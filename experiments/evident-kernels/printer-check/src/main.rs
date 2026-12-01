// Parses printed Rust (with syn) and WGSL (with naga) back and compares each function with
// the AST it was printed from, in the canonical form of EvidentKernels.Canonical
// (experiments/evident-kernels/EvidentKernels/Canonical.lean).
//
// Usage: printer-check ASTS RUST_ROOT WGSL_ROOT
//
// ASTS holds lines `<rust|wgsl> <domain>/<model> <function> <canonical form>`
// (`lake exe generate asts`). For each line, the function of that name is read from
// RUST_ROOT/<domain>/<model>.rs or WGSL_ROOT/<domain>/<model>.wesl (in which `public ` at
// the start of a line, before `fn `, is removed), written in the canonical form and
// compared with the line. Each WGSL file must pass the naga validator and hold no function
// that ASTS does not list. Prints one line per function: `ok`, `MISMATCH` (followed by both
// forms) or `ERROR` (the file or the function could not be read into the form, followed by
// the reason), then `<lang> <domain>/<model> <function>`. Exit code 0 if every function is
// ok, 1 if not, 2 on a usage or input error.
use std::collections::{BTreeMap, HashSet};
use std::path::Path;
use std::process::exit;

fn usage_error(msg: String) -> ! {
    eprintln!("{msg}");
    exit(2);
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 4 {
        usage_error("usage: printer-check ASTS RUST_ROOT WGSL_ROOT".to_string());
    }
    let asts = std::fs::read_to_string(&args[1])
        .unwrap_or_else(|e| usage_error(format!("cannot read {}: {e}", args[1])));
    // (lang, module) -> [(function, expected form)], in the order of ASTS.
    let mut files: BTreeMap<(String, String), Vec<(String, String)>> = BTreeMap::new();
    for line in asts.lines() {
        let mut parts = line.splitn(4, ' ');
        match (parts.next(), parts.next(), parts.next(), parts.next()) {
            (Some(lang @ ("rust" | "wgsl")), Some(module), Some(name), Some(form)) => files
                .entry((lang.to_string(), module.to_string()))
                .or_default()
                .push((name.to_string(), form.to_string())),
            _ => usage_error(format!("{}: bad line {line:?}", args[1])),
        }
    }
    if files.is_empty() {
        usage_error(format!("{}: no functions", args[1]));
    }
    let mut total = 0;
    let mut ok = 0;
    for ((lang, module), fns) in &files {
        let names: Vec<&str> = fns.iter().map(|(n, _)| n.as_str()).collect();
        let parsed = if lang == "rust" {
            let path = Path::new(&args[2]).join(format!("{module}.rs"));
            read(&path).and_then(|text| rust::functions(&text, &names))
        } else {
            let path = Path::new(&args[3]).join(format!("{module}.wesl"));
            read(&path).and_then(|text| wgsl::functions(&strip_public(&text), &names))
        };
        for (name, expected) in fns {
            total += 1;
            let got = match &parsed {
                Ok(forms) => forms
                    .get(name.as_str())
                    .cloned()
                    .unwrap_or_else(|| Err("no function of this name in the file".to_string())),
                Err(e) => Err(e.clone()),
            };
            match got {
                Ok(form) if &form == expected => {
                    ok += 1;
                    println!("ok {lang} {module} {name}");
                }
                Ok(form) => {
                    println!("MISMATCH {lang} {module} {name}");
                    println!("  AST:    {expected}");
                    println!("  parsed: {form}");
                }
                Err(e) => {
                    println!("ERROR {lang} {module} {name}");
                    for l in e.lines() {
                        println!("  {l}");
                    }
                }
            }
        }
    }
    println!("{ok} of {total} functions match the AST they were printed from");
    exit(if ok == total { 0 } else { 1 });
}

fn read(path: &Path) -> Result<String, String> {
    std::fs::read_to_string(path).map_err(|e| format!("cannot read {}: {e}", path.display()))
}

/// The WESL text as WGSL: `public ` removed before `fn ` at the start of each line, as
/// check.sh does before it runs naga.
fn strip_public(text: &str) -> String {
    text.lines()
        .map(|l| match l.strip_prefix("public fn ") {
            Some(r) => format!("fn {r}"),
            None => l.to_string(),
        })
        .collect::<Vec<_>>()
        .join("\n")
}

/// The canonical form of a function.
fn fn_form(name: &str, params: &[(String, String)], ret: &str, body: &[String], result: &str) -> String {
    let params: String = params.iter().map(|(p, t)| format!(" ({p} {t})")).collect();
    let body: String = body.iter().map(|s| format!(" {s}")).collect();
    format!("(fn {name} (params{params}) (ret {ret}) (body{body}) (result {result}))")
}

/// The functions of a file, each as its canonical form or the reason it has none.
type Forms = BTreeMap<String, Result<String, String>>;

mod rust {
    use super::{fn_form, Forms};
    use syn::{BinOp, Expr, FnArg, Item, Lit, Pat, ReturnType, Stmt, Type, UnOp, Visibility};

    /// The top-level functions `names` of the Rust file `text`, parsed with syn.
    pub fn functions(text: &str, names: &[&str]) -> Result<Forms, String> {
        let file = syn::parse_file(text).map_err(|e| format!("syn cannot parse the file: {e}"))?;
        let mut out = Forms::new();
        for item in &file.items {
            if let Item::Fn(f) = item {
                let name = f.sig.ident.to_string();
                if names.contains(&name.as_str()) && out.insert(name.clone(), function(f)).is_some() {
                    return Err(format!("two functions named {name}"));
                }
            }
        }
        Ok(out)
    }

    fn function(f: &syn::ItemFn) -> Result<String, String> {
        if !matches!(f.vis, Visibility::Public(_)) {
            return Err("not `pub`".into());
        }
        if f.attrs.iter().any(|a| !a.path().is_ident("doc")) {
            return Err("an attribute other than a doc comment".into());
        }
        let s = &f.sig;
        if s.constness.is_some()
            || s.asyncness.is_some()
            || s.unsafety.is_some()
            || s.abi.is_some()
            || !s.generics.params.is_empty()
            || s.generics.where_clause.is_some()
            || s.variadic.is_some()
        {
            return Err("a qualifier, generics or a variadic in the signature".into());
        }
        let mut params = Vec::new();
        for a in &s.inputs {
            let FnArg::Typed(t) = a else {
                return Err("a receiver parameter".into());
            };
            params.push((ident_pat(&t.pat, false)?, ty(&t.ty)?));
        }
        // A function without a result type (one that updates an array in place) has no tail
        // expression; its form has `none` for both.
        let (ret, body, result) = match &s.output {
            ReturnType::Type(_, t) => {
                let Some((Stmt::Expr(result, None), body)) = f.block.stmts.split_last() else {
                    return Err("the body does not end with a tail expression".into());
                };
                (ty(t)?, body, expr(result)?)
            }
            ReturnType::Default => {
                if let Some(Stmt::Expr(_, None)) = f.block.stmts.last() {
                    return Err("a tail expression in a function without a result type".into());
                }
                ("none".to_string(), &f.block.stmts[..], "none".to_string())
            }
        };
        let body = body.iter().map(stmt).collect::<Result<Vec<_>, _>>()?;
        Ok(fn_form(&s.ident.to_string(), &params, &ret, &body, &result))
    }

    /// A plain identifier pattern, with `mut` exactly when `mutable`.
    fn ident_pat(p: &Pat, mutable: bool) -> Result<String, String> {
        match p {
            Pat::Ident(i)
                if i.attrs.is_empty()
                    && i.by_ref.is_none()
                    && i.subpat.is_none()
                    && i.mutability.is_some() == mutable =>
            {
                Ok(i.ident.to_string())
            }
            _ => Err(format!("a pattern other than {}an identifier", if mutable { "`mut` " } else { "" })),
        }
    }

    /// A type: a single identifier, an array `[T; N]` with an integer literal `N`, written
    /// `(array T N)`, or a reference `&mut T` (`(ref_mut T)`) or `&T` (`(ref T)`) without a
    /// lifetime.
    fn ty(t: &Type) -> Result<String, String> {
        match t {
            Type::Path(p) if p.qself.is_none() => p
                .path
                .get_ident()
                .map(|i| i.to_string())
                .ok_or_else(|| "a type other than a single identifier".into()),
            Type::Array(a) => match &a.len {
                Expr::Lit(syn::ExprLit { lit: Lit::Int(n), attrs }) if attrs.is_empty() => {
                    let suffix = if n.suffix().is_empty() { String::new() } else { n.suffix().to_string() };
                    Ok(format!("(array {} {}{suffix})", ty(&a.elem)?, n.base10_digits()))
                }
                _ => Err("an array type whose length is not an integer literal".into()),
            },
            Type::Reference(r) if r.lifetime.is_none() => {
                Ok(format!("({} {})", if r.mutability.is_some() { "ref_mut" } else { "ref" }, ty(&r.elem)?))
            }
            _ => Err("a type other than an identifier, an array or a reference".into()),
        }
    }

    fn stmt(s: &Stmt) -> Result<String, String> {
        match s {
            Stmt::Local(l) if l.attrs.is_empty() => {
                // `let mut x = e;` or `let x = e;`
                let (kind, name) = match ident_pat(&l.pat, true) {
                    Ok(n) => ("let_mut", n),
                    Err(_) => ("let", ident_pat(&l.pat, false)?),
                };
                match &l.init {
                    Some(init) if init.diverge.is_none() => Ok(format!("({kind} {name} {})", expr(&init.expr)?)),
                    _ => Err(format!("`let {name}` without a plain initializer")),
                }
            }
            // `*x = e;`
            Stmt::Expr(Expr::Assign(a), Some(_)) if a.attrs.is_empty() => match &*a.left {
                Expr::Unary(u) if u.attrs.is_empty() && matches!(u.op, UnOp::Deref(_)) => {
                    Ok(format!("(assign_deref {} {})", place(&u.expr)?, expr(&a.right)?))
                }
                _ => Ok(format!("(assign {} {})", place(&a.left)?, expr(&a.right)?)),
            },
            Stmt::Expr(Expr::Binary(b), Some(_)) if b.attrs.is_empty() => {
                let op = match b.op {
                    BinOp::BitXorAssign(_) => "xor",
                    BinOp::ShlAssign(_) => "shl",
                    BinOp::ShrAssign(_) => "shr",
                    BinOp::MulAssign(_) => "mul",
                    BinOp::DivAssign(_) => "div",
                    _ => return Err("an expression statement that is not an assignment".into()),
                };
                Ok(format!("(op_assign {op} {} {})", place(&b.left)?, expr(&b.right)?))
            }
            _ => Err("a statement other than `let mut`, `let`, an assignment or a compound assignment".into()),
        }
    }

    /// A variable: a path of one identifier.
    fn place(e: &Expr) -> Result<String, String> {
        match e {
            Expr::Path(p) if p.attrs.is_empty() && p.qself.is_none() => p
                .path
                .get_ident()
                .map(|i| i.to_string())
                .ok_or_else(|| "a path that is not a variable".into()),
            _ => Err("an assigned place that is not a variable".into()),
        }
    }

    fn expr(e: &Expr) -> Result<String, String> {
        match e {
            Expr::Path(_) => Ok(format!("(var {})", place(e)?)),
            Expr::Paren(p) if p.attrs.is_empty() => expr(&p.expr),
            Expr::Binary(b) if b.attrs.is_empty() => {
                let op = match b.op {
                    BinOp::BitXor(_) => "xor",
                    BinOp::Shl(_) => "shl",
                    BinOp::Shr(_) => "shr",
                    BinOp::Mul(_) => "mul",
                    BinOp::Div(_) => "div",
                    BinOp::Rem(_) => "rem",
                    _ => return Err("a binary operator other than ^, <<, >>, *, / and %".into()),
                };
                Ok(format!("(bin {op} {} {})", expr(&b.left)?, expr(&b.right)?))
            }
            // `if a < b { t } else { f }`: a comparison as the condition, and one expression
            // in each block.
            Expr::If(i) if i.attrs.is_empty() => {
                let Some((_, else_branch)) = &i.else_branch else {
                    return Err("an `if` without `else`".into());
                };
                let Expr::Block(f) = &**else_branch else {
                    return Err("an `else if`".into());
                };
                if !f.attrs.is_empty() || f.label.is_some() {
                    return Err("an `else` block with an attribute or a label".into());
                }
                Ok(format!("(if {} {} {})", comparison(&i.cond)?, block(&i.then_branch)?, block(&f.block)?))
            }
            Expr::Array(a) if a.attrs.is_empty() => {
                let elems = a.elems.iter().map(|e| expr(e).map(|f| format!(" {f}"))).collect::<Result<String, _>>()?;
                Ok(format!("(array{elems})"))
            }
            Expr::Index(i) if i.attrs.is_empty() => Ok(format!("(index {} {})", expr(&i.expr)?, expr(&i.index)?)),
            Expr::MethodCall(m) if m.attrs.is_empty() && m.turbofish.is_none() => {
                let [arg] = m.args.iter().collect::<Vec<_>>()[..] else {
                    return Err(format!("the method call {} with other than one argument", m.method));
                };
                Ok(format!("(method {} {} {})", m.method, expr(&m.receiver)?, expr(arg)?))
            }
            Expr::Lit(l) if l.attrs.is_empty() => match &l.lit {
                // base10_digits is the value in decimal, whatever the base of the text.
                Lit::Int(i) if i.suffix().is_empty() => Ok(format!("(lit {})", i.base10_digits())),
                Lit::Int(i) => Ok(format!("(lit {} {})", i.base10_digits(), i.suffix())),
                Lit::Float(f) => {
                    let digits = f.base10_digits();
                    if digits.contains(['e', 'E']) {
                        return Err(format!("the float literal {digits} has an exponent"));
                    }
                    let Some((int, frac)) = digits.split_once('.') else {
                        return Err(format!("the float literal {digits} has no decimal point"));
                    };
                    let m: u128 = format!("{int}{frac}")
                        .parse()
                        .map_err(|e| format!("the float literal {digits}: {e}"))?;
                    let suffix = if f.suffix().is_empty() { String::new() } else { format!(" {}", f.suffix()) };
                    Ok(format!("(f32 {m} {}{suffix})", frac.len()))
                }
                _ => Err("a literal other than an integer or a float".into()),
            },
            _ => Err(
                "an expression other than a variable, a literal, a parenthesized or a binary expression, an if expression, a method call, an array or an index"
                    .into(),
            ),
        }
    }

    /// The condition of an `if`: `a == b` or `a < b`, written `(cmp eq A B)` or
    /// `(cmp lt A B)`.
    fn comparison(e: &Expr) -> Result<String, String> {
        match e {
            Expr::Binary(b) if b.attrs.is_empty() => {
                let op = match b.op {
                    BinOp::Eq(_) => "eq",
                    BinOp::Lt(_) => "lt",
                    _ => return Err("a condition other than a comparison == or <".into()),
                };
                Ok(format!("(cmp {op} {} {})", expr(&b.left)?, expr(&b.right)?))
            }
            _ => Err("a condition that is not a comparison".into()),
        }
    }

    /// A block that holds one tail expression and nothing else.
    fn block(b: &syn::Block) -> Result<String, String> {
        match &b.stmts[..] {
            [Stmt::Expr(e, None)] => expr(e),
            _ => Err("a block of an `if` that is not one tail expression".into()),
        }
    }
}

mod wgsl {
    use super::{fn_form, Forms, HashSet};
    use naga::{
        AddressSpace, ArraySize, BinaryOperator, Expression, Function, Handle, Literal, LocalVariable, Module, Scalar, Span,
        Statement, TypeInner,
    };

    /// The functions of the WGSL text, parsed and validated with naga. Every function of the
    /// module must be one of `names`.
    pub fn functions(text: &str, names: &[&str]) -> Result<Forms, String> {
        let module = naga::front::wgsl::parse_str(text)
            .map_err(|e| format!("naga cannot parse the file:\n{}", e.emit_to_string(text)))?;
        naga::valid::Validator::new(naga::valid::ValidationFlags::all(), naga::valid::Capabilities::empty())
            .validate(&module)
            .map_err(|e| format!("naga rejects the file:\n{}", e.emit_to_string(text)))?;
        if !module.entry_points.is_empty() {
            return Err("the file has an entry point".into());
        }
        let mut out = Forms::new();
        for (_, f) in module.functions.iter() {
            let name = f.name.clone().unwrap_or_default();
            if !names.contains(&name.as_str()) {
                return Err(format!("the file has a function {name:?} without an AST"));
            }
            if out.insert(name.clone(), function(&module, f)).is_some() {
                return Err(format!("two functions named {name}"));
            }
        }
        Ok(out)
    }

    fn ty(module: &Module, t: Handle<naga::Type>) -> String {
        match module.types[t].inner {
            TypeInner::Scalar(Scalar::U32) => "u32".into(),
            TypeInner::Scalar(Scalar::I32) => "i32".into(),
            TypeInner::Scalar(Scalar::F32) => "f32".into(),
            TypeInner::Array { base, size: ArraySize::Constant(n), .. } => format!("(array {} {n})", ty(module, base)),
            TypeInner::Pointer { base, space: AddressSpace::Function } => format!("(ptr function {})", ty(module, base)),
            ref other => format!("{other:?}").replace(' ', ""),
        }
    }

    fn start(span: Span) -> Result<usize, String> {
        span.to_range()
            .map(|r| r.start)
            .ok_or_else(|| "a declaration or statement without a source span".to_string())
    }

    /// The function in canonical form. naga keeps a `var` whose initializer is a constant
    /// as a local variable with that initializer and no statement, and turns any other
    /// `var` into a local variable without initializer and a store. A `let` is a named
    /// expression, emitted where the `let` is; a read of it is the same expression. A store
    /// through a pointer parameter is `*p = e;`. The declarations and statements are put back
    /// in source order by their spans; the first store to a variable without initializer is
    /// its declaration. A function without a result type has `none` as its result type and
    /// result; naga may end its body with a `return;`, which is not in the form.
    fn function(module: &Module, f: &Function) -> Result<String, String> {
        let mut params = Vec::new();
        for a in &f.arguments {
            if a.binding.is_some() {
                return Err("a parameter with a binding".into());
            }
            params.push((a.name.clone().ok_or("a parameter without a name")?, ty(module, a.ty)));
        }
        let ret = match &f.result {
            Some(r) if r.binding.is_none() => ty(module, r.ty),
            None => "none".to_string(),
            _ => return Err("a result with a binding".into()),
        };
        let reader = Reader { module, f, params: &params };
        // (source position, statement in canonical form); the return is kept apart.
        let mut stmts: Vec<(usize, String)> = Vec::new();
        let mut declared: HashSet<Handle<LocalVariable>> = HashSet::new();
        for (h, v) in f.local_variables.iter() {
            if let Some(init) = v.init {
                let form = format!("(var {} {})", reader.local(h)?, reader.expr(init)?);
                stmts.push((start(f.local_variables.get_span(h))?, form));
                declared.insert(h);
            }
        }
        // The expressions emitted since the last store or return: each store or return must
        // use exactly these, so that every read happens at the statement that uses it.
        let mut emitted: HashSet<Handle<Expression>> = HashSet::new();
        let mut result = None;
        let mut returned = false;
        for (s, span) in f.body.span_iter() {
            if returned {
                return Err("a statement after the return".into());
            }
            match s {
                Statement::Emit(range) => {
                    emitted.extend(range.clone());
                    // Each `let` in the range: its initializer is used here.
                    for h in range.clone() {
                        if let Some(name) = f.named_expressions.get(&h) {
                            let form = format!("(let {name} {})", reader.unnamed(h)?);
                            reader.take_emitted_unnamed(h, &mut emitted)?;
                            stmts.push((start(f.expressions.get_span(h))?, form));
                        }
                    }
                }
                Statement::Store { pointer, value } => {
                    let form = reader.expr(*value)?;
                    reader.take_emitted(*value, &mut emitted)?;
                    match f.expressions[*pointer] {
                        Expression::LocalVariable(v) => {
                            let kind = if declared.insert(v) { "var" } else { "assign" };
                            stmts.push((start(*span)?, format!("({kind} {} {form})", reader.local(v)?)));
                        }
                        Expression::FunctionArgument(i) => {
                            stmts.push((start(*span)?, format!("(assign_deref {} {form})", params[i as usize].0)));
                        }
                        _ => return Err("a store to something other than a local variable or a parameter".into()),
                    }
                }
                Statement::Return { value: Some(v) } => {
                    let form = reader.expr(*v)?;
                    reader.take_emitted(*v, &mut emitted)?;
                    result = Some(form);
                    returned = true;
                }
                Statement::Return { value: None } if f.result.is_none() => returned = true,
                _ => return Err(format!("a statement other than a store or a return: {s:?}")),
            }
        }
        if !emitted.is_empty() {
            return Err("expressions emitted that no statement uses".into());
        }
        let result = match (result, &f.result) {
            (Some(r), Some(_)) => r,
            (None, None) => "none".to_string(),
            _ => return Err("no return in a function with a result type".into()),
        };
        stmts.sort_by_key(|(p, _)| *p);
        let body: Vec<String> = stmts.into_iter().map(|(_, s)| s).collect();
        Ok(fn_form(f.name.as_deref().unwrap_or(""), &params, &ret, &body, &result))
    }

    struct Reader<'a> {
        module: &'a Module,
        f: &'a Function,
        params: &'a [(String, String)],
    }

    impl Reader<'_> {
        fn local(&self, v: Handle<LocalVariable>) -> Result<String, String> {
            self.f.local_variables[v].name.clone().ok_or_else(|| "a variable without a name".into())
        }

        /// An expression; a named expression (a `let`) is a read of its name.
        fn expr(&self, h: Handle<Expression>) -> Result<String, String> {
            match self.f.named_expressions.get(&h) {
                Some(name) => Ok(format!("(var {name})")),
                None => self.unnamed(h),
            }
        }

        /// An element of a pointer parameter to an array: `(*p)[i]`, an `AccessIndex` or an
        /// `Access` on the parameter.
        fn element(&self, h: Handle<Expression>) -> Result<String, String> {
            let (base, index) = match self.f.expressions[h] {
                Expression::AccessIndex { base, index } => (base, format!("(lit u32 {index})")),
                Expression::Access { base, index } => (base, self.expr(index)?),
                _ => return Err("a load from something other than a local variable or an array element".into()),
            };
            match self.f.expressions[base] {
                Expression::FunctionArgument(i) => {
                    Ok(format!("(index (deref (var {})) {index})", self.params[i as usize].0))
                }
                _ => Err("an element of something other than a pointer parameter".into()),
            }
        }

        /// The expression itself, also when it is named.
        fn unnamed(&self, h: Handle<Expression>) -> Result<String, String> {
            match &self.f.expressions[h] {
                Expression::FunctionArgument(i) => Ok(format!("(var {})", self.params[*i as usize].0)),
                Expression::Load { pointer } => match self.f.expressions[*pointer] {
                    Expression::LocalVariable(v) => Ok(format!("(var {})", self.local(v)?)),
                    _ => self.element(*pointer),
                },
                Expression::Compose { ty: t, components } => match self.module.types[*t].inner {
                    TypeInner::Array { base, size: ArraySize::Constant(n), .. } => {
                        let elems =
                            components.iter().map(|c| self.expr(*c).map(|f| format!(" {f}"))).collect::<Result<String, _>>()?;
                        Ok(format!("(array {} {n}{elems})", ty(self.module, base)))
                    }
                    _ => Err("a value constructor of a type other than a fixed-size array".into()),
                },
                Expression::Binary { op, left, right } => {
                    let (kind, op) = match op {
                        BinaryOperator::ExclusiveOr => ("bin", "xor"),
                        BinaryOperator::ShiftLeft => ("bin", "shl"),
                        BinaryOperator::ShiftRight => ("bin", "shr"),
                        BinaryOperator::Add => ("bin", "add"),
                        BinaryOperator::Multiply => ("bin", "mul"),
                        BinaryOperator::Divide => ("bin", "div"),
                        BinaryOperator::Modulo => ("bin", "rem"),
                        BinaryOperator::Equal => ("cmp", "eq"),
                        BinaryOperator::Less => ("cmp", "lt"),
                        other => return Err(format!("the binary operator {other:?}")),
                    };
                    Ok(format!("({kind} {op} {} {})", self.expr(*left)?, self.expr(*right)?))
                }
                // `select(f, t, c)`: naga's `accept` is the value when `c` holds.
                Expression::Select { condition, accept, reject } => Ok(format!(
                    "(select {} {} {})",
                    self.expr(*condition)?,
                    self.expr(*accept)?,
                    self.expr(*reject)?
                )),
                Expression::Literal(l) => Ok(match l {
                    Literal::U32(n) => format!("(lit u32 {n})"),
                    Literal::I32(n) => format!("(lit i32 {n})"),
                    // naga holds the value, not the digits, so this never equals a decimal
                    // literal of the AST.
                    Literal::F32(x) => format!("(lit f32 0x{:08x})", x.to_bits()),
                    other => format!("(lit {other:?})"),
                }),
                other => Err(format!("the expression {other:?}")),
            }
        }

        /// Removes from `emitted` the expressions of the tree at `h` that naga emits (all
        /// but literals, arguments, variable references and named expressions, which their
        /// `let` uses). Fails if one of them was not emitted since the last statement, or if
        /// other emitted expressions remain.
        fn take_emitted(&self, h: Handle<Expression>, emitted: &mut HashSet<Handle<Expression>>) -> Result<(), String> {
            self.take(h, emitted, false)?;
            if emitted.is_empty() {
                Ok(())
            } else {
                Err("expressions emitted before a statement that does not use them".into())
            }
        }

        /// Removes the expressions of the tree of the initializer of a `let` at `h`.
        fn take_emitted_unnamed(
            &self,
            h: Handle<Expression>,
            emitted: &mut HashSet<Handle<Expression>>,
        ) -> Result<(), String> {
            self.take(h, emitted, true)
        }

        fn take(&self, h: Handle<Expression>, emitted: &mut HashSet<Handle<Expression>>, root_named: bool) -> Result<(), String> {
            let mut stack = vec![(h, root_named)];
            while let Some((e, own)) = stack.pop() {
                if !own && self.f.named_expressions.contains_key(&e) {
                    continue;
                }
                match &self.f.expressions[e] {
                    Expression::Literal(_) | Expression::FunctionArgument(_) | Expression::LocalVariable(_) => {}
                    Expression::Load { pointer } => {
                        if !emitted.remove(&e) {
                            return Err("a load not emitted right before the statement that uses it".into());
                        }
                        stack.push((*pointer, false));
                    }
                    Expression::Binary { left, right, .. } => {
                        if !emitted.remove(&e) {
                            return Err("an operation not emitted right before the statement that uses it".into());
                        }
                        stack.push((*left, false));
                        stack.push((*right, false));
                    }
                    Expression::AccessIndex { base, .. } => {
                        if !emitted.remove(&e) {
                            return Err("an element access not emitted right before the statement that uses it".into());
                        }
                        stack.push((*base, false));
                    }
                    Expression::Access { base, index } => {
                        if !emitted.remove(&e) {
                            return Err("an element access not emitted right before the statement that uses it".into());
                        }
                        stack.push((*base, false));
                        stack.push((*index, false));
                    }
                    Expression::Compose { components, .. } => {
                        if !emitted.remove(&e) {
                            return Err("a value constructor not emitted right before the statement that uses it".into());
                        }
                        stack.extend(components.iter().map(|c| (*c, false)));
                    }
                    Expression::Select { condition, accept, reject } => {
                        if !emitted.remove(&e) {
                            return Err("a select not emitted right before the statement that uses it".into());
                        }
                        stack.push((*condition, false));
                        stack.push((*accept, false));
                        stack.push((*reject, false));
                    }
                    other => return Err(format!("the expression {other:?}")),
                }
            }
            Ok(())
        }
    }
}
