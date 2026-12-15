// Parses the printed Rust (syn) and WGSL (naga, validated) of the negation cases of
// tests/generation (F32NegPrint.lean) back and compares the result expression of each function
// with the canonical form of the AST it was printed from (F32NegPrint.rustForm and
// F32NegPrint.wgslForm, written by `lake exe neg-print-cases forms`).
//
// Usage: neg-print-check FORMS RUST_FILE WGSL_FILE
//
// FORMS holds lines `rust|wgsl <tab> name <tab> form`. Prints `MISMATCH` lines and a summary.
// Exit code 0 if every function parsed and matched, 1 if not (a file that does not parse or
// validate counts as a mismatch of every function in it), 2 on a usage error.
use std::collections::BTreeMap;
use std::process::exit;

fn rust_forms(text: &str) -> Result<BTreeMap<String, String>, String> {
    use syn::{BinOp, Expr, Item, Lit, Stmt, Type, UnOp};
    fn form(e: &Expr) -> String {
        match e {
            Expr::Paren(p) => form(&p.expr),
            Expr::Unary(u) if matches!(u.op, UnOp::Neg(_)) => format!("(neg {})", form(&u.expr)),
            Expr::Binary(b) => {
                let op = match b.op {
                    BinOp::Add(_) => "add",
                    BinOp::Sub(_) => "sub",
                    BinOp::Mul(_) => "mul",
                    BinOp::Div(_) => "div",
                    BinOp::Shl(_) => "shl",
                    BinOp::Lt(_) => return format!("(cmp lt {} {})", form(&b.left), form(&b.right)),
                    _ => "other:syn:binop",
                };
                format!("(bin {op} {} {})", form(&b.left), form(&b.right))
            }
            Expr::MethodCall(m) if m.args.is_empty() && ["sqrt", "trunc", "floor"].contains(&m.method.to_string().as_str()) => {
                format!("({} {})", m.method, form(&m.receiver))
            }
            Expr::Call(c) if c.args.len() == 1 && matches!(&*c.func, Expr::Path(p) if path_is(&p.path, &["f32", "from_bits"])) => {
                format!("(from_bits {})", form(&c.args[0]))
            }
            Expr::Cast(c) => match &*c.ty {
                Type::Path(p) if p.path.is_ident("f32") => format!("(as_f32 {})", form(&c.expr)),
                Type::Path(p) if p.path.is_ident("u32") => format!("(as_u32 {})", form(&c.expr)),
                _ => "(other:syn:cast)".into(),
            },
            Expr::Path(p) => match p.path.get_ident() {
                Some(i) => format!("(var {i})"),
                None => "(other:syn:path)".into(),
            },
            Expr::Lit(l) => match &l.lit {
                Lit::Float(f) => format!("(f32 {f})"),
                Lit::Int(i) if i.suffix() == "u32" => format!("(lit u32 {})", i.base10_digits()),
                _ => "(other:syn:lit)".into(),
            },
            Expr::If(i) => match (i.then_branch.stmts.as_slice(), &i.else_branch) {
                ([Stmt::Expr(t, None)], Some((_, f))) => match &**f {
                    Expr::Block(b) => match b.block.stmts.as_slice() {
                        [Stmt::Expr(f, None)] => format!("(if {} {} {})", form(&i.cond), form(t), form(f)),
                        _ => "(other:syn:if)".into(),
                    },
                    _ => "(other:syn:if)".into(),
                },
                _ => "(other:syn:if)".into(),
            },
            Expr::Unary(_) => "(other:syn:unary)".into(),
            Expr::MethodCall(m) => format!("(other:syn:method:{})", m.method),
            Expr::Call(_) => "(other:syn:call)".into(),
            Expr::Block(_) => "(other:syn:block)".into(),
            _ => "(other:syn:expr)".into(),
        }
    }
    fn path_is(p: &syn::Path, names: &[&str]) -> bool {
        p.segments.len() == names.len() && p.segments.iter().zip(names).all(|(s, n)| s.ident == n && s.arguments.is_none())
    }
    let file = syn::parse_file(text).map_err(|e| format!("syn: {e}"))?;
    let mut out = BTreeMap::new();
    for item in &file.items {
        if let Item::Fn(f) = item {
            let result = match f.block.stmts.last() {
                Some(Stmt::Expr(e, None)) => form(e),
                _ => "(no result)".into(),
            };
            out.insert(f.sig.ident.to_string(), result);
        }
    }
    Ok(out)
}

fn wgsl_forms(text: &str) -> Result<BTreeMap<String, String>, String> {
    use naga::{BinaryOperator, Expression, Function, Handle, Literal, MathFunction, ScalarKind, Statement, UnaryOperator};
    fn form(f: &Function, h: Handle<Expression>) -> String {
        match &f.expressions[h] {
            Expression::FunctionArgument(i) => format!("(var {})", f.arguments[*i as usize].name.clone().unwrap_or_default()),
            Expression::Literal(Literal::F32(x)) => format!("(lit f32 0x{:08x})", x.to_bits()),
            Expression::Literal(Literal::U32(n)) => format!("(lit u32 {n})"),
            Expression::Unary { op: UnaryOperator::Negate, expr } => format!("(neg {})", form(f, *expr)),
            Expression::Binary { op, left, right } => {
                let op = match op {
                    BinaryOperator::Add => "bin add",
                    BinaryOperator::Subtract => "bin sub",
                    BinaryOperator::Multiply => "bin mul",
                    BinaryOperator::Divide => "bin div",
                    BinaryOperator::ShiftLeft => "bin shl",
                    BinaryOperator::Less => "cmp lt",
                    other => return format!("(other:naga:{other:?})"),
                };
                format!("({op} {} {})", form(f, *left), form(f, *right))
            }
            Expression::Math { fun, arg, .. } => {
                let name = match fun {
                    MathFunction::Sqrt => "sqrt",
                    MathFunction::Trunc => "trunc",
                    MathFunction::Floor => "floor",
                    other => return format!("(other:naga:{other:?})"),
                };
                format!("({name} {})", form(f, *arg))
            }
            Expression::As { expr, kind: ScalarKind::Float, convert: Some(4) } => format!("(as_f32 {})", form(f, *expr)),
            Expression::As { expr, kind: ScalarKind::Uint, convert: Some(4) } => format!("(as_u32 {})", form(f, *expr)),
            // `bitcast<f32>(e)`: a conversion that keeps the bits (`convert: None`).
            Expression::As { expr, kind: ScalarKind::Float, convert: None } => format!("(from_bits {})", form(f, *expr)),
            Expression::Select { condition, accept, reject } => {
                format!("(if {} {} {})", form(f, *condition), form(f, *accept), form(f, *reject))
            }
            other => format!("(other:naga:{other:?})"),
        }
    }
    let module = naga::front::wgsl::parse_str(text).map_err(|e| format!("naga: {}", e.emit_to_string(text)))?;
    naga::valid::Validator::new(naga::valid::ValidationFlags::all(), naga::valid::Capabilities::empty())
        .validate(&module)
        .map_err(|e| format!("naga validation: {e:?}"))?;
    let mut out = BTreeMap::new();
    for (_, f) in module.functions.iter() {
        let result = f.body.iter().find_map(|s| match s {
            Statement::Return { value: Some(v) } => Some(form(f, *v)),
            _ => None,
        });
        out.insert(f.name.clone().unwrap_or_default(), result.unwrap_or_else(|| "(no result)".into()));
    }
    Ok(out)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 4 {
        eprintln!("usage: neg-print-check FORMS RUST_FILE WGSL_FILE");
        exit(2);
    }
    let read = |p: &str| std::fs::read_to_string(p).unwrap_or_else(|e| {
        eprintln!("cannot read {p}: {e}");
        exit(2)
    });
    let forms = read(&args[1]);
    let rust = rust_forms(&read(&args[2]));
    let wgsl = wgsl_forms(&read(&args[3]));
    for (lang, r) in [("rust", &rust), ("wgsl", &wgsl)] {
        if let Err(e) = r {
            println!("ERROR {lang}: {e}");
        }
    }
    let (mut total, mut ok) = (0, 0);
    for line in forms.lines() {
        let parts: Vec<&str> = line.split('\t').collect();
        let [lang, name, expected] = parts[..] else {
            eprintln!("bad line {line:?}");
            exit(2)
        };
        total += 1;
        let parsed = if lang == "rust" { &rust } else { &wgsl };
        let got = parsed.as_ref().ok().and_then(|m| m.get(name));
        if got.map(String::as_str) == Some(expected) {
            ok += 1;
        } else {
            println!("MISMATCH {lang} {name}\n  printed from {expected}\n  parsed       {got:?}");
        }
    }
    println!("{ok} of {total} functions parsed back to the tree they were printed from");
    exit(if ok == total && total > 0 { 0 } else { 1 });
}
