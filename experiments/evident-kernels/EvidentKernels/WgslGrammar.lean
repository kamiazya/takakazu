import EvidentKernels.Canonical

/-!
# Printed WGSL read with the rules of the WGSL grammar (a subset)

naga accepts WGSL that the grammar of the WGSL specification rejects: it reads
`x ^ x << 13u` as `x ^ (x << 13u)`, although an operand of `^` must be a
`unary_expression` (WGSL § 8.19 Expression Grammar Summary), and it gives an unsuffixed
literal the type its context asks for. So a check through naga alone does not catch a
printer that drops parentheses where the grouping that naga picks is the intended one, nor
a printer that drops the suffix `u` where WGSL converts the literal to `u32`.

This module reads WGSL text with the productions of the WGSL grammar (W3C Candidate
Recommendation Draft, 28 November 2026, https://www.w3.org/TR/2026/CRD-WGSL-20261128/),
restricted to the forms that `Evidentc.Wgsl.U32FnDef.print` and `FnDef.print` use for the
`u32` subset, and writes each function in the canonical form of `EvidentKernels.Canonical`.
Every text it accepts is derived by the listed productions only, so it is a WGSL
translation unit (up to the semantic rules, which naga checks), and the tree it writes is
the one the grammar gives. A text that uses any other production is rejected, even where
it is valid WGSL: the check is strict, not complete. The README of this experiment lists
each production of the subset next to the rule of the specification it restricts.

Unlike naga's IR, the form keeps the suffix of a literal: `13u` is `(lit u32 13)`, `13` is
`(lit abstract_int 13)` (an `AbstractInt`, WGSL § 3.5.2), so a dropped suffix shows even
where WGSL would convert the literal to `u32`.

Tokens (WGSL § 3.1, § 3.3, § 3.5.2, § 3.7, § 3.9, § 16): comments are removed first; a
block comment is not in the subset. At each position the lexer takes the longest WGSL token,
or stops when that token is not in the subset (a floating point or hexadecimal literal, an
identifier with a non-ASCII code point, a reserved word). Template lists (§ 3.9 Template
Lists) are in the subset only after the identifiers `array` and `ptr`, with `<` right after
the identifier: there the lexer marks `<` as `_template_args_start`, and each `>` up to the
matching one as `_template_args_end`, as the template list discovery of § 3.9 does (so the
`>>` that ends `ptr<function, array<u32, 4>>` is two template ends, not a shift). Inside a
template list the parser accepts only identifiers, decimal integer literals, `,` and nested
template lists, which have no `<` or `>` of their own, so the discovery finds the same
`>`. Elsewhere the parser accepts `>` only inside `>>` and `->`, and `<` only inside `<<`
and as the comparison `a < b` (§ 8.9) between two `unary_expression`s, which the subset
writes only as an `expression`: the argument of a call or an expression in parentheses. The
discovery pops a candidate `ident <` at once when the next code point is `<`; a candidate
`ident <` of a comparison is popped by the `)` that closes the enclosing call or
parentheses, and no `>` comes before it at its nesting depth, because the right operand is a
`unary_expression`, whose `>` tokens are all inside parentheses or template lists of their
own. So there the longest token is also the token that the context-aware tokenizer of § 3.1
returns, and `<` of a comparison is `_less_than`.

What is assumed, not checked: that the WGSL grammar is unambiguous (§ 3.1 says it is
parsed with an LALR(1) parser), so that the tree written here is the only one; and that the
productions below are copied correctly from the specification. Nothing here is proven.
-/

namespace EvidentKernels.WgslGrammar

open Canonical (fnForm)

inductive Tok where
  | ident (s : String)
  | kw (s : String)
  /-- An integer literal: its value and its suffix (`""`, `"i"` or `"u"`). -/
  | int (n : Nat) (suffix : String)
  | sym (s : String)
  /-- `_template_args_start` (§ 3.9). -/
  | tmplStart
  /-- `_template_args_end` (§ 3.9). -/
  | tmplEnd
  deriving Repr, DecidableEq, Inhabited

def Tok.show : Tok → String
  | .ident s => s!"the identifier {s}"
  | .kw s => s!"the keyword {s}"
  | .int n s => s!"the literal {n}{s}"
  | .sym s => s!"'{s}'"
  | .tmplStart => "the start of a template list"
  | .tmplEnd => "the end of a template list"

/-- Blankspace, WGSL § 3.2. -/
def blank (c : Char) : Bool :=
  [0x20, 0x09, 0x0A, 0x0B, 0x0C, 0x0D, 0x85, 0x200E, 0x200F, 0x2028, 0x2029].contains c.toNat

/-- The code points that start a line break, WGSL § 3.2; a line-ending comment ends
before them (§ 3.3). -/
def lineBreak (c : Char) : Bool :=
  [0x0A, 0x0B, 0x0C, 0x0D, 0x85, 0x2028, 0x2029].contains c.toNat

/-- WGSL § 16.1. -/
def keywords : List String :=
  ["alias", "break", "case", "const", "const_assert", "continue", "continuing", "default",
   "diagnostic", "discard", "else", "enable", "false", "fn", "for", "if", "let", "loop",
   "override", "requires", "return", "struct", "switch", "true", "var", "while"]

/-- WGSL § 16.2. -/
def reserved : List String :=
  ["NULL", "Self", "abstract", "active", "alignas", "alignof", "as", "asm", "asm_fragment",
   "async", "attribute", "auto", "await", "become", "cast", "catch", "class", "co_await",
   "co_return", "co_yield", "coherent", "column_major", "common", "compile",
   "compile_fragment", "concept", "const_cast", "consteval", "constexpr", "constinit",
   "crate", "debugger", "decltype", "delete", "demote", "demote_to_helper", "do",
   "dynamic_cast", "enum", "explicit", "export", "extends", "extern", "external",
   "fallthrough", "filter", "final", "finally", "friend", "from", "fxgroup", "get", "goto",
   "groupshared", "highp", "impl", "implements", "import", "inline", "instanceof",
   "interface", "layout", "lowp", "macro", "macro_rules", "match", "mediump", "meta", "mod",
   "module", "move", "mut", "mutable", "namespace", "new", "nil", "noexcept", "noinline",
   "nointerpolation", "non_coherent", "noncoherent", "noperspective", "null", "nullptr",
   "of", "operator", "package", "packoffset", "partition", "pass", "patch",
   "pixelfragment", "precise", "precision", "premerge", "priv", "protected", "pub",
   "public", "readonly", "ref", "regardless", "register", "reinterpret_cast", "require",
   "resource", "restrict", "self", "set", "shared", "sizeof", "smooth", "snorm", "static",
   "static_assert", "static_cast", "std", "subroutine", "super", "target", "template",
   "this", "thread_local", "throw", "trait", "try", "type", "typedef", "typeid", "typename",
   "typeof", "union", "unless", "unorm", "unsafe", "unsized", "use", "using", "varying",
   "virtual", "volatile", "wgsl", "where", "with", "writeonly", "yield"]

/-- The syntactic tokens of WGSL § 16.3 other than `_`, longest first. -/
def syms : List String :=
  ["<<=", ">>=",
   "&&", "->", "==", "!=", ">=", ">>", "<=", "<<", "--", "++", "||", "+=", "-=", "*=", "/=",
   "%=", "&=", "|=", "^=",
   "&", "@", "/", "!", "[", "]", "{", "}", ":", ",", "=", ">", "<", "%", "-", ".", "+", "|",
   "(", ")", ";", "*", "~", "^"]

def identChar (c : Char) : Bool := c.isAlphanum || c == '_'

/-- The identifiers after which a template list is in the subset (type-generators, § 6.10). -/
def templated : List String := ["array", "ptr"]

/-- The tokens of `cs`, comments and blankspace removed. `depth` is the number of template
lists open. -/
partial def lex (cs : List Char) (acc : Array Tok := #[]) (depth : Nat := 0) :
    Except String (Array Tok) :=
  match cs with
  | [] => if depth == 0 then .ok acc else .error "a template list is not closed"
  | '/' :: '/' :: rest => lex (rest.dropWhile (!lineBreak ·)) acc depth
  | '/' :: '*' :: _ => .error "a block comment (not in the subset)"
  | '>' :: rest =>
    if depth > 0 then lex rest (acc.push .tmplEnd) (depth - 1)
    else match syms.find? (·.toList.isPrefixOf cs) with
      | some s => lex (cs.drop s.length) (acc.push (.sym s)) depth
      | none => .error "'>' does not start a WGSL token in the subset"
  | c :: rest =>
    if blank c then lex rest acc depth
    else if c.isDigit then
      let digits := cs.takeWhile Char.isDigit
      let rest := cs.drop digits.length
      let s := String.mk digits
      if c == '0' && (rest.head? == some 'x' || rest.head? == some 'X') then
        .error s!"a hexadecimal literal after {s} (not in the subset)"
      else if rest.head?.any (['.', 'e', 'E', 'f', 'h'].contains ·) then
        .error s!"a floating point literal at {s} (not in the subset)"
      else if c == '0' && digits.length > 1 then
        .error s!"the integer literal {s} has a leading zero (WGSL § 3.5.2)"
      else
        let (suffix, rest) := match rest with
          | 'u' :: r => ("u", r)
          | 'i' :: r => ("i", r)
          | r => ("", r)
        lex rest (acc.push (.int s.toNat! suffix)) depth
    else if c.isAlpha || c == '_' then
      let w := cs.takeWhile identChar
      let rest := cs.drop w.length
      let s := String.mk w
      if rest.head?.any (fun d => d.toNat ≥ 0x80 && !blank d) then
        .error s!"a non-ASCII code point after {s} (not in the subset)"
      else if s == "_" then lex rest (acc.push (.sym "_")) depth
      else if s.startsWith "__" then .error s!"{s} starts with __ (WGSL § 3.7)"
      else if keywords.contains s then lex rest (acc.push (.kw s)) depth
      else if reserved.contains s then .error s!"{s} is a reserved word (WGSL § 16.2)"
      else match rest with
        | '<' :: r =>
          if r.head? == some '<' || r.head? == some '=' then lex rest (acc.push (.ident s)) depth
          else if templated.contains s then
            lex r ((acc.push (.ident s)).push .tmplStart) (depth + 1)
          else .error s!"a template list after {s} (not in the subset)"
        | _ => lex rest (acc.push (.ident s)) depth
    else
      match syms.find? (·.toList.isPrefixOf cs) with
      | some s => lex (cs.drop s.length) (acc.push (.sym s)) depth
      | none => .error s!"{c.quote} does not start a WGSL token in the subset"

abbrev P := StateT (List Tok) (Except String)

def peek : P (Option Tok) := return (← get).head?

def next (what : String) : P Tok := do
  match ← get with
  | [] => throw s!"expected {what}, found the end of the text"
  | t :: ts => set ts; pure t

def expect (t : Tok) : P Unit := do
  let u ← next t.show
  unless u == t do throw s!"expected {t.show}, found {u.show}"

def ident : P String := do
  match ← next "an identifier" with
  | .ident s => pure s
  | u => throw s!"expected an identifier, found {u.show}"

/-- An integer literal in canonical form. A literal with suffix `u` or `i` that the type
cannot represent is a shader-creation error (WGSL § 3.5.2). -/
def literal (n : Nat) : String → Except String String
  | "u" => if n < 2 ^ 32 then .ok s!"(lit u32 {n})" else .error s!"{n}u does not fit u32 (WGSL § 3.5.2)"
  | "i" => if n < 2 ^ 31 then .ok s!"(lit i32 {n})" else .error s!"{n}i does not fit i32 (WGSL § 3.5.2)"
  | _ => .ok s!"(lit abstract_int {n})"

/-- The element count of an array type: a decimal integer literal (`template_arg_expression`
restricted to a literal). Without a suffix, the form is the number; a suffixed literal keeps
its suffix in the form, so that a printer that adds one shows. -/
def elementCount : P String := do
  match ← next "an element count" with
  | .int n "" => pure (toString n)
  | .int n sfx => pure s!"{n}{sfx}"
  | u => throw s!"expected an element count, found {u.show}"

/-- `type_specifier → template_elaborated_ident`, restricted to an identifier without a
template list (`u32`), `array` with the template list `<T, N>` (§ 6.2.9; `T` a type of the
subset, `N` an element count), and `ptr` with the template list `<function, T>` (§ 6.5.3,
§ 14.3; the address space `function`, no access mode), as a form: `u32`,
`(array u32 4)`, `(ptr function (array u32 4))`. -/
partial def typeSpec : P String := do
  match ← next "a type" with
  | .ident "array" =>
    expect .tmplStart
    let t ← typeSpec
    expect (.sym ",")
    let n ← elementCount
    expect .tmplEnd
    pure s!"(array {t} {n})"
  | .ident "ptr" =>
    expect .tmplStart
    expect (.ident "function")
    expect (.sym ",")
    let t ← typeSpec
    expect .tmplEnd
    pure s!"(ptr function {t})"
  | .ident s => pure s
  | u => throw s!"expected a type, found {u.show}"

mutual
  /-- `unary_expression`, restricted to `'*' unary_expression` (indirection, § 8.15) and
  `singular_expression → primary_expression component_or_swizzle_specifier?`, where
  `component_or_swizzle_specifier` is restricted to one `'[' expression ']'` (§ 8.5.3), and
  `primary_expression` to `template_elaborated_ident` without `template_list`, `literal →
  int_literal → decimal_int_literal`, `paren_expression`, and `call_expression → call_phrase
  → template_elaborated_ident argument_expression_list` with the identifier `array` and its
  template list (the value constructor of § 17.1.2.1), or with the identifier `select` and
  no template list and three arguments (§ 17.3.3), whose arguments have no trailing comma.
  `select(f, t, c)` is written `(select C T F)`: the condition, the value when it holds, and
  the value otherwise. -/
  partial def unary : P String := do
    if (← peek) == some (.sym "*") then
      discard (next "'*'")
      return s!"(deref {← unary})"
    let p ← primary
    if (← peek) == some (.sym "[") then
      discard (next "'['")
      let i ← expression
      expect (.sym "]")
      pure s!"(index {p} {i})"
    else pure p

  partial def primary : P String := do
    match ← next "an operand" with
    | .ident "array" =>
      expect .tmplStart
      let t ← typeSpec
      expect (.sym ",")
      let n ← elementCount
      expect .tmplEnd
      expect (.sym "(")
      let mut args := #[← expression]
      while (← peek) == some (.sym ",") do
        discard (next "','")
        args := args.push (← expression)
      expect (.sym ")")
      pure s!"(array {t} {n}{String.join (args.toList.map (" " ++ ·))})"
    | .ident "select" =>
      expect (.sym "(")
      let f ← expression
      expect (.sym ",")
      let t ← expression
      expect (.sym ",")
      let c ← expression
      expect (.sym ")")
      pure s!"(select {c} {t} {f})"
    | .ident s => pure s!"(var {s})"
    | .int n sfx => liftM (m := Except String) (literal n sfx)
    | .sym "(" =>
      let e ← expression
      expect (.sym ")")
      pure e
    | u => throw s!"expected an identifier, an integer literal or '(', found {u.show}"

  /-- `expression`, restricted to
  `bitwise_expression → binary_xor_expression '^' unary_expression`,
  `binary_and_expression '&' unary_expression` and `binary_or_expression '|'
  unary_expression` (each left recursive, ending in `unary_expression`: a chain of one of
  `^`, `&` and `|`) and
  `relational_expression → shift_expression`, where `shift_expression` is
  `unary_expression ('<<' | '>>') unary_expression` or `additive_expression`, and
  `additive_expression` is restricted to `additive_expression additive_operator
  multiplicative_expression` with `additive_operator` one of `+` and `-` and each
  `multiplicative_expression → unary_expression` (a chain of `+` and `-`), to
  `multiplicative_expression → multiplicative_expression multiplicative_operator
  unary_expression` with `multiplicative_operator` one of `*`, `/` and `%` (a chain of `*`,
  `/` and `%`), or to `multiplicative_expression → unary_expression`; and to
  `relational_expression → shift_expression ('<' | '==') shift_expression` with each
  `shift_expression` restricted to `unary_expression` (§ 8.9), written `(cmp lt A B)` and
  `(cmp eq A B)`. A chain is grouped to the left, as the productions are left recursive;
  `+` and `-` are not mixed with `*`, `/` or `%` without parentheses, and none of `^`, `&`
  and `|` with another operator. Any other token after the expression
  ends it, and the caller rejects it unless it may follow. -/
  partial def expression : P String := do
    let a ← unary
    let chain (tok op : String) : P String := do
      let mut acc := a
      while (← peek) == some (.sym tok) do
        discard (next s!"'{tok}'")
        acc := s!"(bin {op} {acc} {← unary})"
      pure acc
    -- A chain of the operators `ops` (token and form) of one level of precedence.
    let mixed (ops : List (String × String)) : P String := do
      let mut acc := a
      repeat
        match ← peek with
        | some (.sym t) =>
          match ops.lookup t with
          | some op => discard (next s!"'{t}'"); acc := s!"(bin {op} {acc} {← unary})"
          | none => break
        | _ => break
      pure acc
    match ← peek with
    | some (.sym "^") => chain "^" "xor"
    | some (.sym "&") => chain "&" "and"
    | some (.sym "|") => chain "|" "or"
    | some (.sym "+") | some (.sym "-") => mixed [("+", "add"), ("-", "sub")]
    | some (.sym "*") | some (.sym "/") | some (.sym "%") =>
      mixed [("*", "mul"), ("/", "div"), ("%", "rem")]
    | some (.sym "<") => discard (next "'<'"); pure s!"(cmp lt {a} {← unary})"
    | some (.sym "==") => discard (next "'=='"); pure s!"(cmp eq {a} {← unary})"
    | some (.sym "<<") => discard (next "'<<'"); pure s!"(bin shl {a} {← unary})"
    | some (.sym ">>") => discard (next "'>>'"); pure s!"(bin shr {a} {← unary})"
    | _ => pure a
end

/-- `statement*` of the function body, then `}`: `variable_or_value_statement ';'` with
`variable_decl '=' expression` and `variable_decl` restricted to `'var' ident` (no
template list, no type), or with `'let' optionally_typed_ident '=' expression` and
`optionally_typed_ident` restricted to `ident` (no type, § 7.2.3);
`variable_updating_statement ';'` with `assignment_statement → lhs_expression '='
expression` and `lhs_expression` restricted to an `ident` or to `'*' lhs_expression` with
an `ident` (§ 9.2.1); `for_statement` (§ 9.4.4) restricted to `'for' '(' for_header ')'
compound_statement` (no attributes), with `for_header → for_init ';' expression ';'
for_update`, `for_init` restricted to `'var' ident '=' expression` (as above), `for_update`
to `increment_statement → lhs_expression '++'` with an `ident` (§ 9.3), and the body a
`compound_statement` of these statements without a `return`; and `return_statement ';'` with
an expression, which must be the last statement. The statements in canonical form, and the
returned expression, or `none` when the body ends without a `return`. -/
partial def body (acc : Array String) : P (Array String × String) := do
  match ← next "a statement" with
  | .kw "for" =>
    expect (.sym "(")
    expect (.kw "var")
    let i ← ident
    expect (.sym "=")
    let init ← expression
    expect (.sym ";")
    let cond ← expression
    expect (.sym ";")
    let j ← ident
    expect (.sym "++")
    expect (.sym ")")
    expect (.sym "{")
    let (stmts, result) ← body #[]
    unless result == "none" do throw "a return in the body of a for loop (not in the subset)"
    body (acc.push (s!"(for (var {i} {init}) {cond} (increment {j}) (body" ++
      String.join (stmts.toList.map (" " ++ ·)) ++ "))"))
  | .kw "var" =>
    let n ← ident
    expect (.sym "=")
    let e ← expression
    expect (.sym ";")
    body (acc.push s!"(var {n} {e})")
  | .kw "let" =>
    let n ← ident
    expect (.sym "=")
    let e ← expression
    expect (.sym ";")
    body (acc.push s!"(let {n} {e})")
  | .ident n =>
    expect (.sym "=")
    let e ← expression
    expect (.sym ";")
    body (acc.push s!"(assign {n} {e})")
  | .sym "*" =>
    let n ← ident
    expect (.sym "=")
    let e ← expression
    expect (.sym ";")
    body (acc.push s!"(assign_deref {n} {e})")
  | .kw "return" =>
    let e ← expression
    expect (.sym ";")
    expect (.sym "}")
    pure (acc, e)
  | .sym "}" => pure (acc, "none")
  | u => throw s!"expected 'var', 'let', 'for', an assignment, 'return' or '}}', found {u.show}"

/-- `param`, restricted to `ident ':' type_specifier` (no attributes), with the types of
`typeSpec`. -/
def param : P (String × String) := do
  let n ← ident
  expect (.sym ":")
  pure (n, ← typeSpec)

/-- `function_decl`, restricted to `function_header compound_statement` (no attributes),
with `function_header` restricted to `'fn' ident '(' param_list? ')' ('->'
type_specifier)?` (no attributes, no trailing comma in `param_list`; the result type as in
`typeSpec`) and `compound_statement` to `'{' statement* '}'`. A function with a result type
must end with a `return`, and one without must have none (the form writes `none` for both).
The name and the function in canonical form. -/
def function : P (String × String) := do
  expect (.kw "fn")
  let name ← ident
  expect (.sym "(")
  let mut params := #[]
  if (← peek) != some (.sym ")") then
    params := params.push (← param)
    while (← peek) == some (.sym ",") do
      discard (next "','")
      params := params.push (← param)
  expect (.sym ")")
  let ret ← if (← peek) == some (.sym "->") then do
      discard (next "'->'")
      typeSpec
    else pure "none"
  expect (.sym "{")
  let (stmts, result) ← body #[]
  if (ret == "none") != (result == "none") then
    throw s!"the function {name} has {if ret == "none" then "no " else ""}result type but {if result == "none" then "no " else "a "}return"
  pure (name, fnForm name params.toList ret stmts.toList result)

/-- `function_decl*` up to the end of the tokens. -/
partial def functions (acc : Array (String × String)) : P (Array (String × String)) := do
  if (← get).isEmpty then pure acc else functions (acc.push (← function))

/-- `translation_unit`, restricted to `global_decl*` with `global_decl → function_decl`:
the functions of a WGSL text, in order, each with its canonical form. -/
def translationUnit (text : String) : Except String (List (String × String)) := do
  pure (← (functions #[]).run' (← lex text.toList).toList).toList

/-- The WESL text of a module of the package as WGSL: `public ` removed before `fn ` at the
start of each line, as in `check.sh` and `printer-check`. -/
def stripPublic (text : String) : String :=
  "\n".intercalate ((text.splitOn "\n").map fun l =>
    if l.startsWith "public fn " then (l.drop "public ".length).copy else l)

/-- A single expression, in canonical form (for the fixtures below). -/
def expr (text : String) : Except String String := do
  let (e, rest) ← expression.run (← lex text.toList).toList
  unless rest.isEmpty do throw s!"unexpected {rest.head!.show}"
  pure e

-- The grammar groups as the printer means, and keeps the suffix of a literal.
#guard (expr "x ^ (x << 13u)").toOption == some "(bin xor (var x) (bin shl (var x) (lit u32 13)))"
#guard (expr "x ^ (x << 13)").toOption == some "(bin xor (var x) (bin shl (var x) (lit abstract_int 13)))"
#guard (expr "a ^ b ^ c").toOption == some "(bin xor (bin xor (var a) (var b)) (var c))"
#guard (expr "(c >> 8u) ^ ((magic << 16u) >> 24u)").toOption ==
  some "(bin xor (bin shr (var c) (lit u32 8)) (bin shr (bin shl (var magic) (lit u32 16)) (lit u32 24)))"
#guard (expr "((x))").toOption == some "(var x)"
#guard (expr "(((s0 + s3) << 7u) ^ ((s0 + s3) >> 25u)) + s0").toOption ==
  some ("(bin add (bin xor (bin shl (bin add (var s0) (var s3)) (lit u32 7)) " ++
    "(bin shr (bin add (var s0) (var s3)) (lit u32 25))) (var s0))")
#guard (expr "a + b + c").toOption == some "(bin add (bin add (var a) (var b)) (var c))"
#guard (expr "a * b * 9u").toOption == some "(bin mul (bin mul (var a) (var b)) (lit u32 9))"
-- An operand of `^` is a unary_expression, and so are both operands of a shift
-- (WGSL § 8.19): these are not WGSL, although naga 30.0.2 accepts the first three.
#guard (expr "x ^ x << 13u").toOption.isNone
#guard (expr "x << 13u ^ x").toOption.isNone
#guard (expr "x << 1u << 2u").toOption.isNone
#guard (expr "c >> 8u ^ magic << 16u >> 24u").toOption.isNone
-- An operand of `^` is a unary_expression, and so is each operand of a shift, so an
-- additive or multiplicative expression there needs parentheses (WGSL § 8.19).
#guard (expr "x ^ y + z").toOption.isNone
#guard (expr "x + y ^ z").toOption.isNone
#guard (expr "x + y << 7u").toOption.isNone
#guard (expr "x << 7u + y").toOption.isNone
-- Valid WGSL, but outside the subset: `+` and `*` mixed without parentheses.
#guard (expr "a + b * c").toOption.isNone
#guard (expr "a * b + c").toOption.isNone
-- `-` is additive and `/` multiplicative, grouped to the left with `+` and with `*` and `%`
-- (§ 8.8, § 8.19).
#guard (expr "a - b").toOption == some "(bin sub (var a) (var b))"
#guard (expr "a + b - c").toOption == some "(bin sub (bin add (var a) (var b)) (var c))"
#guard (expr "a / b * c").toOption == some "(bin mul (bin div (var a) (var b)) (var c))"
#guard (expr "a - b / c").toOption.isNone
-- `&` and `|` are bitwise like `^`: a chain of one operator, each operand a
-- unary_expression (§ 8.10, § 8.19), so mixing them, or with another operator, needs
-- parentheses.
#guard (expr "a & b & 255u").toOption == some "(bin and (bin and (var a) (var b)) (lit u32 255))"
#guard (expr "a | (b << 8u)").toOption == some "(bin or (var a) (bin shl (var b) (lit u32 8)))"
#guard (expr "a & b | c").toOption.isNone
#guard (expr "a | b ^ c").toOption.isNone
#guard (expr "a & b + c").toOption.isNone
#guard (expr "a + b & c").toOption.isNone
#guard (expr "a & b << 2u").toOption.isNone
-- `%` is multiplicative, a comparison is between two unary_expressions, and select takes the
-- value when the condition fails first (§ 8.8, § 8.9, § 17.3.3).
#guard (expr "a % b % c").toOption == some "(bin rem (bin rem (var a) (var b)) (var c))"
#guard (expr "a * b % c").toOption == some "(bin rem (bin mul (var a) (var b)) (var c))"
#guard (expr "a + b % c").toOption.isNone
#guard (expr "x < y").toOption == some "(cmp lt (var x) (var y))"
#guard (expr "x == 0u").toOption == some "(cmp eq (var x) (lit u32 0))"
#guard (expr "(x ^ y) < (z % 3u)").toOption ==
  some "(cmp lt (bin xor (var x) (var y)) (bin rem (var z) (lit u32 3)))"
#guard (expr "x ^ y < z").toOption.isNone
#guard (expr "x < y ^ z").toOption.isNone
#guard (expr "x < y << 2u").toOption.isNone
#guard (expr "x < y < z").toOption.isNone
#guard (expr "x<y").toOption.isNone
#guard (expr "x <= y").toOption.isNone
#guard (expr "x != y").toOption.isNone
#guard (expr "select(b, 1u, b == 0u)").toOption ==
  some "(select (cmp eq (var b) (lit u32 0)) (lit u32 1) (var b))"
#guard (expr "r % select(b, 1u, b == 0u)").toOption ==
  some "(bin rem (var r) (select (cmp eq (var b) (lit u32 0)) (lit u32 1) (var b)))"
#guard (expr "select(1u, 0u, r < (x % y))").toOption ==
  some "(select (cmp lt (var r) (bin rem (var x) (var y))) (lit u32 0) (lit u32 1))"
#guard (expr "select(1u, 0u)").toOption.isNone
#guard (expr "select(1u, 0u, a, b)").toOption.isNone
#guard (expr "select<u32>(1u, 0u, a)").toOption.isNone
-- Outside the subset or not WGSL tokens.
#guard (expr "012u").toOption.isNone
#guard (expr "0x1u").toOption.isNone
#guard (expr "1.0").toOption.isNone
#guard (expr "4294967296u").toOption.isNone
#guard (expr "4294967295u").toOption == some "(lit u32 4294967295)"
#guard (expr "public").toOption.isNone
#guard (expr "__x").toOption.isNone
#guard (expr "f(x)").toOption.isNone
-- Arrays, indirection and indexing (§ 3.9, § 6.2.9, § 8.5.3, § 8.15, § 17.1.2.1).
#guard (expr "(*state)[0u]").toOption == some "(index (deref (var state)) (lit u32 0))"
#guard (expr "*state[0u]").toOption == some "(deref (index (var state) (lit u32 0)))"
#guard (expr "array<u32, 2>(a, b ^ c)").toOption ==
  some "(array u32 2 (var a) (bin xor (var b) (var c)))"
#guard (expr "array<u32, 2u>(a, b)").toOption == some "(array u32 2u (var a) (var b))"
#guard (expr "array<u32, 2>(a, b,)").toOption.isNone
#guard (expr "array(a, b)").toOption.isNone
#guard (expr "vec2<u32>(a, b)").toOption.isNone
#guard (expr "a < b < c").toOption.isNone
#guard (translationUnit ("fn f(state: ptr<function, array<u32, 2>>) {\n    let a = (*state)[0u];\n" ++
  "    *state = array<u32, 2>(a, a);\n}")).toOption == some [("f",
  "(fn f (params (state (ptr function (array u32 2)))) (ret none) (body " ++
  "(let a (index (deref (var state)) (lit u32 0))) (assign_deref state (array u32 2 (var a) (var a)))) " ++
  "(result none))")]
#guard (translationUnit "fn f(a: u32) -> array<u32, 1> { return array<u32, 1>(a); }").toOption ==
  some [("f", "(fn f (params (a u32)) (ret (array u32 1)) (body) (result (array u32 1 (var a))))")]
-- A result type needs a return, and a return needs a result type.
#guard (translationUnit "fn f(a: u32) -> u32 { }").toOption.isNone
#guard (translationUnit "fn f(a: u32) { return a; }").toOption.isNone
#guard (translationUnit "fn f(p: ptr<private, array<u32, 2>>) { }").toOption.isNone
#guard (translationUnit "fn f(p: ptr<function, array<u32, 2>) { }").toOption.isNone
#guard (translationUnit "fn f(x: u32) -> u32 { return x; } // end").toOption ==
  some [("f", "(fn f (params (x u32)) (ret u32) (body) (result (var x)))")]
#guard (translationUnit "fn f(x: u32) -> u32 { return x; x = x; }").toOption.isNone
#guard (translationUnit "fn f(x: u32) -> u32 { var y: u32 = x; return y; }").toOption.isNone
#guard (translationUnit "/* c */ fn f(x: u32) -> u32 { return x; }").toOption.isNone
-- `for` with a `var` initializer, a condition and an increment (§ 9.4.4, § 9.3).
#guard (translationUnit ("fn f(x: u32) -> u32 {\n    var s = x;\n    for (var i = 0u; i < 4u; i++) {\n" ++
  "        s = s ^ i;\n    }\n    return s;\n}")).toOption == some [("f",
  "(fn f (params (x u32)) (ret u32) (body (var s (var x)) (for (var i (lit u32 0)) " ++
  "(cmp lt (var i) (lit u32 4)) (increment i) (body (assign s (bin xor (var s) (var i)))))) (result (var s)))")]
-- Outside the subset: a for loop without its parts, with `+=` or `i = i + 1u` as the update, with a
-- `let` initializer, with a return in its body, or with parentheses around the header missing.
#guard (translationUnit "fn f(x: u32) -> u32 { for (;;) { } return x; }").toOption.isNone
#guard (translationUnit "fn f(x: u32) -> u32 { for (var i = 0u; i < 4u; i += 1u) { } return x; }").toOption.isNone
#guard (translationUnit "fn f(x: u32) -> u32 { for (var i = 0u; i < 4u; i = i + 1u) { } return x; }").toOption.isNone
#guard (translationUnit "fn f(x: u32) -> u32 { for (let i = 0u; i < 4u; i++) { } return x; }").toOption.isNone
#guard (translationUnit "fn f(x: u32) -> u32 { for (var i = 0u; i < 4u; i++) { return x; } return x; }").toOption.isNone
#guard (translationUnit "fn f(x: u32) -> u32 { for var i = 0u; i < 4u; i++ { } return x; }").toOption.isNone
-- The printed text of every WGSL kernel reads back as the AST it was printed from.
#guard Canonical.kernels.all fun (_, _, w) =>
  (translationUnit ("\n\n".intercalate (w.map (·.text)))).toOption ==
    some (w.map fun f => (f.name, f.canonical))

end EvidentKernels.WgslGrammar
