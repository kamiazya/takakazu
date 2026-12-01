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

Tokens (WGSL § 3.1, § 3.3, § 3.5.2, § 3.7, § 16): comments are removed first; a block
comment is not in the subset. At each position the lexer takes the longest WGSL token, or
stops when that token is not in the subset (a floating point or hexadecimal literal, an
identifier with a non-ASCII code point, a reserved word). Since the parser accepts `<` and
`>` only inside `<<`, `>>` and `->`, and the template list discovery of WGSL § 3.9 pops a
candidate `ident <` at once when the next code point is `<`, an accepted text has no
template list, and the longest token is also the token that the context-aware tokenizer of
§ 3.1 returns.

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
  deriving Repr, DecidableEq, Inhabited

def Tok.show : Tok → String
  | .ident s => s!"the identifier {s}"
  | .kw s => s!"the keyword {s}"
  | .int n s => s!"the literal {n}{s}"
  | .sym s => s!"'{s}'"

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

/-- The tokens of `cs`, comments and blankspace removed. -/
partial def lex (cs : List Char) (acc : Array Tok := #[]) : Except String (Array Tok) :=
  match cs with
  | [] => .ok acc
  | '/' :: '/' :: rest => lex (rest.dropWhile (!lineBreak ·)) acc
  | '/' :: '*' :: _ => .error "a block comment (not in the subset)"
  | c :: rest =>
    if blank c then lex rest acc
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
        lex rest (acc.push (.int s.toNat! suffix))
    else if c.isAlpha || c == '_' then
      let w := cs.takeWhile identChar
      let rest := cs.drop w.length
      let s := String.mk w
      if rest.head?.any (fun d => d.toNat ≥ 0x80 && !blank d) then
        .error s!"a non-ASCII code point after {s} (not in the subset)"
      else if s == "_" then lex rest (acc.push (.sym "_"))
      else if s.startsWith "__" then .error s!"{s} starts with __ (WGSL § 3.7)"
      else if keywords.contains s then lex rest (acc.push (.kw s))
      else if reserved.contains s then .error s!"{s} is a reserved word (WGSL § 16.2)"
      else lex rest (acc.push (.ident s))
    else
      match syms.find? (·.toList.isPrefixOf cs) with
      | some s => lex (cs.drop s.length) (acc.push (.sym s))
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

mutual
  /-- `unary_expression → singular_expression → primary_expression` (no
  `component_or_swizzle_specifier`), and `primary_expression` restricted to
  `template_elaborated_ident` without `template_list`, `literal → int_literal →
  decimal_int_literal`, and `paren_expression`. -/
  partial def unary : P String := do
    match ← next "an operand" with
    | .ident s => pure s!"(var {s})"
    | .int n sfx => liftM (m := Except String) (literal n sfx)
    | .sym "(" =>
      let e ← expression
      expect (.sym ")")
      pure e
    | u => throw s!"expected an identifier, an integer literal or '(', found {u.show}"

  /-- `expression`, restricted to
  `bitwise_expression → binary_xor_expression '^' unary_expression` (with
  `binary_xor_expression` left recursive, ending in `unary_expression`) and
  `relational_expression → shift_expression`, where `shift_expression` is
  `unary_expression ('<<' | '>>') unary_expression` or `additive_expression`, and
  `additive_expression` is restricted to `additive_expression '+' multiplicative_expression`
  with each `multiplicative_expression → unary_expression` (a chain of `+`), to
  `multiplicative_expression → multiplicative_expression '*' unary_expression` (a chain of
  `*`), or to `multiplicative_expression → unary_expression`. A chain of one operator is
  grouped to the left, as both productions are left recursive; `+` and `*` are not mixed
  without parentheses. Any other token after the expression ends it, and the caller
  rejects it unless it may follow. -/
  partial def expression : P String := do
    let a ← unary
    let chain (tok op : String) : P String := do
      let mut acc := a
      while (← peek) == some (.sym tok) do
        discard (next s!"'{tok}'")
        acc := s!"(bin {op} {acc} {← unary})"
      pure acc
    match ← peek with
    | some (.sym "^") => chain "^" "xor"
    | some (.sym "+") => chain "+" "add"
    | some (.sym "*") => chain "*" "mul"
    | some (.sym "<<") => discard (next "'<<'"); pure s!"(bin shl {a} {← unary})"
    | some (.sym ">>") => discard (next "'>>'"); pure s!"(bin shr {a} {← unary})"
    | _ => pure a
end

/-- `statement*` of the function body, then `}`: `variable_or_value_statement ';'` with
`variable_decl '=' expression` and `variable_decl` restricted to `'var' ident` (no
template list, no type), `variable_updating_statement ';'` with
`assignment_statement → lhs_expression '=' expression` and `lhs_expression` restricted to
an `ident`, and `return_statement ';'` with an expression, which must be the last
statement. The statements in canonical form, and the returned expression. -/
partial def body (acc : Array String) : P (Array String × String) := do
  match ← next "a statement" with
  | .kw "var" =>
    let n ← ident
    expect (.sym "=")
    let e ← expression
    expect (.sym ";")
    body (acc.push s!"(var {n} {e})")
  | .ident n =>
    expect (.sym "=")
    let e ← expression
    expect (.sym ";")
    body (acc.push s!"(assign {n} {e})")
  | .kw "return" =>
    let e ← expression
    expect (.sym ";")
    expect (.sym "}")
    pure (acc, e)
  | u => throw s!"expected 'var', an assignment or 'return', found {u.show}"

/-- `param`, restricted to `ident ':' type_specifier`, with `type_specifier →
template_elaborated_ident` without `template_list` (no attributes). -/
def param : P (String × String) := do
  let n ← ident
  expect (.sym ":")
  pure (n, ← ident)

/-- `function_decl`, restricted to `function_header compound_statement` (no attributes),
with `function_header` restricted to `'fn' ident '(' param_list? ')' '->'
template_elaborated_ident` (a result type, no attributes, no trailing comma in
`param_list`) and `compound_statement` to `'{' statement* '}'`. The name and the function
in canonical form. -/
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
  expect (.sym "->")
  let ret ← ident
  expect (.sym "{")
  let (stmts, result) ← body #[]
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
    if l.startsWith "public fn " then l.drop "public ".length else l)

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
-- Valid WGSL, but outside the subset: `+` and `*` mixed without parentheses, and `-`.
#guard (expr "a + b * c").toOption.isNone
#guard (expr "a * b + c").toOption.isNone
#guard (expr "a - b").toOption.isNone
-- Outside the subset or not WGSL tokens.
#guard (expr "x < y").toOption.isNone
#guard (expr "012u").toOption.isNone
#guard (expr "0x1u").toOption.isNone
#guard (expr "1.0").toOption.isNone
#guard (expr "4294967296u").toOption.isNone
#guard (expr "4294967295u").toOption == some "(lit u32 4294967295)"
#guard (expr "public").toOption.isNone
#guard (expr "__x").toOption.isNone
#guard (expr "f(x)").toOption.isNone
#guard (translationUnit "fn f(x: u32) -> u32 { return x; } // end").toOption ==
  some [("f", "(fn f (params (x u32)) (ret u32) (body) (result (var x)))")]
#guard (translationUnit "fn f(x: u32) -> u32 { return x; x = x; }").toOption.isNone
#guard (translationUnit "fn f(x: u32) -> u32 { var y: u32 = x; return y; }").toOption.isNone
#guard (translationUnit "/* c */ fn f(x: u32) -> u32 { return x; }").toOption.isNone
-- The printed text of every WGSL kernel reads back as the AST it was printed from.
#guard Canonical.kernels.all fun (_, _, w) =>
  (translationUnit ("\n\n".intercalate (w.map (·.text)))).toOption ==
    some (w.map fun f => (f.name, f.canonical))

end EvidentKernels.WgslGrammar
