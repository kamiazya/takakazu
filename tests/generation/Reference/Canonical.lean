import Reference.RustLower
import Reference.Package

/-!
# The Rust and WGSL ASTs of the reference model in a canonical form

`check.sh` checks the printers `Evidentc.Rust` and `Evidentc.Wgsl` on the reference model by
parsing the printed text back (`printer-check/`: syn for Rust, naga for WGSL) and comparing
the result with the AST it was printed from. Both sides are written in the canonical form
below, an S-expression, and compared as text. Only functions of one `u32` parameter
(`Rust.FnDef`, `Wgsl.FnDef`), which the reference model has, are written; expressions and
statements keep every constructor of the ASTs, so the definitions stay total.

The form keeps what decides the meaning of the function and drops the rest:

* a function: `(fn NAME (params (P TY) ...) (ret TY) (body S ...) (result E))`;
* a Rust statement: `(let_mut N E)`, `(let N E)`, `(assign N E)`, `(op_assign OP N E)`, and a
  loop `(for I (range A B) (body S ...))`; a WGSL statement: `(var N E)`, `(let N E)`,
  `(assign N E)`, and a loop `(for (var I E) C (increment I) (body S ...))`;
* an expression: `(var N)`, `(bin OP A B)` with `OP` one of
  `xor and or shl shr add sub mul div rem`, an integer literal `(lit N u32)` in Rust (printed
  with the suffix `u32`) and `(lit u32 N)` in WGSL (printed with the suffix `u`), and the
  forms of the other constructors below, which the reference model does not use. `(e)` is
  written as `e`: parentheses are compared through the tree they give, not as text.

Nothing here is proven; the form is checked against the printed text by `printer-check`.
-/

namespace Reference.Canonical

open Evidentc

def binOp : Rust.BinOp → String
  | .xor => "xor" | .and => "and" | .or => "or" | .shl => "shl" | .shr => "shr" | .add => "add"
  | .sub => "sub" | .mul => "mul" | .div => "div" | .rem => "rem"

def wgslBinOp : Wgsl.BinOp → String
  | .xor => "xor" | .and => "and" | .or => "or" | .shl => "shl" | .shr => "shr" | .add => "add"
  | .sub => "sub" | .mul => "mul" | .div => "div" | .rem => "rem"

def rustCmpOp : Rust.CmpOp → String
  | .eq => "eq" | .lt => "lt"

def wgslCmpOp : Wgsl.CmpOp → String
  | .eq => "eq" | .lt => "lt"

def rustTy : Rust.Ty → String
  | .u32 => "u32" | .f32 => "f32"

def wgslTy : Wgsl.Ty → String
  | .u32 => "u32" | .f32 => "f32"

def fnForm (name : String) (params : List (String × String)) (ret : String)
    (body : List String) (result : String) : String :=
  s!"(fn {name} (params{String.join (params.map fun (p, t) => s!" ({p} {t})")}) (ret {ret}) " ++
  s!"(body{String.join (body.map (" " ++ ·))}) (result {result}))"

/-- The integer literal `nu32`: `(lit N u32)`, as syn writes a literal with a suffix. The
printer writes every integer literal of an expression, and the count of a range, with the
suffix `u32`. -/
def rustU32Lit (n : Nat) : String := s!"(lit {n} u32)"

def rustExpr : Rust.Expr → String
  | .var n => s!"(var {n})"
  | .lit n => rustU32Lit n
  | .f32Lit m e => s!"(f32 {m} {e})"
  | .paren a => rustExpr a
  | .bin op a b => s!"(bin {binOp op} {rustExpr a} {rustExpr b})"
  | .neg a => s!"(neg {rustExpr a})"
  | .method m r a => s!"(method {m.token} {rustExpr r} {rustExpr a})"
  | .asF32 a => s!"(as_f32 {rustExpr a})"
  | .sqrt a => s!"(sqrt {rustExpr a})"
  | .trunc a => s!"(trunc {rustExpr a})"
  | .floor a => s!"(floor {rustExpr a})"
  | .asU32 a => s!"(as_u32 {rustExpr a})"
  | .fromBits a => s!"(from_bits {rustExpr a})"
  | .exponentField x => s!"(exponent_field {x})"
  | .ifElse op a b t f =>
    s!"(if (cmp {rustCmpOp op} {rustExpr a} {rustExpr b}) {rustExpr t} {rustExpr f})"

partial def rustStmt : Rust.Stmt → String
  | .letMut n e => s!"(let_mut {n} {rustExpr e})"
  | .letImm n e => s!"(let {n} {rustExpr e})"
  | .assign n e => s!"(assign {n} {rustExpr e})"
  | .opAssign op n e => s!"(op_assign {binOp op} {n} {rustExpr e})"
  | .forRange i n body =>
    s!"(for {i} (range (lit 0) {rustU32Lit n}) (body{String.join (body.map (" " ++ rustStmt ·))}))"

def rustFn (f : Rust.FnDef) : String :=
  fnForm f.name [(f.param, rustTy f.paramTy)] (rustTy f.retTy) (f.body.map rustStmt)
    (rustExpr f.result)

def wgslExpr : Wgsl.Expr → String
  | .var n => s!"(var {n})"
  | .lit n => s!"(lit u32 {n})"
  | .f32Lit m e => s!"(f32 {m} {e})"
  | .paren a => wgslExpr a
  | .bin op a b => s!"(bin {wgslBinOp op} {wgslExpr a} {wgslExpr b})"
  | .neg a => s!"(neg {wgslExpr a})"
  | .f32Of a => s!"(as_f32 {wgslExpr a})"
  | .sqrt a => s!"(sqrt {wgslExpr a})"
  | .trunc a => s!"(trunc {wgslExpr a})"
  | .floor a => s!"(floor {wgslExpr a})"
  | .u32Of a => s!"(as_u32 {wgslExpr a})"
  | .bitcastF32 a => s!"(from_bits {wgslExpr a})"
  | .exponentField x => s!"(exponent_field {x})"
  | .select op a b t f =>
    s!"(select (cmp {wgslCmpOp op} {wgslExpr a} {wgslExpr b}) {wgslExpr t} {wgslExpr f})"

partial def wgslStmt : Wgsl.Stmt → String
  | .varDecl n e => s!"(var {n} {wgslExpr e})"
  | .letDecl n e => s!"(let {n} {wgslExpr e})"
  | .assign n e => s!"(assign {n} {wgslExpr e})"
  | .forRange i n body =>
    s!"(for (var {i} {wgslExpr (.lit 0)}) (cmp lt (var {i}) {wgslExpr (.lit n)}) (increment {i}) " ++
      s!"(body{String.join (body.map (" " ++ wgslStmt ·))}))"

def wgslFn (f : Wgsl.FnDef) : String :=
  fnForm f.name [(f.param, wgslTy f.paramTy)] (wgslTy f.retTy) (f.body.map wgslStmt)
    (wgslExpr f.result)

#guard rustFn xorshift32Rust =
  "(fn xorshift32_step (params (state u32)) (ret u32) (body (let_mut x (var state)) " ++
  "(op_assign xor x (bin shl (var x) (lit 13 u32))) (op_assign xor x (bin shr (var x) (lit 17 u32))) " ++
  "(op_assign xor x (bin shl (var x) (lit 5 u32)))) (result (var x)))"
#guard wgslFn xorshift32Wgsl =
  "(fn xorshift32_step (params (state u32)) (ret u32) (body (var x (var state)) " ++
  "(assign x (bin xor (var x) (bin shl (var x) (lit u32 13)))) " ++
  "(assign x (bin xor (var x) (bin shr (var x) (lit u32 17)))) " ++
  "(assign x (bin xor (var x) (bin shl (var x) (lit u32 5))))) (result (var x)))"

/-- A function printed from an AST: its name, its text (`print` of the AST) and the AST in
canonical form. -/
structure Printed where
  name : String
  text : String
  canonical : String

def ofRust (f : Rust.FnDef) : Printed := ⟨f.name, f.print, rustFn f⟩
def ofWgsl (f : Wgsl.FnDef) : Printed := ⟨f.name, f.print, wgslFn f⟩

/-- The kernels of the module of the reference crate: the Rust function printed into
`src/random/xorshift32.rs` and the WGSL function printed into
`src/shaders/random/xorshift32.wesl`, each from its AST. -/
def kernels : List (Evidentc.Wesl.ModPath × List Printed × List Printed) := [
  (modulePath, [ofRust xorshift32Rust], [ofWgsl xorshift32Wgsl])]

/-- The modules of the package whose printed functions printer-check does not compare with
their ASTs: the fixtures of `Constructs`, whose functions return an array or store one through
a pointer, which the canonical forms above do not cover. Every module of the package is in
`kernels` or here. -/
def notRoundTripped : List Evidentc.Wesl.ModPath := [arrayStatePath, guardedDivPath]

#guard kernels.map (·.1) ++ notRoundTripped = referencePackage.modules.map (·.path)
#guard kernels.all fun (_, r, w) => r.map (·.name) == w.map (·.name)

end Reference.Canonical
