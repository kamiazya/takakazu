import Evidentc.Target.Rust
import Evidentc.Target.Wgsl
import IntegerPrng.RustLower
import EvidentKernels.Package

/-!
# The Rust and WGSL ASTs of the kernels in a canonical form

`check.sh` checks the printers `Evidentc.Rust` and `Evidentc.Wgsl` on the kernels of the
crate by parsing the printed text back (`printer-check/`: syn for Rust, naga for WGSL;
and `EvidentKernels.WgslGrammar`, the WGSL grammar, for WGSL) and comparing the result with the AST it was printed from. Both sides are written in the
canonical form below, an S-expression, and compared as text.

The form keeps what decides the meaning of the function and drops the rest:

* a function: `(fn NAME (params (P TY) ...) (ret TY) (body S ...) (result E))`;
* a Rust statement: `(let_mut N E)`, `(let N E)` (`let N = E;`), `(assign N E)`,
  `(op_assign OP N E)`, and a loop
  `(for I (range A B) (body S ...))` (`for I in A..B { S ... }`, with `I` an immutable
  binding);
  a WGSL statement: `(var N E)`, `(let N E)` (`let N = E;`), `(assign N E)`, and a loop
  `(for (var I E) C (increment I) (body S ...))` (`for (var I = E; C; I++) { S ... }`);
* a function with several result words: the result type `(array u32 N)` and the result
  `(array E ...)` in Rust (`-> [u32; N]`, tail `[E, ...]`) and `(array u32 N E ...)` in WGSL
  (`-> array<u32, N>`, `return array<u32, N>(E, ...);`); a function that updates an array in
  place: the parameter `(S (ref_mut (array u32 N)))` in Rust (`S: &mut [u32; N]`) and
  `(S (ptr function (array u32 N)))` in WGSL, `(ret none)` and `(result none)`, the
  statements `(let N E)` (`let N = E;`), whose initializer reads a word of the array,
  `(index (var S) (lit I))` in Rust (`S[I]`) and `(index (deref (var S)) (lit u32 I))` in
  WGSL (`(*S)[Iu]`), and the last statement `(assign_deref S E)` (`*S = E;`), which stores
  an array;
* an expression: `(var N)`, `(bin OP A B)` with `OP` one of
  `xor and or shl shr add sub mul div rem`,
  a choice between two values on a comparison, `(if (cmp OP A B) T F)` in Rust
  (`if A OP B { T } else { F }`) and `(select (cmp OP A B) T F)` in WGSL
  (`select(F, T, A OP B)`), with `OP` one of `eq lt` and `T` the value when the comparison
  holds,
  a conversion to `f32` `(as_f32 E)` (Rust `E as f32`, WGSL `f32(E)`), a Rust method call `(method M R A)` (`R.M(A)`, with `M` one of
  `wrapping_add wrapping_sub wrapping_mul rotate_left`), an integer literal `(lit N u32)` in Rust (printed
  with the suffix `u32`) and `(lit u32 N)` in WGSL (printed with the suffix `u`), and a decimal
  literal `(f32 M E)` (digits `M`, `E` digits after the point), a square root `(sqrt E)`
  (Rust `E.sqrt()`, WGSL `sqrt(E)`), a truncation `(trunc E)` (Rust `E.trunc()`, WGSL
  `trunc(E)`), a conversion to `u32` `(as_u32 E)` (Rust `E as u32`, WGSL `u32(E)`), a bit
  cast `(from_bits E)` (Rust `f32::from_bits(E)`, WGSL `bitcast<f32>(E)`) and a negation
  `(neg E)` (`-E`); no kernel of the crate has one of the last five, so `printer-check` never
  meets them). `(e)` is written as `e`: parentheses are compared through the tree
  they give, not as text. The printer parenthesizes every compound operand, so a missing
  parenthesis shows as a different tree wherever it changes the grouping.

Nothing here is proven; the form is checked against the printed text by `printer-check`.
-/

namespace EvidentKernels.Canonical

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

def rustU32Fn (f : Rust.U32FnDef) : String :=
  fnForm f.name (f.params.map (·, "u32")) "u32" (f.body.map rustStmt) (rustExpr f.result)

def rustArrayType (n : Nat) : String := s!"(array u32 {n})"

def rustArray (es : List Rust.Expr) : String :=
  s!"(array{String.join (es.map (" " ++ rustExpr ·))})"

def rustArrayFn (f : Rust.ArrayFnDef) : String :=
  fnForm f.name (f.params.map (·, "u32")) (rustArrayType f.results.length)
    (f.body.map rustStmt) (rustArray f.results)

def rustInPlaceFn (f : Rust.InPlaceFnDef) : String :=
  let loads := (f.loads.zip (List.range f.loads.length)).map fun (n, i) =>
    s!"(let {n} (index (var {f.state}) (lit {i})))"
  fnForm f.name [(f.state, s!"(ref_mut {rustArrayType f.results.length})")] "none"
    (loads ++ f.body.map rustStmt ++ [s!"(assign_deref {f.state} {rustArray f.results})"]) "none"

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

def wgslU32Fn (f : Wgsl.U32FnDef) : String :=
  fnForm f.name (f.params.map (·, "u32")) "u32" (f.body.map wgslStmt) (wgslExpr f.result)

def wgslArrayType (n : Nat) : String := s!"(array u32 {n})"

def wgslArray (es : List Wgsl.Expr) : String :=
  s!"(array u32 {es.length}{String.join (es.map (" " ++ wgslExpr ·))})"

def wgslArrayFn (f : Wgsl.ArrayFnDef) : String :=
  fnForm f.name (f.params.map (·, "u32")) (wgslArrayType f.results.length)
    (f.body.map wgslStmt) (wgslArray f.results)

def wgslInPlaceFn (f : Wgsl.InPlaceFnDef) : String :=
  let loads := (f.loads.zip (List.range f.loads.length)).map fun (n, i) =>
    s!"(let {n} (index (deref (var {f.state})) (lit u32 {i})))"
  fnForm f.name [(f.state, s!"(ptr function {wgslArrayType f.results.length})")] "none"
    (loads ++ f.body.map wgslStmt ++ [s!"(assign_deref {f.state} {wgslArray f.results})"]) "none"

#guard rustFn ⟨"f", "x", .u32, .u32, [.letMut "y" (.var "x"), .opAssign .xor "y" (.bin .shl (.var "y") (.lit 3))],
    .var "y"⟩ =
  "(fn f (params (x u32)) (ret u32) (body (let_mut y (var x)) (op_assign xor y (bin shl (var y) (lit 3 u32)))) (result (var y)))"
#guard rustExpr (.method .rotateLeft (.method .wrappingAdd (.var "a") (.var "b")) (.lit 7)) =
  "(method rotate_left (method wrapping_add (var a) (var b)) (lit 7 u32))"
#guard wgslU32Fn ⟨"g", ["a", "b"], [.varDecl "c" (.lit 7)], .bin .xor (.paren (.var "a")) (.var "c")⟩ =
  "(fn g (params (a u32) (b u32)) (ret u32) (body (var c (lit u32 7))) (result (bin xor (var a) (var c))))"

/-- A function printed from an AST: its name, its text (`print` of the AST) and the AST in
canonical form. -/
structure Printed where
  name : String
  text : String
  canonical : String

def ofRust (f : Rust.FnDef) : Printed := ⟨f.name, f.print, rustFn f⟩
def ofRustU32 (f : Rust.U32FnDef) : Printed := ⟨f.name, f.print, rustU32Fn f⟩
def ofWgsl (f : Wgsl.FnDef) : Printed := ⟨f.name, f.print, wgslFn f⟩
def ofWgslU32 (f : Wgsl.U32FnDef) : Printed := ⟨f.name, f.print, wgslU32Fn f⟩
def ofRustArray (f : Rust.ArrayFnDef) : Printed := ⟨f.name, f.print, rustArrayFn f⟩
def ofRustInPlace (f : Rust.InPlaceFnDef) : Printed := ⟨f.name, f.print, rustInPlaceFn f⟩
def ofWgslArray (f : Wgsl.ArrayFnDef) : Printed := ⟨f.name, f.print, wgslArrayFn f⟩
def ofWgslInPlace (f : Wgsl.InPlaceFnDef) : Printed := ⟨f.name, f.print, wgslInPlaceFn f⟩

/-- The kernels of each module of the crate: the Rust functions printed into
`src/<domain>/<model>.rs` and the WGSL functions printed into
`src/shaders/<domain>/<model>.wesl`, each from its AST, in the order of the file. -/
def kernels : List (Evidentc.Wesl.ModPath × List Printed × List Printed) := [
  (⟨"random", "xorshift32"⟩, [ofRust IntegerPrng.xorshift32Rust], [ofWgsl IntegerPrng.xorshift32Wgsl]),
  (⟨"random", "chip_word"⟩, [ofRustU32 ChipWord.chipWordRust, ofRustU32 ChipWord.state32Rust],
    [ofWgslU32 ChipWord.chipWordWgsl, ofWgslU32 ChipWord.state32Wgsl]),
  (⟨"random", "xoshiro128_output"⟩,
    [ofRustU32 Xoshiro128Output.plusPlusRust, ofRustU32 Xoshiro128Output.starStarRust],
    [ofWgslU32 Xoshiro128Output.plusPlusWgsl, ofWgslU32 Xoshiro128Output.starStarWgsl]),
  (⟨"random", "xoshiro128_state"⟩,
    [ofRustArray Xoshiro128State.nextRust, ofRustInPlace Xoshiro128State.advanceRust],
    [ofWgslArray Xoshiro128State.nextWgsl, ofWgslInPlace Xoshiro128State.advanceWgsl]),
  (⟨"random", "bounded_u32"⟩, [ofRustArray BoundedU32.tryRust], [ofWgslArray BoundedU32.tryWgsl]),
  (⟨"image", "tile_pattern"⟩,
    [ofRustU32 TilePattern.tileRust, ofRustU32 TilePattern.maskedRust, ofRustU32 TilePattern.pixelRust],
    [ofWgslU32 TilePattern.tileWgsl, ofWgslU32 TilePattern.maskedWgsl, ofWgslU32 TilePattern.pixelWgsl]),
  (⟨"checksum", "crc16_ccitt_false"⟩, [ofRustU32 Crc16.crcRust], [ofWgslU32 Crc16.crcWgsl])]

-- Every module of the package, with the same WGSL functions as `printedFns`, and a Rust
-- function of the same name for each.
#guard kernels.map (·.1) = kernelsPackage.modules.map (·.path)
#guard kernels.map (fun (_, _, w) => w.map (·.text)) = printedFns.map (·.2)
#guard kernels.all fun (_, r, w) => r.map (·.name) == w.map (·.name)

#guard rustInPlaceFn ⟨"f", "s", ["a"], [], [.var "a"]⟩ =
  "(fn f (params (s (ref_mut (array u32 1)))) (ret none) (body (let a (index (var s) (lit 0))) " ++
  "(assign_deref s (array (var a)))) (result none))"
#guard rustExpr (.bin .rem (.var "r") (.ifElse .eq (.var "b") (.lit 0) (.lit 1) (.var "b"))) =
  "(bin rem (var r) (if (cmp eq (var b) (lit 0 u32)) (lit 1 u32) (var b)))"
#guard wgslExpr (.bin .rem (.var "r") (.select .eq (.var "b") (.lit 0) (.lit 1) (.var "b"))) =
  "(bin rem (var r) (select (cmp eq (var b) (lit u32 0)) (lit u32 1) (var b)))"
#guard rustStmt (.forRange "i" 4 [.assign "s" (.var "i")]) =
  "(for i (range (lit 0) (lit 4 u32)) (body (assign s (var i))))"
#guard wgslStmt (.forRange "i" 4 [.assign "s" (.var "i")]) =
  "(for (var i (lit u32 0)) (cmp lt (var i) (lit u32 4)) (increment i) (body (assign s (var i))))"
#guard wgslArrayFn ⟨"g", ["a"], [], [.var "a", .lit 3]⟩ =
  "(fn g (params (a u32)) (ret (array u32 2)) (body) (result (array u32 2 (var a) (lit u32 3))))"

end EvidentKernels.Canonical
