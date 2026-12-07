import Evidentc.Json
import Evidentc.Target.RustIndexed
import Evidentc.Target.WgslIndexed
import Evidentc.Target.RustF32Indexed
import Evidentc.Target.WgslF32Indexed

/-!
# A static cost measure of the Rust and WGSL functions that the generators emit

For each function printed from a target AST (`Evidentc.Rust`, `Evidentc.Wgsl` and their
indexed extensions), the number of operations of each kind (`Op`) that its text contains,
computed from the AST. The printers print each node of these ASTs as one construct of the
language, so the count is that of the printed text as far as the printers are faithful,
which is assumed, not proven (for the kernels of crates/evident-kernels, the printer check
of experiments/evident-kernels tests it by parsing the text back).

Two counts are given for each function:

* `static`: every operation once, where it is written; the body of a loop counts once;
* `per_call`: the operations that one call evaluates, each operation counted once for every
  iteration of each loop that contains it (the product of their trip counts). Every loop of
  these ASTs runs exactly its literal count (no `break`, `continue` or early `return`), so
  this is exact for straight-line code and loops. Both values of a WGSL `select` and of a
  Rust `if` expression of two values are counted: WGSL evaluates both arguments of
  `select`, while Rust evaluates one value of an `if`, so for a Rust `if` whose values are
  not variables or literals the count is an upper bound.

and the loops of the function in source order (outer before inner): for each, its depth
(0 for a loop that no loop contains), its trip count and the `static` count of its body
(nested loops included once). The loop's own counter, comparison and increment
(`for i in 0..Nu32` in Rust, `for (var i = 0u; i < Nu; i++)` in WGSL) are not counted as
operations; the trip count stands for them.

What is counted (`Op.key`): `u32` xor, and, or, shifts, rotation, wrapping `+`, `-` and `*` (in Rust
the methods `wrapping_add`, `wrapping_sub` and `wrapping_mul`, in WGSL `+`, `-` and `*` on `u32`), `/` and `%`; the
comparisons `==` and `<` and the choice of one of two values (`select` in WGSL, an `if`
expression in Rust); `f32` `<`, `+`, `-`, `*`, `/`, square root (`e.sqrt()` in Rust, `sqrt(e)`
in WGSL), truncation (`e.trunc()`, `trunc(e)`), floor (`e.floor()`, `floor(e)`) and negation (`-e`); the conversions `u32` to `f32`
(`e as f32`, `f32(e)`), `f32` to `u32` (`e as u32`, `u32(e)`) and, in Rust, `u32` to `usize`
(`e as usize`, printed for an array index that is not a literal); the reading of a `u32` bit
pattern as an `f32` value (`f32::from_bits(e)`, `bitcast<f32>(e)`) and of the bit pattern of an `f32`
value as a `u32` value (`e.to_bits()`, `bitcast<u32>(e)`, printed for the exponent field, which also
counts a `u32` shift, an and and a conversion to `f32`); and loads and stores of array elements, one per element:
`*state = [...]` stores all `N` elements of the array. Not counted: reading a variable, a
literal, a parenthesis, a declaration or an assignment of a value, building an array value,
the parameters and the return.

This is a static measure of the emitted code, not a benchmark. It says nothing about how a
compiler or driver optimises the code (constant folding, common subexpressions, instruction
selection such as rotations or fused multiply-adds), about scheduling, latency or throughput
of the operations, which differ between kinds and between machines, about memory traffic,
caches and register pressure, about the bounds checks that Rust and WGSL implementations
may add to an index that is not a constant, or about GPU occupancy.

The types of the operands of a WGSL `+`, `*` or `/`, and of a Rust `/`, decide whether it
counts as `u32` or `f32`: expressions are counted in the type of the place they appear in (`u32` statements, indices
and conversions to `f32`; `f32` declarations, results and stored values), which is how the
lowerings of `Evidentc.Ir` print them.

This module depends on Lean core only.
-/

namespace Evidentc.Cost

/-- A kind of operation. -/
inductive Op where
  | xor | and | or | shl | shr | rotateLeft | addU32 | subU32 | mulU32 | divU32 | remU32
  | eq | lt | select
  | addF32 | subF32 | mulF32 | divF32 | sqrtF32 | truncF32 | floorF32 | negF32 | ltF32
  | u32ToF32 | f32ToU32 | u32ToUsize | u32BitsToF32 | f32BitsToU32
  | load | store
  deriving Repr, DecidableEq

/-- Every kind, in the order of the manifest. -/
def Op.all : List Op :=
  [.xor, .and, .or, .shl, .shr, .rotateLeft, .addU32, .subU32, .mulU32, .divU32, .remU32, .eq, .lt,
    .select, .addF32, .subF32, .mulF32, .divF32, .sqrtF32, .truncF32, .floorF32, .negF32, .ltF32, .u32ToF32, .f32ToU32,
    .u32ToUsize, .u32BitsToF32, .f32BitsToU32, .load, .store]

/-- The name of the kind in the manifest. -/
def Op.key : Op → String
  | .xor => "u32.xor" | .and => "u32.and" | .or => "u32.or" | .shl => "u32.shl" | .shr => "u32.shr"
  | .rotateLeft => "u32.rotate_left"
  | .addU32 => "u32.add" | .subU32 => "u32.sub" | .mulU32 => "u32.mul" | .divU32 => "u32.div"
  | .remU32 => "u32.rem" | .eq => "u32.eq" | .lt => "u32.lt" | .select => "select"
  | .addF32 => "f32.add" | .subF32 => "f32.sub" | .mulF32 => "f32.mul" | .divF32 => "f32.div"
  | .sqrtF32 => "f32.sqrt" | .truncF32 => "f32.trunc" | .floorF32 => "f32.floor"
  | .negF32 => "f32.neg"
  | .ltF32 => "f32.lt"
  | .u32ToF32 => "u32_to_f32" | .f32ToU32 => "f32_to_u32" | .u32ToUsize => "u32_to_usize"
  | .u32BitsToF32 => "u32_bits_to_f32" | .f32BitsToU32 => "f32_bits_to_u32"
  | .load => "load" | .store => "store"

/-- A loop: its depth, its trip count and the operations written in its body. -/
structure Loop where
  depth : Nat
  trips : Nat
  body : List Op

/-- The operations of a piece of code, each with the number of times one call evaluates it,
and its loops in source order. -/
structure Tally where
  ops : List (Op × Nat) := []
  loops : List Loop := []

instance : Append Tally := ⟨fun a b => ⟨a.ops ++ b.ops, a.loops ++ b.loops⟩⟩

/-- The operations `xs`, each evaluated `m` times. -/
def Tally.of (m : Nat) (xs : List Op) : Tally := ⟨xs.map (·, m), []⟩

/-- A loop at depth `d` with `trips` iterations, whose body has the tally `b` (computed with
the multiplier of the loop times `trips`, at depth `d + 1`). -/
def Tally.loop (d trips : Nat) (b : Tally) : Tally :=
  ⟨b.ops, ⟨d, trips, b.ops.map (·.1)⟩ :: b.loops⟩

/-! ## Rust -/

/-- A Rust binary operator in an expression of type `f32` (`f32 = true`) or `u32`. -/
def rustBinOp (f32 : Bool) : Rust.BinOp → Op
  | .xor => .xor | .and => .and | .or => .or | .shl => .shl | .shr => .shr | .rem => .remU32
  | .add => .addF32 | .sub => .subF32 | .mul => .mulF32
  | .div => if f32 then .divF32 else .divU32

/-- A Rust comparison of operands of type `f32` (`f32 = true`) or `u32`. -/
def rustCmpOp (f32 : Bool) : Rust.CmpOp → Op
  | .eq => .eq | .lt => if f32 then .ltF32 else .lt

def rustMethod : Rust.Method → Op
  | .wrappingAdd => .addU32 | .wrappingSub => .subU32 | .wrappingMul => .mulU32
  | .rotateLeft => .rotateLeft

/-- The operations of a Rust expression of type `f32` (`f32 = true`) or `u32`. Only `/`
depends on the type: `+`, `-` and `*` are given a value on `f32` only, the wrapping methods on
`u32` only, and `/` and `<` on both. The operands of `e as f32` and of `f32::from_bits(e)` are
`u32`; the operands of `-e`, `e as u32`, `e.sqrt()`, `e.trunc()` and `e.floor()` are `f32`; the operands of the
comparison of an `if` have the type of its values, as both semantics give them (an `f32` `if`
compares `f32` values). -/
def rustExpr (f32 : Bool) : Rust.Expr → List Op
  | .var _ | .lit _ | .f32Lit _ _ => []
  | .paren a => rustExpr f32 a
  | .bin op a b => rustBinOp f32 op :: rustExpr f32 a ++ rustExpr f32 b
  | .method m r a => rustMethod m :: rustExpr false r ++ rustExpr false a
  | .asF32 a => .u32ToF32 :: rustExpr false a
  | .sqrt a => .sqrtF32 :: rustExpr true a
  | .trunc a => .truncF32 :: rustExpr true a
  | .floor a => .floorF32 :: rustExpr true a
  | .neg a => .negF32 :: rustExpr true a
  | .asU32 a => .f32ToU32 :: rustExpr true a
  | .fromBits a => .u32BitsToF32 :: rustExpr false a
  | .exponentField _ => [.u32ToF32, .and, .shr, .f32BitsToU32]
  | .ifElse op a b t f =>
    rustCmpOp f32 op :: .select :: rustExpr f32 a ++ rustExpr f32 b ++ rustExpr f32 t ++ rustExpr f32 f

/-- An array index as `Rust.Expr.indexText` prints it: a literal as itself, any other
expression cast to `usize`. -/
def rustIndex : Rust.Expr → List Op
  | .lit _ => []
  | e => .u32ToUsize :: rustExpr false e

mutual
/-- A Rust statement, evaluated `m` times per call, at loop depth `d`. -/
def rustStmt (m d : Nat) : Rust.Stmt → Tally
  | .letMut _ e | .letImm _ e | .assign _ e => .of m (rustExpr false e)
  | .opAssign op _ e => .of m (rustBinOp false op :: rustExpr false e)
  | .forRange _ n body => .loop d n (rustStmts (m * n) (d + 1) body)

def rustStmts (m d : Nat) : List Rust.Stmt → Tally
  | [] => {}
  | s :: ss => rustStmt m d s ++ rustStmts m d ss
end

mutual
def rustIStmt (m d : Nat) : Rust.IStmt → Tally
  | .stmt s => rustStmt m d s
  | .load _ e => .of m (.load :: rustIndex e)
  | .store e v => .of m (.store :: rustIndex e ++ rustExpr false v)
  | .forRange _ n body => .loop d n (rustIStmts (m * n) (d + 1) body)

def rustIStmts (m d : Nat) : List Rust.IStmt → Tally
  | [] => {}
  | s :: ss => rustIStmt m d s ++ rustIStmts m d ss
end

mutual
def rustFIStmt (m d : Nat) : Rust.FIStmt → Tally
  | .load _ _ e => .of m (.load :: rustIndex e)
  | .store _ e v => .of m (.store :: rustIndex e ++ rustExpr true v)
  | .forRange _ n body => .loop d n (rustFIStmts (m * n) (d + 1) body)

def rustFIStmts (m d : Nat) : List Rust.FIStmt → Tally
  | [] => {}
  | s :: ss => rustFIStmt m d s ++ rustFIStmts m d ss
end

/-! ## WGSL -/

/-- A WGSL binary operator in an expression of type `f32` (`f32 = true`) or `u32`. -/
def wgslBinOp (f32 : Bool) : Wgsl.BinOp → Op
  | .xor => .xor | .and => .and | .or => .or | .shl => .shl | .shr => .shr | .rem => .remU32
  | .add => if f32 then .addF32 else .addU32
  | .sub => if f32 then .subF32 else .subU32
  | .mul => if f32 then .mulF32 else .mulU32
  | .div => if f32 then .divF32 else .divU32

/-- A WGSL comparison of operands of type `f32` (`f32 = true`) or `u32`. -/
def wgslCmpOp (f32 : Bool) : Wgsl.CmpOp → Op
  | .eq => .eq | .lt => if f32 then .ltF32 else .lt

/-- The operations of a WGSL expression of type `f32` (`f32 = true`) or `u32`. The operands
of a conversion `f32(e)` and of a bit cast `bitcast<f32>(e)` are `u32`; the operands of `u32(e)`,
`sqrt(e)`, `trunc(e)`, `floor(e)` and `-e` are `f32`; the operands of the comparison of a `select` have the type
of its values, as both semantics give them. -/
def wgslExpr (f32 : Bool) : Wgsl.Expr → List Op
  | .var _ | .lit _ | .f32Lit _ _ => []
  | .paren a => wgslExpr f32 a
  | .bin op a b => wgslBinOp f32 op :: wgslExpr f32 a ++ wgslExpr f32 b
  | .f32Of a => .u32ToF32 :: wgslExpr false a
  | .sqrt a => .sqrtF32 :: wgslExpr true a
  | .trunc a => .truncF32 :: wgslExpr true a
  | .floor a => .floorF32 :: wgslExpr true a
  | .neg a => .negF32 :: wgslExpr true a
  | .u32Of a => .f32ToU32 :: wgslExpr true a
  | .bitcastF32 a => .u32BitsToF32 :: wgslExpr false a
  | .exponentField _ => [.u32ToF32, .and, .shr, .f32BitsToU32]
  | .select op a b t f =>
    wgslCmpOp f32 op :: .select :: wgslExpr f32 a ++ wgslExpr f32 b ++ wgslExpr f32 t ++ wgslExpr f32 f

mutual
/-- A WGSL statement of the `u32` subset, evaluated `m` times per call, at loop depth `d`. -/
def wgslStmt (m d : Nat) : Wgsl.Stmt → Tally
  | .varDecl _ e | .letDecl _ e | .assign _ e => .of m (wgslExpr false e)
  | .forRange _ n body => .loop d n (wgslStmts (m * n) (d + 1) body)

def wgslStmts (m d : Nat) : List Wgsl.Stmt → Tally
  | [] => {}
  | s :: ss => wgslStmt m d s ++ wgslStmts m d ss
end

mutual
def wgslIStmt (m d : Nat) : Wgsl.IStmt → Tally
  | .stmt s => wgslStmt m d s
  | .load _ e => .of m (.load :: wgslExpr false e)
  | .store e v => .of m (.store :: wgslExpr false e ++ wgslExpr false v)
  | .forRange _ n body => .loop d n (wgslIStmts (m * n) (d + 1) body)

def wgslIStmts (m d : Nat) : List Wgsl.IStmt → Tally
  | [] => {}
  | s :: ss => wgslIStmt m d s ++ wgslIStmts m d ss
end

mutual
def wgslFIStmt (m d : Nat) : Wgsl.FIStmt → Tally
  | .load _ _ e => .of m (.load :: wgslExpr false e)
  | .store _ e v => .of m (.store :: wgslExpr false e ++ wgslExpr true v)
  | .forRange _ n body => .loop d n (wgslFIStmts (m * n) (d + 1) body)

def wgslFIStmts (m d : Nat) : List Wgsl.FIStmt → Tally
  | [] => {}
  | s :: ss => wgslFIStmt m d s ++ wgslFIStmts m d ss
end

/-! ## Functions -/

/-- The cost of one emitted function: its name and its tally. -/
structure FnCost where
  name : String
  tally : Tally

def ofRust (f : Rust.FnDef) : FnCost :=
  ⟨f.name, rustStmts 1 0 f.body ++ .of 1 (rustExpr (f.retTy == .f32) f.result)⟩

def ofRustU32 (f : Rust.U32FnDef) : FnCost :=
  ⟨f.name, rustStmts 1 0 f.body ++ .of 1 (rustExpr false f.result)⟩

def ofRustF32 (f : Rust.F32FnDef) : FnCost :=
  ⟨f.name, rustStmts 1 0 f.body ++
    .of 1 (f.lets.flatMap (rustExpr true ·.2) ++ rustExpr true f.result)⟩

def ofRustArray (f : Rust.ArrayFnDef) : FnCost :=
  ⟨f.name, rustStmts 1 0 f.body ++ .of 1 (f.results.flatMap (rustExpr false))⟩

/-- `let l = state[i];` for each load, and `*state = [...]`, a store of every element. -/
def ofRustInPlace (f : Rust.InPlaceFnDef) : FnCost :=
  ⟨f.name, .of 1 (f.loads.map fun _ => .load) ++ rustStmts 1 0 f.body ++
    .of 1 (f.results.flatMap (rustExpr false) ++ f.results.map fun _ => .store)⟩

def ofRustIndexed (f : Rust.IndexedFnDef) : FnCost := ⟨f.name, rustIStmts 1 0 f.body⟩

def ofRustF32Indexed (f : Rust.FIndexedFnDef) : FnCost := ⟨f.name, rustFIStmts 1 0 f.body⟩

def ofWgsl (f : Wgsl.FnDef) : FnCost :=
  ⟨f.name, wgslStmts 1 0 f.body ++ .of 1 (wgslExpr (f.retTy == .f32) f.result)⟩

def ofWgslU32 (f : Wgsl.U32FnDef) : FnCost :=
  ⟨f.name, wgslStmts 1 0 f.body ++ .of 1 (wgslExpr false f.result)⟩

def ofWgslF32 (f : Wgsl.F32FnDef) : FnCost :=
  ⟨f.name, wgslStmts 1 0 f.body ++
    .of 1 (f.lets.flatMap (wgslExpr true ·.2) ++ wgslExpr true f.result)⟩

def ofWgslArray (f : Wgsl.ArrayFnDef) : FnCost :=
  ⟨f.name, wgslStmts 1 0 f.body ++ .of 1 (f.results.flatMap (wgslExpr false))⟩

/-- `let l = (*state)[iu];` for each load, and `*state = array<u32, N>(...)`, a store of
every element. -/
def ofWgslInPlace (f : Wgsl.InPlaceFnDef) : FnCost :=
  ⟨f.name, .of 1 (f.loads.map fun _ => .load) ++ wgslStmts 1 0 f.body ++
    .of 1 (f.results.flatMap (wgslExpr false) ++ f.results.map fun _ => .store)⟩

def ofWgslIndexed (f : Wgsl.IndexedFnDef) : FnCost := ⟨f.name, wgslIStmts 1 0 f.body⟩

def ofWgslF32Indexed (f : Wgsl.FIndexedFnDef) : FnCost := ⟨f.name, wgslFIStmts 1 0 f.body⟩

/-! ## Counts and the manifest section -/

/-- The number of times `op` occurs in `xs`, each occurrence weighted. -/
def count (xs : List (Op × Nat)) (op : Op) : Nat :=
  (xs.filter (·.1 == op)).foldl (· + ·.2) 0

/-- The counts as an inline object in the order of `Op.all`, without the kinds that do not
occur. -/
def countsJson (xs : List (Op × Nat)) : String :=
  Json.inlineObject (Op.all.filterMap fun op =>
    let n := count xs op
    if n == 0 then none else some (op.key, toString n))

/-- The `static` counts: each operation once. -/
def FnCost.static (c : FnCost) : List (Op × Nat) := c.tally.ops.map fun (op, _) => (op, 1)

def Loop.json (l : Loop) : String :=
  Json.inlineObject [("depth", toString l.depth), ("trips", toString l.trips),
    ("body", countsJson (l.body.map (·, 1)))]

/-- One function as an inline object: `static`, `per_call` and `loops`. -/
def FnCost.json (c : FnCost) : String :=
  Json.inlineObject [("static", countsJson c.static), ("per_call", countsJson c.tally.ops),
    ("loops", "[" ++ ", ".intercalate (c.tally.loops.map Loop.json) ++ "]")]

/-- What the section measures, written into it so that a manifest explains itself. -/
def note : String :=
  "static measure of the emitted code, not a benchmark (Evidentc.Cost): the operations of each kind written in each function (static) and evaluated by one call (per_call, loop bodies times their trip counts; both values of a select or an if counted), and its loops; loop counters, comparisons and increments are not counted. Says nothing about compiler or driver optimisation, scheduling, memory, register pressure or GPU occupancy"

/-- The manifest member `cost` at nesting depth `depth`: the note, then one line per Rust
and per WGSL function, in the order given. -/
def manifestMember (depth : Nat) (rust wgsl : List FnCost) : String :=
  let fns (cs : List FnCost) := Json.objectLines (depth + 1) (cs.map fun c => (c.name, c.json))
  Json.objectLines depth [("note", Json.str note), ("rust", fns rust), ("wgsl", fns wgsl)]

/-! ## Checks on small functions

The counts of small ASTs, and that the lowering changes that the measure is meant to show
(a shared subexpression computed twice, a constant no longer folded, a different trip count)
change it. -/

private def xs : Rust.FnDef :=
  ⟨"f", "x", .u32, .u32, [.letMut "y" (.var "x"), .opAssign .xor "y" (.bin .shl (.var "y") (.lit 13)),
    .opAssign .xor "y" (.bin .shr (.var "y") (.lit 17)), .opAssign .xor "y" (.bin .shl (.var "y") (.lit 5))],
    .var "y"⟩

#guard (ofRust xs).json =
  "{\"static\": {\"u32.xor\": 3, \"u32.shl\": 2, \"u32.shr\": 1}, " ++
  "\"per_call\": {\"u32.xor\": 3, \"u32.shl\": 2, \"u32.shr\": 1}, \"loops\": []}"

-- A loop of 32 iterations inside a loop of 4: per_call multiplies, static does not.
private def nested : Wgsl.U32FnDef :=
  ⟨"g", ["a"], [.varDecl "s" (.var "a"),
    .forRange "i" 4 [.assign "s" (.bin .add (.var "s") (.var "i")),
      .forRange "j" 32 [.assign "s" (.bin .xor (.var "s") (.bin .shl (.var "s") (.lit 1)))]]],
    .bin .mul (.var "s") (.lit 3)⟩

#guard (ofWgslU32 nested).json =
  "{\"static\": {\"u32.xor\": 1, \"u32.shl\": 1, \"u32.add\": 1, \"u32.mul\": 1}, " ++
  "\"per_call\": {\"u32.xor\": 128, \"u32.shl\": 128, \"u32.add\": 4, \"u32.mul\": 1}, " ++
  "\"loops\": [{\"depth\": 0, \"trips\": 4, \"body\": {\"u32.xor\": 1, \"u32.shl\": 1, \"u32.add\": 1}}, " ++
  "{\"depth\": 1, \"trips\": 32, \"body\": {\"u32.xor\": 1, \"u32.shl\": 1}}]}"

-- A different trip count changes per_call and the loop, not static.
#guard (ofWgslU32 { nested with body := [.forRange "i" 5 [.assign "s" (.lit 0)]] }).json ≠
  (ofWgslU32 { nested with body := [.forRange "i" 4 [.assign "s" (.lit 0)]] }).json

-- A shared subexpression bound once and read twice, against the same computed twice.
#guard (ofRustU32 ⟨"h", ["a", "b"], [.letImm "t" (.method .wrappingMul (.var "a") (.var "b"))],
    .bin .xor (.var "t") (.bin .shr (.var "t") (.lit 16))⟩).json ≠
  (ofRustU32 ⟨"h", ["a", "b"], [],
    .bin .xor (.method .wrappingMul (.var "a") (.var "b"))
      (.bin .shr (.method .wrappingMul (.var "a") (.var "b")) (.lit 16))⟩).json

-- A folded constant against the same constant computed in the code.
#guard (ofWgslU32 ⟨"k", ["a"], [], .bin .mul (.var "a") (.lit 15)⟩).json ≠
  (ofWgslU32 ⟨"k", ["a"], [], .bin .mul (.var "a") (.bin .add (.lit 7) (.lit 8))⟩).json

-- f32 context in WGSL: `+` in a stored f32 value is f32, in the index it is u32; Rust prints
-- `as usize` for the index, not for a literal one.
#guard (ofWgslF32Indexed ⟨"w", ["a", "b"], 3, [.forRange "i" 1 [.load "l" 0 (.bin .add (.var "i") (.lit 2)),
    .store 1 (.bin .add (.var "i") (.lit 1)) (.bin .add (.paren (.var "l")) (.f32Lit 1 0))]]⟩).json =
  "{\"static\": {\"u32.add\": 2, \"f32.add\": 1, \"load\": 1, \"store\": 1}, " ++
  "\"per_call\": {\"u32.add\": 2, \"f32.add\": 1, \"load\": 1, \"store\": 1}, " ++
  "\"loops\": [{\"depth\": 0, \"trips\": 1, \"body\": {\"u32.add\": 2, \"f32.add\": 1, \"load\": 1, \"store\": 1}}]}"
#guard (ofRustF32Indexed ⟨"r", [("a", false), ("b", true)], 3, [.load "l" 0 (.lit 0),
    .store 1 (.var "i") (.bin .mul (.paren (.var "l")) (.f32Lit 2 0))]⟩).json =
  "{\"static\": {\"f32.mul\": 1, \"u32_to_usize\": 1, \"load\": 1, \"store\": 1}, " ++
  "\"per_call\": {\"f32.mul\": 1, \"u32_to_usize\": 1, \"load\": 1, \"store\": 1}, \"loops\": []}"

-- `/` is u32 in u32 statements and f32 in f32 declarations, in Rust as in WGSL.
#guard (ofRustU32 ⟨"q", ["a"], [], .bin .div (.var "a") (.lit 3)⟩).json =
  "{\"static\": {\"u32.div\": 1}, \"per_call\": {\"u32.div\": 1}, \"loops\": []}"
#guard (ofRustF32 ⟨"q", [("x", .f32)], [], [], .bin .div (.var "x") (.f32Lit 3 0)⟩).json =
  "{\"static\": {\"f32.div\": 1}, \"per_call\": {\"f32.div\": 1}, \"loops\": []}"
#guard (ofWgslU32 ⟨"q", ["a"], [], .bin .div (.var "a") (.lit 3)⟩).json =
  "{\"static\": {\"u32.div\": 1}, \"per_call\": {\"u32.div\": 1}, \"loops\": []}"

-- An in-place update of 4 words: 4 loads, 4 stores.
#guard (ofRustInPlace ⟨"p", "state", ["a", "b", "c", "d"], [],
    [.var "b", .var "c", .var "d", .method .wrappingAdd (.var "a") (.lit 1)]⟩).json =
  "{\"static\": {\"u32.add\": 1, \"load\": 4, \"store\": 4}, " ++
  "\"per_call\": {\"u32.add\": 1, \"load\": 4, \"store\": 4}, \"loops\": []}"

end Evidentc.Cost
