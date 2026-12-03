import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower
import TwoSum.TwoProd

/-!
# The error terms as programs of the shared IR, lowered to Rust and WGSL

`fastProgram` and `twoProgram` are the error terms of FastTwoSum and TwoSum, and
`dekkerProgram` that of Dekker's TwoProd with Veltkamp's splitting, as `f32` programs
of the shared IR (`Evidentc.Ir.F32Program`): two `f32` parameters `a` and `b`, one declaration
per intermediate value, and the error `e` as the result. The rounded sum `s` is the caller's
`a + b`. Their value over every binary32 interface is `TwoSum.fastTwoSumErr ops a b` and
`TwoSum.twoSumErr ops a b` (`fastProgram_evalWith`, `twoProgram_evalWith`), so over
`Evidentc.Binary32.rne` the theorems `TwoSum.fastTwoSum_exact` and `TwoSum.twoSum_exact`
apply to the IR's value (`fastProgram_exact`, `twoProgram_exact`).

`fastRust`, `twoRust`, `fastWgsl` and `twoWgsl` are the outputs of the checked lowerings of
the evidentc library. `fastRust_evalF32` and the three others prove that each AST returns the
program's value over every binary32 interface: a lowering proof, about the ASTs that the
generator prints. That Rust's or a WGSL implementation's `f32` operations are those of
`Evidentc.Binary32.rne` is not proven; the generator records it as assumed (Rust) or unknown
(WGSL) claims. Neither program has a shared subexpression for `Evidentc.Ir.F32Program.rewrite`
to compute once, so both are lowered as written; no rewrite of the shared library reassociates
`+` or `-`.

This module depends on Lean core and evidentc only.
-/

namespace TwoSum

open Evidentc Evidentc.Ir

/-- FastTwoSum's error term: `let s = a + b; let z = s - a; b - z`. -/
def fastProgram : F32Program where
  params := [("a", .f32), ("b", .f32)]
  body := []
  decls := [("s", .add (.var "a") (.var "b")), ("z", .sub (.var "s") (.var "a"))]
  result := .sub (.var "b") (.var "z")

/-- TwoSum's error term: `let s = a + b; let ap = s - b; let bp = s - ap; let da = a - ap;
let db = b - bp; da + db`. -/
def twoProgram : F32Program where
  params := [("a", .f32), ("b", .f32)]
  body := []
  decls := [("s", .add (.var "a") (.var "b")), ("ap", .sub (.var "s") (.var "b")),
    ("bp", .sub (.var "s") (.var "ap")), ("da", .sub (.var "a") (.var "ap")),
    ("db", .sub (.var "b") (.var "bp"))]
  result := .add (.var "da") (.var "db")

/-- Dekker's TwoProd without a fused multiply-add (1971): each operand split by Veltkamp's
method with the constant `2^12 + 1 = 4097` into a high and a low half, `c = 4097 · a`,
`ah = c − (c − a)`, `al = a − ah`, then `p = a · b` and the error term
`(((ah · bh − p) + ah · bl) + al · bh) + al · bl`. 17 operations. Its correctness on binary32
is proven on a range in `TwoSum.Dekker` (`TwoSum.dekker_exact`), and tested on the CPU. -/
def dekkerProgram : F32Program where
  params := [("a", .f32), ("b", .f32)]
  body := []
  decls := [("ca", .mul (.lit 4097 0) (.var "a")), ("ah", .sub (.var "ca") (.sub (.var "ca") (.var "a"))),
    ("al", .sub (.var "a") (.var "ah")),
    ("cb", .mul (.lit 4097 0) (.var "b")), ("bh", .sub (.var "cb") (.sub (.var "cb") (.var "b"))),
    ("bl", .sub (.var "b") (.var "bh")),
    ("p", .mul (.var "a") (.var "b"))]
  result := .add (.add (.add (.sub (.mul (.var "ah") (.var "bh")) (.var "p"))
    (.mul (.var "ah") (.var "bl"))) (.mul (.var "al") (.var "bh"))) (.mul (.var "al") (.var "bl"))

theorem fastProgram_checked : fastProgram.checked = true := by decide

theorem twoProgram_checked : twoProgram.checked = true := by decide

theorem dekkerProgram_checked : dekkerProgram.checked = true := by decide

section Value

variable {F : Type} (ops : Binary32Ops F)

/-- Veltkamp's split of `a`: the high half `c − (c − a)` with `c = 4097 · a`. -/
def splitHi (a : F) : F :=
  let c := ops.mul (ops.ofDecimal 4097 0) a
  ops.sub c (ops.sub c a)

/-- Dekker's TwoProd's error term, written with the operations of `ops`. -/
def dekkerErr (a b : F) : F :=
  let ah := splitHi ops a
  let al := ops.sub a ah
  let bh := splitHi ops b
  let bl := ops.sub b bh
  let p := ops.mul a b
  ops.add (ops.add (ops.add (ops.sub (ops.mul ah bh) p) (ops.mul ah bl)) (ops.mul al bh)) (ops.mul al bl)

theorem dekkerProgram_evalWith (a b : F) :
    dekkerProgram.evalWith ops [.inr a, .inr b] = some (dekkerErr ops a b) := rfl

theorem fastProgram_evalWith (a b : F) :
    fastProgram.evalWith ops [.inr a, .inr b] = some (fastTwoSumErr ops a b) := rfl

theorem twoProgram_evalWith (a b : F) :
    twoProgram.evalWith ops [.inr a, .inr b] = some (twoSumErr ops a b) := rfl

end Value

/-- The IR's value of FastTwoSum's program meets `fastTwoSum_exact`: under its hypotheses it
is finite, and with the rounded sum `s = a + b` it gives `a + b = s + e` exactly. -/
theorem fastProgram_exact {a b : BitVec 32} (ha : Binary32.isFinite a = true)
    (hb : Binary32.isFinite b = true) (hba : Binary32.units b ≤ Binary32.units a)
    (hs : Binary32.isFinite (Binary32.add a b) = true) :
    ∃ e, fastProgram.eval [.inr a, .inr b] = some e ∧ Binary32.isFinite e = true ∧
      Binary32.signedUnits a + Binary32.signedUnits b =
        Binary32.signedUnits (Binary32.add a b) + Binary32.signedUnits e :=
  ⟨_, fastProgram_evalWith Binary32.rne a b, (fastTwoSum_exact ha hb hba hs).1,
    (fastTwoSum_exact ha hb hba hs).2.1⟩

/-- The IR's value of TwoSum's program meets `twoSum_exact`. -/
theorem twoProgram_exact {a b : BitVec 32} (ha : Binary32.isFinite a = true)
    (hb : Binary32.isFinite b = true) (hs : Binary32.isFinite (Binary32.add a b) = true)
    (ha' : Binary32.isFinite (Binary32.sub (Binary32.add a b) b) = true) :
    ∃ e, twoProgram.eval [.inr a, .inr b] = some e ∧ Binary32.isFinite e = true ∧
      Binary32.signedUnits a + Binary32.signedUnits b =
        Binary32.signedUnits (Binary32.add a b) + Binary32.signedUnits e :=
  ⟨_, twoProgram_evalWith Binary32.rne a b, (twoSum_exact ha hb hs ha').1,
    (twoSum_exact ha hb hs ha').2.1⟩

/-- Dekker's TwoProd on two pairs, decided by the kernel: with `a = b = 1 + 2^-23` it recovers
the product error `2^-46`, as the fused multiply-add does; with `a = 0x5F7FF843`,
`b = 0xDF7FFB5C` (both near `±2^64`) the product `p` is finite, near `−MAX`, but `ah · bh`
overflows and the error term is not finite. That pair is outside the range of
`TwoSum.dekker_exact`, which asks for `|a · b| ≤ 2^127`. -/
theorem dekker_examples :
    HoldsProd (dekkerErr Binary32.rne 0x3F800001 0x3F800001) 0x3F800001 0x3F800001 = true ∧
      dekkerErr Binary32.rne 0x3F800001 0x3F800001 = twoProdErr 0x3F800001 0x3F800001 ∧
      Binary32.isFinite (Binary32.mul 0x5F7FF843 0xDF7FFB5C) = true ∧
      HoldsProd (dekkerErr Binary32.rne 0x5F7FF843 0xDF7FFB5C) 0x5F7FF843 0xDF7FFB5C = false := by
  decide +kernel

/-- The names of the emitted functions. -/
def fastName : String := "fast_two_sum_err"
def twoName : String := "two_sum_err"
def dekkerName : String := "dekker_two_prod_err"

def fastRust : Rust.F32FnDef := fastProgram.toRust fastName
def twoRust : Rust.F32FnDef := twoProgram.toRust twoName
def fastWgsl : Wgsl.F32FnDef := fastProgram.toWgsl fastName
def twoWgsl : Wgsl.F32FnDef := twoProgram.toWgsl twoName
def dekkerRust : Rust.F32FnDef := dekkerProgram.toRust dekkerName
def dekkerWgsl : Wgsl.F32FnDef := dekkerProgram.toWgsl dekkerName

theorem fast_toRust? : fastProgram.toRust? fastName = .ok fastRust := by
  unfold Ir.F32Program.toRust?; rw [if_pos fastProgram_checked]; rfl

theorem two_toRust? : twoProgram.toRust? twoName = .ok twoRust := by
  unfold Ir.F32Program.toRust?; rw [if_pos twoProgram_checked]; rfl

theorem fast_toWgsl? : fastProgram.toWgsl? fastName = .ok fastWgsl := by
  unfold Ir.F32Program.toWgsl?; rw [if_pos fastProgram_checked]; rfl

theorem two_toWgsl? : twoProgram.toWgsl? twoName = .ok twoWgsl := by
  unfold Ir.F32Program.toWgsl?; rw [if_pos twoProgram_checked]; rfl

theorem dekker_toRust? : dekkerProgram.toRust? dekkerName = .ok dekkerRust := by
  unfold Ir.F32Program.toRust?; rw [if_pos dekkerProgram_checked]; rfl

theorem dekker_toWgsl? : dekkerProgram.toWgsl? dekkerName = .ok dekkerWgsl := by
  unfold Ir.F32Program.toWgsl?; rw [if_pos dekkerProgram_checked]; rfl

/-- The Rust AST of FastTwoSum returns its error term over every binary32 interface. -/
theorem fastRust_evalF32 {F : Type} (ops : Binary32Ops F) (a b : F) :
    fastRust.evalF32 ops [.inr a, .inr b] = some (fastTwoSumErr ops a b) := by
  rw [Ir.F32Program.toRust?_eval ops fastName fastProgram fastRust fast_toRust?,
    fastProgram_evalWith]

/-- The Rust AST of TwoSum returns its error term over every binary32 interface. -/
theorem twoRust_evalF32 {F : Type} (ops : Binary32Ops F) (a b : F) :
    twoRust.evalF32 ops [.inr a, .inr b] = some (twoSumErr ops a b) := by
  rw [Ir.F32Program.toRust?_eval ops twoName twoProgram twoRust two_toRust?, twoProgram_evalWith]

/-- The WGSL AST of FastTwoSum returns its error term over every binary32 interface. -/
theorem fastWgsl_evalF32 {F : Type} (ops : Binary32Ops F) (a b : F) :
    fastWgsl.evalF32 ops [.inr a, .inr b] = some (fastTwoSumErr ops a b) := by
  rw [Ir.F32Program.toWgsl?_eval ops fastName fastProgram fastWgsl fast_toWgsl?,
    fastProgram_evalWith]

/-- The WGSL AST of TwoSum returns its error term over every binary32 interface. -/
theorem twoWgsl_evalF32 {F : Type} (ops : Binary32Ops F) (a b : F) :
    twoWgsl.evalF32 ops [.inr a, .inr b] = some (twoSumErr ops a b) := by
  rw [Ir.F32Program.toWgsl?_eval ops twoName twoProgram twoWgsl two_toWgsl?, twoProgram_evalWith]

/-- The Rust AST of Dekker's TwoProd returns its error term over every binary32 interface. -/
theorem dekkerRust_evalF32 {F : Type} (ops : Binary32Ops F) (a b : F) :
    dekkerRust.evalF32 ops [.inr a, .inr b] = some (dekkerErr ops a b) := by
  rw [Ir.F32Program.toRust?_eval ops dekkerName dekkerProgram dekkerRust dekker_toRust?,
    dekkerProgram_evalWith]

/-- The WGSL AST of Dekker's TwoProd returns its error term over every binary32 interface. -/
theorem dekkerWgsl_evalF32 {F : Type} (ops : Binary32Ops F) (a b : F) :
    dekkerWgsl.evalF32 ops [.inr a, .inr b] = some (dekkerErr ops a b) := by
  rw [Ir.F32Program.toWgsl?_eval ops dekkerName dekkerProgram dekkerWgsl dekker_toWgsl?,
    dekkerProgram_evalWith]

/-- No `+`, `-` or `*` of the three WGSL ASTs is a const-expression. -/
theorem wgsl_noConstArith :
    fastWgsl.noConstArith = true ∧ twoWgsl.noConstArith = true ∧ dekkerWgsl.noConstArith = true :=
  ⟨Ir.F32Program.toWgsl?_noConstArith fastName fastProgram fastWgsl fast_toWgsl?,
    Ir.F32Program.toWgsl?_noConstArith twoName twoProgram twoWgsl two_toWgsl?,
    Ir.F32Program.toWgsl?_noConstArith dekkerName dekkerProgram dekkerWgsl dekker_toWgsl?⟩

end TwoSum
