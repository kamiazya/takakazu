import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# The exponent of an `f32` value, read from its bits

`Bits.program` computes `exponent_f32(x)`, the unbiased exponent `E - 127` of `x` as an `f32`
integer, where `E` is the biased exponent field of the bits of `x`. For a normal `x` this is
`⌊log₂ |x|⌋` (`program_eval_exponent`). It reads the field with the IR's operation
`Evidentc.Ir.FExpr.exponentField`, where `Log.program` finds the exponent by seven levels of
comparisons, and subtracts the bias: `exponentField(x) - 127`, one exact subtraction.

Its value over every binary32 interface is `value ops x` (`program_evalWith`), and its Rust and
WGSL ASTs, from the checked lowerings, return that value (`bitsRust_evalF32`, `bitsWgsl_evalF32`).
In `Binary32.rne`, on every bit pattern (`program_eval_of_isFinite`,
`program_eval_of_not_isFinite`):

* a finite pattern gives the finite `f32` integer `E - 127`: `⌊log₂ |x|⌋` for a normal `x` of
  either sign, `-127` for both zeros and every subnormal;
* an infinity or a NaN gives no value, since WGSL's value there is indeterminate under its Finite
  Math Assumption (`Binary32.exponentField`).

That a target computes these values assumes that the emitted `to_bits`/`bitcast<u32>`, shift,
mask and conversion compute the field (`Evidentc.Target.Rust`, `Evidentc.Target.Wgsl`); on WGSL,
§ 15.7.2 may flush a subnormal to zero, which leaves the field `0`.

This module depends on Lean core and evidentc only.
-/

namespace F32Transcendentals.Bits

open Evidentc Evidentc.Ir

/-- The program with the bias `b` subtracted: the kernel for `b = 127`, a negative control for
another `b`. -/
def programWith (b : Nat) : F32Program where
  params := [("x", .f32)]
  body := []
  decls := []
  result := .sub (.exponentField "x") (.lit b 0)

/-- The kernel: the unbiased exponent of `x`. -/
def program : F32Program := programWith 127

theorem program_checked : program.checked = true := by decide

section Value

variable {F : Type} (ops : Binary32Ops F)

/-- The value of `program` over `ops`. -/
def value (x : F) : Option F := do
  let e ← ops.exponentField x
  pure (ops.sub (ops.ofU32 e) (ops.ofDecimal 127 0))

theorem program_evalWith (x : F) : program.evalWith ops [.inr x] = value ops x := by
  simp only [program, programWith, F32Program.evalWith, value]
  simp [bindParams, execStmts, execFDecls, FExpr.evalWith, List.lookup]
  cases ops.exponentField x <;> rfl

end Value

/-- The value of the subtraction for the biased exponent `E`: the conversion of `E` to `f32`
minus `127`. -/
def unbiased (E : Nat) : BitVec 32 :=
  Binary32.rne.sub (Binary32.ofU32 (BitVec.ofNat 32 E)) (Binary32.rne.ofDecimal 127 0)

/-- The conversion and the subtraction are exact: for every biased exponent `E` of a finite value,
`unbiased E` is the finite `f32` integer `E - 127`. Decided by the kernel on the 255 values of
`E`. -/
theorem unbiased_exact : ∀ E, E < 255 →
    Binary32.isFinite (unbiased E) = true ∧
      Binary32.signedUnits (unbiased E) = ((E : Int) - 127) * 2 ^ 149 := by
  decide +kernel

/-- On a finite pattern the kernel's value is `unbiased E`, the finite `f32` integer `E - 127`
(`unbiased_exact`), `E` the biased exponent field of `x`. -/
theorem program_eval_of_isFinite (x : BitVec 32) (h : Binary32.isFinite x = true) :
    program.eval [.inr x] = some (unbiased (Binary32.expField x)) := by
  rw [F32Program.eval, program_evalWith]
  simp only [value, Binary32.rne, Binary32.exponentField, if_pos h, Option.pure_def,
    Option.bind_eq_bind, Option.some_bind]
  rfl

/-- On an infinity or a NaN the kernel has no value. -/
theorem program_eval_of_not_isFinite (x : BitVec 32) (h : Binary32.isFinite x = false) :
    program.eval [.inr x] = none := by
  rw [F32Program.eval, program_evalWith]
  simp only [value, Binary32.rne, Binary32.exponentField, h, Bool.false_eq_true, if_false,
    Option.bind_eq_bind, Option.none_bind]

/-- **The exponent of a normal value.** For every normal `x`, of either sign, the kernel returns a
finite `z` that is the integer `E - 127` (in units of `2^-149`), and
`2^(E - 127) ≤ |x| < 2^(E - 126)` (in the same units), so `z = ⌊log₂ |x|⌋`. -/
theorem program_eval_exponent (x : BitVec 32) (hn : Binary32.isNormal x = true) :
    ∃ z, program.eval [.inr x] = some z ∧ Binary32.isFinite z = true ∧
      Binary32.signedUnits z = ((Binary32.expField x : Int) - 127) * 2 ^ 149 ∧
      2 ^ 23 * 2 ^ (Binary32.expField x - 1) ≤ Binary32.units x ∧
      Binary32.units x < 2 ^ 24 * 2 ^ (Binary32.expField x - 1) := by
  simp only [Binary32.isNormal, bne_iff_ne, ne_eq, Bool.and_eq_true] at hn
  have hE : Binary32.expField x < 255 := by
    have hx := x.isLt
    simp only [Binary32.expField] at hn ⊢; omega
  have hfin : Binary32.isFinite x = true := by
    simp only [Binary32.isFinite, bne_iff_ne, ne_eq]; omega
  obtain ⟨hf, hu⟩ := unbiased_exact _ hE
  refine ⟨_, program_eval_of_isFinite x hfin, hf, hu, ?_, ?_⟩
  all_goals
    have hT : Binary32.fracField x < 2 ^ 23 := by simp only [Binary32.fracField]; omega
    simp only [Binary32.units, if_neg hn.1]
  · exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)

/-! ## Rust and WGSL -/

/-- The name of the emitted function. -/
def name : String := "exponent_f32"

def bitsRust : Rust.F32FnDef := program.toRust name
def bitsWgsl : Wgsl.F32FnDef := program.toWgsl name

theorem program_toRust? : program.toRust? name = .ok bitsRust := by
  unfold Ir.F32Program.toRust?; rw [if_pos program_checked]; rfl

theorem program_toWgsl? : program.toWgsl? name = .ok bitsWgsl := by
  unfold Ir.F32Program.toWgsl?; rw [if_pos program_checked]; rfl

/-- The Rust AST of `exponent_f32` returns the kernel's value over every binary32 interface. -/
theorem bitsRust_evalF32 {F : Type} (ops : Binary32Ops F) (x : F) :
    bitsRust.evalF32 ops [.inr x] = value ops x := by
  rw [Ir.F32Program.toRust?_eval ops name program bitsRust program_toRust?, program_evalWith]

/-- The WGSL AST of `exponent_f32` returns the kernel's value over every binary32 interface. -/
theorem bitsWgsl_evalF32 {F : Type} (ops : Binary32Ops F) (x : F) :
    bitsWgsl.evalF32 ops [.inr x] = value ops x := by
  rw [Ir.F32Program.toWgsl?_eval ops name program bitsWgsl program_toWgsl?, program_evalWith]

/-- No `+`, `-` or `*` of the WGSL AST is a const-expression. -/
theorem bitsWgsl_noConstArith : bitsWgsl.noConstArith = true :=
  program.toWgsl?_noConstArith name bitsWgsl program_toWgsl?

/-- Negative control of check.sh: the bias 126 in place of 127. -/
def mutantBias : F32Program := programWith 126

theorem mutantBias_checked : mutantBias.checked = true := by decide

-- `1` gives `+0`, `2` gives `1`, `0.75` gives `-1`, `-3` gives `1`, `2^-126` gives `-126`, the
-- largest finite value gives `127`; `+0`, `-0` and the smallest and largest subnormals give
-- `-127`; `+∞`, `-∞` and NaNs of either sign give no value.
#guard program.eval [.inr 0x3F800000] = some 0x00000000
#guard program.eval [.inr 0x40000000] = some 0x3F800000
#guard program.eval [.inr 0x3F400000] = some 0xBF800000
#guard program.eval [.inr 0xC0400000] = some 0x3F800000
#guard program.eval [.inr 0x00800000] = some 0xC2FC0000
#guard program.eval [.inr 0x7F7FFFFF] = some 0x42FE0000
#guard program.eval [.inr 0x00000000] = some 0xC2FE0000
#guard program.eval [.inr 0x80000000] = some 0xC2FE0000
#guard program.eval [.inr 0x00000001] = some 0xC2FE0000
#guard program.eval [.inr 0x807FFFFF] = some 0xC2FE0000
#guard program.eval [.inr 0x7F800000] = none
#guard program.eval [.inr 0xFF800000] = none
#guard program.eval [.inr 0x7FC00000] = none
#guard program.eval [.inr 0xFFC00001] = none
#guard mutantBias.eval [.inr 0x40000000] ≠ some 0x3F800000

end F32Transcendentals.Bits
