import ForwardDual.Proof.Derivative
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.NormNum

/-!
# Where the dual evaluation is not the derivative

Three different reasons, kept apart.

## No derivative exists: a kink

`absRule s` is a dual rule for the absolute value: the value `|a|` and the tangent
`sign(a) · a'`, with a chosen number `s` in place of the sign at `a = 0`.

* `absRule_hasDerivAt`: at `x ≠ 0` its tangent is the derivative of `|·|`.
* `absRule_zero_not_derivative`: at `0`, for every choice of `s`, the tangent it returns is
  not a derivative of `|·|`, because none exists (mathlib's `not_differentiableAt_abs_zero`).

## No derivative exists: a pole

`recip` is `1 / x`. Over `ℝ`, where mathlib defines `a / 0 = 0`:

* `recip_not_definedAt_zero`: the side condition of `hasDerivAt_eval` fails at `0`;
* `recip_not_differentiableAt_zero`: the function is not differentiable at `0`;
* `recip_dual_zero`: the dual evaluation still returns a dual number there, `(0, 0)`.

`ratio_definedAt_iff`: the example `x / (x² - 1)` meets the side condition exactly away from
`1` and `-1`; `poly_definedAt`: the polynomial example meets it everywhere.

## The derivative exists and binary32 rounds: value and tangent separately

The emitted functions run the dual evaluation in binary32. On the bit patterns of
`Evidentc.Binary32.rne` (round to nearest, ties to even), decided by the kernel, with the exact
values over `ℝ` from the theorems above:

* `poly_value_rounded_at_259`: at `x = 259` the value component is neither the exact value
  `17373462` nor the binary32 value nearest to it, while the tangent component is the exact
  derivative `201241`.
* `ratio_tangent_rounded_at_66`: at `x = 66` the value component is the binary32 value nearest
  to the exact value `66/4355`, while the tangent component is neither the exact derivative
  `-4357/18966025` nor the binary32 value nearest to it.
* `ratio_pole_binary32`: at the pole `x = 1` the value component is `+∞` and the tangent
  component `-∞`.

A finite binary32 pattern `b` denotes `Binary32.signedUnits b · 2^-149`, so `b` denotes the
rational `n / d` exactly when `signedUnits b · d = n · 2^149`; `Binary32.ofRat neg p q` is the
pattern nearest to `± p / q · 2^-149`.
-/

namespace ForwardDual

open Evidentc

/-! ## A kink -/

/-- A dual rule for `|·|` with the tangent factor `s` at `0`. -/
noncomputable def absRule (s : ℝ) (a : Dual ℝ) : Dual ℝ :=
  ⟨|a.val|, (if 0 < a.val then 1 else if a.val < 0 then -1 else s) * a.tan⟩

/-- Away from `0` the tangent of the rule is the derivative of the absolute value. -/
theorem absRule_hasDerivAt (s : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => |y|) (absRule s ⟨x, 1⟩).tan x := by
  rcases lt_or_gt_of_ne hx with h | h
  · have : (absRule s ⟨x, 1⟩).tan = -1 := by simp [absRule, h, not_lt.mpr h.le]
    rw [this]; exact hasDerivAt_abs_neg h
  · have : (absRule s ⟨x, 1⟩).tan = 1 := by simp [absRule, h]
    rw [this]; exact hasDerivAt_abs_pos h

/-- At `0` no choice of `s` makes the tangent of the rule a derivative: `|·|` has none. -/
theorem absRule_zero_not_derivative (s : ℝ) :
    ¬ HasDerivAt (fun y : ℝ => |y|) (absRule s ⟨0, 1⟩).tan 0 :=
  fun h => not_differentiableAt_abs_zero h.differentiableAt

/-! ## A pole -/

/-- `1 / x`. -/
def recip : Expr := .div (.const 1) .var

theorem recip_not_definedAt_zero : ¬ recip.DefinedAt (0 : ℝ) := by
  simp [recip, Expr.DefinedAt]

theorem recip_not_differentiableAt_zero :
    ¬ DifferentiableAt ℝ (fun y : ℝ => recip.eval (Arith.field ℝ) y) 0 := by
  have : (fun y : ℝ => recip.eval (Arith.field ℝ) y) = fun y => y⁻¹ := by
    funext y; simp [recip]
  rw [this, differentiableAt_inv_iff]
  simp

/-- At the pole the dual evaluation over `ℝ` returns `(0, 0)`, by the convention `a / 0 = 0`:
a tangent where no derivative exists. -/
theorem recip_dual_zero : recip.eval (Arith.field ℝ).dual ⟨0, 1⟩ = ⟨0, 0⟩ := by
  rw [eval_dual_field]; simp [recip, Expr.D]

theorem poly_definedAt (x : ℝ) : poly.DefinedAt x := by
  simp [poly, Expr.DefinedAt]

theorem ratio_definedAt_iff (x : ℝ) : ratio.DefinedAt x ↔ x ≠ 1 ∧ x ≠ -1 := by
  have h : x * x - 1 = (x - 1) * (x + 1) := by ring
  simp [ratio, Expr.DefinedAt, h, sub_eq_zero, add_eq_zero_iff_eq_neg]

/-! ## Rounding in binary32 -/

/-- The arithmetic of the emitted functions: binary32 with round to nearest, ties to even. -/
abbrev f32 : Arith (BitVec 32) := Arith.ofOps Binary32.rne

theorem poly_value_rounded_at_259 :
    -- the exact value and derivative at 259
    poly.eval (Arith.field ℝ) 259 = 17373462 ∧
    HasDerivAt (fun y : ℝ => poly.eval (Arith.field ℝ) y) 201241 259 ∧
    -- the input pattern denotes 259
    Binary32.signedUnits (Binary32.ofU32 259) = 259 * 2 ^ 149 ∧
    -- the seed pattern denotes 1
    Binary32.signedUnits (Binary32.ofU32 1) = 1 * 2 ^ 149 ∧
    -- what the emitted functions return
    (valueProgram poly).eval [.inr (Binary32.ofU32 259)] = some 0x4B848C8C#32 ∧
    (tangentProgram poly).eval [.inr (Binary32.ofU32 259), .inr (Binary32.ofU32 1)] =
      some 0x48448640#32 ∧
    -- the value is finite, not exact and not the nearest
    Binary32.isFinite 0x4B848C8C#32 = true ∧
    Binary32.signedUnits 0x4B848C8C#32 ≠ 17373462 * 2 ^ 149 ∧
    0x4B848C8C#32 ≠ Binary32.ofRat false (17373462 * 2 ^ 149) 1 ∧
    -- the tangent is finite and exact
    Binary32.isFinite 0x48448640#32 = true ∧
    Binary32.signedUnits 0x48448640#32 = 201241 * 2 ^ 149 := by
  refine ⟨by norm_num [poly], ?_, by decide +kernel, by decide +kernel, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · have h := hasDerivAt_eval poly 259 (poly_definedAt _)
    have e : poly.D.eval (Arith.field ℝ) 259 = 201241 := by norm_num [poly, Expr.D]
    rwa [e] at h
  · rw [Ir.F32Program.eval, valueProgram_evalWith]
    exact congrArg some (by decide +kernel)
  · rw [Ir.F32Program.eval, tangentProgram_evalWith]
    exact congrArg some (by decide +kernel)

theorem ratio_tangent_rounded_at_66 :
    ratio.eval (Arith.field ℝ) 66 = 66 / 4355 ∧
    HasDerivAt (fun y : ℝ => ratio.eval (Arith.field ℝ) y) (-4357 / 18966025) 66 ∧
    Binary32.signedUnits (Binary32.ofU32 66) = 66 * 2 ^ 149 ∧
    -- the seed pattern denotes 1
    Binary32.signedUnits (Binary32.ofU32 1) = 1 * 2 ^ 149 ∧
    (valueProgram ratio).eval [.inr (Binary32.ofU32 66)] = some 0x3C784CA7#32 ∧
    (tangentProgram ratio).eval [.inr (Binary32.ofU32 66), .inr (Binary32.ofU32 1)] =
      some 0xB970E2C3#32 ∧
    -- the value is the nearest binary32 value to 66/4355
    0x3C784CA7#32 = Binary32.ofRat false (66 * 2 ^ 149) 4355 ∧
    -- the tangent is finite, not exact and not the nearest
    Binary32.isFinite 0xB970E2C3#32 = true ∧
    Binary32.signedUnits 0xB970E2C3#32 * 18966025 ≠ -4357 * 2 ^ 149 ∧
    0xB970E2C3#32 ≠ Binary32.ofRat true (4357 * 2 ^ 149) 18966025 := by
  refine ⟨by norm_num [ratio], ?_, by decide +kernel, by decide +kernel, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
  · have h := hasDerivAt_eval ratio 66 ((ratio_definedAt_iff _).2 ⟨by norm_num, by norm_num⟩)
    have e : ratio.D.eval (Arith.field ℝ) 66 = -4357 / 18966025 := by norm_num [ratio, Expr.D]
    rwa [e] at h
  · rw [Ir.F32Program.eval, valueProgram_evalWith]
    exact congrArg some (by decide +kernel)
  · rw [Ir.F32Program.eval, tangentProgram_evalWith]
    exact congrArg some (by decide +kernel)

/-- At the pole `x = 1`, where `ratio` has no derivative to compute, the emitted functions
return `+∞` and `-∞`. -/
theorem ratio_pole_binary32 :
    ¬ ratio.DefinedAt (1 : ℝ) ∧
    -- the pattern of the point and of the seed denotes 1
    Binary32.signedUnits (Binary32.ofU32 1) = 1 * 2 ^ 149 ∧
    (valueProgram ratio).eval [.inr (Binary32.ofU32 1)] = some (Binary32.inf false) ∧
    (tangentProgram ratio).eval [.inr (Binary32.ofU32 1), .inr (Binary32.ofU32 1)] =
      some (Binary32.inf true) := by
  refine ⟨by simp [ratio_definedAt_iff], by decide +kernel, ?_, ?_⟩
  · rw [Ir.F32Program.eval, valueProgram_evalWith]
    exact congrArg some (by decide +kernel)
  · rw [Ir.F32Program.eval, tangentProgram_evalWith]
    exact congrArg some (by decide +kernel)

end ForwardDual
