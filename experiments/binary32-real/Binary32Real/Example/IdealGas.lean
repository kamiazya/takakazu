import Binary32Real.Interval

/-!
# Example: the density of an ideal gas, a model with two inputs

A second model besides derive-rayleigh, to show that the error bound of a new model needs
no lemma specific to it. The density of dry air as an ideal gas is `ρ = p · M / (R · T)`
(kg/m³), with the pressure `p` in Pa, the temperature `T` in K, the molar mass
`M = 0.0289644` kg/mol and the gas constant `R = 8.314462618` J/(mol·K). The f32
expression is `(p * 0.0289644) / (8.314462618 * T)`.

On the box `1000 ≤ p ≤ 10^6`, `100 ≤ T ≤ 1000`, the side condition is `gas_safeOn`, closed by
`norm_num` on the generic definitions, and the error bound is `gas_f32_error`, an instance of
`Expr.rne_error_on`. A control, `gas_not_safeOn_wide`, shows that the side condition fails
on a box whose products overflow the range.
-/

set_option exponentiation.threshold 512

-- `2 ^ k` on `ℝ` must not unfold through `npowRec`: see `Binary32Real/Basic.lean`.
attribute [local irreducible] npowRec

namespace Binary32Real.Example

open Evidentc Evidentc.Binary32 Binary32Real

/-- `(p * 0.0289644) / (8.314462618 * T)`. -/
def gas : Expr :=
  .div (.mul (.input "p") (.lit 289644 7)) (.mul (.lit 8314462618 9) (.input "T"))

/-- The input box: `1000 ≤ p ≤ 10^6` (Pa) and `100 ≤ T ≤ 1000` (K). -/
noncomputable def gasBox (n : String) : ℝ × ℝ := if n = "p" then (1000, 10 ^ 6) else (100, 1000)

/-- The side condition holds on the whole box, by `norm_num` on the generic definitions. -/
theorem gas_safeOn : gas.SafeOn rneModel gasBox := by
  have hTp : ("T" : String) ≠ "p" := by decide
  norm_num [gas, gasBox, hTp, Expr.SafeOn, Expr.ival, Expr.bounds, litExact, InRange, rneModel, u,
    abs_of_pos]

/-- Control: on a box with pressures up to `10^40` Pa, `p · M` can exceed `2^127`, and
`Expr.SafeOn` is false, so the check is not vacuous. -/
theorem gas_not_safeOn_wide :
    ¬ gas.SafeOn rneModel (fun n => if n = "p" then (1000, 10 ^ 40) else (100, 1000)) := by
  have hTp : ("T" : String) ≠ "p" := by decide
  norm_num [gas, hTp, Expr.SafeOn, Expr.ival, Expr.bounds, litExact, InRange, rneModel, u,
    abs_of_pos]

theorem gas_bounds :
    gas.bounds rneModel = ((1 - u) ^ 3 / (1 + u) ^ 2, (1 + u) ^ 3 / (1 - u) ^ 2) := by
  have := u_pos; have := u_lt
  have h1 : 1 - u ≠ 0 := by linarith
  have h2 : 1 + u ≠ 0 := by linarith
  simp only [gas, Expr.bounds, litExact, rneModel]
  norm_num
  constructor <;> field_simp <;> ring

/-- The relative error bound of the expression, `(1 + u)^3 / (1 - u)^2 - 1`, is below
`5.0001 · u`. -/
theorem gas_bound_le :
    max ((gas.bounds rneModel).2 - 1) (1 - (gas.bounds rneModel).1) ≤ 50001 / 10000 * u := by
  rw [gas_bounds]; unfold u; rw [max_le_iff]; constructor <;> norm_num

/-- **The f32 error of the ideal gas model.** For finite binary32 inputs `p` and `T` with
`1000 ≤ p ≤ 10^6` and `100 ≤ T ≤ 1000`, the expression read in binary32 with
round-to-nearest-even is finite and within `5.0001 · u` relative of `p · M / (R · T)`. -/
theorem gas_f32_error (p T : BitVec 32) (hp : isFinite p = true) (hT : isFinite T = true)
    (hp1 : 1000 ≤ toReal p) (hp2 : toReal p ≤ 10 ^ 6) (hT1 : 100 ≤ toReal T)
    (hT2 : toReal T ≤ 1000) :
    let σ : String → BitVec 32 := fun n => if n = "p" then p else T
    let ρ := toReal p * 0.0289644 / (8.314462618 * toReal T)
    isFinite (gas.evalF32 Binary32.rne σ) = true ∧
      |toReal (gas.evalF32 Binary32.rne σ) - ρ| ≤ 50001 / 10000 * u * ρ := by
  intro σ ρ
  have hσ : ∀ n, isFinite (σ n) = true := by intro n; simp only [σ]; split <;> assumption
  have hTp : ("T" : String) ≠ "p" := by decide
  have hin : gas.InBox gasBox (fun n => toReal (σ n)) := by
    simp only [gas, Expr.InBox, gasBox, σ, if_pos, if_neg hTp, if_true]
    exact ⟨⟨⟨hp1, hp2⟩, trivial⟩, trivial, hT1, hT2⟩
  have hreal : gas.evalReal (fun n => toReal (σ n)) = ρ := by
    simp only [gas, Expr.evalReal, σ, ρ, if_true, if_neg hTp]; norm_num
  obtain ⟨hf, hr, he⟩ := gas.rne_error_on gasBox gas_safeOn σ hσ hin
  rw [hreal] at hr he
  exact ⟨hf, le_trans he (mul_le_mul_of_nonneg_right gas_bound_le hr.le)⟩

end Binary32Real.Example
