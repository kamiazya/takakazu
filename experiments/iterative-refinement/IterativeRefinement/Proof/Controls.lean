import IterativeRefinement.Proof.Refine

/-!
# Negative controls: two plausible acceptance tests, each refuted on a known input

Each test below differs from `accepts` in one place, and a theorem proves that it accepts an
iterate whose error exceeds the tolerance, on one input whose bits and integers are computed by
the kernel (`decide +kernel`, no `Lean.ofReduceBool`):

* `acceptsF32` evaluates the residual `b - A x` in binary32 rounded to nearest instead of
  exactly. On `A = diag(3, 1)`, `b = (1, 0)` it accepts `x = (fl(1/3), 0)` with
  `tol = 2^-30`: the binary32 residual is `0` (`3 · fl(1/3)` rounds to `1`), but
  `|x_1 - 1/3| = 2^-25 / 3 > 2^-30` (`residualF32_not_sound`). An inexact residual hides the
  error it is meant to measure.
* `acceptsResidualOnly` accepts when `‖b - A x‖∞ ≤ tol` (exact), without the factor
  `‖A⁻¹‖∞`. On `A = [[1, 1], [1, 1 + 2^-20]]`, `b = (2, 2 + 2^-20)`, whose solution is
  `(1, 1)`, it accepts `x = (2, 0)` with `tol = 2^-10`, whose residual is `(0, 2^-20)` and
  whose error is `1` (`residualOnly_not_sound`). A small residual means a small error only
  with a bound on the conditioning.

The model rejects both iterates (`ctl_bits`). On the same inputs it returns `notConverging`
(the nearest binary32 values to `1/3` miss the tolerance) and `accepted` with `x = (1, 1)`
(`ctl_model_bits`). Every outcome is reached on some input (`outcomes_reached`).
-/

set_option exponentiation.threshold 512

-- `2 ^ k` on `ℝ` must not unfold through `npowRec`: see `Binary32Real/Basic.lean`.
attribute [local irreducible] npowRec

namespace IterativeRefinement

open Evidentc Evidentc.Binary32 Binary32Real

/-- The acceptance test with the residual evaluated in binary32, rounded to nearest. -/
def acceptsF32 (s : System) (tol x1 x2 : BitVec 32) : Bool :=
  let r1 := sub s.b1 (add (mul s.a11 x1) (mul s.a12 x2))
  let r2 := sub s.b2 (add (mul s.a21 x1) (mul s.a22 x2))
  isFinite r1 && isFinite r2 &&
    decide (max (signedUnits r1).natAbs (signedUnits r2).natAbs * 2 ^ 149 * invNormU s ≤
      (signedUnits tol).natAbs * (detU s).natAbs)

/-- The acceptance test `‖b - A x‖∞ ≤ tol` on the exact residual, without the conditioning. -/
def acceptsResidualOnly (s : System) (tol x1 x2 : BitVec 32) : Bool :=
  decide (resNorm (residual s x1 x2) ≤ (signedUnits tol).natAbs * 2 ^ 149)

/-- `A = diag(3, 1)`, `b = (1, 0)`. -/
def ctlDiag : System := ⟨0x40400000, 0, 0, 0x3F800000, 0x3F800000, 0⟩
/-- `2^-30`. -/
def tolDiag : BitVec 32 := 0x30800000
/-- `A = [[1, 1], [1, 1 + 2^-20]]`, `b = (2, 2 + 2^-20)`. -/
def ctlNear : System := ⟨0x3F800000, 0x3F800000, 0x3F800000, 0x3F800008, 0x40000000, 0x40000004⟩
/-- `2^-10`. -/
def tolNear : BitVec 32 := 0x3A800000

/-- An iterate whose first component misses every real solution by more than `|tol|`, from an
integer inequality the kernel can decide. -/
theorem err_gt (s : System) (tol x1 : BitVec 32) (hD : detU s ≠ 0)
    (h : (signedUnits tol).natAbs * (detU s).natAbs <
      (signedUnits x1 * detU s - (exactSolution s).1 * 2 ^ 149).natAbs)
    (y1 y2 : ℝ) (hy : IsSolution s y1 y2) : |toReal tol| < |toReal x1 - y1| := by
  obtain ⟨hy1, -⟩ := (exactSolution_spec s hD).2 y1 y2 hy
  have hd : (exactSolution s).2.2 = detU s := rfl
  rw [hd] at hy1
  have hD' : ((detU s : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hD
  have hc : (0 : ℝ) < 2 ^ 149 := by positivity
  have hDp : (0 : ℝ) < |(detU s : ℝ)| := abs_pos.mpr hD'
  have hR : (((signedUnits tol).natAbs * (detU s).natAbs : ℕ) : ℝ) <
      ((signedUnits x1 * detU s - (exactSolution s).1 * 2 ^ 149).natAbs : ℝ) := by
    exact_mod_cast h
  simp only [Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat] at hR
  have e : toReal x1 - y1 = ((signedUnits x1 : ℝ) * detU s - (exactSolution s).1 * 2 ^ 149) /
      (2 ^ 149 * detU s) := by
    rw [hy1]; unfold toReal; field_simp; ring
  rw [e, abs_div, abs_mul, abs_of_pos hc]
  unfold toReal
  rw [abs_div, abs_of_pos hc, div_lt_div_iff₀ hc (by positivity)]
  nlinarith [mul_lt_mul_of_pos_left hR hc]

/-- The bits and integers of the controls, computed by the kernel: the two variants accept,
the model rejects, and the integer inequalities of `err_gt` hold. -/
theorem ctl_bits :
    acceptsF32 ctlDiag tolDiag 0x3EAAAAAB 0 = true ∧ accepts ctlDiag tolDiag 0x3EAAAAAB 0 = false ∧
      detU ctlDiag ≠ 0 ∧
      (signedUnits tolDiag).natAbs * (detU ctlDiag).natAbs <
        (signedUnits 0x3EAAAAAB * detU ctlDiag - (exactSolution ctlDiag).1 * 2 ^ 149).natAbs ∧
    acceptsResidualOnly ctlNear tolNear 0x40000000 0 = true ∧
      accepts ctlNear tolNear 0x40000000 0 = false ∧ detU ctlNear ≠ 0 ∧
      (signedUnits tolNear).natAbs * (detU ctlNear).natAbs <
        (signedUnits 0x40000000 * detU ctlNear - (exactSolution ctlNear).1 * 2 ^ 149).natAbs := by
  decide +kernel

/-- **Negative control**: accepting on a residual evaluated in binary32 accepts an iterate
whose error exceeds the tolerance. -/
theorem residualF32_not_sound :
    acceptsF32 ctlDiag tolDiag 0x3EAAAAAB 0 = true ∧
      ∀ y1 y2, IsSolution ctlDiag y1 y2 → toReal tolDiag < |toReal 0x3EAAAAAB - y1| := by
  obtain ⟨h1, -, h3, h4, -⟩ := ctl_bits
  exact ⟨h1, fun y1 y2 hy => lt_of_le_of_lt (le_abs_self _) (err_gt _ _ _ h3 h4 y1 y2 hy)⟩

/-- **Negative control**: accepting on a small exact residual, without the conditioning,
accepts an iterate whose error exceeds the tolerance. -/
theorem residualOnly_not_sound :
    acceptsResidualOnly ctlNear tolNear 0x40000000 0 = true ∧
      ∀ y1 y2, IsSolution ctlNear y1 y2 → toReal tolNear < |toReal 0x40000000 - y1| := by
  obtain ⟨-, -, -, -, h1, -, h3, h4⟩ := ctl_bits
  exact ⟨h1, fun y1 y2 hy => lt_of_le_of_lt (le_abs_self _) (err_gt _ _ _ h3 h4 y1 y2 hy)⟩

/-- The model on the inputs of the controls, with the budget 8. -/
theorem ctl_model_bits :
    refine 8 ctlDiag tolDiag = ⟨.notConverging, 0x3EAAAAAB, 0, 2⟩ ∧
      refine 8 ctlNear tolNear = ⟨.accepted, 0x3F800000, 0x3F800000, 1⟩ := by
  decide +kernel

/-- Every outcome is reached: `budgetExhausted` with one inner solve on `ctlDiag`, the
others on inputs of the vectors (a zero second pivot in binary32, an overflowing first
iterate, a singular matrix). -/
theorem outcomes_reached :
    (refine 1 ctlDiag tolDiag).status = .budgetExhausted ∧
      (refine 8 ⟨0x40400000, 0x3F800000, 0x3F800000, 0x3EAAAAAB, 0x3F800000, 0x3F800000⟩
        0x33800000).status = .factorizationFailed ∧
      (refine 8 ⟨0x0DA24260, 0, 0, 0x0DA24260, 0x7F000000, 0x7F000000⟩ 0x3F800000).status =
        .notConverging ∧
      (refine 8 ⟨0x3F800000, 0x40000000, 0x40000000, 0x40800000, 0x3F800000, 0x3F800000⟩
        0x3F800000).status = .invalid := by
  decide +kernel

end IterativeRefinement
