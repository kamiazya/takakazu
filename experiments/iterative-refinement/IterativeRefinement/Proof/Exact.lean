import IterativeRefinement.Defs
import Binary32Real.Basic

/-!
# The exact part: the solution, and why the acceptance test bounds the error

Bit patterns are read as real numbers by `Binary32Real.toReal`, which is
`signedUnits x / 2^149` (for a finite `x`, its value).

For a nonsingular 2×2 matrix, `det A · (x - y) = adj(A) · (A x - A y)` (Cramer's rule), so for
the solution `y` of `A y = b`:

  `|det A| · |x_i - y_i| ≤ (row sum i of |adj(A)|) · ‖b - A x‖∞`

(`cramer_err`). The acceptance test bounds the right-hand side by `tol · |det A|`, in integers
scaled by powers of `2^149` (`accepts_sound`).

Searched before writing (AGENTS.md): mathlib v4.19.0 has `Matrix.inv`, `Matrix.det_fin_two`
and Cramer's rule for matrices over a commutative ring (`Matrix.cramer`,
`Matrix.mulVec_cramer`), and operator norms of matrices (`Matrix.linfty_opNorm`, a scoped
instance). For two unknowns the identities below are one `ring` each, so they are stated on
the eight real numbers directly; no matrix of mathlib is used.
-/

set_option exponentiation.threshold 512

-- `2 ^ k` on `ℝ` must not unfold through `npowRec`: see `Binary32Real/Basic.lean`.
attribute [local irreducible] npowRec

namespace IterativeRefinement

open Evidentc Evidentc.Binary32 Binary32Real

/-- `(y1, y2)` is a real solution of the system read over ℝ. -/
def IsSolution (s : System) (y1 y2 : ℝ) : Prop :=
  toReal s.a11 * y1 + toReal s.a12 * y2 = toReal s.b1 ∧
    toReal s.a21 * y1 + toReal s.a22 * y2 = toReal s.b2

/-- **The error bound from the residual** (Cramer's rule): if `A y = b`, `det A ≠ 0`, both
residual components of `x` are at most `ρ` and `max(|a22| + |a12|, |a21| + |a11|) · ρ` is at
most `t · |det A|`, then `|x_i - y_i| ≤ t`. -/
theorem cramer_err {a11 a12 a21 a22 b1 b2 x1 x2 y1 y2 ρ t : ℝ}
    (h1 : a11 * y1 + a12 * y2 = b1) (h2 : a21 * y1 + a22 * y2 = b2)
    (hr1 : |b1 - (a11 * x1 + a12 * x2)| ≤ ρ) (hr2 : |b2 - (a21 * x1 + a22 * x2)| ≤ ρ)
    (hD : a11 * a22 - a12 * a21 ≠ 0)
    (hm : max (|a22| + |a12|) (|a21| + |a11|) * ρ ≤ t * |a11 * a22 - a12 * a21|) :
    |x1 - y1| ≤ t ∧ |x2 - y2| ≤ t := by
  set D := a11 * a22 - a12 * a21 with hDdef
  set r1 := b1 - (a11 * x1 + a12 * x2)
  set r2 := b2 - (a21 * x1 + a22 * x2)
  have hDp : 0 < |D| := abs_pos.mpr hD
  have hρ : 0 ≤ ρ := le_trans (abs_nonneg _) hr1
  have k1 : D * (x1 - y1) = a12 * r2 - a22 * r1 := by
    simp only [r1, r2, hDdef, ← h1, ← h2]; ring
  have k2 : D * (x2 - y2) = a21 * r1 - a11 * r2 := by
    simp only [r1, r2, hDdef, ← h1, ← h2]; ring
  have bnd : ∀ (p q u v : ℝ), |u| ≤ ρ → |v| ≤ ρ → |p * u - q * v| ≤ (|q| + |p|) * ρ := by
    intro p q u v hu hv
    calc |p * u - q * v| ≤ |p * u| + |q * v| := abs_sub _ _
      _ = |p| * |u| + |q| * |v| := by rw [abs_mul, abs_mul]
      _ ≤ |p| * ρ + |q| * ρ := by gcongr
      _ = (|q| + |p|) * ρ := by ring
  constructor
  · have e : |D| * |x1 - y1| ≤ |D| * t := by
      rw [← abs_mul, k1]
      calc |a12 * r2 - a22 * r1| ≤ (|a22| + |a12|) * ρ := bnd _ _ _ _ hr2 hr1
        _ ≤ max (|a22| + |a12|) (|a21| + |a11|) * ρ := by gcongr; exact le_max_left _ _
        _ ≤ t * |D| := hm
        _ = |D| * t := by ring
    exact le_of_mul_le_mul_left e hDp
  · have e : |D| * |x2 - y2| ≤ |D| * t := by
      rw [← abs_mul, k2]
      calc |a21 * r1 - a11 * r2| ≤ (|a11| + |a21|) * ρ := bnd _ _ _ _ hr1 hr2
        _ ≤ max (|a22| + |a12|) (|a21| + |a11|) * ρ := by
          gcongr; rw [add_comm]; exact le_max_right _ _
        _ ≤ t * |D| := hm
        _ = |D| * t := by ring
    exact le_of_mul_le_mul_left e hDp

/-- The residual components are the real residual times `2^298`. -/
theorem residual_eq (s : System) (x1 x2 : BitVec 32) :
    ((residual s x1 x2).1 : ℝ) =
        (toReal s.b1 - (toReal s.a11 * toReal x1 + toReal s.a12 * toReal x2)) * 2 ^ 298 ∧
      ((residual s x1 x2).2 : ℝ) =
        (toReal s.b2 - (toReal s.a21 * toReal x1 + toReal s.a22 * toReal x2)) * 2 ^ 298 := by
  unfold residual toReal
  constructor <;> (push_cast; field_simp; ring)

/-- `detU` is `det A` times `2^298`. -/
theorem detU_eq (s : System) :
    (detU s : ℝ) = (toReal s.a11 * toReal s.a22 - toReal s.a12 * toReal s.a21) * 2 ^ 298 := by
  unfold detU toReal
  push_cast; ring

/-- `invNormU` is the largest absolute row sum of `adj(A)` times `2^149`. -/
theorem invNormU_eq (s : System) :
    (invNormU s : ℝ) = max (|toReal s.a22| + |toReal s.a12|) (|toReal s.a21| + |toReal s.a11|) * 2 ^ 149 := by
  unfold invNormU toReal
  have c : (0 : ℝ) < 2 ^ 149 := by positivity
  simp only [abs_div, abs_of_pos c, Nat.cast_max, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]
  rw [max_mul_of_nonneg _ _ c.le]
  congr 1 <;> field_simp

/-- **The acceptance test bounds the error**: if `det A ≠ 0` and `x` passes `accepts`, then
`|x_i - y_i| ≤ |tol|` for every real solution `y` of `A y = b`. -/
theorem accepts_sound (s : System) (tol x1 x2 : BitVec 32) (hD : detU s ≠ 0)
    (h : accepts s tol x1 x2 = true) (y1 y2 : ℝ) (hy : IsSolution s y1 y2) :
    |toReal x1 - y1| ≤ |toReal tol| ∧ |toReal x2 - y2| ≤ |toReal tol| := by
  have c : (0 : ℝ) < 2 ^ 149 := by positivity
  have hN : (resNorm (residual s x1 x2) : ℝ) * invNormU s ≤
      ((signedUnits tol).natAbs : ℝ) * (detU s).natAbs := by
    unfold accepts at h
    exact_mod_cast of_decide_eq_true h
  obtain ⟨e1, e2⟩ := residual_eq s x1 x2
  have hρ : (resNorm (residual s x1 x2) : ℝ) =
      max |((residual s x1 x2).1 : ℝ)| |((residual s x1 x2).2 : ℝ)| := by
    unfold resNorm; simp only [Nat.cast_max, Nat.cast_natAbs, Int.cast_abs]
  have hT : ((signedUnits tol).natAbs : ℝ) = |toReal tol| * 2 ^ 149 := by
    unfold toReal; rw [Nat.cast_natAbs, Int.cast_abs, abs_div, abs_of_pos c]; field_simp
  have hDr : ((detU s).natAbs : ℝ) =
      |toReal s.a11 * toReal s.a22 - toReal s.a12 * toReal s.a21| * 2 ^ 298 := by
    rw [Nat.cast_natAbs, Int.cast_abs, detU_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 298)]
  have hD' : toReal s.a11 * toReal s.a22 - toReal s.a12 * toReal s.a21 ≠ 0 := by
    intro h0
    apply hD
    exact_mod_cast (show (detU s : ℝ) = 0 by rw [detU_eq, h0, zero_mul])
  set ρ := (resNorm (residual s x1 x2) : ℝ) / 2 ^ 298
  have hr1 : |toReal s.b1 - (toReal s.a11 * toReal x1 + toReal s.a12 * toReal x2)| ≤ ρ := by
    have : |((residual s x1 x2).1 : ℝ)| ≤ resNorm (residual s x1 x2) := by
      rw [hρ]; exact le_max_left _ _
    rw [e1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 298)] at this
    simp only [ρ]; rw [le_div_iff₀ (by positivity)]; exact this
  have hr2 : |toReal s.b2 - (toReal s.a21 * toReal x1 + toReal s.a22 * toReal x2)| ≤ ρ := by
    have : |((residual s x1 x2).2 : ℝ)| ≤ resNorm (residual s x1 x2) := by
      rw [hρ]; exact le_max_right _ _
    rw [e2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 298)] at this
    simp only [ρ]; rw [le_div_iff₀ (by positivity)]; exact this
  refine cramer_err hy.1 hy.2 hr1 hr2 hD' ?_
  rw [invNormU_eq, hT, hDr] at hN
  have h447 : (0 : ℝ) < 2 ^ 447 := by positivity
  have := div_le_div_of_nonneg_right hN h447.le
  simp only [ρ]
  calc max (|toReal s.a22| + |toReal s.a12|) (|toReal s.a21| + |toReal s.a11|) *
        ((resNorm (residual s x1 x2) : ℝ) / 2 ^ 298)
      = (resNorm (residual s x1 x2) : ℝ) *
          (max (|toReal s.a22| + |toReal s.a12|) (|toReal s.a21| + |toReal s.a11|) * 2 ^ 149) /
            2 ^ 447 := by field_simp; try ring
    _ ≤ |toReal tol| * 2 ^ 149 *
          (|toReal s.a11 * toReal s.a22 - toReal s.a12 * toReal s.a21| * 2 ^ 298) / 2 ^ 447 := this
    _ = |toReal tol| * |toReal s.a11 * toReal s.a22 - toReal s.a12 * toReal s.a21| := by
          field_simp; try ring

/-- **The exact solution**: when `det A ≠ 0`, `(n1 / d, n2 / d)` of `exactSolution` solves the
system, and every real solution is that one. -/
theorem exactSolution_spec (s : System) (hD : detU s ≠ 0) :
    IsSolution s (((exactSolution s).1 : ℝ) / (exactSolution s).2.2)
        (((exactSolution s).2.1 : ℝ) / (exactSolution s).2.2) ∧
      ∀ y1 y2, IsSolution s y1 y2 →
        y1 = ((exactSolution s).1 : ℝ) / (exactSolution s).2.2 ∧
          y2 = ((exactSolution s).2.1 : ℝ) / (exactSolution s).2.2 := by
  have hD' : ((detU s : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hD
  unfold exactSolution IsSolution
  simp only
  unfold detU at hD' ⊢
  unfold toReal
  push_cast at hD' ⊢
  -- Without `field_simp`: `D * D⁻¹ = 1` for the determinant `D`, and each identity is a
  -- polynomial one in the entries, `D⁻¹` and the unknowns.
  have hinv := mul_inv_cancel₀ hD'
  constructor
  · constructor
    · first
        | (field_simp; ring)
        | linear_combination ((signedUnits s.b1 : ℤ) : ℝ) / 2 ^ 149 * hinv
    · -- `field_simp` does not clear this denominator (it is not `hD'` as written), and `ring`
      -- then leaves the goal open without failing, so `first` would not reach the fallback.
      linear_combination ((signedUnits s.b2 : ℤ) : ℝ) / 2 ^ 149 * hinv
  · rintro y1 y2 ⟨h1, h2⟩
    first
      | (have g1 := h1
         have g2 := h2
         field_simp at g1 g2
         constructor
         · field_simp
           linear_combination (signedUnits s.a22 : ℝ) * g1 - (signedUnits s.a12 : ℝ) * g2
         · field_simp
           linear_combination (signedUnits s.a11 : ℝ) * g2 - (signedUnits s.a21 : ℝ) * g1)
      | constructor
        · linear_combination (-y1) * hinv +
            2 ^ 149 * (((signedUnits s.a11 : ℤ) : ℝ) * ((signedUnits s.a22 : ℤ) : ℝ) -
              ((signedUnits s.a12 : ℤ) : ℝ) * ((signedUnits s.a21 : ℤ) : ℝ))⁻¹ *
              ((signedUnits s.a22 : ℤ) : ℝ) * h1 -
            2 ^ 149 * (((signedUnits s.a11 : ℤ) : ℝ) * ((signedUnits s.a22 : ℤ) : ℝ) -
              ((signedUnits s.a12 : ℤ) : ℝ) * ((signedUnits s.a21 : ℤ) : ℝ))⁻¹ *
              ((signedUnits s.a12 : ℤ) : ℝ) * h2
        · linear_combination (-y2) * hinv +
            2 ^ 149 * (((signedUnits s.a11 : ℤ) : ℝ) * ((signedUnits s.a22 : ℤ) : ℝ) -
              ((signedUnits s.a12 : ℤ) : ℝ) * ((signedUnits s.a21 : ℤ) : ℝ))⁻¹ *
              ((signedUnits s.a11 : ℤ) : ℝ) * h2 -
            2 ^ 149 * (((signedUnits s.a11 : ℤ) : ℝ) * ((signedUnits s.a22 : ℤ) : ℝ) -
              ((signedUnits s.a12 : ℤ) : ℝ) * ((signedUnits s.a21 : ℤ) : ℝ))⁻¹ *
              ((signedUnits s.a21 : ℤ) : ℝ) * h1

/-- **The test accepts an exact solution**: if `x` solves the system exactly over ℝ, it passes
`accepts` for every tolerance. -/
theorem accepts_of_solution (s : System) (tol x1 x2 : BitVec 32)
    (h : IsSolution s (toReal x1) (toReal x2)) : accepts s tol x1 x2 = true := by
  obtain ⟨e1, e2⟩ := residual_eq s x1 x2
  rw [h.1, sub_self, zero_mul] at e1
  rw [h.2, sub_self, zero_mul] at e2
  have z1 : (residual s x1 x2).1 = 0 := by exact_mod_cast e1
  have z2 : (residual s x1 x2).2 = 0 := by exact_mod_cast e2
  unfold accepts resNorm
  rw [z1, z2]
  simp

end IterativeRefinement
