import AdaptivePredicates.Defs
import Binary32Real.Basic
import Binary32Real.Convert
import Binary32Real.Full

/-!
# Rounding facts used by the predicates

`Binary32Real.Full` gives every binary32 operation rounded to nearest whose exact result
`t` is below the overflow threshold as `t · (1 + δ) + η` with `|δ| ≤ u = 2^-24` and
`|η| ≤ 2^-150` (`Binary32Real.Rounded`), where `η` is nonzero only for a result below
`2^-126`. A sum or difference of two binary32 values is an integer number of units of
`2^-149`, as is its rounded result; a result below `2^-126` is then exact, since two such
integers within half a unit are equal (`rel_of_grid`). So a sum or difference has the purely
relative form `t · (1 + δ)` (`add_grid`, `sub_grid`); a product keeps its `η`.

This is the observation that sums and differences do not underflow (J. R. Hauser, "Handling
floating-point exceptions in numeric programs", ACM TOPLAS 18(2), 1996), proven here for the
binary32 model of the shared library.

Searched before writing (AGENTS.md): `Binary32Real` (experiments/binary32-real) has the
model with underflow (`Rounded`, `add_err`, `sub_err`, `mul_err`) and the relative form for
results of at least `2^-126` (`Rounded.rel`), not the exactness of small sums;
experiments/two-sum proves it on integers (`TwoSum.small_rep`, `TwoSum.rn_of_rep`), without
the real numbers, in a package that does not depend on mathlib. mathlib v4.19.0 has no
floating point grid (`Mathlib/Data/FP/Basic.lean` has unsafe operations only).
-/

set_option exponentiation.threshold 512

-- `2 ^ k` on `ℝ` must not unfold through `npowRec`: see `Binary32Real/Basic.lean`.
attribute [local irreducible] npowRec

namespace AdaptivePredicates

open Evidentc Evidentc.Binary32 Binary32Real

/-- The exact orientation expression of three points, over ℝ. -/
noncomputable def orientReal (a b c : Point) : ℝ :=
  (toReal b.x - toReal a.x) * (toReal c.y - toReal a.y) -
    (toReal b.y - toReal a.y) * (toReal c.x - toReal a.x)

/-- **The exact stage computes the exact value**: `exactDet` is the orientation expression
in units of `2^-298`. -/
theorem exactDet_eq (a b c : Point) : orientReal a b c = (exactDet a b c : ℝ) / 2 ^ 298 := by
  unfold orientReal exactDet toReal
  push_cast
  ring

/-- Two values on the grid of `2^-149` within `2^-150` of each other are equal; so a rounded
result on that grid whose exact value is also on it has the relative form. -/
theorem rel_of_grid {t z : ℝ} {m n : ℤ} (ht : t = m / 2 ^ 149) (hz : z = n / 2 ^ 149)
    (h : Rounded t z) : ∃ δ : ℝ, |δ| ≤ u ∧ z = t * (1 + δ) := by
  by_cases hn : 1 / 2 ^ 126 ≤ |t|
  · exact h.rel hn
  · push_neg at hn
    have hab := h.abs_of_lt hn
    refine ⟨0, by simp [u_pos.le], ?_⟩
    have e : ((n - m : ℤ) : ℝ) = (z - t) * 2 ^ 149 := by rw [ht, hz]; push_cast; field_simp
    have h2 : |((n - m : ℤ) : ℝ)| ≤ 1 / 2 := by
      rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 149)]
      calc |z - t| * 2 ^ 149 ≤ 1 / 2 ^ 150 * 2 ^ 149 := by gcongr
        _ = 1 / 2 := by norm_num
    have h3 : (|n - m| : ℤ) < 1 := by
      have : ((|n - m| : ℤ) : ℝ) < 1 := by
        rw [Int.cast_abs]; exact lt_of_le_of_lt h2 (by norm_num)
      exact_mod_cast this
    have h4 : n = m := by rw [abs_lt] at h3; omega
    rw [hz, ht, h4]; ring

theorem toReal_def (x : BitVec 32) : toReal x = (signedUnits x : ℝ) / 2 ^ 149 := rfl

/-- **A sum is rounded with a relative error only**: for finite `x`, `y` with
`|x + y|` below the overflow threshold, `x ⊕ y` is finite and `(x + y) · (1 + δ)`,
`|δ| ≤ u`. -/
theorem add_grid {x y : BitVec 32} (hx : isFinite x = true) (hy : isFinite y = true)
    (h : |toReal x + toReal y| < overflowThreshold) :
    isFinite (add x y) = true ∧
      ∃ δ : ℝ, |δ| ≤ u ∧ toReal (add x y) = (toReal x + toReal y) * (1 + δ) := by
  obtain ⟨hf, hr⟩ := add_err x y hx hy h
  refine ⟨hf, rel_of_grid (m := signedUnits x + signedUnits y) ?_ (toReal_def _) hr⟩
  unfold toReal; push_cast; ring

/-- **A difference is rounded with a relative error only** (as `add_grid`). -/
theorem sub_grid {x y : BitVec 32} (hx : isFinite x = true) (hy : isFinite y = true)
    (h : |toReal x - toReal y| < overflowThreshold) :
    isFinite (sub x y) = true ∧
      ∃ δ : ℝ, |δ| ≤ u ∧ toReal (sub x y) = (toReal x - toReal y) * (1 + δ) := by
  obtain ⟨hf, hr⟩ := sub_err x y hx hy h
  refine ⟨hf, rel_of_grid (m := signedUnits x - signedUnits y) ?_ (toReal_def _) hr⟩
  unfold toReal; push_cast; ring

/-! ## Signs, zeros and magnitudes of bit patterns -/

theorem units_zero_iff (x : BitVec 32) : units x = 0 ↔ isZero x = true := by
  have hx := x.isLt
  unfold units isZero expField fracField
  simp only [beq_iff_eq]
  constructor
  · intro h
    split at h
    · omega
    · exfalso
      have : 0 < (2 ^ 23 + x.toNat % 2 ^ 23) * 2 ^ (x.toNat / 2 ^ 23 % 2 ^ 8 - 1) := by positivity
      omega
  · intro h
    rw [if_pos (by omega)]; omega

theorem sgn_false' : sgn false = 1 := rfl
theorem sgn_true' : sgn true = -1 := rfl

/-- The value of a bit pattern with the sign bit clear is its units times `2^-149`; with it
set, the negation of that. -/
theorem toReal_signBit (x : BitVec 32) :
    toReal x = if signBit x then -((units x : ℝ) / 2 ^ 149) else (units x : ℝ) / 2 ^ 149 := by
  rw [toReal_eq]; cases signBit x <;> simp [sgn_false', sgn_true']

theorem toReal_zero_of_isZero {x : BitVec 32} (h : isZero x = true) : toReal x = 0 := by
  rw [toReal_eq, (units_zero_iff x).2 h]; simp

theorem toReal_pos_of {x : BitVec 32} (hs : signBit x = false) (hz : isZero x = false) :
    0 < toReal x := by
  have hu : units x ≠ 0 := fun h => by rw [(units_zero_iff x).1 h] at hz; exact absurd hz (by simp)
  rw [toReal_signBit, hs, if_neg (by simp)]
  have : (0 : ℝ) < units x := by exact_mod_cast Nat.pos_of_ne_zero hu
  positivity

theorem toReal_neg_of {x : BitVec 32} (hs : signBit x = true) (hz : isZero x = false) :
    toReal x < 0 := by
  have hu : units x ≠ 0 := fun h => by rw [(units_zero_iff x).1 h] at hz; exact absurd hz (by simp)
  rw [toReal_signBit, hs, if_pos rfl]
  have : (0 : ℝ) < units x := by exact_mod_cast Nat.pos_of_ne_zero hu
  have : (0 : ℝ) < (units x : ℝ) / 2 ^ 149 := by positivity
  linarith

/-- An input of the filter has magnitude at most `2^60`. -/
theorem abs_le_of_inRange {x : BitVec 32} (h : inRange x = true) :
    isFinite x = true ∧ |toReal x| ≤ 2 ^ 60 := by
  simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, ?_⟩
  rw [abs_toReal]
  have : (units x : ℝ) ≤ 2 ^ 209 := by exact_mod_cast h.2
  rw [div_le_iff₀ (by positivity)]
  calc (units x : ℝ) ≤ 2 ^ 209 := this
    _ = 2 ^ 60 * 2 ^ 149 := by norm_num

/-- `|x|` on bits (`absB`) is finite when `x` is, and its value is `|x|`. -/
theorem absB_spec {x : BitVec 32} (hx : isFinite x = true) :
    isFinite (absB x) = true ∧ toReal (absB x) = |toReal x| := by
  unfold absB
  cases hs : signBit x
  · simp only [Bool.false_eq_true, if_false]
    refine ⟨hx, ?_⟩
    rw [abs_of_nonneg]
    rw [toReal_signBit, hs]; simp only [Bool.false_eq_true, if_false]; positivity
  · simp only [if_true]
    refine ⟨by rw [isFinite_neg]; exact hx, ?_⟩
    rw [toReal_neg, abs_of_nonpos]
    rw [toReal_signBit, hs]; simp only [if_true]
    have : (0 : ℝ) ≤ (units x : ℝ) / 2 ^ 149 := by positivity
    linarith

theorem overflowThreshold_gt : (2 : ℝ) ^ 127 < overflowThreshold := by
  unfold overflowThreshold; norm_num

end AdaptivePredicates
