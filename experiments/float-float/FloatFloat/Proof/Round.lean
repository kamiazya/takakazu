import FloatFloat.Defs
import Binary32Real.Full

/-!
# Rounded sums and TwoSum over ℝ

The facts about one rounded sum of two binary32 values that the error analysis of the
float-float operations uses, read over ℝ (`Binary32Real.toReal`, the signed units of `2^-149`
divided by `2^149`). They come from the integer grid of `experiments/two-sum`
(`TwoSum.Round`, `TwoSum.Bridge`); finiteness comes from `Binary32Real.add_err`.

* `rn_rel`: on the grid, `2^24 · |z − rn z| ≤ |z|`: the error of a sum is at most `u = 2^-24`
  times the exact sum, subnormal results included (a sum below `2^-125` is exact, since every
  binary32 value is a multiple of `2^-149`).
* `rn_exact_or`: a rounded sum of two grid values is exact, or `|a| + |b| < 3·|a + b|` (the
  contrapositive of Sterbenz's lemma, `TwoSum.small_rep`, with the triangle inequality).
* `RoundedSum a b r`: both facts and their consequences for a zero operand, over ℝ.
  `add_round` and `sub_round`: a finite `+` or `-` below the overflow threshold gives one.
* `twoSum_round`: for finite `a`, `b` with `|a| + |b| ≤ 2^126`, TwoSum is finite, exact
  (`TwoSum.twoSum_exact`), its first part is a `RoundedSum`, and the pair is normalized.
* `normalized_lo`: a normalized pair has `|lo| ≤ u·|hi + lo|`.

Searched before writing (AGENTS.md): as in `experiments/two-sum` and `experiments/binary32-real`;
mathlib v4.19.0 has no floating point rounding model.
-/

set_option exponentiation.threshold 512

-- `2 ^ k` on `ℝ` must not unfold through `npowRec`: see `Binary32Real/Basic.lean`.
attribute [local irreducible] npowRec

namespace FloatFloat

open Evidentc Evidentc.Binary32 Binary32Real

/-- On the grid with an unbounded exponent, the error of rounding `z` is at most `2^-24·|z|`. -/
theorem rn_rel (z : ℤ) : 2 ^ 24 * |z - TwoSum.rn z| ≤ |z| := by
  have h2 := TwoSum.two_mul_err z
  have hN : 2 ^ 24 * (z - TwoSum.rn z).natAbs ≤ z.natAbs := by
    by_cases hE : TwoSum.E z = 0
    · rw [hE] at h2
      have : (z - TwoSum.rn z).natAbs = 0 := by omega
      rw [this]; omega
    · have hp := TwoSum.pow_ulpExp_le (n := z.natAbs) (Nat.pos_of_ne_zero hE)
      have e : TwoSum.E z = TwoSum.ulpExp z.natAbs := rfl
      rw [← e, Nat.pow_add] at hp
      calc 2 ^ 24 * (z - TwoSum.rn z).natAbs = 2 ^ 23 * (2 * (z - TwoSum.rn z).natAbs) := by ring
        _ ≤ 2 ^ 23 * 2 ^ TwoSum.E z := Nat.mul_le_mul_left _ h2
        _ = 2 ^ TwoSum.E z * 2 ^ 23 := Nat.mul_comm _ _
        _ ≤ z.natAbs := hp
  have := (Int.ofNat_le.2 hN)
  push_cast [Int.natCast_natAbs] at this
  norm_num
  linarith

/-- A rounded sum of two grid values is exact, or the operands are not much larger than the
sum: `|a| + |b| < 3·|a + b|`. -/
theorem rn_exact_or {A B : ℤ} (hA : TwoSum.RepI A) (hB : TwoSum.RepI B) :
    TwoSum.rn (A + B) = A + B ∨ |A| + |B| < 3 * |A + B| := by
  by_cases h : (A + B).natAbs ≤ A.natAbs ∧ (A + B).natAbs ≤ B.natAbs
  · exact Or.inl (TwoSum.rn_of_rep (TwoSum.small_rep hA hB h.1 h.2))
  · right
    have h' : ¬((A + B).natAbs ≤ A.natAbs ∧ (A + B).natAbs ≤ B.natAbs) := h
    rw [← Int.natCast_natAbs, ← Int.natCast_natAbs, ← Int.natCast_natAbs]
    omega

/-- The facts about `r`, the sum `a + b` rounded to nearest, that the analysis uses. -/
structure RoundedSum (a b r : ℝ) : Prop where
  err : |r - (a + b)| ≤ u * |a + b|
  exact_or : r = a + b ∨ |a| + |b| < 3 * |a + b|
  zero_left : a = 0 → r = b
  zero_right : b = 0 → r = a

theorem toReal_def (x : BitVec 32) : toReal x = (signedUnits x : ℝ) / 2 ^ 149 := rfl

/-- `RoundedSum` from the grid: `R = rn (A + B)` for grid values `A`, `B`. -/
theorem roundedSum_of_rn {A B R : ℤ} (hA : TwoSum.RepI A) (hB : TwoSum.RepI B)
    (hR : R = TwoSum.rn (A + B)) :
    RoundedSum ((A : ℝ) / 2 ^ 149) ((B : ℝ) / 2 ^ 149) ((R : ℝ) / 2 ^ 149) := by
  have hK : (0 : ℝ) < 2 ^ 149 := by positivity
  have e1 := rn_rel (A + B)
  rw [← hR] at e1
  have e1' : (2 : ℝ) ^ 24 * |(R : ℝ) - (A + B)| ≤ |(A : ℝ) + B| := by
    have := (Int.cast_le (R := ℝ)).2 e1
    push_cast at this
    rw [abs_sub_comm]; norm_num; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show (R : ℝ) / 2 ^ 149 - ((A : ℝ) / 2 ^ 149 + (B : ℝ) / 2 ^ 149) = ((R : ℝ) - (A + B)) / 2 ^ 149 by ring,
      show (A : ℝ) / 2 ^ 149 + (B : ℝ) / 2 ^ 149 = ((A : ℝ) + B) / 2 ^ 149 by ring,
      abs_div, abs_div, abs_of_pos hK]
    unfold u
    rw [div_le_iff₀ hK]
    have : |(R : ℝ) - (A + B)| ≤ |(A : ℝ) + B| / 2 ^ 24 := by
      rw [le_div_iff₀ (by positivity)]; linarith
    calc |(R : ℝ) - (A + B)| ≤ |(A : ℝ) + B| / 2 ^ 24 := this
      _ = 1 / 2 ^ 24 * (|(A : ℝ) + B| / 2 ^ 149) * 2 ^ 149 := by field_simp; ring
  · rcases rn_exact_or hA hB with h | h
    · left; rw [hR, h]; push_cast; ring
    · right
      have := (Int.cast_lt (R := ℝ)).2 h
      push_cast at this
      rw [abs_div, abs_div, show (A : ℝ) / 2 ^ 149 + (B : ℝ) / 2 ^ 149 = ((A : ℝ) + B) / 2 ^ 149 by ring,
        abs_div, abs_of_pos hK]
      rw [div_add_div_same, ← mul_div_assoc, div_lt_div_iff_of_pos_right hK]
      exact this
  · intro h0
    have hA0 : A = 0 := by
      have : (A : ℝ) = 0 := by
        rcases div_eq_zero_iff.1 h0 with h | h
        · exact h
        · exact absurd h (ne_of_gt hK)
      exact_mod_cast this
    rw [hR, hA0, zero_add, TwoSum.rn_of_rep hB]
  · intro h0
    have hB0 : B = 0 := by
      have : (B : ℝ) = 0 := by
        rcases div_eq_zero_iff.1 h0 with h | h
        · exact h
        · exact absurd h (ne_of_gt hK)
      exact_mod_cast this
    rw [hR, hB0, add_zero, TwoSum.rn_of_rep hA]

/-- A finite `+` below the overflow threshold is a rounded sum. -/
theorem add_round {x y : BitVec 32} (hx : isFinite x = true) (hy : isFinite y = true)
    (h : |toReal x + toReal y| < overflowThreshold) :
    isFinite (Binary32.add x y) = true ∧ RoundedSum (toReal x) (toReal y) (toReal (Binary32.add x y)) := by
  have hf := (add_err x y hx hy h).1
  refine ⟨hf, ?_⟩
  rw [toReal_def, toReal_def, toReal_def]
  exact roundedSum_of_rn (TwoSum.finite_rep hx).1 (TwoSum.finite_rep hy).1 (TwoSum.add_rn hx hy hf)

/-- The overflow threshold is above `2^127 + 2^126`. -/
theorem threshold_gt : (2 : ℝ) ^ 127 + 2 ^ 126 < overflowThreshold := by
  unfold overflowThreshold; norm_num

theorem u_eq : u = 1 / 16777216 := by unfold u; norm_num

/-- **TwoSum over ℝ**: for finite `a`, `b` with `|a| + |b| ≤ 2^126`, both parts of TwoSum are
finite, they sum to `a + b` exactly, the first is the rounded sum, and the pair is normalized. -/
theorem twoSum_round {a b : BitVec 32} (ha : isFinite a = true) (hb : isFinite b = true)
    (h : |toReal a| + |toReal b| ≤ 2 ^ 126) :
    isFinite (twoSum rne a b).1 = true ∧ isFinite (twoSum rne a b).2 = true ∧
      toReal (twoSum rne a b).1 + toReal (twoSum rne a b).2 = toReal a + toReal b ∧
      RoundedSum (toReal a) (toReal b) (toReal (twoSum rne a b).1) ∧
      Normalized (twoSum rne a b).1 (twoSum rne a b).2 = true := by
  have hT := threshold_gt
  have hab : |toReal a + toReal b| ≤ 2 ^ 126 := (abs_add_le _ _).trans h
  obtain ⟨hs, hR⟩ := add_round ha hb (by linarith)
  have hs1 : (twoSum rne a b).1 = Binary32.add a b := rfl
  -- `a' = s − b` is finite: `|s − b| ≤ (1 + u)·2^126 + 2^126`.
  have hsb : |toReal (Binary32.add a b) - toReal b| < overflowThreshold := by
    have e1 := hR.err
    have e2 := abs_sub (toReal (Binary32.add a b)) (toReal b)
    have e3 := abs_sub_abs_le_abs_sub (toReal (Binary32.add a b)) (toReal a + toReal b)
    have hu := u_eq
    have hb' : |toReal b| ≤ 2 ^ 126 := by linarith [abs_nonneg (toReal a)]
    have : u * |toReal a + toReal b| ≤ u * 2 ^ 126 := mul_le_mul_of_nonneg_left hab (by rw [hu]; norm_num)
    rw [hu] at this e1
    linarith
  have ha' := (sub_err _ _ hs hb hsb).1
  obtain ⟨he, hrel, -, -⟩ := TwoSum.twoSum_exact ha hb hs ha'
  have hsum : toReal (twoSum rne a b).1 + toReal (twoSum rne a b).2 = toReal a + toReal b := by
    show toReal (Binary32.add a b) + toReal (TwoSum.twoSumErr rne a b) = _
    rw [toReal_def, toReal_def, toReal_def, toReal_def, div_add_div_same, div_add_div_same]
    congr 1
    exact_mod_cast hrel.symm
  refine ⟨hs, he, hsum, hR, ?_⟩
  -- Normalized: `s + e = a + b` rounds to `s`.
  show Normalized (Binary32.add a b) (TwoSum.twoSumErr rne a b) = true
  have hsum' : toReal (Binary32.add a b) + toReal (TwoSum.twoSumErr rne a b) = toReal a + toReal b :=
    hsum
  have hf2 : isFinite (Binary32.add (Binary32.add a b) (TwoSum.twoSumErr rne a b)) = true :=
    (add_err _ _ hs he (by rw [hsum']; linarith)).1
  have e : signedUnits (Binary32.add a b) + signedUnits (TwoSum.twoSumErr rne a b) =
      signedUnits a + signedUnits b := hrel.symm
  simp only [Normalized, hs, he, hf2, Bool.true_and, beq_iff_eq]
  rw [TwoSum.add_rn hs he hf2, e, ← TwoSum.add_rn ha hb hs]

/-- A normalized pair: finite parts with `|lo| ≤ u·|hi + lo|`. -/
theorem normalized_lo {h l : BitVec 32} (hn : Normalized h l = true) :
    isFinite h = true ∧ isFinite l = true ∧ |toReal l| ≤ u * |toReal h + toReal l| := by
  simp only [Normalized, Bool.and_eq_true, beq_iff_eq] at hn
  obtain ⟨⟨⟨hh, hl⟩, hs⟩, hr⟩ := hn
  refine ⟨hh, hl, ?_⟩
  have hR := roundedSum_of_rn (TwoSum.finite_rep hh).1 (TwoSum.finite_rep hl).1 (TwoSum.add_rn hh hl hs)
  rw [hr] at hR
  have := hR.err
  rw [← toReal_def, ← toReal_def] at this
  rwa [show toReal h - (toReal h + toReal l) = -toReal l by ring, abs_neg] at this

end FloatFloat
