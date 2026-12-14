import Binary32Real.Basic

/-!
# The standard model for square root

`Evidentc.Binary32.sqrt` (in the shared library, Lean core only) rounds `√x` for a positive
finite `x` of `k` units through the rational `t + 1/2` (or `t` for an exact square), where
`t = ⌊√n⌋` and `n = k · 2^149` (`Evidentc.Binary32.sqrtWith`). This file proves that the
result is within half a spacing of `√x`, and so the standard model `√x · (1 + δ)` with
`|δ| ≤ u = 2^-24` (`sqrt_rel`), for every positive finite `x`: `√x` lies in
`[2^-74.5, 2^64)`, inside the normal range, so no range condition is needed.

The bound is the one of a correctly rounded square root, but the theorem does not state that
the result is the binary32 value nearest to `√x`, only that it is within half a spacing of
the result's own binade; that it is the IEEE 754 squareRoot with roundTiesToEven is tested in
`Evidentc/Target/Binary32.lean`.

Searched before writing (AGENTS.md): mathlib v4.19.0 has `Real.sqrt` and its lemmas
(`Real.le_sqrt`, `Real.sqrt_lt'`, `Real.sqrt_div'`, `Real.sqrt_sq`, `Real.sqrt_pos`), and
`Nat.sqrt` with `Real.nat_sqrt_le_real_sqrt` and `Real.real_sqrt_lt_nat_sqrt_succ`; the shared
library's `Evidentc.Binary32.natSqrt` is a different definition (Lean core only, evaluated by
the kernel), so its floor property `Evidentc.Binary32.natSqrt_spec` is used directly instead of
an equation with `Nat.sqrt`. Nothing in mathlib or Batteries bounds the rounding error of a
square root.

This file depends on mathlib; the shared library does not.
-/

set_option exponentiation.threshold 512

-- `2 ^ k` on `ℝ` must not unfold through `npowRec`: see `Binary32Real/Basic.lean`.
attribute [local irreducible] npowRec

namespace Binary32Real

open Evidentc Evidentc.Binary32

/-- Every finite value has fewer than `2^277` units (the largest is `(2^24 - 1) · 2^253`). -/
theorem units_lt (x : BitVec 32) (hx : isFinite x = true) : units x < 2 ^ 277 := by
  have hE : expField x ≤ 254 := by
    have : expField x < 2 ^ 8 := Nat.mod_lt _ (by norm_num)
    simp only [isFinite, bne_iff_ne, ne_eq] at hx
    omega
  have hF : fracField x < 2 ^ 23 := Nat.mod_lt _ (by norm_num)
  unfold units
  split
  · omega
  · calc (2 ^ 23 + fracField x) * 2 ^ (expField x - 1) < 2 ^ 24 * 2 ^ (expField x - 1) :=
          Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ ≤ 2 ^ 24 * 2 ^ 253 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ = 2 ^ 277 := by rw [← pow_add]

/-- **The standard model for square root**: for a finite `x > 0`, `Binary32.sqrt x` is
finite, positive, and equal to `√x · (1 + δ)` with `|δ| ≤ u`. -/
theorem sqrt_rel (x : BitVec 32) (hx : isFinite x = true) (hpos : 0 < toReal x) :
    isFinite (sqrt x) = true ∧ isZero (sqrt x) = false ∧ signBit (sqrt x) = false ∧
      ∃ δ : ℝ, |δ| ≤ u ∧ toReal (sqrt x) = Real.sqrt (toReal x) * (1 + δ) := by
  have hsb : signBit x = false := by
    cases hb : signBit x
    · rfl
    · exfalso
      have : toReal x ≤ 0 := by
        rw [toReal_eq, hb]; unfold sgn
        simp only [if_true, neg_one_mul, neg_nonpos]; positivity
      linarith
  have hu0 := units_ne_zero_of_toReal x (ne_of_gt hpos)
  have hz : isZero x = false := isZero_eq_false x hu0
  have hk2 := units_lt x hx
  have hval : sqrt x = ofRat false (2 * natSqrt (units x * 2 ^ 149) +
      (if natSqrt (units x * 2 ^ 149) * natSqrt (units x * 2 ^ 149) = units x * 2 ^ 149
        then 0 else 1)) 2 := by
    simp only [sqrt, sqrtWith, not_isNaN_of_isFinite hx, hz, hsb, not_isInf_of_isFinite hx,
      Bool.false_eq_true, if_false]
  set k := units x with hk
  set n := k * 2 ^ 149 with hn
  set t := natSqrt n with ht
  obtain ⟨ht1, ht2⟩ := natSqrt_spec n
  rw [← ht] at ht1 ht2
  set e := if t * t = n then 0 else 1 with he
  have he1 : e ≤ 1 := by rw [he]; split <;> omega
  have hn1 : 2 ^ 149 ≤ n := by
    rw [hn]
    calc 2 ^ 149 = 1 * 2 ^ 149 := (Nat.one_mul _).symm
      _ ≤ k * 2 ^ 149 := Nat.mul_le_mul_right _ (Nat.one_le_iff_ne_zero.mpr hu0)
  have hn2 : n < 2 ^ 426 := by
    rw [hn]
    calc k * 2 ^ 149 < 2 ^ 277 * 2 ^ 149 := Nat.mul_lt_mul_of_pos_right hk2 (by positivity)
      _ = 2 ^ 426 := by rw [← pow_add]
  have ht_lo : 2 ^ 74 ≤ t := by
    by_contra hc
    have h1 : t + 1 ≤ 2 ^ 74 := by omega
    have h2 : (t + 1) * (t + 1) ≤ 2 ^ 74 * 2 ^ 74 := Nat.mul_le_mul h1 h1
    rw [← pow_add] at h2
    have : n < 2 ^ 148 := lt_of_lt_of_le ht2 h2
    have : 2 ^ 148 < 2 ^ 149 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
    omega
  have ht_hi : t < 2 ^ 213 := by
    by_contra hc
    have h1 : 2 ^ 213 ≤ t := by omega
    have h2 : 2 ^ 213 * 2 ^ 213 ≤ t * t := Nat.mul_le_mul h1 h1
    rw [← pow_add] at h2
    omega
  obtain ⟨s, m, hr, hm1, hm2, hs, herr, hbig, -⟩ :=
    roundMag_spec (2 * t + e) 2 (by norm_num) (by omega) (by omega)
  -- The integer facts: with `M = m · 2^s` and `2^s = 2H`, `|2M - (2t + e)| ≤ 2H`.
  push_cast at herr
  set X : ℤ := (m : ℤ) * (2 * 2 ^ s) - (2 * t + e) with hX
  have hX1 : X ≤ 2 ^ s := by linarith [le_abs_self X]
  have hX2 : -X ≤ 2 ^ s := by linarith [neg_abs_le X]
  have hs1 : 1 ≤ s := by
    by_contra hc
    have hs0 : s = 0 := by omega
    rw [hs0] at hX2 hX
    have : (m : ℤ) ≤ 2 ^ 24 := by exact_mod_cast hm2
    have : ((2 ^ 74 : ℕ) : ℤ) ≤ t := by exact_mod_cast ht_lo
    push_cast at this hX
    omega
  obtain ⟨H, hH⟩ : ∃ H, 2 ^ s = 2 * H := ⟨2 ^ (s - 1), by
    rw [← pow_succ', Nat.sub_add_cancel hs1]⟩
  set M := m * 2 ^ s with hM
  have hHZ : (2 : ℤ) ^ s = 2 * (H : ℤ) := by exact_mod_cast hH
  have hXM : X = 2 * (M : ℤ) - (2 * t + e) := by rw [hX, hM]; push_cast; ring
  rw [hHZ, hXM] at hX1 hX2
  have hbig' : 2 ^ 23 * 2 ^ s ≤ t := by
    have : 2 ^ 23 * (2 * 2 ^ s) = 2 * (2 ^ 23 * 2 ^ s) := by ring
    omega
  have hup : (M : ℤ) - t ≤ H := by omega
  have hdn0 : e = 0 → (t : ℤ) - M ≤ H := by intro h0; rw [h0] at hX2; push_cast at hX2; omega
  have hdn1 : e = 1 → (t : ℤ) - M + 1 ≤ H := by intro h1; rw [h1] at hX2; push_cast at hX2; omega
  -- Over ℝ: `r = √n` with `t ≤ r < t + 1`, `r = t` for a square.
  set r := Real.sqrt (n : ℝ) with hrdef
  have htr : (t : ℝ) ≤ r := Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast ht1)
  have hrt : r < t + 1 := by
    rw [hrdef, Real.sqrt_lt' (by positivity)]
    rw [sq]; exact_mod_cast ht2
  have hupR : (M : ℝ) - r ≤ H := by
    have : ((M : ℤ) : ℝ) - ((t : ℤ) : ℝ) ≤ ((H : ℤ) : ℝ) := by exact_mod_cast hup
    push_cast at this; linarith
  have hdnR : r - M ≤ H := by
    by_cases h0 : t * t = n
    · have he0 : e = 0 := if_pos h0
      have hrt' : r = t := by
        have hc : ((t : ℝ) * t) = (n : ℝ) := by exact_mod_cast h0
        rw [hrdef, ← hc]; exact Real.sqrt_mul_self (by positivity)
      have : ((t : ℤ) : ℝ) - ((M : ℤ) : ℝ) ≤ ((H : ℤ) : ℝ) := by exact_mod_cast hdn0 he0
      push_cast at this; linarith
    · have he1' : e = 1 := if_neg h0
      have h3 := (Int.cast_le (R := ℝ)).2 (hdn1 he1')
      push_cast at h3
      linarith
  have hHR : (H : ℝ) = 2 ^ s / 2 := by
    have : ((2 ^ s : ℕ) : ℝ) = ((2 * H : ℕ) : ℝ) := by rw [hH]
    push_cast at this; linarith
  have hbigR : (2 : ℝ) ^ 23 * 2 ^ s ≤ r := by
    have : ((2 ^ 23 * 2 ^ s : ℕ) : ℝ) ≤ t := by exact_mod_cast hbig'
    push_cast at this; linarith
  have hrpos : 0 < r := lt_of_lt_of_le (by positivity) hbigR
  -- The encoding of the result.
  have hz' : sqrt x = signed false (s * 2 ^ 23 + m) := by rw [hval, ofRat, hr]
  obtain ⟨hu, hsb', hfin, hzero⟩ := signed_spec false s m hs hm1 hm2
  rw [hz']
  refine ⟨hfin, hzero, hsb', ?_⟩
  have hres : toReal (signed false (s * 2 ^ 23 + m)) = (M : ℝ) / 2 ^ 149 := by
    rw [toReal_eq, hsb', hu, hM]; unfold sgn; push_cast; simp
  have hxR : toReal x = (n : ℝ) / (2 ^ 149) ^ 2 := by
    rw [toReal_eq, hsb, hn]; unfold sgn; push_cast; field_simp; ring
  have hsqrt : Real.sqrt (toReal x) = r / 2 ^ 149 := by
    rw [hxR, Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity)]
  refine ⟨((M : ℝ) - r) / r, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hrpos, div_le_iff₀ hrpos, abs_le]
    have hb : (H : ℝ) ≤ u * r := by
      rw [hHR]
      calc (2 : ℝ) ^ s / 2 = u * (2 ^ 23 * 2 ^ s) := by unfold u; ring
        _ ≤ u * r := mul_le_mul_of_nonneg_left hbigR u_pos.le
    constructor <;> linarith
  · rw [hres, hsqrt]
    field_simp
    ring

end Binary32Real
