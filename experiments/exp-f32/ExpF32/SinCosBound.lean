import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Binary32Real.Exp
import F32Transcendentals.SinCos

/-!
# The error bounds of `sin_f32` and `cos_f32`

`F32Transcendentals.SinCos.sinProgram` and `cosProgram` compute `sin x` and `cos x` from the
IR's operations (see `F32Transcendentals/SinCos.lean` in `experiments/f32-transcendentals`,
which depends on Lean core and evidentc only). This file proves, against mathlib's `Real.sin`
and `Real.cos`:

**`sin_f32_error`**, **`cos_f32_error`**: for every finite `x` with `|x| ≤ π`, the program
returns (in the IR's semantics, `Binary32.rne`) a finite `z` with `|z - sin x| ≤ 4.2·u·|sin x|`,
respectively `|z - cos x| ≤ 4.2·u·|cos x|`, `u = 2^-24`.

The proof follows the program:

* **Exact sums on a grid** (`add_exact_grid`). A sum of two binary32 values whose exact value is
  `j·2^e` units with `j < 2^24` is exact. It gives `x - 0 = x`, `0 - s = -s`, and
  `x - k·pio2Hi` exact for `|x| ≥ 1/2` (Sterbenz's lemma, here from the units of `x`,
  `units_dvd`). A sum that is not exact is rounded with relative error at most `u` also below
  the normal range (`add_rel`), since the exact sum of two binary32 values is a multiple of
  `2^-149`.
* **Reduction** (`reduce`). `t = x·(2/π) + 4.5` lies in `[2.49, 6.51]`, so `trunc(t)` is an
  integer `kᵢ` between `2` and `6`, and with `k = kᵢ - 4`, `|x - k·π/2| ≤ 0.7855`. For each of
  the five values of `kᵢ` the kernel decides that `k = kᵢ - 4` and the three products by the
  parts of `π/2` are exact, and which quadrant the choice takes (`per_ki`).
* **Reduced argument** (`reduced`). With `ρ = x - k·π/2`: for `k = 0`, `r = x` exactly; for
  `k ≠ 0`, `x - k·pio2Hi` is exact, the two additions are rounded relative to `ρ`, and
  `|ρ| ≥ 3·10^-8` because `x` is a multiple of `2^-23` (`far`, with `π` to 20 digits from
  mathlib), so the error of the split, below `2.2·10^-20`, is negligible: `|r - ρ| ≤ 2.0001·u·|ρ|`.
* **Polynomials** (`sincos_step`, `sinPoly`, `cosPoly`). Each step `c - y·q` of Horner's form
  adds at most the rounding of a product and of a difference to the error of `q`; the rounding of
  `r²` enters through the Lipschitz constant of `y·ps(y)` and `y·pc(y)` (`ps_lip`, `pc_lip`).
  `s = r - r·(r²·ps)` is within `1.6·u·|sin r|` of `sin r`, and `c = 1 - r²·pc` within
  `2.53·u·cos r` of `cos r`, for `|r| ≤ 0.7856`; below `|r| = 2^-100` the products round to zero
  and `s = r` exactly.
* **Taylor remainders** (`taylor`). `sin` and `cos` are the imaginary and real parts of
  `exp(i·r)`; `Complex.exp_bound` with 11 terms bounds both remainders by `|r|^11·12/(11!·11)`.
* **Back to `ρ`** (`transfer`). `|sin r - sin ρ| ≤ |r - ρ|` and
  `|cos r - cos ρ| ≤ (|sin ρ| + |r - ρ|/2)·|r - ρ|`, with `|sin ρ| ≥ 0.8971·|ρ|`, `cos ρ ≥ 0.7069`
  and `|ρ|·|sin ρ| ≤ 0.8·cos ρ` on `|ρ| ≤ 0.7856` (`trig_bounds`): `s` is within about `3.83·u` of
  `sin ρ` and `c` within about `4.13·u` of `cos ρ`, relative; both are stated as `4.2·u`.
* **Quadrant** (`sel_ki`, `sincos_error`). `sin x` and `cos x` are `±sin ρ` or `±cos ρ`, chosen as
  the program chooses; since each function uses both polynomials, each gets the larger bound.

The bound is a bound, not the largest error; the largest errors that the tests of
`experiments/exp-f32` observe are smaller.

Searched before writing (AGENTS.md): mathlib v4.19.0 has `Real.sin_bound` and `Real.cos_bound`
(degree 3 and 2 only, too weak here), `Complex.exp_bound` (used here), `Real.pi_gt_d20` and
`Real.pi_lt_d20` (used here); it has no floating point argument reduction or Horner error bound.
`Binary32Real.horner_step` (`experiments/binary32-real`) covers a step `c + r·q` with `c ≥ 0`
only, so the step with a subtraction is proven here (`sincos_step`).
-/

set_option exponentiation.threshold 512

-- `2 ^ k` on `ℝ` must not unfold through `npowRec`: see `Binary32Real/Basic.lean`.
attribute [local irreducible] npowRec

namespace ExpF32.SinCosBound

open Evidentc Evidentc.Binary32 Binary32Real F32Transcendentals.SinCos

/-! ## Exact sums on a grid, and sums rounded relative to their value -/

/-- `j·2^e` units with `j < 2^24` is a finite binary32 value: rounding gives it back. -/
theorem exactRat_grid (j e : ℕ) (hj : j < 2 ^ 24) (he : e ≤ 253) :
    exactRat (j * 2 ^ e) 1 = true := by
  have hp : j * 2 ^ e ≤ (2 ^ 24 - 1) * 2 ^ 253 :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) he)
  have hhi : 2 * (j * 2 ^ e) < (2 ^ 25 - 1) * (1 * 2 ^ 253) := by norm_num at hp ⊢; omega
  obtain ⟨s, m, hr, hm, hs, htop, hlo, herr, hbig, hsmall⟩ :=
    roundMag_full (j * 2 ^ e) 1 (by norm_num) hhi
  -- `2·|m·2^s - p| ≤ 2^s` as two inequalities.
  set A : ℤ := ((m * (1 * 2 ^ s) : ℕ) : ℤ) - ((j * 2 ^ e : ℕ) : ℤ) with hA
  have hA1 : 2 * A ≤ 1 * 2 ^ s := by have := le_abs_self A; push_cast at herr ⊢; linarith
  have hA2 : -(1 * 2 ^ s) ≤ 2 * A := by have := neg_abs_le A; push_cast at herr ⊢; linarith
  have hms : m * 2 ^ s = j * 2 ^ e := by
    rcases Nat.lt_or_ge (j * 2 ^ e) (2 ^ 23) with h | h
    · have := hsmall (by simpa using h)
      subst this
      simp only [hA, pow_zero, mul_one, one_mul, Nat.cast_mul, Nat.cast_pow] at hA1 hA2 ⊢
      push_cast at hA1 hA2
      have : (m : ℤ) = ((j * 2 ^ e : ℕ) : ℤ) := by push_cast; omega
      exact_mod_cast this
    · have h2 := hbig (by simpa using h)
      have hse : s ≤ e := by
        by_contra hc
        have h3 : 2 ^ 24 * 2 ^ e ≤ 2 ^ 23 * 2 ^ s :=
          calc 2 ^ 24 * 2 ^ e = 2 ^ 23 * 2 ^ (e + 1) := by ring
            _ ≤ 2 ^ 23 * 2 ^ s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
        have h4 : j * 2 ^ e < 2 ^ 24 * 2 ^ e := Nat.mul_lt_mul_of_pos_right hj (by positivity)
        simp only [one_mul] at h2
        omega
      obtain ⟨d, rfl⟩ : ∃ d, e = s + d := ⟨e - s, by omega⟩
      have hpos : (0 : ℤ) < 2 ^ s := by positivity
      have e1 : A = ((m : ℤ) - (j * 2 ^ d : ℕ)) * 2 ^ s := by
        rw [hA]; push_cast; ring
      rw [e1] at hA1 hA2
      have b1 : 2 * ((m : ℤ) - (j * 2 ^ d : ℕ)) ≤ 1 :=
        le_of_mul_le_mul_right (by linarith) hpos
      have b2 : -1 ≤ 2 * ((m : ℤ) - (j * 2 ^ d : ℕ)) :=
        le_of_mul_le_mul_right (by linarith) hpos
      have : (m : ℤ) = (j * 2 ^ d : ℕ) := by omega
      have : m = j * 2 ^ d := by exact_mod_cast this
      rw [this, pow_add]; ring
  have hb : s * 2 ^ 23 + m < infMag := by
    simp only [infMag]
    rcases Nat.lt_or_ge s 253 with h | h
    · omega
    · have := htop (by omega); omega
  obtain ⟨hu, -, -⟩ := signed_full false s m hm hs htop hlo
  simp only [exactRat, hr, hb, decide_true, Bool.true_and, beq_iff_eq, mul_one]
  have : signed false (s * 2 ^ 23 + m) = BitVec.ofNat 32 (s * 2 ^ 23 + m) := rfl
  rw [← this, hu, hms]

/-- **An exact sum on a grid**: if the exact sum of two finite values is `±j·2^e` units with
`j < 2^24`, `x + y` is finite and is the exact sum. -/
theorem add_exact_grid (x y : BitVec 32) (hx : isFinite x = true) (hy : isFinite y = true)
    (j e : ℕ) (hj : j < 2 ^ 24) (he : e ≤ 253)
    (hS : (signedUnits x + signedUnits y).natAbs = j * 2 ^ e) :
    isFinite (add x y) = true ∧ toReal (add x y) = toReal x + toReal y := by
  set S := signedUnits x + signedUnits y with hSdef
  have hsum : toReal x + toReal y = (S : ℝ) / 2 ^ 149 := by
    unfold toReal; rw [hSdef]; push_cast; ring
  by_cases hS0 : S = 0
  · have hadd : add x y = zero (signBit x && signBit y) := by
      simp only [add, addWith, not_isNaN_of_isFinite hx, not_isNaN_of_isFinite hy,
        not_isInf_of_isFinite hx, not_isInf_of_isFinite hy, Bool.false_or, Bool.false_eq_true,
        if_false, roundSum, ← hSdef, if_pos hS0]
    rw [hadd, hsum, hS0, toReal_zero]
    exact ⟨isFinite_zero _, by simp⟩
  · have hadd : add x y = ofRat (decide (S < 0)) S.natAbs 1 := by
      simp only [add, addWith, not_isNaN_of_isFinite hx, not_isNaN_of_isFinite hy,
        not_isInf_of_isFinite hx, not_isInf_of_isFinite hy, Bool.false_or, Bool.false_eq_true,
        if_false, roundSum, ← hSdef, if_neg hS0]
    have hex : exactRat S.natAbs 1 = true := by rw [hS]; exact exactRat_grid j e hj he
    obtain ⟨hf, hv⟩ := ofRat_exactRat (decide (S < 0)) _ _ (by norm_num) hex
    rw [hadd]
    refine ⟨hf, ?_⟩
    rw [hv, hsum, Nat.cast_natAbs]; unfold sgn
    by_cases hneg : S < 0
    · simp [hneg, abs_of_neg hneg]; ring
    · simp [hneg, abs_of_nonneg (not_lt.1 hneg)]

/-- The units of a finite value are `j·2^e` with `j < 2^24` and `e ≤ 253`. -/
theorem units_grid (x : BitVec 32) (hx : isFinite x = true) :
    ∃ j e : ℕ, units x = j * 2 ^ e ∧ j < 2 ^ 24 ∧ e ≤ 253 := by
  have hE : expField x ≠ 255 := by simpa [isFinite] using hx
  have hE' : expField x < 256 := by unfold expField; omega
  have hF : fracField x < 2 ^ 23 := by unfold fracField; omega
  by_cases h0 : expField x = 0
  · exact ⟨fracField x, 0, by simp [units, h0], by omega, by omega⟩
  · exact ⟨2 ^ 23 + fracField x, expField x - 1, by simp [units, h0], by omega, by omega⟩

/-- For `|x| ≥ 2^n / 2^126` (`units x ≥ 2^(n + 23)`), `2^n` divides the units of `x`. -/
theorem units_dvd (x : BitVec 32) (n : ℕ) (h : 2 ^ (n + 23) ≤ units x) : 2 ^ n ∣ units x := by
  have hF : fracField x < 2 ^ 23 := by unfold fracField; omega
  by_cases h0 : expField x = 0
  · simp only [units, h0, if_true] at h
    have : 2 ^ 23 ≤ 2 ^ (n + 23) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · simp only [units, h0, if_false] at h ⊢
    have hn : n ≤ expField x - 1 := by
      by_contra hc
      have h1 : (2 ^ 23 + fracField x) * 2 ^ (expField x - 1) < 2 ^ 24 * 2 ^ (expField x - 1) :=
        Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      have h2 : 2 ^ 24 * 2 ^ (expField x - 1) ≤ 2 ^ (n + 23) := by
        rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact Dvd.dvd.mul_left (Nat.pow_dvd_pow 2 hn) _

/-- The signed units are `toReal x · 2^149`. -/
theorem signedUnits_eq (x : BitVec 32) : (signedUnits x : ℝ) = toReal x * 2 ^ 149 := by
  unfold toReal; field_simp

/-- A value below the smallest subnormal in magnitude is zero. -/
theorem toReal_eq_zero (z : BitVec 32) (h : |toReal z| < 1 / 2 ^ 149) : toReal z = 0 := by
  have h1 : |(signedUnits z : ℝ)| < 1 := by
    rw [signedUnits_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 149)]
    calc |toReal z| * 2 ^ 149 < 1 / 2 ^ 149 * 2 ^ 149 :=
          mul_lt_mul_of_pos_right h (by positivity)
      _ = 1 := by norm_num
  have h2 : signedUnits z = 0 := by
    rw [← Int.cast_abs] at h1
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  unfold toReal; rw [h2]; simp

/-- **A sum rounded relative to its value**: for finite `x`, `y` below the overflow threshold,
`x + y` is within `u·|x + y|` of the exact sum, also below the normal range, where the exact sum,
a multiple of `2^-149`, is a binary32 value. -/
theorem add_rel (x y : BitVec 32) (hx : isFinite x = true) (hy : isFinite y = true)
    (h : |toReal x + toReal y| < overflowThreshold) :
    isFinite (add x y) = true ∧
      |toReal (add x y) - (toReal x + toReal y)| ≤ u * |toReal x + toReal y| := by
  obtain ⟨hf, δ, η, hδ, hη, h1, h2, hz⟩ := add_err x y hx hy h
  refine ⟨hf, ?_⟩
  by_cases ht : 1 / 2 ^ 126 ≤ |toReal x + toReal y|
  · rw [hz, h1 ht, add_zero, show (toReal x + toReal y) * (1 + δ) - (toReal x + toReal y) =
      (toReal x + toReal y) * δ by ring, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hδ (abs_nonneg _)
  · have hδ0 := h2 (lt_of_not_ge ht)
    simp only [hδ0, add_zero, mul_one] at hz
    -- `η` is a multiple of `2^-149` of magnitude at most `2^-150`, so zero.
    have hN : ((signedUnits (add x y) - (signedUnits x + signedUnits y) : ℤ) : ℝ) =
        η * 2 ^ 149 := by
      push_cast; rw [signedUnits_eq, signedUnits_eq, signedUnits_eq, hz]; ring
    have hlt : |((signedUnits (add x y) - (signedUnits x + signedUnits y) : ℤ) : ℝ)| < 1 := by
      rw [hN, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 149)]
      calc |η| * 2 ^ 149 ≤ 1 / 2 ^ 150 * 2 ^ 149 :=
            mul_le_mul_of_nonneg_right hη (by positivity)
        _ < 1 := by norm_num
    rw [← Int.cast_abs] at hlt
    have h0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
    have : η = 0 := by
      have : ((0 : ℤ) : ℝ) = η * 2 ^ 149 := by rw [← h0]; exact hN
      simp at this; exact this
    rw [hz, this]; simp [mul_nonneg u_pos.le (abs_nonneg _)]

/-- `x - y` rounded relative to its value (`add_rel`). -/
theorem sub_rel' (x y : BitVec 32) (hx : isFinite x = true) (hy : isFinite y = true)
    (h : |toReal x - toReal y| < overflowThreshold) :
    isFinite (sub x y) = true ∧
      |toReal (sub x y) - (toReal x - toReal y)| ≤ u * |toReal x - toReal y| := by
  have e : sub x y = add x (neg y) := rfl
  have hn : toReal x - toReal y = toReal x + toReal (neg y) := by rw [toReal_neg]; ring
  rw [e, hn]
  rw [hn] at h
  exact add_rel x (neg y) hx (by rw [isFinite_neg]; exact hy) h

/-- `x + 0 = x`, exactly, for a zero of either sign. -/
theorem add_zero_exact (x y : BitVec 32) (hx : isFinite x = true) (hy : isFinite y = true)
    (h0 : toReal y = 0) : isFinite (add x y) = true ∧ toReal (add x y) = toReal x := by
  have hy0 : signedUnits y = 0 := by
    have := signedUnits_eq y; rw [h0, zero_mul] at this; exact_mod_cast this
  obtain ⟨j, e, hu, hj, he⟩ := units_grid x hx
  have hS : (signedUnits x + signedUnits y).natAbs = j * 2 ^ e := by
    rw [hy0, add_zero, ← hu]; unfold signedUnits; split <;> simp
  obtain ⟨hf, hv⟩ := add_exact_grid x y hx hy j e hj he hS
  exact ⟨hf, by rw [hv, h0, add_zero]⟩

/-- `z - y = -y`, exactly, for a zero `z` of either sign. -/
theorem zero_sub_exact (z y : BitVec 32) (hz : isFinite z = true) (hy : isFinite y = true)
    (h0 : toReal z = 0) : isFinite (sub z y) = true ∧ toReal (sub z y) = -toReal y := by
  have e : sub z y = add (neg y) z := by
    show add z (neg y) = add (neg y) z
    simp only [add, addWith, Bool.or_comm, Bool.and_comm, add_comm (signedUnits z)]
    have := not_isNaN_of_isFinite hz
    have := not_isNaN_of_isFinite (show isFinite (neg y) = true by rw [isFinite_neg]; exact hy)
    have hi1 := not_isInf_of_isFinite hz
    have hi2 := not_isInf_of_isFinite (show isFinite (neg y) = true by rw [isFinite_neg]; exact hy)
    simp_all
  rw [e]
  obtain ⟨hf, hv⟩ := add_zero_exact (neg y) z (by rw [isFinite_neg]; exact hy) hz h0
  exact ⟨hf, by rw [hv, toReal_neg]⟩

/-! ## Taylor polynomials of `sin` and `cos` -/

/-- The Taylor polynomial of `sin` of degree 9. -/
noncomputable def sinT (ρ : ℝ) : ℝ :=
  ρ - ρ ^ 3 / 6 + ρ ^ 5 / 120 - ρ ^ 7 / 5040 + ρ ^ 9 / 362880

/-- The Taylor polynomial of `cos` of degree 10. -/
noncomputable def cosT (ρ : ℝ) : ℝ :=
  1 - ρ ^ 2 / 2 + ρ ^ 4 / 24 - ρ ^ 6 / 720 + ρ ^ 8 / 40320 - ρ ^ 10 / 3628800

/-- **The Taylor remainders** (`Complex.exp_bound` with 11 terms at `i·ρ`, whose imaginary and
real parts are `sin ρ` and `cos ρ`): both are at most `|ρ|^11 · 12/(11!·11)` for `|ρ| ≤ 1`. -/
theorem taylor (ρ : ℝ) (h : |ρ| ≤ 1) :
    |Real.sin ρ - sinT ρ| ≤ |ρ| ^ 11 * (12 / 439084800) ∧
      |Real.cos ρ - cosT ρ| ≤ |ρ| ^ 11 * (12 / 439084800) := by
  have hn : ‖(ρ : ℂ) * Complex.I‖ = |ρ| := by simp
  have hb := Complex.exp_bound (x := (ρ : ℂ) * Complex.I) (by rw [hn]; exact h) (n := 11)
    (by norm_num)
  have hsum : ∑ m ∈ Finset.range 11, ((ρ : ℂ) * Complex.I) ^ m / (m.factorial : ℂ) =
      (cosT ρ : ℂ) + (sinT ρ : ℂ) * Complex.I := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, mul_pow, cosT, sinT]
    push_cast
    have h2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have h3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, h2]; ring
    have h4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
    have h5 : Complex.I ^ 5 = Complex.I := by rw [pow_succ, h4]; ring
    have h6 : Complex.I ^ 6 = -1 := by rw [pow_succ, h5, Complex.I_mul_I]
    have h7 : Complex.I ^ 7 = -Complex.I := by rw [pow_succ, h6]; ring
    have h8 : Complex.I ^ 8 = 1 := by rw [pow_succ, h7]; rw [neg_mul, Complex.I_mul_I]; ring
    have h9 : Complex.I ^ 9 = Complex.I := by rw [pow_succ, h8]; ring
    have h10 : Complex.I ^ 10 = -1 := by rw [pow_succ, h9, Complex.I_mul_I]
    simp only [h2, h3, h4, h5, h6, h7, h8, h9, h10]
    ring
  rw [hsum, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hn] at hb
  have e : (Real.cos ρ : ℂ) + (Real.sin ρ : ℂ) * Complex.I - ((cosT ρ : ℂ) + (sinT ρ : ℂ) * Complex.I) =
      ((Real.cos ρ - cosT ρ : ℝ) : ℂ) + ((Real.sin ρ - sinT ρ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e] at hb
  have hk : ((Nat.succ 11 : ℕ) : ℝ) * ((Nat.factorial 11 : ℕ) * (11 : ℕ) : ℝ)⁻¹ = 12 / 439084800 := by
    norm_num [Nat.factorial]
  rw [hk] at hb
  constructor
  · have := Complex.abs_im_le_norm (((Real.cos ρ - cosT ρ : ℝ) : ℂ) + ((Real.sin ρ - sinT ρ : ℝ) : ℂ) * Complex.I)
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, zero_add, add_zero] at this
    linarith
  · have := Complex.abs_re_le_norm (((Real.cos ρ - cosT ρ : ℝ) : ℂ) + ((Real.sin ρ - sinT ρ : ℝ) : ℂ) * Complex.I)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_mul] at this
    linarith

/-- The remainder bound on `|ρ| ≤ 0.7856`: `|ρ|^11 · 12/(11!·11) ≤ |ρ|·2.5·10^-9`, and
`≤ 2.1·10^-9`. -/
theorem taylor_small (ρ : ℝ) (h : |ρ| ≤ 7856 / 10000) :
    |Real.sin ρ - sinT ρ| ≤ |ρ| * (25 / 10 ^ 10) ∧ |Real.cos ρ - cosT ρ| ≤ 21 / 10 ^ 10 := by
  obtain ⟨h1, h2⟩ := taylor ρ (by linarith)
  have ha := abs_nonneg ρ
  have h10 : |ρ| ^ 10 ≤ (7856 / 10000) ^ 10 := pow_le_pow_left₀ ha h 10
  have h11 : |ρ| ^ 11 ≤ (7856 / 10000) ^ 11 := pow_le_pow_left₀ ha h 11
  constructor
  · calc |Real.sin ρ - sinT ρ| ≤ |ρ| ^ 11 * (12 / 439084800) := h1
      _ = |ρ| * (|ρ| ^ 10 * (12 / 439084800)) := by ring
      _ ≤ |ρ| * (25 / 10 ^ 10) := by
        apply mul_le_mul_of_nonneg_left _ ha
        have : (7856 / 10000 : ℝ) ^ 10 * (12 / 439084800) ≤ 25 / 10 ^ 10 := by norm_num
        nlinarith
  · have : (7856 / 10000 : ℝ) ^ 11 * (12 / 439084800) ≤ 21 / 10 ^ 10 := by norm_num
    nlinarith

/-- `sinT ρ = ρ·g(ρ²)` and `cosT ρ = h(ρ²)`, with `g` and `h` polynomials in `y = ρ²`. -/
theorem sinT_eq (ρ : ℝ) : sinT ρ = ρ * (1 - ρ ^ 2 / 6 + (ρ ^ 2) ^ 2 / 120 - (ρ ^ 2) ^ 3 / 5040 +
    (ρ ^ 2) ^ 4 / 362880) := by unfold sinT; ring

theorem cosT_eq (ρ : ℝ) : cosT ρ = 1 - ρ ^ 2 / 2 + (ρ ^ 2) ^ 2 / 24 - (ρ ^ 2) ^ 3 / 720 +
    (ρ ^ 2) ^ 4 / 40320 - (ρ ^ 2) ^ 5 / 3628800 := by unfold cosT; ring

/-- **Bounds on `[-0.7856, 0.7856]`**: `|sin ρ| ≥ 0.8971·|ρ|`, `cos ρ ≥ 0.7069`, and
`|ρ|·|sin ρ| ≤ 0.8·cos ρ`. -/
theorem trig_bounds (ρ : ℝ) (h : |ρ| ≤ 7856 / 10000) :
    8971 / 10000 * |ρ| ≤ |Real.sin ρ| ∧ 7069 / 10000 ≤ Real.cos ρ ∧
      |ρ| * |Real.sin ρ| ≤ 8 / 10 * Real.cos ρ := by
  obtain ⟨hs, hc⟩ := taylor_small ρ h
  have ha := abs_nonneg ρ
  have hya : ρ ^ 2 = |ρ| ^ 2 := (sq_abs ρ).symm
  have hy1 : ρ ^ 2 ≤ 61717 / 100000 := by rw [hya]; nlinarith
  have hS : |sinT ρ| = |ρ| * (1 - ρ ^ 2 / 6 + (ρ ^ 2) ^ 2 / 120 - (ρ ^ 2) ^ 3 / 5040 +
      (ρ ^ 2) ^ 4 / 362880) := by
    have hy0 := sq_nonneg ρ
    have hp : 0 < 1 - ρ ^ 2 / 6 + (ρ ^ 2) ^ 2 / 120 - (ρ ^ 2) ^ 3 / 5040 + (ρ ^ 2) ^ 4 / 362880 := by
      nlinarith [pow_nonneg hy0 3, pow_nonneg hy0 4, pow_nonneg hy0 2]
    rw [sinT_eq, abs_mul, abs_of_pos hp]
  have hsin := abs_sub_abs_le_abs_sub (Real.sin ρ) (sinT ρ)
  have hsin' := abs_sub_abs_le_abs_sub (sinT ρ) (Real.sin ρ)
  rw [abs_sub_comm] at hsin'
  have hcos := (abs_le.1 hc).1
  rw [hS] at hsin hsin'
  rw [cosT_eq] at hcos
  rw [hya] at hy1 hsin hsin' hcos
  generalize |ρ| = a at *
  generalize hy : a ^ 2 = y at *
  have hy0 : 0 ≤ y := by rw [← hy]; positivity
  have hg1 : 1 - y / 6 ≤ 1 - y / 6 + y ^ 2 / 120 - y ^ 3 / 5040 + y ^ 4 / 362880 := by
    nlinarith [pow_nonneg hy0 3, pow_nonneg hy0 4, pow_nonneg hy0 2]
  have hg2 : 1 - y / 6 + y ^ 2 / 120 - y ^ 3 / 5040 + y ^ 4 / 362880 ≤ 1 - y / 6 + y ^ 2 / 120 := by
    nlinarith [pow_nonneg hy0 3, pow_nonneg hy0 4]
  have hC1 : 7069 / 10000 + 21 / 10 ^ 10 ≤
      1 - y / 2 + y ^ 2 / 24 - y ^ 3 / 720 + y ^ 4 / 40320 - y ^ 5 / 3628800 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hy1) hy0, mul_nonneg (mul_nonneg (sub_nonneg.2 hy1) hy0) hy0,
      pow_nonneg hy0 4, pow_nonneg hy0 5, mul_nonneg (pow_nonneg hy0 4) (sub_nonneg.2 hy1)]
  refine ⟨?_, by linarith, ?_⟩
  · have : a * (1 - y / 6) ≤ a * (1 - y / 6 + y ^ 2 / 120 - y ^ 3 / 5040 + y ^ 4 / 362880) :=
      mul_le_mul_of_nonneg_left hg1 ha
    have : a * (8971 / 10000 + 25 / 10 ^ 10) ≤ a * (1 - y / 6) :=
      mul_le_mul_of_nonneg_left (by linarith) ha
    linarith
  · -- `a·|sin ρ| ≤ a·(a·g + 2.5·10^-9·a) ≤ y·(1 - y/6 + y²/120) + 2.5·10^-9·y ≤ 0.5657`.
    have h1 : |Real.sin ρ| ≤ a * (1 - y / 6 + y ^ 2 / 120) + a * (25 / 10 ^ 10) := by
      have := mul_le_mul_of_nonneg_left hg2 ha; linarith
    have h2 : a * |Real.sin ρ| ≤ a * (a * (1 - y / 6 + y ^ 2 / 120) + a * (25 / 10 ^ 10)) :=
      mul_le_mul_of_nonneg_left h1 ha
    have h3 : a * (a * (1 - y / 6 + y ^ 2 / 120) + a * (25 / 10 ^ 10)) =
        y * (1 - y / 6 + y ^ 2 / 120) + y * (25 / 10 ^ 10) := by rw [← hy]; ring
    have h5 : y * (1 - y / 6 + y ^ 2 / 120) ≤ 5557 / 10000 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hy1) hy0, mul_nonneg (mul_nonneg (sub_nonneg.2 hy1) hy0) hy0]
    have hc' : 7069 / 10000 ≤ Real.cos ρ := by linarith
    linarith

/-! ## Literals -/

/-- The bit patterns of the literals. -/
theorem lit_bits : litVal rne twoOverPi = 0x3F22F983 ∧ litVal rne shift = 0x40900000 ∧
    litVal rne four = 0x40800000 ∧ litVal rne pio2Hi = 0x3FC90FDB ∧
    litVal rne pio2Mid = 0x333BBD2E ∧ litVal rne pio2Lo = 0x26F72CED := by
  decide +kernel

theorem sin_coeff_bits : sinCoeffs.map (litVal rne) = [0x3E2AAAAB, 0x3C088889, 0x39500D01,
    0x3638EF1D] := by decide +kernel

theorem cos_coeff_bits : cosCoeffs.map (litVal rne) = [0x3F000000, 0x3D2AAAAB, 0x3AB60B61,
    0x37D00D01, 0x3493F27E] := by decide +kernel

theorem one_bits : ofDecimal 10 1 = 0x3F800000 := by decide +kernel
theorem zero_bits : ofDecimal 0 1 = 0x00000000 := by decide +kernel

theorem tpv : toReal 0x3F22F983 = 10680707 / 2 ^ 24 := by
  rw [toReal_bits _ (10680707 * 2 ^ 125) (by decide +kernel) (by decide +kernel)]; norm_num
theorem shv : toReal 0x40900000 = 9 / 2 := by
  rw [toReal_bits _ (9 * 2 ^ 148) (by decide +kernel) (by decide +kernel)]; norm_num
theorem hiv : toReal 0x3FC90FDB = 13176795 / 2 ^ 23 := by
  rw [toReal_bits _ (13176795 * 2 ^ 126) (by decide +kernel) (by decide +kernel)]; norm_num
theorem midv : toReal 0x333BBD2E = 6151831 / 2 ^ 47 := by
  rw [toReal_bits _ (6151831 * 2 ^ 102) (by decide +kernel) (by decide +kernel)]; norm_num
theorem lov : toReal 0x26F72CED = 16198893 / 2 ^ 73 := by
  rw [toReal_bits _ (16198893 * 2 ^ 76) (by decide +kernel) (by decide +kernel)]; norm_num
theorem s9v : toReal 0x3638EF1D = 12119837 / 2 ^ 42 := by
  rw [toReal_bits _ (12119837 * 2 ^ 107) (by decide +kernel) (by decide +kernel)]; norm_num
theorem c8v : toReal 0x37D00D01 = 13634817 / 2 ^ 39 := by
  rw [toReal_bits _ (13634817 * 2 ^ 110) (by decide +kernel) (by decide +kernel)]; norm_num
theorem c10v : toReal 0x3493F27E = 4847935 / 2 ^ 44 := by
  rw [toReal_bits _ (4847935 * 2 ^ 105) (by decide +kernel) (by decide +kernel)]; norm_num
theorem zerov : toReal (0x00000000 : BitVec 32) = 0 := by
  have : (0x00000000 : BitVec 32) = zero false := by decide
  rw [this, toReal_zero]

/-- `π` to 20 digits (`Real.pi_gt_d20`, `Real.pi_lt_d20`). -/
theorem pi_bounds : 3.14159265358979323846 < Real.pi ∧ Real.pi < 3.14159265358979323847 :=
  ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩

/-! ## The reduction -/

theorem tVal_eq (x : BitVec 32) : tVal rne x = add (mul x 0x3F22F983) 0x40900000 := by
  simp only [tVal, lit_bits.1, lit_bits.2.1]; rfl

/-- **The reduction**: for a finite `x` with `|x| ≤ π`, `trunc(t)` is an integer `kᵢ` between
`2` and `6`, and `|x - (kᵢ - 4)·π/2| ≤ 0.7855`. -/
theorem reduce (x : BitVec 32) (hx : isFinite x = true) (hπ : |toReal x| ≤ Real.pi) :
    ∃ ki : ℕ, 2 ≤ ki ∧ ki ≤ 6 ∧ trunc (tVal rne x) = ofRat false (ki * 2 ^ 149) 1 ∧
      |toReal x - ((ki : ℝ) - 4) * (Real.pi / 2)| ≤ 7855 / 10000 := by
  obtain ⟨hp1, hp2⟩ := pi_bounds
  set X := toReal x with hXd
  have hthr : (300 : ℝ) < overflowThreshold := by unfold overflowThreshold; norm_num
  have hXc : |X * (10680707 / 2 ^ 24)| ≤ 2001 / 1000 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10680707 / 2 ^ 24)]
    have := mul_le_mul_of_nonneg_right hπ (by norm_num : (0 : ℝ) ≤ 10680707 / 2 ^ 24)
    linarith
  obtain ⟨hmf, hm⟩ := mul_err x 0x3F22F983 hx (by decide) (by rw [tpv]; linarith)
  rw [tpv] at hm
  have em := hm.abs_sub_le
  rw [u_val] at em
  set M := toReal (mul x 0x3F22F983)
  have hMb : |M| ≤ 2002 / 1000 := by
    have := abs_sub_abs_le_abs_sub M (X * (10680707 / 2 ^ 24))
    have : (1 / 2 ^ 24 : ℝ) * |X * (10680707 / 2 ^ 24)| ≤ 1 / 2 ^ 24 * (2001 / 1000) :=
      mul_le_mul_of_nonneg_left hXc (by norm_num)
    linarith
  have hMs : |M + toReal (0x40900000 : BitVec 32)| ≤ 6502 / 1000 := by
    rw [shv]; refine le_trans (abs_add_le _ _) ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 9 / 2)]; linarith
  obtain ⟨htf, ht⟩ := add_rel (mul x 0x3F22F983) 0x40900000 hmf (by decide) (by linarith)
  rw [shv] at ht hMs
  rw [← tVal_eq] at htf ht
  rw [u_val] at ht
  set T := toReal (tVal rne x)
  -- `t` is within `6·10^-7` of `x·2/π + 4.5`: `|x·c - x·2/π| ≤ |c·π - 2| ≤ 8.1·10^-8`.
  have hP : 0 < Real.pi := Real.pi_pos
  have hcp : |10680707 / 2 ^ 24 * Real.pi - 2| ≤ 81 / 10 ^ 9 := by
    rw [abs_le]; constructor <;> nlinarith
  have hXp : |X * (10680707 / 2 ^ 24) - X * (2 / Real.pi)| ≤ 81 / 10 ^ 9 := by
    have e : X * (10680707 / 2 ^ 24) - X * (2 / Real.pi) =
        X / Real.pi * (10680707 / 2 ^ 24 * Real.pi - 2) := by field_simp
    rw [e, abs_mul]
    have : |X / Real.pi| ≤ 1 := by
      rw [abs_div, abs_of_pos hP, div_le_one hP]; exact hπ
    calc |X / Real.pi| * |10680707 / 2 ^ 24 * Real.pi - 2| ≤ 1 * (81 / 10 ^ 9) :=
          mul_le_mul this hcp (abs_nonneg _) (by norm_num)
      _ = 81 / 10 ^ 9 := by ring
  have heT : |T - (X * (2 / Real.pi) + 9 / 2)| ≤ 6 / 10 ^ 7 := by
    have : (1 / 2 ^ 24 : ℝ) * |M + 9 / 2| ≤ 1 / 2 ^ 24 * (6502 / 1000) :=
      mul_le_mul_of_nonneg_left hMs (by norm_num)
    have : (1 / 2 ^ 24 : ℝ) * |X * (10680707 / 2 ^ 24)| ≤ 1 / 2 ^ 24 * (2001 / 1000) :=
      mul_le_mul_of_nonneg_left hXc (by norm_num)
    calc |T - (X * (2 / Real.pi) + 9 / 2)| =
        |(T - (M + 9 / 2)) + (M - X * (10680707 / 2 ^ 24)) +
          (X * (10680707 / 2 ^ 24) - X * (2 / Real.pi))| := by ring_nf
      _ ≤ |T - (M + 9 / 2)| + |M - X * (10680707 / 2 ^ 24)| +
          |X * (10680707 / 2 ^ 24) - X * (2 / Real.pi)| :=
        le_trans (abs_add_le _ _) (add_le_add_left (abs_add_le _ _) _)
      _ ≤ 6 / 10 ^ 7 := by norm_num at *; linarith
  have hq : |X * (2 / Real.pi)| ≤ 2 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.pi)]
    calc |X| * (2 / Real.pi) ≤ Real.pi * (2 / Real.pi) :=
          mul_le_mul_of_nonneg_right hπ (by positivity)
      _ = 2 := by field_simp
  rw [abs_le] at heT hq
  have hTpos : 0 < T := by linarith
  have hs := signBit_of_pos _ hTpos
  obtain ⟨hk1, hk2⟩ := floor_units (tVal rne x) hs
  rw [trunc_of_pos _ htf hs]
  generalize units (tVal rne x) / 2 ^ 149 = ki at hk1 hk2 ⊢
  have hki1 : 2 ≤ ki := by
    by_contra hc
    have : (ki : ℝ) ≤ 1 := by exact_mod_cast (by omega : ki ≤ 1)
    linarith
  have hki2 : ki ≤ 6 := by
    by_contra hc
    have : (7 : ℝ) ≤ ki := by exact_mod_cast (by omega : 7 ≤ ki)
    linarith
  refine ⟨ki, hki1, hki2, rfl, ?_⟩
  have e : X - ((ki : ℝ) - 4) * (Real.pi / 2) =
      Real.pi / 2 * (X * (2 / Real.pi) - ((ki : ℝ) - 4)) := by field_simp; ring
  rw [e, abs_mul, abs_of_pos (by positivity)]
  have hd : |X * (2 / Real.pi) - ((ki : ℝ) - 4)| ≤ 1 / 2 + 6 / 10 ^ 7 := by
    rw [abs_le]; constructor <;> linarith
  calc Real.pi / 2 * |X * (2 / Real.pi) - ((ki : ℝ) - 4)| ≤
        Real.pi / 2 * (1 / 2 + 6 / 10 ^ 7) := mul_le_mul_of_nonneg_left hd (by positivity)
    _ ≤ 7855 / 10000 := by nlinarith

/-! ## The exact steps, for each `kᵢ` -/

/-- `k = trunc(t) - 4` for `trunc(t) = kᵢ`. -/
def kBitsOf (ki : ℕ) : BitVec 32 := sub (ofRat false (ki * 2 ^ 149) 1) 0x40800000

/-- For `kᵢ`, `kᵢ - 4` is exact (`+0` for `kᵢ = 4`), so are `k·pio2Hi`, `k·pio2Mid`, `k·pio2Lo`,
and for `kᵢ ≠ 4` the units of `k·pio2Hi` are a multiple of `2^125`. -/
def perKiOk (ki : ℕ) : Bool :=
  (if ki = 4 then kBitsOf ki == 0 else
    subExact (ofRat false (ki * 2 ^ 149) 1) 0x40800000 &&
      units (mul (kBitsOf ki) 0x3FC90FDB) % 2 ^ 125 == 0) &&
    mulExact (kBitsOf ki) 0x3FC90FDB && mulExact (kBitsOf ki) 0x333BBD2E &&
    mulExact (kBitsOf ki) 0x26F72CED

/-- Every `kᵢ` from `2` to `6`, decided by the kernel. -/
theorem per_ki_all : (List.range' 2 5).all perKiOk = true := by decide +kernel

theorem fourv : toReal 0x40800000 = 4 := by
  rw [toReal_bits _ (2 ^ 151) (by decide +kernel) (by decide +kernel)]; norm_num

/-- **The exact steps**: for `2 ≤ kᵢ ≤ 6`, `k` is `kᵢ - 4` and its products by the three parts of
`π/2` are exact. -/
theorem per_ki (ki : ℕ) (h1 : 2 ≤ ki) (h2 : ki ≤ 6) :
    isFinite (kBitsOf ki) = true ∧ toReal (kBitsOf ki) = (ki : ℝ) - 4 ∧
      (∀ c : BitVec 32, c = 0x3FC90FDB ∨ c = 0x333BBD2E ∨ c = 0x26F72CED →
        isFinite (mul (kBitsOf ki) c) = true ∧
          toReal (mul (kBitsOf ki) c) = ((ki : ℝ) - 4) * toReal c) ∧
      (ki ≠ 4 → 2 ^ 125 ∣ units (mul (kBitsOf ki) 0x3FC90FDB)) := by
  have hok : perKiOk ki = true :=
    List.all_eq_true.1 per_ki_all ki (List.mem_range'_1.2 ⟨h1, by omega⟩)
  simp only [perKiOk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨hk, hm1⟩, hm2⟩, hm3⟩ := hok
  have hkv : isFinite (kBitsOf ki) = true ∧ toReal (kBitsOf ki) = (ki : ℝ) - 4 := by
    by_cases h4 : ki = 4
    · subst h4
      have : kBitsOf 4 = 0 := by decide +kernel
      rw [this, zerov]; exact ⟨by decide, by norm_num⟩
    · rw [if_neg h4] at hk
      simp only [Bool.and_eq_true] at hk
      obtain ⟨hf, hv⟩ := sub_exact _ _ hk.1
      exact ⟨hf, by unfold kBitsOf; rw [hv, (toReal_ofRat_nat ki (by omega) (by omega)).2, fourv]⟩
  refine ⟨hkv.1, hkv.2, ?_, ?_⟩
  · rintro c (rfl | rfl | rfl)
    · obtain ⟨hf, hv⟩ := mul_exact _ _ hm1; exact ⟨hf, by rw [hv, hkv.2]⟩
    · obtain ⟨hf, hv⟩ := mul_exact _ _ hm2; exact ⟨hf, by rw [hv, hkv.2]⟩
    · obtain ⟨hf, hv⟩ := mul_exact _ _ hm3; exact ⟨hf, by rw [hv, hkv.2]⟩
  · intro h4
    rw [if_neg h4] at hk
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    exact Nat.dvd_of_mod_eq_zero hk.2

theorem kVal_eq (ki : ℕ) : kVal rne (ofRat false (ki * 2 ^ 149) 1) = kBitsOf ki := by
  simp only [kVal, lit_bits.2.2.1]; rfl

theorem rVal_eq (x k : BitVec 32) : rVal rne x k =
    add (add (sub x (mul k 0x3FC90FDB)) (mul k 0x333BBD2E)) (mul k 0x26F72CED) := by
  simp only [rVal, lit_bits.2.2.2.1, lit_bits.2.2.2.2.1, lit_bits.2.2.2.2.2]; rfl

/-! ## The reduced argument -/

/-- `x` is `n / 2^23` with an integer `n` when `|x| ≥ 1`. -/
theorem grid23 (x : BitVec 32) (h : 1 ≤ |toReal x|) : ∃ n : ℤ, toReal x = n / 2 ^ 23 := by
  have hu : 2 ^ (126 + 23) ≤ units x := by
    rw [abs_toReal, le_div_iff₀ (by positivity), one_mul] at h
    exact_mod_cast h
  obtain ⟨m, hm⟩ := units_dvd x 126 hu
  refine ⟨if signBit x then -(m : ℤ) else m, ?_⟩
  rw [toReal_eq, hm]; unfold sgn
  split <;> push_cast <;> field_simp <;> ring

/-- `n / 2^23` is at least `3·10^-8` away from `k·π/2` for `k = ±1, ±2` (from `π` to 20 digits). -/
theorem far (n : ℤ) (k : ℝ) (hk : k = 1 ∨ k = 2 ∨ k = -1 ∨ k = -2) :
    3 / 10 ^ 8 ≤ |(n : ℝ) / 2 ^ 23 - k * (Real.pi / 2)| := by
  obtain ⟨hp1, hp2⟩ := pi_bounds
  have a := le_abs_self ((n : ℝ) / 2 ^ 23 - k * (Real.pi / 2))
  have b := neg_abs_le ((n : ℝ) / 2 ^ 23 - k * (Real.pi / 2))
  rcases hk with rfl | rfl | rfl | rfl
  · rcases le_or_gt n 13176794 with h | h
    · have : (n : ℝ) ≤ 13176794 := by exact_mod_cast h
      linarith
    · have : (13176795 : ℝ) ≤ n := by exact_mod_cast h
      linarith
  · rcases le_or_gt n 26353589 with h | h
    · have : (n : ℝ) ≤ 26353589 := by exact_mod_cast h
      linarith
    · have : (26353590 : ℝ) ≤ n := by exact_mod_cast h
      linarith
  · rcases le_or_gt n (-13176795) with h | h
    · have : (n : ℝ) ≤ -13176795 := by exact_mod_cast h
      linarith
    · have : (-13176794 : ℝ) ≤ n := by exact_mod_cast h
      linarith
  · rcases le_or_gt n (-26353590) with h | h
    · have : (n : ℝ) ≤ -26353590 := by exact_mod_cast h
      linarith
    · have : (-26353589 : ℝ) ≤ n := by exact_mod_cast h
      linarith

theorem signedUnits_neg (y : BitVec 32) : signedUnits (neg y) = -signedUnits y := by
  have h : (signedUnits (neg y) : ℝ) = ((-signedUnits y : ℤ) : ℝ) := by
    push_cast; rw [signedUnits_eq, signedUnits_eq, toReal_neg]; ring
  exact_mod_cast h

theorem two_pow_dvd_signedUnits (x : BitVec 32) (n : ℕ) (h : 2 ^ n ∣ units x) :
    (2 ^ n : ℤ) ∣ signedUnits x := by
  have : ((2 ^ n : ℕ) : ℤ) ∣ (units x : ℤ) := Int.natCast_dvd_natCast.2 h
  push_cast at this
  unfold signedUnits; split
  · exact (Int.dvd_neg).2 this
  · exact this

/-- **The reduced argument**: with `ρ = x - k·π/2`, `r` is finite and `|r - ρ| ≤ 2.0001·u·|ρ|`;
for `k = 0`, `r = x`. -/
theorem reduced (x : BitVec 32) (hx : isFinite x = true) (ki : ℕ) (h1 : 2 ≤ ki) (h2 : ki ≤ 6)
    (hρ : |toReal x - ((ki : ℝ) - 4) * (Real.pi / 2)| ≤ 7855 / 10000) :
    isFinite (rVal rne x (kBitsOf ki)) = true ∧
      |toReal (rVal rne x (kBitsOf ki)) - (toReal x - ((ki : ℝ) - 4) * (Real.pi / 2))| ≤
        20001 / 10000 * u * |toReal x - ((ki : ℝ) - 4) * (Real.pi / 2)| := by
  obtain ⟨hkf, hkv, hprod, hdvd⟩ := per_ki ki h1 h2
  obtain ⟨hm1f, hm1⟩ := hprod _ (Or.inl rfl)
  obtain ⟨hm2f, hm2⟩ := hprod _ (Or.inr (Or.inl rfl))
  obtain ⟨hm3f, hm3⟩ := hprod _ (Or.inr (Or.inr rfl))
  rw [hiv] at hm1; rw [midv] at hm2; rw [lov] at hm3
  rw [rVal_eq]
  set X := toReal x
  set K : ℝ := (ki : ℝ) - 4 with hKd
  have hthr : (300 : ℝ) < overflowThreshold := by unfold overflowThreshold; norm_num
  have hsub : ∀ a b : BitVec 32, sub a b = add a (neg b) := fun _ _ => rfl
  by_cases h4 : ki = 4
  · -- `k = 0`: every product is zero and every sum exact.
    have hK0 : K = 0 := by rw [hKd, h4]; norm_num
    rw [hK0, zero_mul] at hm1 hm2 hm3
    have hn1 : toReal (neg (mul (kBitsOf ki) 0x3FC90FDB)) = 0 := by rw [toReal_neg, hm1, neg_zero]
    obtain ⟨hr1f, hr1⟩ := add_zero_exact x _ hx (by rw [isFinite_neg]; exact hm1f) hn1
    rw [← hsub] at hr1f hr1
    obtain ⟨hr2f, hr2⟩ := add_zero_exact _ _ hr1f hm2f hm2
    obtain ⟨hrf, hr⟩ := add_zero_exact _ _ hr2f hm3f hm3
    refine ⟨hrf, ?_⟩
    rw [hr, hr2, hr1, hK0, zero_mul, sub_zero, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) u_pos.le) (abs_nonneg _)
  · obtain ⟨hp1, hp2⟩ := pi_bounds
    have hK : K = 1 ∨ K = 2 ∨ K = -1 ∨ K = -2 := by
      rw [hKd]
      rcases (by omega : ki = 2 ∨ ki = 3 ∨ ki = 5 ∨ ki = 6) with h | h | h | h <;> subst h <;> norm_num
    have hKa : |K| ≤ 2 := by rcases hK with h | h | h | h <;> rw [h] <;> norm_num
    set ρ := X - K * (Real.pi / 2) with hρd
    -- `x - k·pio2Hi` is exact (Sterbenz): both have units that are multiples of `2^125`.
    have hX : 1 / 2 ≤ |X| := by
      have hKp : 1 ≤ |K| := by rcases hK with h | h | h | h <;> rw [h] <;> norm_num
      have : |K * (Real.pi / 2)| ≤ |X| + |ρ| := by
        have := abs_sub_abs_le_abs_sub (K * (Real.pi / 2)) X
        rw [abs_sub_comm] at this; linarith
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2)] at this
      have : Real.pi / 2 ≤ |K| * (Real.pi / 2) := le_mul_of_one_le_left (by positivity) hKp
      linarith
    have hux : 2 ^ (125 + 23) ≤ units x := by
      rw [abs_toReal, le_div_iff₀ (by positivity)] at hX
      have : ((2 ^ 148 : ℕ) : ℝ) ≤ units x := by push_cast; linarith
      exact_mod_cast this
    obtain ⟨T, hT⟩ := dvd_sub (two_pow_dvd_signedUnits x 125 (units_dvd x 125 hux))
      (two_pow_dvd_signedUnits _ 125 (hdvd h4))
    have hD : |X - K * (13176795 / 2 ^ 23)| < 1 := by
      have : |K * (Real.pi / 2 - 13176795 / 2 ^ 23)| ≤ 2 * (1 / 10 ^ 7) := by
        rw [abs_mul]
        exact mul_le_mul hKa (by rw [abs_le]; constructor <;> linarith) (abs_nonneg _) (by norm_num)
      calc |X - K * (13176795 / 2 ^ 23)| = |ρ + K * (Real.pi / 2 - 13176795 / 2 ^ 23)| := by
            rw [hρd]; ring_nf
        _ ≤ |ρ| + |K * (Real.pi / 2 - 13176795 / 2 ^ 23)| := abs_add_le _ _
        _ < 1 := by linarith
    have hS : (signedUnits x + signedUnits (neg (mul (kBitsOf ki) 0x3FC90FDB))).natAbs =
        T.natAbs * 2 ^ 125 := by
      rw [signedUnits_neg, ← sub_eq_add_neg, hT, Int.natAbs_mul]; simp; ring
    have hTb : T.natAbs < 2 ^ 24 := by
      have hS' : |((signedUnits x - signedUnits (mul (kBitsOf ki) 0x3FC90FDB) : ℤ) : ℝ)| < 2 ^ 149 := by
        rw [Int.cast_sub, signedUnits_eq, signedUnits_eq, hm1, ← sub_mul, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 149)]
        calc |X - K * (13176795 / 2 ^ 23)| * 2 ^ 149 < 1 * 2 ^ 149 :=
              mul_lt_mul_of_pos_right hD (by positivity)
          _ = 2 ^ 149 := one_mul _
      rw [← Int.cast_abs] at hS'
      have hint : |signedUnits x - signedUnits (mul (kBitsOf ki) 0x3FC90FDB)| < 2 ^ 149 := by
        exact_mod_cast hS'
      rw [hT, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ 125)] at hint
      have h3 : |T| < 2 ^ 24 :=
        lt_of_mul_lt_mul_left (by rw [← pow_add]; exact hint) (by positivity : (0 : ℤ) ≤ 2 ^ 125)
      have : (T.natAbs : ℤ) < 2 ^ 24 := by rw [Int.natCast_natAbs]; exact h3
      omega
    obtain ⟨hr1f, hr1⟩ := add_exact_grid x _ hx (by rw [isFinite_neg]; exact hm1f) T.natAbs 125
      hTb (by norm_num) hS
    rw [toReal_neg, hm1, ← hsub] at hr1
    rw [← hsub] at hr1f
    rw [← sub_eq_add_neg] at hr1
    -- The two additions, rounded relative to their values.
    set A := toReal (sub x (mul (kBitsOf ki) 0x3FC90FDB)) + toReal (mul (kBitsOf ki) 0x333BBD2E)
    have hlo : |K * (16198893 / 2 ^ 73)| ≤ 344 / 10 ^ 17 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16198893 / 2 ^ 73)]
      calc |K| * (16198893 / 2 ^ 73) ≤ 2 * (16198893 / 2 ^ 73) :=
            mul_le_mul_of_nonneg_right hKa (by norm_num)
        _ ≤ 344 / 10 ^ 17 := by norm_num
    have hC : |X - K * (13176795 / 2 ^ 23) + K * (6151831 / 2 ^ 47) + K * (16198893 / 2 ^ 73) - ρ|
        ≤ 2 / 10 ^ 20 := by
      have e : X - K * (13176795 / 2 ^ 23) + K * (6151831 / 2 ^ 47) + K * (16198893 / 2 ^ 73) - ρ =
          K * (Real.pi / 2 - (13176795 / 2 ^ 23 - 6151831 / 2 ^ 47 - 16198893 / 2 ^ 73)) := by
        rw [hρd]; ring
      rw [e, abs_mul]
      calc |K| * |Real.pi / 2 - (13176795 / 2 ^ 23 - 6151831 / 2 ^ 47 - 16198893 / 2 ^ 73)|
          ≤ 2 * (1 / 10 ^ 20) :=
            mul_le_mul hKa (by rw [abs_le]; constructor <;> linarith) (abs_nonneg _) (by norm_num)
        _ = 2 / 10 ^ 20 := by ring
    have hA : |A| ≤ |ρ| + 344 / 10 ^ 17 + 2 / 10 ^ 20 := by
      have e : A = (X - K * (13176795 / 2 ^ 23) + K * (6151831 / 2 ^ 47) +
          K * (16198893 / 2 ^ 73) - ρ) + ρ - K * (16198893 / 2 ^ 73) := by
        simp only [A]; rw [hr1, hm2]; ring
      rw [e]
      have := abs_sub (X - K * (13176795 / 2 ^ 23) + K * (6151831 / 2 ^ 47) +
        K * (16198893 / 2 ^ 73) - ρ + ρ) (K * (16198893 / 2 ^ 73))
      have := abs_add_le (X - K * (13176795 / 2 ^ 23) + K * (6151831 / 2 ^ 47) +
        K * (16198893 / 2 ^ 73) - ρ) ρ
      linarith
    have hAo : |A| < overflowThreshold := by linarith [abs_nonneg ρ]
    obtain ⟨hr2f, hr2⟩ := add_rel _ _ hr1f hm2f hAo
    set B := toReal (add (sub x (mul (kBitsOf ki) 0x3FC90FDB)) (mul (kBitsOf ki) 0x333BBD2E)) +
      toReal (mul (kBitsOf ki) 0x26F72CED)
    have hB : |B| ≤ (1 + u) * |A| + 344 / 10 ^ 17 := by
      have e : B = (toReal (add (sub x (mul (kBitsOf ki) 0x3FC90FDB)) (mul (kBitsOf ki) 0x333BBD2E))
          - A) + A + K * (16198893 / 2 ^ 73) := by simp only [B]; rw [hm3]; ring
      rw [e]
      have := abs_add_le ((toReal (add (sub x (mul (kBitsOf ki) 0x3FC90FDB)) (mul (kBitsOf ki) 0x333BBD2E))
          - A) + A) (K * (16198893 / 2 ^ 73))
      have := abs_add_le (toReal (add (sub x (mul (kBitsOf ki) 0x3FC90FDB)) (mul (kBitsOf ki) 0x333BBD2E))
          - A) A
      linarith
    have hBo : |B| < overflowThreshold := by
      have : u * |A| ≤ |A| := mul_le_of_le_one_left (abs_nonneg _) (by linarith [u_lt])
      linarith [abs_nonneg ρ]
    obtain ⟨hrf, hr⟩ := add_rel _ _ hr2f hm3f hBo
    refine ⟨hrf, ?_⟩
    -- `|ρ| ≥ 3·10^-8`: near a multiple of `π/2`, `x` is on the grid `2^-23`.
    have hρl : 3 / 10 ^ 8 ≤ |ρ| := by
      by_cases hs : 1 / 5 ≤ |ρ|
      · linarith
      · have hX1 : 1 ≤ |X| := by
          have hKp : 1 ≤ |K| := by rcases hK with h | h | h | h <;> rw [h] <;> norm_num
          have : |K * (Real.pi / 2)| ≤ |X| + |ρ| := by
            have := abs_sub_abs_le_abs_sub (K * (Real.pi / 2)) X
            rw [abs_sub_comm] at this; linarith
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2)] at this
          have : Real.pi / 2 ≤ |K| * (Real.pi / 2) := le_mul_of_one_le_left (by positivity) hKp
          linarith
        obtain ⟨n, hn⟩ := grid23 x hX1
        have := far n K hK
        rw [hρd, show X = toReal x from rfl, hn]; exact this
    -- `r - ρ = (r - B) + (r₂ - A) + (A + k·pio2Lo - ρ)`.
    have e : toReal (add (add (sub x (mul (kBitsOf ki) 0x3FC90FDB)) (mul (kBitsOf ki) 0x333BBD2E))
        (mul (kBitsOf ki) 0x26F72CED)) - ρ =
        (toReal (add (add (sub x (mul (kBitsOf ki) 0x3FC90FDB)) (mul (kBitsOf ki) 0x333BBD2E))
          (mul (kBitsOf ki) 0x26F72CED)) - B) +
        (toReal (add (sub x (mul (kBitsOf ki) 0x3FC90FDB)) (mul (kBitsOf ki) 0x333BBD2E)) - A) +
        (X - K * (13176795 / 2 ^ 23) + K * (6151831 / 2 ^ 47) + K * (16198893 / 2 ^ 73) - ρ) := by
      simp only [A, B]; rw [hr1, hm2, hm3]; ring
    rw [e]
    have t1 := abs_add_le ((toReal (add (add (sub x (mul (kBitsOf ki) 0x3FC90FDB))
      (mul (kBitsOf ki) 0x333BBD2E)) (mul (kBitsOf ki) 0x26F72CED)) - B) +
      (toReal (add (sub x (mul (kBitsOf ki) 0x3FC90FDB)) (mul (kBitsOf ki) 0x333BBD2E)) - A))
      (X - K * (13176795 / 2 ^ 23) + K * (6151831 / 2 ^ 47) + K * (16198893 / 2 ^ 73) - ρ)
    have t2 := abs_add_le (toReal (add (add (sub x (mul (kBitsOf ki) 0x3FC90FDB))
      (mul (kBitsOf ki) 0x333BBD2E)) (mul (kBitsOf ki) 0x26F72CED)) - B)
      (toReal (add (sub x (mul (kBitsOf ki) 0x3FC90FDB)) (mul (kBitsOf ki) 0x333BBD2E)) - A)
    rw [u_val] at hr hr2 hB ⊢
    have hb1 : 1 / 2 ^ 24 * |B| ≤ 1 / 2 ^ 24 * ((1 + 1 / 2 ^ 24) * |A| + 344 / 10 ^ 17) :=
      mul_le_mul_of_nonneg_left hB (by norm_num)
    have hb2 : 1 / 2 ^ 24 * |A| ≤ 1 / 2 ^ 24 * (|ρ| + 344 / 10 ^ 17 + 2 / 10 ^ 20) :=
      mul_le_mul_of_nonneg_left hA (by norm_num)
    have hb3 : 1 / 2 ^ 24 * ((1 + 1 / 2 ^ 24) * |A|) ≤
        1 / 2 ^ 24 * ((1 + 1 / 2 ^ 24) * (|ρ| + 344 / 10 ^ 17 + 2 / 10 ^ 20)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA (by norm_num)) (by norm_num)
    linarith

/-! ## The polynomials -/

/-- **One step of Horner's form with a subtraction**, for `sin` and `cos`: if `q` is within `E`
of `Q`, with `|Q| ≤ B`, and `|y| ≤ Y`, then `c - y·q`, with its product and its difference each
rounded once, is within `E'` of `c - y·Q`. (`Binary32Real.horner_step` is the step `c + r·q`.) -/
theorem sincos_step (y q c : BitVec 32) (hy : isFinite y = true) (hq : isFinite q = true)
    (hc : isFinite c = true) {Y E B Q E' C : ℝ} (hyY : |toReal y| ≤ Y) (hY : Y ≤ 1)
    (hqQ : |toReal q - Q| ≤ E) (hQ : |Q| ≤ B) (hBE : B + E ≤ 2) (hcv : toReal c = C)
    (hC0 : 0 ≤ C) (hC1 : C ≤ 1)
    (hE' : u * (C + Y * B + (u * (Y * (B + E)) + 1 / 2 ^ 150 + Y * E)) +
      (u * (Y * (B + E)) + 1 / 2 ^ 150 + Y * E) ≤ E') :
    isFinite (sub c (mul y q)) = true ∧ |toReal (sub c (mul y q)) - (C - toReal y * Q)| ≤ E' := by
  subst hcv
  have hthr : (300 : ℝ) < overflowThreshold := by unfold overflowThreshold; norm_num
  have hY0 : 0 ≤ Y := le_trans (abs_nonneg _) hyY
  have hE0 : 0 ≤ E := le_trans (abs_nonneg _) hqQ
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) hQ
  have hq' : |toReal q| ≤ B + E := by
    have := abs_sub_abs_le_abs_sub (toReal q) Q; linarith
  have hyq : |toReal y * toReal q| ≤ Y * (B + E) := by
    rw [abs_mul]; exact mul_le_mul hyY hq' (abs_nonneg _) hY0
  have hYBE : Y * (B + E) ≤ 2 := by
    have := mul_le_mul hY hBE (by linarith) (by norm_num); linarith
  obtain ⟨hmf, hm⟩ := mul_err y q hy hq (by linarith)
  have em := hm.abs_sub_le
  have hum : u * |toReal y * toReal q| ≤ u * (Y * (B + E)) := mul_le_mul_of_nonneg_left hyq u_pos.le
  have hyE : |toReal y * (toReal q - Q)| ≤ Y * E := by
    rw [abs_mul]; exact mul_le_mul hyY hqQ (abs_nonneg _) hY0
  have hyQ : |toReal y * Q| ≤ Y * B := by
    rw [abs_mul]; exact mul_le_mul hyY hQ (abs_nonneg _) hY0
  set M := toReal (mul y q)
  have hMQ : |M - toReal y * Q| ≤ u * (Y * (B + E)) + 1 / 2 ^ 150 + Y * E := by
    calc |M - toReal y * Q| = |(M - toReal y * toReal q) + toReal y * (toReal q - Q)| := by ring_nf
      _ ≤ |M - toReal y * toReal q| + |toReal y * (toReal q - Q)| := abs_add_le _ _
      _ ≤ _ := by linarith
  have hcM : |toReal c - M| ≤ toReal c + Y * B + (u * (Y * (B + E)) + 1 / 2 ^ 150 + Y * E) := by
    calc |toReal c - M| = |toReal c - toReal y * Q - (M - toReal y * Q)| := by ring_nf
      _ ≤ |toReal c - toReal y * Q| + |M - toReal y * Q| := abs_sub _ _
      _ ≤ toReal c + Y * B + |M - toReal y * Q| := by
        have := abs_sub (toReal c) (toReal y * Q); rw [abs_of_nonneg hC0] at this; linarith
      _ ≤ _ := by linarith
  have hsmall : u * (Y * (B + E)) + 1 / 2 ^ 150 + Y * E ≤ 3 := by
    have : u * (Y * (B + E)) ≤ 1 / 1000 * 2 :=
      mul_le_mul u_lt.le hYBE (by positivity) (by norm_num)
    have : Y * E ≤ 1 * 2 := mul_le_mul hY (by linarith) hE0 (by norm_num)
    have : (1 : ℝ) / 2 ^ 150 ≤ 1 / 2 := by norm_num
    linarith
  have hYB : Y * B ≤ 1 * 2 := mul_le_mul hY (by linarith) hB0 (by norm_num)
  obtain ⟨hsf, hs⟩ := sub_rel' c (mul y q) hc hmf (by linarith)
  refine ⟨hsf, ?_⟩
  have hus : u * |toReal c - M| ≤ u * (toReal c + Y * B + (u * (Y * (B + E)) + 1 / 2 ^ 150 + Y * E)) :=
    mul_le_mul_of_nonneg_left hcM u_pos.le
  calc |toReal (sub c (mul y q)) - (toReal c - toReal y * Q)|
      = |(toReal (sub c (mul y q)) - (toReal c - M)) - (M - toReal y * Q)| := by ring_nf
    _ ≤ |toReal (sub c (mul y q)) - (toReal c - M)| + |M - toReal y * Q| := abs_sub _ _
    _ ≤ E' := by linarith

/-- `|c - y·Q| ≤ c + Y·B`. -/
theorem step_bound {c y Q Y B B' : ℝ} (hy : |y| ≤ Y) (hQ : |Q| ≤ B) (hc : 0 ≤ c)
    (h : c + Y * B ≤ B') : |c - y * Q| ≤ B' := by
  have hY0 : 0 ≤ Y := le_trans (abs_nonneg _) hy
  have : |y * Q| ≤ Y * B := by rw [abs_mul]; exact mul_le_mul hy hQ (abs_nonneg _) hY0
  have := abs_sub c (y * Q)
  rw [abs_of_nonneg hc] at this
  linarith

/-- The `sin` polynomial in `y = r²` with the binary32 coefficients, exactly. -/
noncomputable def ps (y : ℝ) : ℝ :=
  11184811 / 2 ^ 26 - y * (8947849 / 2 ^ 30 - y * (13634817 / 2 ^ 36 - y * (12119837 / 2 ^ 42)))

/-- The `cos` polynomial in `y = r²` with the binary32 coefficients, exactly. -/
noncomputable def pc (y : ℝ) : ℝ :=
  1 / 2 - y * (11184811 / 2 ^ 28 - y * (11930465 / 2 ^ 33 - y * (13634817 / 2 ^ 39 -
    y * (4847935 / 2 ^ 44))))

/-- **The rounding of the `sin` polynomial** for `|y| ≤ 0.6172`. -/
theorem sin_horner (y : BitVec 32) (hy : isFinite y = true) (hyY : |toReal y| ≤ 6172 / 10000) :
    isFinite (hornerAltVal rne y (sinCoeffs.map (litVal rne))) = true ∧
      |toReal (hornerAltVal rne y (sinCoeffs.map (litVal rne))) - ps (toReal y)| ≤
        543829 / 50000000000000 ∧ |ps (toReal y)| ≤ 1718863 / 10000000 := by
  rw [sin_coeff_bits]
  have hY : (6172 / 10000 : ℝ) ≤ 1 := by norm_num
  have h9 : |toReal (0x3638EF1D : BitVec 32) - 12119837 / 2 ^ 42| ≤ 0 := by rw [s9v]; simp
  have hB9 : |(12119837 / 2 ^ 42 : ℝ)| ≤ 12119837 / 2 ^ 42 := le_of_eq (abs_of_pos (by norm_num))
  obtain ⟨f7, s7⟩ := sincos_step y _ 0x39500D01 hy (by decide) (by decide) hyY hY h9 hB9
    (by norm_num) a7v (by norm_num) (by norm_num) (E' := 1203 / 100000000000000)
    (by rw [u_val]; norm_num)
  have b7 := step_bound (c := 13634817 / 2 ^ 36) hyY hB9 (by norm_num) (B' := 1001 / 5000000)
    (by norm_num)
  obtain ⟨f5, s5⟩ := sincos_step y _ 0x3C088889 hy f7 (by decide) hyY hY s7 b7
    (by norm_num) a5v (by norm_num) (by norm_num) (E' := 51887 / 100000000000000)
    (by rw [u_val]; norm_num)
  have b5 := step_bound (c := 8947849 / 2 ^ 30) hyY b7 (by norm_num) (B' := 84569 / 10000000)
    (by norm_num)
  obtain ⟨f3, s3⟩ := sincos_step y _ 0x3E2AAAAB hy f5 (by decide) hyY hY s5 b5
    (by norm_num) a3v (by norm_num) (by norm_num) (E' := 543829 / 50000000000000)
    (by rw [u_val]; norm_num)
  have b3 := step_bound (c := 11184811 / 2 ^ 26) hyY b5 (by norm_num) (B' := 1718863 / 10000000)
    (by norm_num)
  exact ⟨f3, s3, b3⟩

/-- **The rounding of the `cos` polynomial** for `|y| ≤ 0.6172`. -/
theorem cos_horner (y : BitVec 32) (hy : isFinite y = true) (hyY : |toReal y| ≤ 6172 / 10000) :
    isFinite (hornerAltVal rne y (cosCoeffs.map (litVal rne))) = true ∧
      |toReal (hornerAltVal rne y (cosCoeffs.map (litVal rne))) - pc (toReal y)| ≤
        3456097 / 100000000000000 ∧ |pc (toReal y)| ≤ 5262517 / 10000000 := by
  rw [cos_coeff_bits]
  have hY : (6172 / 10000 : ℝ) ≤ 1 := by norm_num
  have h10 : |toReal (0x3493F27E : BitVec 32) - 4847935 / 2 ^ 44| ≤ 0 := by rw [c10v]; simp
  have hB10 : |(4847935 / 2 ^ 44 : ℝ)| ≤ 4847935 / 2 ^ 44 := le_of_eq (abs_of_pos (by norm_num))
  obtain ⟨f8, s8⟩ := sincos_step y _ 0x37D00D01 hy (by decide) (by decide) hyY hY h10 hB10
    (by norm_num) c8v (by norm_num) (by norm_num) (E' := 3 / 2000000000000)
    (by rw [u_val]; norm_num)
  have b8 := step_bound (c := 13634817 / 2 ^ 39) hyY hB10 (by norm_num) (B' := 1 / 40000)
    (by norm_num)
  obtain ⟨f6, s6⟩ := sincos_step y _ 0x3AB60B61 hy f8 (by decide) hyY hY s8 b8
    (by norm_num) a6v (by norm_num) (by norm_num) (E' := 1711 / 20000000000000)
    (by rw [u_val]; norm_num)
  have b6 := step_bound (c := 11930465 / 2 ^ 33) hyY b8 (by norm_num) (B' := 3511 / 2500000)
    (by norm_num)
  obtain ⟨f4, s4⟩ := sincos_step y _ 0x3D2AAAAB hy f6 (by decide) hyY hY s6 b6
    (by norm_num) a4v (by norm_num) (by norm_num) (E' := 131983 / 50000000000000)
    (by rw [u_val]; norm_num)
  have b4 := step_bound (c := 11184811 / 2 ^ 28) hyY b6 (by norm_num) (B' := 85067 / 2000000)
    (by norm_num)
  obtain ⟨f2, s2⟩ := sincos_step y _ 0x3F000000 hy f4 (by decide) hyY hY s4 b4
    (by norm_num) a2v (by norm_num) (by norm_num) (E' := 3456097 / 100000000000000)
    (by rw [u_val]; norm_num)
  have b2 := step_bound (c := 1 / 2) hyY b4 (by norm_num) (B' := 5262517 / 10000000)
    (by norm_num)
  exact ⟨f2, s2, b2⟩

/-- The sums of the difference quotients of `y^i`, bounded on `|p|, |q| ≤ Y`. -/
theorem lip_terms {p q Y : ℝ} (hp : |p| ≤ Y) (hq : |q| ≤ Y) :
    |p + q| ≤ 2 * Y ∧ |p ^ 2 + p * q + q ^ 2| ≤ 3 * Y ^ 2 ∧
      |p ^ 3 + p ^ 2 * q + p * q ^ 2 + q ^ 3| ≤ 4 * Y ^ 3 ∧
      |p ^ 4 + p ^ 3 * q + p ^ 2 * q ^ 2 + p * q ^ 3 + q ^ 4| ≤ 5 * Y ^ 4 := by
  have hY : 0 ≤ Y := le_trans (abs_nonneg _) hp
  have m : ∀ i j : ℕ, |p ^ i * q ^ j| ≤ Y ^ (i + j) := fun i j => by
    rw [abs_mul, abs_pow, abs_pow, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hp i) (pow_le_pow_left₀ (abs_nonneg _) hq j)
      (by positivity) (by positivity)
  have m1 := m 1 0; have m2 := m 0 1; have m3 := m 2 0; have m4 := m 1 1; have m5 := m 0 2
  have m6 := m 3 0; have m7 := m 2 1; have m8 := m 1 2; have m9 := m 0 3
  have m10 := m 4 0; have m11 := m 3 1; have m12 := m 2 2; have m13 := m 1 3; have m14 := m 0 4
  simp only [pow_zero, mul_one, one_mul, pow_one, zero_add, add_zero, Nat.reduceAdd] at *
  refine ⟨le_trans (abs_add_le _ _) (by linarith), ?_, ?_, ?_⟩
  · have := abs_add_le (p ^ 2 + p * q) (q ^ 2); have := abs_add_le (p ^ 2) (p * q); linarith
  · have := abs_add_le (p ^ 3 + p ^ 2 * q + p * q ^ 2) (q ^ 3)
    have := abs_add_le (p ^ 3 + p ^ 2 * q) (p * q ^ 2); have := abs_add_le (p ^ 3) (p ^ 2 * q); linarith
  · have := abs_add_le (p ^ 4 + p ^ 3 * q + p ^ 2 * q ^ 2 + p * q ^ 3) (q ^ 4)
    have := abs_add_le (p ^ 4 + p ^ 3 * q + p ^ 2 * q ^ 2) (p * q ^ 3)
    have := abs_add_le (p ^ 4 + p ^ 3 * q) (p ^ 2 * q ^ 2); have := abs_add_le (p ^ 4) (p ^ 3 * q)
    linarith

/-- `y·ps(y)` is Lipschitz with constant `0.1772` on `[-0.6172, 0.6172]`. -/
theorem ps_lip {p q : ℝ} (hp : |p| ≤ 6172 / 10000) (hq : |q| ≤ 6172 / 10000) :
    |p * ps p - q * ps q| ≤ 1772 / 10000 * |p - q| := by
  obtain ⟨l1, l2, l3, -⟩ := lip_terms hp hq
  have e : p * ps p - q * ps q = (p - q) * (11184811 / 2 ^ 26 - 8947849 / 2 ^ 30 * (p + q) +
      13634817 / 2 ^ 36 * (p ^ 2 + p * q + q ^ 2) -
      12119837 / 2 ^ 42 * (p ^ 3 + p ^ 2 * q + p * q ^ 2 + q ^ 3)) := by unfold ps; ring
  rw [e, abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [abs_le] at l1 l2 l3 ⊢
  constructor <;> nlinarith

/-- `y·pc(y)` is Lipschitz with constant `0.5531` on `[-0.6172, 0.6172]`. -/
theorem pc_lip {p q : ℝ} (hp : |p| ≤ 6172 / 10000) (hq : |q| ≤ 6172 / 10000) :
    |p * pc p - q * pc q| ≤ 5531 / 10000 * |p - q| := by
  obtain ⟨l1, l2, l3, l4⟩ := lip_terms hp hq
  have e : p * pc p - q * pc q = (p - q) * (1 / 2 - 11184811 / 2 ^ 28 * (p + q) +
      11930465 / 2 ^ 33 * (p ^ 2 + p * q + q ^ 2) -
      13634817 / 2 ^ 39 * (p ^ 3 + p ^ 2 * q + p * q ^ 2 + q ^ 3) +
      4847935 / 2 ^ 44 * (p ^ 4 + p ^ 3 * q + p ^ 2 * q ^ 2 + p * q ^ 3 + q ^ 4)) := by
    unfold pc; ring
  rw [e, abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [abs_le] at l1 l2 l3 l4 ⊢
  constructor <;> nlinarith

/-- `r²` rounded: finite, within `u·r² + 2^-150` of `r²`, and at most `0.6172`. -/
theorem square (r : BitVec 32) (hr : isFinite r = true) (hR : |toReal r| ≤ 7856 / 10000) :
    isFinite (mul r r) = true ∧ |toReal (mul r r) - toReal r ^ 2| ≤ u * toReal r ^ 2 + 1 / 2 ^ 150 ∧
      |toReal (mul r r)| ≤ 6172 / 10000 := by
  have hthr : (300 : ℝ) < overflowThreshold := by unfold overflowThreshold; norm_num
  have h2 : toReal r ^ 2 ≤ 61717 / 100000 := by
    rw [← sq_abs, sq]
    have := mul_le_mul hR hR (abs_nonneg _) (by norm_num); linarith
  have hrr : |toReal r * toReal r| = toReal r ^ 2 := by rw [← sq, abs_of_nonneg (sq_nonneg _)]
  obtain ⟨hf, hm⟩ := mul_err r r hr hr (by rw [hrr]; linarith)
  have e := hm.abs_sub_le
  rw [hrr, ← sq] at e
  refine ⟨hf, e, ?_⟩
  have := abs_sub_abs_le_abs_sub (toReal (mul r r)) (toReal r ^ 2)
  rw [abs_of_nonneg (sq_nonneg (toReal r))] at this
  have : u * toReal r ^ 2 ≤ 1 / 1000 * 1 := mul_le_mul u_lt.le (by linarith) (sq_nonneg _) (by norm_num)
  have : (1 : ℝ) / 2 ^ 150 ≤ 1 / 10 ^ 40 := by norm_num
  have hu : u * toReal r ^ 2 ≤ 1 / 2 ^ 24 * (61717 / 100000) := by
    rw [u_val]; exact mul_le_mul_of_nonneg_left h2 (by norm_num)
  linarith

theorem sVal_eq (r : BitVec 32) : sVal rne r = sub r (mul r (mul (mul r r)
    (hornerAltVal rne (mul r r) (sinCoeffs.map (litVal rne))))) := rfl

theorem cVal_eq (r : BitVec 32) : cVal rne r = sub 0x3F800000 (mul (mul r r)
    (hornerAltVal rne (mul r r) (cosCoeffs.map (litVal rne)))) := by
  have h : rne.ofDecimal 10 1 = (0x3F800000 : BitVec 32) := one_bits
  unfold cVal
  rw [h]
  rfl

/-- `|c - z·Q| ≤ |c| + Y·B` for `|z| ≤ Y` and `|Q| ≤ B`. -/
theorem abs_sub_mul_le {c z Q Y B : ℝ} (hz : |z| ≤ Y) (hQ : |Q| ≤ B) :
    |c - z * Q| ≤ |c| + Y * B := by
  have : |z * Q| ≤ Y * B := by
    rw [abs_mul]; exact mul_le_mul hz hQ (abs_nonneg _) (le_trans (abs_nonneg _) hz)
  linarith [abs_sub c (z * Q)]

set_option maxHeartbeats 1000000 in
/-- **The `sin` polynomial against `sin`**: for a finite `r` with `|r| ≤ 0.7856`,
`s = r - r·(r²·ps)` is finite and within `1.6·u·|sin r|` of `sin r`. Below `|r| = 2^-100` the
products round to zero and `s = r`. -/
theorem sinPoly (r : BitVec 32) (hr : isFinite r = true) (hR : |toReal r| ≤ 7856 / 10000) :
    isFinite (sVal rne r) = true ∧
      |toReal (sVal rne r) - Real.sin (toReal r)| ≤ 16 / 10 * u * |Real.sin (toReal r)| := by
  have hthr : (300 : ℝ) < overflowThreshold := by unfold overflowThreshold; norm_num
  obtain ⟨hyf, hyE, hyB⟩ := square r hr hR
  obtain ⟨hsf, hsE, hPB⟩ := sin_horner _ hyf hyB
  have htb := trig_bounds (toReal r) hR
  have hts := (taylor_small (toReal r) hR).1
  rw [sVal_eq]
  generalize hornerAltVal rne (mul r r) (sinCoeffs.map (litVal rne)) = hs at hsf hsE hPB ⊢
  generalize mul r r = y at hyf hyE hyB hsE hPB ⊢
  generalize hRd : toReal r = R at hR hyE htb hts ⊢
  have ha := abs_nonneg R
  have hR2 : R ^ 2 = |R| ^ 2 := (sq_abs R).symm
  rw [hR2] at hyE
  generalize haD : |R| = a at ha hR hyE htb hts hR2
  have ha2 : a ^ 2 ≤ 61717 / 100000 := by
    rw [sq]; have := mul_le_mul hR hR ha (by norm_num); linarith
  have ha3 : a ^ 3 ≤ 61717 / 100000 * a := by
    rw [pow_succ]; exact mul_le_mul_of_nonneg_right ha2 ha
  have hu := u_val
  have hYv : |toReal y| ≤ a ^ 2 * (1 + u) + 1 / 2 ^ 150 := by
    have := abs_sub_abs_le_abs_sub (toReal y) (a ^ 2)
    rw [abs_of_nonneg (sq_nonneg a)] at this; linarith
  have hYv0 : 0 ≤ a ^ 2 * (1 + u) + 1 / 2 ^ 150 := by linarith [abs_nonneg (toReal y)]
  have hH : |toReal hs| ≤ 1718863 / 10000000 + 543829 / 50000000000000 := by
    have := abs_sub_abs_le_abs_sub (toReal hs) (ps (toReal y)); linarith
  -- The three remaining operations, rounded; then only real numbers.
  have hYH : |toReal y * toReal hs| ≤ 1 / 5 := by
    rw [abs_mul]
    have := mul_le_mul hyB hH (abs_nonneg _) (by norm_num); linarith
  obtain ⟨hwf, hw⟩ := mul_err y hs hyf hsf (by linarith)
  have ew := hw.abs_sub_le
  have hW1 : |toReal (mul y hs)| ≤ 1 / 2 := by
    have := abs_sub_abs_le_abs_sub (toReal (mul y hs)) (toReal y * toReal hs)
    have : u * |toReal y * toReal hs| ≤ 1 / 1000 * 1 :=
      mul_le_mul u_lt.le (by linarith) (abs_nonneg _) (by norm_num)
    have : (1 : ℝ) / 2 ^ 150 ≤ 1 / 1000 := by norm_num
    linarith
  have hRW : |toReal r * toReal (mul y hs)| ≤ 1 / 2 := by
    rw [abs_mul, hRd, haD]
    have := mul_le_mul hR hW1 (abs_nonneg _) (by norm_num); linarith
  obtain ⟨httf, htt⟩ := mul_err r (mul y hs) hr hwf (by linarith)
  have ett := htt.abs_sub_le
  have hTT : |toReal (mul r (mul y hs))| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (toReal (mul r (mul y hs))) (toReal r * toReal (mul y hs))
    have : u * |toReal r * toReal (mul y hs)| ≤ 1 / 1000 * 1 :=
      mul_le_mul u_lt.le (by linarith) (abs_nonneg _) (by norm_num)
    have : (1 : ℝ) / 2 ^ 150 ≤ 1 / 1000 := by norm_num
    linarith
  obtain ⟨hsf', hs'⟩ := sub_rel' r (mul r (mul y hs)) hr httf (by
    have := abs_sub (toReal r) (toReal (mul r (mul y hs)))
    rw [hRd] at this ⊢; rw [haD] at this; linarith)
  refine ⟨hsf', ?_⟩
  have hlip := ps_lip hyB (show |a ^ 2| ≤ 6172 / 10000 by
    rw [abs_of_nonneg (sq_nonneg _)]; linarith)
  rw [hRd] at hRW ett hs'
  have gY := toReal_eq_zero y
  have gW := toReal_eq_zero (mul y hs)
  have gT := toReal_eq_zero (mul r (mul y hs))
  generalize toReal (sub r (mul r (mul y hs))) = S at hs' ⊢
  generalize toReal (mul r (mul y hs)) = TT at ett hs' hTT gT
  generalize toReal (mul y hs) = W at ew ett hRW hW1 gW
  generalize toReal hs = H at hsE hH hYH ew
  generalize toReal y = Yv at hyB hsE hPB hyE hYv hYv0 hYH ew hlip gY
  clear hsf' httf hwf hsf hyf hr hw htt
  -- `w` against `G(r²) = r²·ps(r²)`: `|w - G| ≤ 0.532·u·a² + 1.18·2^-150`.
  have h1 : |Yv * H| ≤ (a ^ 2 * (1 + u) + 1 / 2 ^ 150) *
      (1718863 / 10000000 + 543829 / 50000000000000) := by
    rw [abs_mul]; exact mul_le_mul hYv hH (abs_nonneg _) hYv0
  have h2 : |Yv * (H - ps Yv)| ≤ (a ^ 2 * (1 + u) + 1 / 2 ^ 150) * (543829 / 50000000000000) := by
    rw [abs_mul]; exact mul_le_mul hYv hsE (abs_nonneg _) hYv0
  have h3 := mul_le_mul_of_nonneg_left h1 u_pos.le
  have h4 := mul_le_mul_of_nonneg_left hyE (by norm_num : (0 : ℝ) ≤ 1772 / 10000)
  have hWG : |W - a ^ 2 * ps (a ^ 2)| ≤ a ^ 2 * (532 / 1000 * u) + 1 / 2 ^ 150 * (118 / 100) := by
    calc |W - a ^ 2 * ps (a ^ 2)| = |(W - Yv * H) + Yv * (H - ps Yv) +
          (Yv * ps Yv - a ^ 2 * ps (a ^ 2))| := by ring_nf
      _ ≤ |W - Yv * H| + |Yv * (H - ps Yv)| + |Yv * ps Yv - a ^ 2 * ps (a ^ 2)| :=
        le_trans (abs_add_le _ _) (add_le_add_left (abs_add_le _ _) _)
      _ ≤ _ := by rw [hu] at h2 h3 h4 ew ⊢; ring_nf at h2 h3 h4 ew hlip ⊢; linarith [sq_nonneg a]
  have hz : |a ^ 2| ≤ 6172 / 10000 := by rw [abs_of_nonneg (sq_nonneg _)]; linarith
  have hG : |a ^ 2 * ps (a ^ 2)| ≤ a ^ 2 * (1718863 / 10000000) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    have b9 : |(12119837 / 2 ^ 42 : ℝ)| ≤ 12119837 / 2 ^ 42 := le_of_eq (abs_of_pos (by norm_num))
    have b7 := step_bound (c := 13634817 / 2 ^ 36) hz b9 (by norm_num) (B' := 1001 / 5000000)
      (by norm_num)
    have b5 := step_bound (c := 8947849 / 2 ^ 30) hz b7 (by norm_num) (B' := 84569 / 10000000)
      (by norm_num)
    have b3 := step_bound (c := 11184811 / 2 ^ 26) hz b5 (by norm_num) (B' := 1718863 / 10000000)
      (by norm_num)
    exact mul_le_mul_of_nonneg_left b3 (sq_nonneg _)
  have hW : |W| ≤ a ^ 2 * (1718863 / 10000000 + 532 / 1000 * u) + 1 / 2 ^ 150 * (118 / 100) := by
    have := abs_sub_abs_le_abs_sub W (a ^ 2 * ps (a ^ 2)); linarith
  -- `tt = r·w` against `r·G(r²)`: in both regimes, `|tt - r·G| ≤ 0.704·u·a³ + 2.5·2^-50·a`.
  have hD : |TT - R * (a ^ 2 * ps (a ^ 2))| ≤ a ^ 3 * (704 / 1000 * u) + a * (25 / 10 / 2 ^ 50) := by
    by_cases hreg : 1 / 2 ^ 100 ≤ a
    · have hη : (1 : ℝ) / 2 ^ 150 ≤ a * (1 / 2 ^ 50) := by
        calc (1 : ℝ) / 2 ^ 150 = 1 / 2 ^ 100 * (1 / 2 ^ 50) := by norm_num
          _ ≤ a * (1 / 2 ^ 50) := mul_le_mul_of_nonneg_right hreg (by norm_num)
      have e1 : |R * W| ≤ a * (a ^ 2 * (1718863 / 10000000 + 532 / 1000 * u) +
          1 / 2 ^ 150 * (118 / 100)) := by
        rw [abs_mul, haD]; exact mul_le_mul_of_nonneg_left hW ha
      have e2 : |R * (W - a ^ 2 * ps (a ^ 2))| ≤ a * (a ^ 2 * (532 / 1000 * u) +
          1 / 2 ^ 150 * (118 / 100)) := by
        rw [abs_mul, haD]; exact mul_le_mul_of_nonneg_left hWG ha
      have e3 := mul_le_mul_of_nonneg_left e1 u_pos.le
      calc |TT - R * (a ^ 2 * ps (a ^ 2))| = |(TT - R * W) + R * (W - a ^ 2 * ps (a ^ 2))| := by
            ring_nf
        _ ≤ |TT - R * W| + |R * (W - a ^ 2 * ps (a ^ 2))| := abs_add_le _ _
        _ ≤ _ := by
          rw [hu] at e2 e3 ett ⊢; ring_nf at e2 e3 ett hη ⊢
          have : 0 ≤ a ^ 3 := pow_nonneg ha 3
          linarith
    · -- `a < 2^-100`: `y`, `w` and `tt` are zero.
      have hlt : a < 1 / 2 ^ 100 := lt_of_not_ge hreg
      have ha2' : a ^ 2 ≤ 1 / 2 ^ 200 := by
        rw [sq]; have := mul_le_mul hlt.le hlt.le ha (by norm_num); norm_num at this ⊢; linarith
      have hy0 : Yv = 0 := gY (by rw [hu] at hYv; ring_nf at hYv ha2' ⊢; linarith [sq_nonneg a])
      have hw0 : W = 0 := gW (by
        simp only [hy0, zero_mul, sub_zero, abs_zero, mul_zero, zero_add] at ew
        have : (1 : ℝ) / 2 ^ 150 < 1 / 2 ^ 149 := by norm_num
        linarith)
      have htt0 : TT = 0 := gT (by
        simp only [hw0, mul_zero, sub_zero, abs_zero, zero_add] at ett
        have : (1 : ℝ) / 2 ^ 150 < 1 / 2 ^ 149 := by norm_num
        linarith)
      rw [htt0, zero_sub, abs_neg, abs_mul, haD]
      have : a * |a ^ 2 * ps (a ^ 2)| ≤ a * (a ^ 2 * (1718863 / 10000000)) :=
        mul_le_mul_of_nonneg_left hG ha
      have : a * (a ^ 2 * (1718863 / 10000000)) ≤ a * (25 / 10 / 2 ^ 50) :=
        mul_le_mul_of_nonneg_left (by linarith) ha
      have : 0 ≤ a ^ 3 * (704 / 1000 * u) := mul_nonneg (pow_nonneg ha 3) (by linarith [u_pos])
      linarith
  -- The coefficients and the Taylor remainder.
  have hT : |R - R * (a ^ 2 * ps (a ^ 2)) - sinT R| ≤ a ^ 3 * (89 / 1000 * u) := by
    have e : R - R * (a ^ 2 * ps (a ^ 2)) - sinT R = R * a ^ 2 * ((1 / 6 - 11184811 / 2 ^ 26) -
        a ^ 2 * ((1 / 120 - 8947849 / 2 ^ 30) - a ^ 2 * ((1 / 5040 - 13634817 / 2 ^ 36) -
        a ^ 2 * (1 / 362880 - 12119837 / 2 ^ 42)))) := by
      unfold ps sinT; rw [← hR2]; ring
    have hz0 := sq_nonneg a
    have hX : |(1 / 6 - 11184811 / 2 ^ 26) - a ^ 2 * ((1 / 120 - 8947849 / 2 ^ 30) -
        a ^ 2 * ((1 / 5040 - 13634817 / 2 ^ 36) - a ^ 2 * (1 / 362880 - 12119837 / 2 ^ 42)))| ≤
        89 / 1000 * u := by
      have hz' : |a ^ 2| ≤ 6172 / 10000 := hz
      have q3 : |(1 / 362880 - 12119837 / 2 ^ 42 : ℝ)| ≤ 1 / 10 ^ 13 := by
        rw [abs_le]; constructor <;> norm_num
      have q2 := abs_sub_mul_le (c := 1 / 5040 - 13634817 / 2 ^ 36) hz' q3
      have q1 := abs_sub_mul_le (c := 1 / 120 - 8947849 / 2 ^ 30) hz' q2
      have q0 := abs_sub_mul_le (c := 1 / 6 - 11184811 / 2 ^ 26) hz' q1
      refine le_trans q0 ?_
      rw [hu, abs_of_neg (by norm_num), abs_of_neg (by norm_num), abs_of_neg (by norm_num)]
      norm_num
    calc |R - R * (a ^ 2 * ps (a ^ 2)) - sinT R| = a * a ^ 2 * |(1 / 6 - 11184811 / 2 ^ 26) -
          a ^ 2 * ((1 / 120 - 8947849 / 2 ^ 30) - a ^ 2 * ((1 / 5040 - 13634817 / 2 ^ 36) -
          a ^ 2 * (1 / 362880 - 12119837 / 2 ^ 42)))| := by
          rw [e, abs_mul, abs_mul, haD, abs_of_nonneg hz0]
      _ ≤ a * a ^ 2 * (89 / 1000 * u) := mul_le_mul_of_nonneg_left hX (by positivity)
      _ = a ^ 3 * (89 / 1000 * u) := by ring
  -- The last difference, rounded relative to its value.
  have hE : |R - TT - Real.sin R| ≤ a ^ 3 * (704 / 1000 * u) + a * (25 / 10 / 2 ^ 50) +
      a ^ 3 * (89 / 1000 * u) + a * (25 / 10 ^ 10) := by
    calc |R - TT - Real.sin R| = |-(TT - R * (a ^ 2 * ps (a ^ 2))) +
          (R - R * (a ^ 2 * ps (a ^ 2)) - sinT R) - (Real.sin R - sinT R)| := by ring_nf
      _ ≤ |TT - R * (a ^ 2 * ps (a ^ 2))| + |R - R * (a ^ 2 * ps (a ^ 2)) - sinT R| +
          |Real.sin R - sinT R| := by
        refine le_trans (abs_sub _ _) (add_le_add_left (le_trans (abs_add_le _ _) ?_) _)
        rw [abs_neg]
      _ ≤ _ := add_le_add (add_le_add hD hT) hts
  have hsin := htb.1
  have hEa : a ^ 3 * (704 / 1000 * u) + a * (25 / 10 / 2 ^ 50) + a ^ 3 * (89 / 1000 * u) +
      a * (25 / 10 ^ 10) ≤ a * (5320 / 10000 * u) := by
    have h3 := mul_le_mul_of_nonneg_right ha3 (add_nonneg (mul_nonneg (by norm_num) u_pos.le)
      (mul_nonneg (by norm_num) u_pos.le) : (0 : ℝ) ≤ 704 / 1000 * u + 89 / 1000 * u)
    have : (0 : ℝ) ≤ a := ha
    rw [hu] at h3 ⊢; linarith
  have hRT : |R - TT| ≤ |Real.sin R| + (a * (5320 / 10000 * u)) := by
    have := abs_sub_abs_le_abs_sub (R - TT) (Real.sin R); linarith
  have h5 : a * (5320 / 10000 * u) ≤ |Real.sin R| * (5320 / 8971 * u) := by
    have := mul_le_mul_of_nonneg_right hsin (mul_nonneg (by norm_num) u_pos.le :
      (0 : ℝ) ≤ 5320 / 8971 * u)
    rw [hu] at this ⊢; linarith
  have h6 := mul_le_mul_of_nonneg_left hRT u_pos.le
  calc |S - Real.sin R| = |(S - (R - TT)) + (R - TT - Real.sin R)| := by ring_nf
    _ ≤ |S - (R - TT)| + |R - TT - Real.sin R| := abs_add_le _ _
    _ ≤ 16 / 10 * u * |Real.sin R| := by
      have h7 := le_trans hE hEa
      rw [hu] at hs' h5 h6 h7 ⊢
      linarith [abs_nonneg (Real.sin R)]

set_option maxHeartbeats 1000000 in
/-- **The `cos` polynomial against `cos`**: for a finite `r` with `|r| ≤ 0.7856`,
`c = 1 - r²·pc` is finite and within `2.53·u·cos r` of `cos r`. -/
theorem cosPoly (r : BitVec 32) (hr : isFinite r = true) (hR : |toReal r| ≤ 7856 / 10000) :
    isFinite (cVal rne r) = true ∧
      |toReal (cVal rne r) - Real.cos (toReal r)| ≤ 253 / 100 * u * Real.cos (toReal r) := by
  have hthr : (300 : ℝ) < overflowThreshold := by unfold overflowThreshold; norm_num
  obtain ⟨hyf, hyE, hyB⟩ := square r hr hR
  obtain ⟨hcf, hcE, hQB⟩ := cos_horner _ hyf hyB
  have htb := trig_bounds (toReal r) hR
  have htc := (taylor_small (toReal r) hR).2
  rw [cVal_eq]
  generalize hornerAltVal rne (mul r r) (cosCoeffs.map (litVal rne)) = hc at hcf hcE hQB ⊢
  generalize mul r r = y at hyf hyE hyB hcE hQB ⊢
  have hu := u_val
  have hH : |toReal hc| ≤ 5262517 / 10000000 + 3456097 / 100000000000000 := by
    have := abs_sub_abs_le_abs_sub (toReal hc) (pc (toReal y)); linarith
  have hYH : |toReal y * toReal hc| ≤ 6172 / 10000 * (5262517 / 10000000 + 3456097 / 100000000000000) := by
    rw [abs_mul]; exact mul_le_mul hyB hH (abs_nonneg _) (by norm_num)
  obtain ⟨hwf, hw⟩ := mul_err y hc hyf hcf (by linarith)
  have ew := hw.abs_sub_le
  have hW1 : |toReal (mul y hc)| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (toReal (mul y hc)) (toReal y * toReal hc)
    have : u * |toReal y * toReal hc| ≤ 1 / 1000 * 1 :=
      mul_le_mul u_lt.le (by linarith) (abs_nonneg _) (by norm_num)
    have : (1 : ℝ) / 2 ^ 150 ≤ 1 / 1000 := by norm_num
    linarith
  obtain ⟨hsf', hs'⟩ := sub_rel' 0x3F800000 (mul y hc) (by decide) hwf (by
    rw [a0v]; have := abs_sub (1 : ℝ) (toReal (mul y hc)); norm_num at this; linarith)
  refine ⟨hsf', ?_⟩
  rw [a0v] at hs'
  have hlip := pc_lip hyB (show |toReal r ^ 2| ≤ 6172 / 10000 by
    rw [abs_of_nonneg (sq_nonneg _)]
    rw [← sq_abs, sq]; have := mul_le_mul hR hR (abs_nonneg _) (by norm_num); linarith)
  have hR2 : toReal r ^ 2 ≤ 61717 / 100000 := by
    rw [← sq_abs, sq]; have := mul_le_mul hR hR (abs_nonneg _) (by norm_num); linarith
  generalize toReal (sub 0x3F800000 (mul y hc)) = S at hs' ⊢
  generalize toReal (mul y hc) = W at ew hs' hW1
  generalize toReal hc = H at hcE hH hYH ew
  generalize toReal y = Yv at hyB hcE hQB hyE hYH ew hlip
  generalize toReal r = R at hR hyE htb htc hlip hR2 ⊢
  clear hsf' hwf hcf hyf hr hw
  -- `w` against `H(r²) = r²·pc(r²)`: `|w - H| ≤ 1.0241·u`.
  have h1 : |Yv * (H - pc Yv)| ≤ 6172 / 10000 * (3456097 / 100000000000000) := by
    rw [abs_mul]; exact mul_le_mul hyB hcE (abs_nonneg _) (by norm_num)
  have h3 := mul_le_mul_of_nonneg_left hYH u_pos.le
  have h4 := mul_le_mul_of_nonneg_left hyE (by norm_num : (0 : ℝ) ≤ 5531 / 10000)
  have h5 : u * R ^ 2 ≤ u * (61717 / 100000) := mul_le_mul_of_nonneg_left hR2 u_pos.le
  have hWG : |W - R ^ 2 * pc (R ^ 2)| ≤ 10242 / 10000 * u := by
    calc |W - R ^ 2 * pc (R ^ 2)| = |(W - Yv * H) + Yv * (H - pc Yv) +
          (Yv * pc Yv - R ^ 2 * pc (R ^ 2))| := by ring_nf
      _ ≤ |W - Yv * H| + |Yv * (H - pc Yv)| + |Yv * pc Yv - R ^ 2 * pc (R ^ 2)| :=
        le_trans (abs_add_le _ _) (add_le_add_left (abs_add_le _ _) _)
      _ ≤ _ := by rw [hu] at h3 h4 h5 ew ⊢; linarith
  -- The coefficients: `|1 - H(r²) - cosT r| ≤ 1.3·10^-9`.
  have hz : |R ^ 2| ≤ 6172 / 10000 := by rw [abs_of_nonneg (sq_nonneg _)]; linarith
  have hX : |(11184811 / 2 ^ 28 - 1 / 24) - R ^ 2 * ((11930465 / 2 ^ 33 - 1 / 720) -
      R ^ 2 * ((13634817 / 2 ^ 39 - 1 / 40320) - R ^ 2 * (4847935 / 2 ^ 44 - 1 / 3628800)))| ≤
      13 / 10 ^ 10 := by
    have q3 : |(4847935 / 2 ^ 44 - 1 / 3628800 : ℝ)| ≤ 1 / 10 ^ 14 := by
      rw [abs_le]; constructor <;> norm_num
    have q2 := abs_sub_mul_le (c := 13634817 / 2 ^ 39 - 1 / 40320) hz q3
    have q1 := abs_sub_mul_le (c := 11930465 / 2 ^ 33 - 1 / 720) hz q2
    have q0 := abs_sub_mul_le (c := 11184811 / 2 ^ 28 - 1 / 24) hz q1
    refine le_trans q0 ?_
    rw [abs_of_pos (by norm_num), abs_of_pos (by norm_num), abs_of_pos (by norm_num)]
    norm_num
  have hT : |1 - R ^ 2 * pc (R ^ 2) - cosT R| ≤ 13 / 10 ^ 10 := by
    have e : 1 - R ^ 2 * pc (R ^ 2) - cosT R = (R ^ 2) ^ 2 * ((11184811 / 2 ^ 28 - 1 / 24) -
        R ^ 2 * ((11930465 / 2 ^ 33 - 1 / 720) - R ^ 2 * ((13634817 / 2 ^ 39 - 1 / 40320) -
        R ^ 2 * (4847935 / 2 ^ 44 - 1 / 3628800)))) := by
      unfold pc cosT; ring
    rw [e, abs_mul, abs_of_nonneg (by positivity)]
    have hR4 : (R ^ 2) ^ 2 ≤ 1 := by
      rw [sq]; have := mul_le_mul hR2 hR2 (sq_nonneg _) (by norm_num); linarith
    have := mul_le_mul hR4 hX (abs_nonneg _) (by norm_num)
    linarith
  have hE : |1 - W - Real.cos R| ≤ 10242 / 10000 * u + 34 / 10 ^ 10 := by
    calc |1 - W - Real.cos R| = |-(W - R ^ 2 * pc (R ^ 2)) + (1 - R ^ 2 * pc (R ^ 2) - cosT R) -
          (Real.cos R - cosT R)| := by ring_nf
      _ ≤ |W - R ^ 2 * pc (R ^ 2)| + |1 - R ^ 2 * pc (R ^ 2) - cosT R| + |Real.cos R - cosT R| := by
        refine le_trans (abs_sub _ _) (add_le_add_left (le_trans (abs_add_le _ _) ?_) _)
        rw [abs_neg]
      _ ≤ _ := by linarith
  have hc := htb.2.1
  have hEc : 10242 / 10000 * u + 34 / 10 ^ 10 ≤ Real.cos R * (15300 / 10000 * u) := by
    have := mul_le_mul_of_nonneg_right hc (mul_nonneg (by norm_num) u_pos.le :
      (0 : ℝ) ≤ 15300 / 10000 * u)
    rw [hu] at this ⊢; linarith
  have h1W : |1 - W| ≤ Real.cos R + Real.cos R * (15300 / 10000 * u) := by
    have := abs_sub_abs_le_abs_sub (1 - W) (Real.cos R)
    rw [abs_of_pos (by linarith : (0 : ℝ) < Real.cos R)] at this; linarith
  have h6 := mul_le_mul_of_nonneg_left h1W u_pos.le
  have hcu : u * (Real.cos R * (15300 / 10000 * u)) ≤ Real.cos R * (1 / 10000 * u) := by
    rw [hu]; have : (0 : ℝ) ≤ Real.cos R := by linarith
    nlinarith
  calc |S - Real.cos R| = |(S - (1 - W)) + (1 - W - Real.cos R)| := by ring_nf
    _ ≤ |S - (1 - W)| + |1 - W - Real.cos R| := abs_add_le _ _
    _ ≤ 253 / 100 * u * Real.cos R := by
      have h7 := le_trans hE hEc
      rw [hu] at hs' h6 h7 hcu ⊢
      linarith

/-! ## From `r` back to `ρ`, and the quadrant -/

/-- `|sin a - sin b| ≤ |a - b|`. -/
theorem sin_lip (a b : ℝ) : |Real.sin a - Real.sin b| ≤ |a - b| := by
  rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 := Real.abs_sin_le_abs (x := (a - b) / 2)
  have h2 := Real.abs_cos_le_one ((a + b) / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
  have := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  linarith

set_option maxHeartbeats 1000000 in
/-- **Back to `ρ`**: if `r` is within `2.0001·u·|ρ|` of `ρ`, `|ρ| ≤ 0.7855`, then `s` and `c` are
within `4.2·u` of `sin ρ` and `cos ρ`, relative. -/
theorem transfer (r : BitVec 32) (hr : isFinite r = true) (ρ : ℝ) (hρ : |ρ| ≤ 7855 / 10000)
    (hrρ : |toReal r - ρ| ≤ 20001 / 10000 * u * |ρ|) :
    isFinite (sVal rne r) = true ∧ isFinite (cVal rne r) = true ∧
      |toReal (sVal rne r) - Real.sin ρ| ≤ 42 / 10 * u * |Real.sin ρ| ∧
      |toReal (cVal rne r) - Real.cos ρ| ≤ 42 / 10 * u * Real.cos ρ := by
  have hu := u_val
  have hd : |toReal r - ρ| ≤ 1 / 10 ^ 6 := by
    have : 20001 / 10000 * u * |ρ| ≤ 20001 / 10000 * u * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) (by rw [hu]; norm_num)
    rw [hu] at this hrρ; linarith
  have hR : |toReal r| ≤ 7856 / 10000 := by
    have := abs_sub_abs_le_abs_sub (toReal r) ρ; linarith
  obtain ⟨hsf, hs⟩ := sinPoly r hr hR
  obtain ⟨hcf, hc⟩ := cosPoly r hr hR
  obtain ⟨tb1, tb2, tb3⟩ := trig_bounds ρ (by linarith)
  refine ⟨hsf, hcf, ?_, ?_⟩
  all_goals generalize toReal (sVal rne r) = S at hs ⊢
  all_goals generalize toReal (cVal rne r) = C at hc ⊢
  all_goals generalize toReal r = R at hrρ hd hs hc ⊢
  · -- `|R - ρ| ≤ 2.2296·u·|sin ρ|`.
    have hd' : |R - ρ| ≤ 22296 / 10000 * u * |Real.sin ρ| := by
      have := mul_le_mul_of_nonneg_left tb1 (by rw [hu]; norm_num : (0 : ℝ) ≤ 22296 / 10000 * u)
      rw [hu] at this hrρ ⊢; nlinarith [abs_nonneg ρ]
    have hl := sin_lip R ρ
    have hsR : |Real.sin R| ≤ |Real.sin ρ| + 22296 / 10000 * u * |Real.sin ρ| := by
      have := abs_sub_abs_le_abs_sub (Real.sin R) (Real.sin ρ); linarith
    have h1 := mul_le_mul_of_nonneg_left hsR (by rw [hu]; norm_num : (0 : ℝ) ≤ 16 / 10 * u)
    calc |S - Real.sin ρ| = |(S - Real.sin R) + (Real.sin R - Real.sin ρ)| := by ring_nf
      _ ≤ |S - Real.sin R| + |Real.sin R - Real.sin ρ| := abs_add_le _ _
      _ ≤ _ := by rw [hu] at hs hd' h1 ⊢; nlinarith [abs_nonneg (Real.sin ρ)]
  · -- `|cos R - cos ρ| ≤ (|sin ρ| + |R - ρ|/2)·|R - ρ| ≤ 1.6001·u·cos ρ`.
    have hcc : |Real.cos R - Real.cos ρ| ≤ (|Real.sin ρ| + |R - ρ| / 2) * |R - ρ| := by
      rw [Real.cos_sub_cos, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 : |Real.sin ((R + ρ) / 2)| ≤ |Real.sin ρ| + |R - ρ| / 2 := by
        have := sin_lip ((R + ρ) / 2) ρ
        have e : (R + ρ) / 2 - ρ = (R - ρ) / 2 := by ring
        rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
        have := abs_sub_abs_le_abs_sub (Real.sin ((R + ρ) / 2)) (Real.sin ρ); linarith
      have h2 := Real.abs_sin_le_abs (x := (R - ρ) / 2)
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
      have := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      linarith
    have hk : |Real.sin ρ| * |R - ρ| ≤ 16001 / 10000 * u * Real.cos ρ := by
      have h1 := mul_le_mul_of_nonneg_left hrρ (abs_nonneg (Real.sin ρ))
      have h2 := mul_le_mul_of_nonneg_left tb3 (by rw [hu]; norm_num : (0 : ℝ) ≤ 20001 / 10000 * u)
      rw [hu] at h1 h2 ⊢; nlinarith [abs_nonneg ρ, abs_nonneg (Real.sin ρ)]
    have hsq : |R - ρ| / 2 * |R - ρ| ≤ 1 / 10000 * u * Real.cos ρ := by
      have h1 : |R - ρ| / 2 * |R - ρ| ≤ 1 / 10 ^ 6 / 2 * |R - ρ| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      have h2 : |R - ρ| ≤ 20001 / 10000 * u * (7855 / 10000) :=
        le_trans hrρ (mul_le_mul_of_nonneg_left hρ (by rw [hu]; norm_num))
      rw [hu] at h2 ⊢; nlinarith
    have hcR : Real.cos R ≤ Real.cos ρ + 16002 / 10000 * u * Real.cos ρ := by
      have := (abs_le.1 hcc).2
      have := le_abs_self (Real.cos R - Real.cos ρ)
      nlinarith [abs_nonneg (R - ρ), abs_nonneg (Real.sin ρ)]
    have h1 := mul_le_mul_of_nonneg_left hcR (by rw [hu]; norm_num : (0 : ℝ) ≤ 253 / 100 * u)
    calc |C - Real.cos ρ| = |(C - Real.cos R) + (Real.cos R - Real.cos ρ)| := by ring_nf
      _ ≤ |C - Real.cos R| + |Real.cos R - Real.cos ρ| := abs_add_le _ _
      _ ≤ _ := by
        have : |Real.cos R - Real.cos ρ| ≤ 16002 / 10000 * u * Real.cos ρ := by nlinarith
        rw [hu] at hc h1 this ⊢; nlinarith [tb2]

/-- The choice by the quadrant, for each `kᵢ` (decided by the kernel): `q = kᵢ mod 4`. -/
theorem sel_ki (a b c d : BitVec 32) :
    sel rne (qVal rne (ofRat false (2 * 2 ^ 149) 1)) a b c d = c ∧
    sel rne (qVal rne (ofRat false (3 * 2 ^ 149) 1)) a b c d = d ∧
    sel rne (qVal rne (ofRat false (4 * 2 ^ 149) 1)) a b c d = a ∧
    sel rne (qVal rne (ofRat false (5 * 2 ^ 149) 1)) a b c d = b ∧
    sel rne (qVal rne (ofRat false (6 * 2 ^ 149) 1)) a b c d = c := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> unfold sel
  · rw [if_neg (by decide +kernel), if_neg (by decide +kernel), if_pos (by decide +kernel)]
  · rw [if_neg (by decide +kernel), if_neg (by decide +kernel), if_neg (by decide +kernel)]
  · rw [if_pos (by decide +kernel)]
  · rw [if_neg (by decide +kernel), if_pos (by decide +kernel)]
  · rw [if_neg (by decide +kernel), if_neg (by decide +kernel), if_pos (by decide +kernel)]

/-- `|(-z) - (-t)| = |z - t|`. -/
theorem abs_neg_sub_neg (z t : ℝ) : |-z - -t| = |z - t| := by
  rw [show -z - -t = -(z - t) by ring, abs_neg]

set_option maxHeartbeats 1000000 in
/-- **Both bounds**, for every finite `x` with `|x| ≤ π`. -/
theorem sincos_error (x : BitVec 32) (hx : isFinite x = true) (hπ : |toReal x| ≤ Real.pi) :
    isFinite (sinValue rne x) = true ∧
      |toReal (sinValue rne x) - Real.sin (toReal x)| ≤ 42 / 10 * u * |Real.sin (toReal x)| ∧
      isFinite (cosValue rne x) = true ∧
      |toReal (cosValue rne x) - Real.cos (toReal x)| ≤ 42 / 10 * u * |Real.cos (toReal x)| := by
  obtain ⟨ki, h1, h2, htr, hρ⟩ := reduce x hx hπ
  obtain ⟨hrf, hrρ⟩ := reduced x hx ki h1 h2 hρ
  obtain ⟨hsf, hcf, hs, hc⟩ := transfer _ hrf _ hρ hrρ
  obtain ⟨-, tb2, -⟩ := trig_bounds (toReal x - ((ki : ℝ) - 4) * (Real.pi / 2)) (by linarith)
  have hred : redVal rne x = rVal rne x (kBitsOf ki) := by
    show rVal rne x (kVal rne (trunc (tVal rne x))) = _; rw [htr, kVal_eq]
  have hq : quadVal rne x = qVal rne (ofRat false (ki * 2 ^ 149) 1) := by
    show qVal rne (trunc (tVal rne x)) = _; rw [htr]
  have h0 : rne.ofDecimal 0 1 = (0x00000000 : BitVec 32) := zero_bits
  unfold sinValue cosValue
  rw [hq, hred, h0]
  generalize sVal rne (rVal rne x (kBitsOf ki)) = s at hsf hs ⊢
  generalize cVal rne (rVal rne x (kBitsOf ki)) = c at hcf hc ⊢
  obtain ⟨hnsf, hns⟩ := zero_sub_exact 0x00000000 s (by decide) hsf zerov
  obtain ⟨hncf, hnc⟩ := zero_sub_exact 0x00000000 c (by decide) hcf zerov
  replace hnsf : isFinite (rne.sub 0x00000000 s) = true := hnsf
  replace hns : toReal (rne.sub 0x00000000 s) = -toReal s := hns
  replace hncf : isFinite (rne.sub 0x00000000 c) = true := hncf
  replace hnc : toReal (rne.sub 0x00000000 c) = -toReal c := hnc
  generalize hρd : toReal x - ((ki : ℝ) - 4) * (Real.pi / 2) = ρ at hs hc tb2
  have hcp : 0 < Real.cos ρ := by linarith
  interval_cases ki
  · obtain ⟨e1, -, -, -, -⟩ := sel_ki s c (rne.sub 0x00000000 s) (rne.sub 0x00000000 c)
    obtain ⟨e2, -, -, -, -⟩ := sel_ki c (rne.sub 0x00000000 s) (rne.sub 0x00000000 c) s
    rw [e1, e2, hns, hnc]
    have hX : toReal x = ρ - Real.pi := by rw [← hρd]; push_cast; ring
    rw [hX, Real.sin_sub_pi, Real.cos_sub_pi, abs_neg_sub_neg, abs_neg_sub_neg, abs_neg, abs_neg,
      abs_of_pos hcp]
    exact ⟨hnsf, hs, hncf, hc⟩
  · obtain ⟨-, e1, -, -, -⟩ := sel_ki s c (rne.sub 0x00000000 s) (rne.sub 0x00000000 c)
    obtain ⟨-, e2, -, -, -⟩ := sel_ki c (rne.sub 0x00000000 s) (rne.sub 0x00000000 c) s
    rw [e1, e2, hnc]
    have hX : toReal x = ρ - Real.pi / 2 := by rw [← hρd]; push_cast; ring
    rw [hX, Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two, abs_neg_sub_neg, abs_neg,
      abs_of_pos hcp]
    exact ⟨hncf, hc, hsf, hs⟩
  · obtain ⟨-, -, e1, -, -⟩ := sel_ki s c (rne.sub 0x00000000 s) (rne.sub 0x00000000 c)
    obtain ⟨-, -, e2, -, -⟩ := sel_ki c (rne.sub 0x00000000 s) (rne.sub 0x00000000 c) s
    rw [e1, e2]
    have hX : toReal x = ρ := by rw [← hρd]; push_cast; ring
    rw [hX, abs_of_pos hcp]
    exact ⟨hsf, hs, hcf, hc⟩
  · obtain ⟨-, -, -, e1, -⟩ := sel_ki s c (rne.sub 0x00000000 s) (rne.sub 0x00000000 c)
    obtain ⟨-, -, -, e2, -⟩ := sel_ki c (rne.sub 0x00000000 s) (rne.sub 0x00000000 c) s
    rw [e1, e2, hns]
    have hX : toReal x = ρ + Real.pi / 2 := by rw [← hρd]; push_cast; ring
    rw [hX, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two, abs_neg_sub_neg, abs_neg,
      abs_of_pos hcp]
    exact ⟨hcf, hc, hnsf, hs⟩
  · obtain ⟨-, -, -, -, e1⟩ := sel_ki s c (rne.sub 0x00000000 s) (rne.sub 0x00000000 c)
    obtain ⟨-, -, -, -, e2⟩ := sel_ki c (rne.sub 0x00000000 s) (rne.sub 0x00000000 c) s
    rw [e1, e2, hns, hnc]
    have hX : toReal x = ρ + Real.pi := by rw [← hρd]; push_cast; ring
    rw [hX, Real.sin_add_pi, Real.cos_add_pi, abs_neg_sub_neg, abs_neg_sub_neg, abs_neg, abs_neg,
      abs_of_pos hcp]
    exact ⟨hnsf, hs, hncf, hc⟩

/-- **The error bound of `sin_f32`**: for every finite `x` with `|x| ≤ π`,
`F32Transcendentals.SinCos.sinProgram` returns, in the IR's semantics (binary32 with
round-to-nearest-even), a finite `z` with `|z - sin x| ≤ 4.2·u·|sin x|`, `u = 2^-24`. -/
theorem sin_f32_error (x : BitVec 32) (hx : isFinite x = true) (hπ : |toReal x| ≤ Real.pi) :
    ∃ z, sinProgram.eval [.inr x] = some z ∧ isFinite z = true ∧
      |toReal z - Real.sin (toReal x)| ≤ 42 / 10 * u * |Real.sin (toReal x)| := by
  obtain ⟨hf, he, -, -⟩ := sincos_error x hx hπ
  exact ⟨_, sinProgram_eval x, hf, he⟩

/-- **The error bound of `cos_f32`**: for every finite `x` with `|x| ≤ π`,
`F32Transcendentals.SinCos.cosProgram` returns a finite `z` with
`|z - cos x| ≤ 4.2·u·|cos x|`. -/
theorem cos_f32_error (x : BitVec 32) (hx : isFinite x = true) (hπ : |toReal x| ≤ Real.pi) :
    ∃ z, cosProgram.eval [.inr x] = some z ∧ isFinite z = true ∧
      |toReal z - Real.cos (toReal x)| ≤ 42 / 10 * u * |Real.cos (toReal x)| := by
  obtain ⟨-, -, hf, he⟩ := sincos_error x hx hπ
  exact ⟨_, cosProgram_eval x, hf, he⟩

end ExpF32.SinCosBound
