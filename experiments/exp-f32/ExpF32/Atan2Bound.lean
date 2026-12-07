import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import ExpF32.SinCosBound
import ExpF32.LogBound
import F32Transcendentals.Atan2

/-!
# The error bound of `atan2_f32`

`F32Transcendentals.Atan2.program` computes `atan2(y, x)` from the IR's operations (see
`F32Transcendentals/Atan2.lean` in `experiments/f32-transcendentals`, which depends on Lean core
and evidentc only). This file proves, against mathlib's `Complex.arg`:

**`atan2_f32_error`**: for every pair of finite `y`, `x` that are not both zero, the program
returns (in the IR's semantics, `Binary32.rne`) a finite `z` with
`|z - θ| ≤ 4.1·u·|θ| + 2^-149`, `u = 2^-24`, where `θ` is `Complex.arg (x + y·i)`, except
`θ = -π` for `y = -0` and `x < 0` (`theta`).

The proof follows the program:

* **Choices** (`lt_real`, `negV_fin`, `guardV_fin`). On finite values `<` is the comparison of
  the real values; the sign tests with `1/x` read the sign bit; the NaN guards pass the value.
* **The pair** (`nd_fin`, `scale_fin`). `n` and `d` are the smaller and the larger magnitude;
  below `2^126` they are kept; above, both are multiplied by `0.25`, `d` exactly and `n` exactly
  or within `2^-150`, so the ratio moves by at most `2^-270`.
* **The quotient** (`q_direct`, `q_fold`). Without the fold, `q` is `n/d` rounded once; with it, `n - d` is
  exact (Sterbenz's lemma, `sub_sterbenz`) and `q` is within `2.0001·u·|ρ| + 2^-150` of
  `ρ = (n - d)/(n + d)`, `|ρ| < 1/3`.
* **The polynomial** (`poly`). Ten steps of `SinCosBound.sincos_step` against the polynomial at
  the exact `q²`, the products and the difference after them, the binary32 coefficients and the
  Taylor remainder of `arctan` (`arctan_tail`, from `Real.hasSum_arctan`):
  `|p - arctan q| ≤ u·|q|·(1.0001 + 2.1·q²)`; below `|q| = 2^-100`, `p` is `q - 0`. With the
  quotient's error and `|ρ| ≤ (24/23)·|arctan ρ|` (`abs_le_arctan`), `p` is within
  `3.38·u·|φ| + 1.0001·2^-150` of `φ = arctan ρ` in both branches (`branch`).
* **The angle** (`arg_eq`, `fold_eq`, `theta_eq`). `Complex.arg` is `K ± arctan r` by the sign of `x` and
  the swap (`Complex.tan_arg`, `Real.arctan_tan`, `Real.arctan_inv_of_pos`), and
  `arctan r = π/4 + arctan ρ` (`Real.arctan_add`).
* **The reconstruction** (`offsets`, `recon_real`, `w_err`). `Khi - Klo` is within `4·10^-15` of
  the offset `K` (`π` to 20 digits); `Khi + (±p - Klo)`, rounded twice, is within `4.1·u·θ` of
  `θ` when `K ≠ 0`, where `|arctan ρ| ≤ 0.6941·θ` (the worst case is the fold with `K = π/4`);
  with `K = 0` the two operations are exact and `w = p` (`zero_add_exact`, `zero_real`).

The terms above give about `4.04·u` in the worst case; the theorem states `4.1·u`. It is a bound,
not the largest error; `atan2_cpu.rs` of `experiments/f32-transcendentals` measures the largest
error on 4517265408 pairs.

Searched before writing (AGENTS.md): mathlib v4.19.0 has `Real.hasSum_arctan`,
`Real.arctan_add`, `Real.arctan_one`, `Real.arctan_inv_of_pos`, `Real.arctan_tan`,
`Complex.tan_arg`, `Complex.arg_conj` and `Real.hasDerivAt_arctan` (used here); it has no real
`atan2`, no lemma that gives `Complex.arg` as an arctangent, and no Lipschitz bound of `arctan`
(proven here from the mean value theorem, `arctan_lip`).
-/

set_option exponentiation.threshold 512

namespace ExpF32.Atan2Bound

open Evidentc Evidentc.Binary32 Binary32Real F32Transcendentals

theorem rne_neg : rne.neg = neg := rfl

set_option maxRecDepth 100000 in
/-- The literals of the choices and of the scaling. -/
theorem lits : Atan2.litVal rne Atan2.zero = 0x00000000 ∧ Atan2.litVal rne Atan2.one = 0x3F800000 ∧
    Atan2.litVal rne Atan2.quarter = LogBound.nb 124 0 ∧
    Atan2.litVal rne Atan2.two64 = LogBound.nb 190 0 ∧ Atan2.litVal rne Atan2.two62 = LogBound.nb 188 0 ∧
    rne.ofDecimal 1 0 = 0x3F800000 ∧ rne.ofDecimal 0 0 = 0x00000000 ∧
    isReciprocal (LogBound.nb 190 0) (LogBound.nb 62 0) = true := by
  decide +kernel

/-! ## Comparisons and choices on finite values -/

/-- On finite values, `<` is the comparison of the real values. -/
theorem lt_real {a b : BitVec 32} (ha : isFinite a = true) (hb : isFinite b = true) :
    lt a b = decide (toReal a < toReal b) := by
  simp only [lt, not_isNaN_of_isFinite ha, not_isNaN_of_isFinite hb, Bool.not_false, Bool.true_and]
  rw [decide_eq_decide]
  unfold toReal
  rw [div_lt_div_iff_of_pos_right (by positivity)]
  exact Int.cast_lt.symm

theorem zero_fin : isFinite (0x00000000 : BitVec 32) = true := by decide

/-- A value above `-2^-149` is not negative. -/
theorem nonneg_of_gt {z : BitVec 32} (h : -(1 / 2 ^ 149) < toReal z) : 0 ≤ toReal z := by
  have h1 : ((-1 : ℤ) : ℝ) < (signedUnits z : ℝ) := by
    rw [SinCosBound.signedUnits_eq]; push_cast
    have := mul_lt_mul_of_pos_right h (by positivity : (0 : ℝ) < 2 ^ 149); norm_num at this; linarith
  have h2 : (0 : ℝ) ≤ signedUnits z := by exact_mod_cast (show (0 : ℤ) ≤ signedUnits z by
    have := (Int.cast_lt (R := ℝ)).1 h1; omega)
  rw [SinCosBound.signedUnits_eq] at h2
  exact nonneg_of_mul_nonneg_left h2 (by positivity)

/-- `|a|` of a finite `a`. -/
theorem absVal_fin {a : BitVec 32} (ha : isFinite a = true) :
    isFinite (Atan2.absVal rne a) = true ∧ toReal (Atan2.absVal rne a) = |toReal a| := by
  unfold Atan2.absVal
  rw [lits.1, LogBound.rne_lt, rne_neg, lt_real ha zero_fin, SinCosBound.zerov]
  by_cases h : toReal a < 0
  · simp [h, ha, isFinite_neg, toReal_neg, abs_of_neg h]
  · simp [h, ha, abs_of_nonneg (not_lt.1 h)]

theorem signBit_ofRat_false (p q : ℕ) : signBit (ofRat false p q) = false := by
  have h : roundMag p q < 2 ^ 31 :=
    lt_of_le_of_lt (by simp only [roundMag]; exact min_le_right _ _) (by decide)
  unfold signBit ofRat
  rw [signed_toNat false _ h]
  simp only [Bool.false_eq_true, if_false, decide_eq_false_iff_not, not_le]
  exact h

/-- **The sign tests** of a finite `a` (with `1/a` for a zero) read its sign bit. -/
theorem negV_fin {a : BitVec 32} (ha : isFinite a = true) (t f : BitVec 32) :
    Atan2.negV rne a t f = if signBit a then t else f := by
  unfold Atan2.negV
  rw [lits.1, lits.2.1, LogBound.rne_lt, LogBound.rne_div]
  by_cases h0 : units a = 0
  · have hE : expField a = 0 := by
      by_contra hc
      unfold units at h0; rw [if_neg hc] at h0
      have : 0 < (2 ^ 23 + fracField a) * 2 ^ (expField a - 1) := by positivity
      omega
    have hF : fracField a = 0 := by unfold units at h0; rwa [if_pos hE] at h0
    have : a = 0x00000000 ∨ a = 0x80000000 := by
      unfold expField fracField at *
      have := a.isLt
      rcases (by omega : a.toNat = 0 ∨ a.toNat = 2 ^ 31) with h | h
      · left; exact BitVec.eq_of_toNat_eq (by simp [h])
      · right; exact BitVec.eq_of_toNat_eq (by simp [h])
    rcases this with rfl | rfl
    · rw [show lt (0x00000000 : BitVec 32) 0x00000000 = false by decide +kernel,
        show lt (div 0x3F800000 (0x00000000 : BitVec 32)) 0x00000000 = false by decide +kernel,
        show signBit (0x00000000 : BitVec 32) = false by decide]
      rfl
    · rw [show lt (0x80000000 : BitVec 32) 0x00000000 = false by decide +kernel,
        show lt (div 0x3F800000 (0x80000000 : BitVec 32)) 0x00000000 = true by decide +kernel,
        show signBit (0x80000000 : BitVec 32) = true by decide]
      rfl
  · have hlt : lt a 0x00000000 = signBit a := by
      rw [lt_real ha zero_fin, SinCosBound.zerov, toReal_eq]
      have hu : (0 : ℝ) < units a / 2 ^ 149 := by
        have : (0 : ℝ) < units a := by exact_mod_cast Nat.pos_of_ne_zero h0
        positivity
      cases signBit a
      · simp only [sgn, Bool.false_eq_true, if_false, one_mul]; exact decide_eq_false (not_lt.2 hu.le)
      · simp only [sgn, if_true, neg_one_mul]; exact decide_eq_true (neg_neg_of_pos hu)
    rw [hlt]
    cases hs : signBit a
    · have e : div 0x3F800000 a = ofRat false (units (0x3F800000 : BitVec 32) * 2 ^ 149) (units a) := by
        simp only [div, divWith, not_isNaN_of_isFinite ha, not_isInf_of_isFinite ha,
          isZero_eq_false a h0, hs]
        rfl
      have : lt (div 0x3F800000 a) 0x00000000 = false := by
        have hX : 0 ≤ signedUnits (ofRat false (units (0x3F800000 : BitVec 32) * 2 ^ 149) (units a)) := by
          unfold signedUnits; rw [signBit_ofRat_false]; simp
        rw [e]; unfold lt
        rw [show signedUnits (0x00000000 : BitVec 32) = 0 by decide, decide_eq_false (not_lt.2 hX),
          Bool.and_false]
      rw [this]; rfl
    · simp

/-- **The NaN guard** passes a finite value. -/
theorem guardV_fin {c : BitVec 32} (hc : isFinite c = true) (y n : BitVec 32) :
    Atan2.guardV rne c y n = y := by
  unfold Atan2.guardV
  rw [lits.2.2.2.2.2.1, lits.2.2.2.2.2.2.1, LogBound.rne_lt, lt_real hc LogBound.one_v.1,
    lt_real zero_fin hc, LogBound.one_v.2, SinCosBound.zerov]
  by_cases h : toReal c < 1
  · simp [h]
  · simp [h, show (0 : ℝ) < toReal c by linarith]

/-! ## The pair `(n2, d2)` -/

/-- The magnitudes, the swap, `n` and `d`. -/
theorem nd_fin {y x : BitVec 32} (hy : isFinite y = true) (hx : isFinite x = true) :
    Atan2.swapB rne y x = decide (|toReal x| < |toReal y|) ∧
      isFinite (Atan2.ndVal rne y x).1 = true ∧ isFinite (Atan2.ndVal rne y x).2 = true ∧
      toReal (Atan2.ndVal rne y x).1 = (if |toReal x| < |toReal y| then |toReal x| else |toReal y|) ∧
      toReal (Atan2.ndVal rne y x).2 = (if |toReal x| < |toReal y| then |toReal y| else |toReal x|) := by
  obtain ⟨fx, vx⟩ := absVal_fin hx
  obtain ⟨fy, vy⟩ := absVal_fin hy
  have hs : Atan2.swapB rne y x = decide (|toReal x| < |toReal y|) := by
    unfold Atan2.swapB; rw [LogBound.rne_lt, lt_real fx fy, vx, vy]
  refine ⟨hs, ?_⟩
  unfold Atan2.ndVal
  rw [hs]
  by_cases h : |toReal x| < |toReal y| <;> simp [h, fx, fy, vx, vy]

/-- `d - d = +0` for a finite `d`, so `n1 = n` and `d1 = d` for a finite positive `d`. -/
theorem nd1_fin {n d : BitVec 32} (hd : isFinite d = true) (hpos : 0 < toReal d) :
    Atan2.nd1 rne n d = (n, d) := by
  have hthr : (0 : ℝ) < overflowThreshold := by unfold overflowThreshold; norm_num
  obtain ⟨hf, hv⟩ := SinCosBound.sub_rel' d d hd hd (by rw [sub_self, abs_zero]; exact hthr)
  rw [sub_self, abs_zero, mul_zero, abs_nonpos_iff, sub_zero] at hv
  unfold Atan2.nd1
  rw [lits.1, lits.2.1, LogBound.rne_lt, LogBound.rne_sub, lt_real hf LogBound.one_v.1,
    lt_real zero_fin hd, hv, LogBound.one_v.2, SinCosBound.zerov]
  simp [hpos]

theorem nbv (S : ℕ) (hS : S ≤ 253) : toReal (LogBound.nb S 0) = 2 ^ S / 2 ^ 126 := by
  rw [LogBound.toReal_nb S 0 hS (by norm_num)]; field_simp; ring

/-- A positive normal value at least `2^c / 2^126` is `nb S T` with `S ≥ c`. -/
theorem eq_nb_ge {w : BitVec 32} (hw : isFinite w = true) (c : ℕ)
    (h : 2 ^ c / 2 ^ 126 ≤ toReal w) :
    ∃ S T, c ≤ S ∧ S ≤ 253 ∧ T < 2 ^ 23 ∧ w = LogBound.nb S T := by
  obtain ⟨S, T, hS, hT, rfl⟩ := LogBound.eq_nb w hw
    (le_trans (by rw [div_le_div_iff_of_pos_right (by positivity)]; exact one_le_pow₀ (by norm_num)) h)
  refine ⟨S, T, ?_, hS, hT, rfl⟩
  by_contra hlt
  rw [LogBound.toReal_nb S T hS hT] at h
  have h1 : ((2 ^ 23 + T) * 2 ^ S : ℕ) < 2 ^ (c + 23) := by
    calc (2 ^ 23 + T) * 2 ^ S < 2 ^ 24 * 2 ^ S := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = 2 ^ (S + 24) := by ring
      _ ≤ 2 ^ (c + 23) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : ((2 ^ 23 + T) * 2 ^ S : ℝ) < 2 ^ (c + 23) := by exact_mod_cast h1
  rw [pow_add] at h2
  have : (2 : ℝ) ^ c / 2 ^ 126 = 2 ^ c * 2 ^ 23 / 2 ^ 149 := by field_simp; ring
  rw [this, div_le_div_iff_of_pos_right (by positivity)] at h
  linarith

/-- A finite value is below `2^128`. -/
theorem lt_two128 {w : BitVec 32} (hw : isFinite w = true) : |toReal w| < 2 ^ 128 := by
  obtain ⟨j, e, hu, hj, he⟩ := SinCosBound.units_grid w hw
  have h1 : units w < 2 ^ 277 := by
    rw [hu]
    calc j * 2 ^ e < 2 ^ 24 * 2 ^ e := Nat.mul_lt_mul_of_pos_right hj (by positivity)
      _ ≤ 2 ^ 24 * 2 ^ 253 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) he)
      _ = 2 ^ 277 := by norm_num
  rw [abs_toReal, div_lt_iff₀ (by positivity)]
  have : (units w : ℝ) < 2 ^ 277 := by exact_mod_cast h1
  norm_num at this ⊢; linarith

/-- `nb S T · 0.25 = nb (S - 2) T`, a quarter of `nb S T`, for `S ≥ 2`. -/
theorem nb_quarter (S T : ℕ) (h2 : 2 ≤ S) (hS : S ≤ 253) (hT : T < 2 ^ 23) :
    mul (LogBound.nb S T) (LogBound.nb 124 0) = LogBound.nb (S + 124 - 126) T ∧
      isFinite (LogBound.nb (S + 124 - 126) T) = true ∧
      toReal (LogBound.nb (S + 124 - 126) T) = toReal (LogBound.nb S T) / 4 := by
  refine ⟨LogBound.mul_nb S T 124 hS hT (by norm_num) (by omega) (by omega),
    (LogBound.nb_parts _ T (by omega) hT).2.2.2.1, ?_⟩
  rw [LogBound.toReal_nb _ _ (by omega) hT, LogBound.toReal_nb _ _ hS hT]
  have : (2 : ℝ) ^ S = 2 ^ (S + 124 - 126) * 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  rw [this]; ring

set_option maxHeartbeats 1000000 in
/-- **The scaling**: `(n2, d2)` are finite, `0 ≤ n2 ≤ d2`, `0 < d2 < 2^126`, and `n2/d2` is within
`2^-270` of `n/d`. -/
theorem scale_fin {n d : BitVec 32} (hn : isFinite n = true) (hd : isFinite d = true)
    (hn0 : 0 ≤ toReal n) (hnd : toReal n ≤ toReal d) (hd0 : 0 < toReal d) :
    isFinite (Atan2.scale rne (n, d)).1 = true ∧ isFinite (Atan2.scale rne (n, d)).2 = true ∧
      0 ≤ toReal (Atan2.scale rne (n, d)).1 ∧
      toReal (Atan2.scale rne (n, d)).1 ≤ toReal (Atan2.scale rne (n, d)).2 ∧
      0 < toReal (Atan2.scale rne (n, d)).2 ∧ toReal (Atan2.scale rne (n, d)).2 < 2 ^ 126 ∧
      |toReal (Atan2.scale rne (n, d)).1 / toReal (Atan2.scale rne (n, d)).2 -
        toReal n / toReal d| ≤ 1 / 2 ^ 270 := by
  obtain ⟨-, -, l4, l64, l62, -, -, lrec⟩ := lits
  unfold Atan2.scale
  rw [l4, l64, l62, LogBound.rne_lt, LogBound.rne_div, LogBound.rne_mul]
  simp only
  have v64 : toReal (LogBound.nb 190 0) = 2 ^ 64 := by rw [nbv 190 (by norm_num)]; norm_num
  have v62 : toReal (LogBound.nb 188 0) = 2 ^ 62 := by rw [nbv 188 (by norm_num)]; norm_num
  have f64 := (LogBound.nb_parts 190 0 (by norm_num) (by norm_num)).2.2.2.1
  have f62 := (LogBound.nb_parts 188 0 (by norm_num) (by norm_num)).2.2.2.1
  have hthr : (2 : ℝ) ^ 127 < overflowThreshold := by unfold overflowThreshold; norm_num
  have hdmax : toReal d < 2 ^ 128 := by have := lt_two128 hd; rw [abs_of_pos hd0] at this; exact this
  by_cases hb : toReal d < 2 ^ 126
  · -- `d < 2^126`: `d ≤ 2^126 - 2^102`, so `t = d / 2^64 < 2^62`, and the pair is kept.
    have hle : units d + 2 ^ 251 ≤ 2 ^ 275 := by
      have hU := abs_toReal d
      rw [abs_of_pos hd0] at hU
      have hlt : units d < 2 ^ 275 := by
        have : (units d : ℝ) < 2 ^ 275 := by
          rw [hU, div_lt_iff₀ (by positivity)] at hb; norm_num at hb ⊢; linarith
        exact_mod_cast this
      rcases Nat.lt_or_ge (units d) (2 ^ 274) with h | h
      · have : (2 : ℕ) ^ 274 + 2 ^ 251 ≤ 2 ^ 275 := by norm_num
        omega
      · obtain ⟨k, hk⟩ := SinCosBound.units_dvd d 251 (by rw [show 251 + 23 = 274 from rfl]; exact h)
        have hk24 : k < 2 ^ 24 := by
          rw [hk] at hlt
          exact Nat.lt_of_mul_lt_mul_left (a := 2 ^ 251) (by rw [← pow_add]; exact hlt)
        rw [hk, show (2 : ℕ) ^ 275 = 2 ^ 251 * 2 ^ 24 by norm_num]
        calc 2 ^ 251 * k + 2 ^ 251 = 2 ^ 251 * (k + 1) := by ring
          _ ≤ 2 ^ 251 * 2 ^ 24 := Nat.mul_le_mul_left _ hk24
    have hd' : toReal d ≤ 2 ^ 126 - 2 ^ 102 := by
      have hU := abs_toReal d
      rw [abs_of_pos hd0] at hU
      have : (units d : ℝ) + 2 ^ 251 ≤ 2 ^ 275 := by exact_mod_cast hle
      rw [hU, div_le_iff₀ (by positivity)]; norm_num at this ⊢; linarith
    obtain ⟨ft, rt⟩ := div_err d (LogBound.nb 190 0) hd f64 (by rw [v64]; positivity) (by
      rw [v64, abs_div, abs_of_pos hd0, abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
      have : (2 : ℝ) ^ 127 * 2 ^ 64 < overflowThreshold * 2 ^ 64 :=
        mul_lt_mul_of_pos_right hthr (by positivity)
      norm_num at this ⊢; linarith)
    have et := rt.abs_sub_le
    rw [v64, abs_div, abs_of_pos hd0, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64), u_val] at et
    rw [lt_real ft f62, v62, decide_eq_true (by rw [abs_le] at et; linarith)]
    simp only [if_true]
    exact ⟨hn, hd, hn0, hnd, hd0, hb, by simp⟩
  · push_neg at hb
    obtain ⟨S, T, hS1, hS, hT, rfl⟩ := eq_nb_ge hd 252
      (by rw [show (2 : ℝ) ^ 252 / 2 ^ 126 = 2 ^ 126 by norm_num]; exact hb)
    have ht : div (LogBound.nb S T) (LogBound.nb 190 0) = LogBound.nb (S + 62 - 126) T := by
      rw [div_eq_mul_of_isReciprocal lrec, LogBound.mul_nb S T 62 hS hT (by norm_num) (by omega)
        (by omega)]
    rw [ht, LogBound.lt_nb _ _ _ _ (by omega) hT (by norm_num) (by norm_num)]
    simp only [show ¬(S + 62 - 126 < 188 ∨ (S + 62 - 126 = 188 ∧ T < 0)) by omega, decide_false,
      Bool.false_eq_true, if_false]
    obtain ⟨e2, f2, v2⟩ := nb_quarter S T (by omega) hS hT
    rw [e2, v2]
    set D := toReal (LogBound.nb S T)
    have v4 : toReal (LogBound.nb 124 0) = 1 / 4 := by rw [nbv 124 (by norm_num)]; norm_num
    have f4 := (LogBound.nb_parts 124 0 (by norm_num) (by norm_num)).2.2.2.1
    -- `n · 0.25` is exact from `2^-124` up, and within `2^-150` below.
    obtain ⟨fn2, hn2a, hn2b⟩ : isFinite (mul n (LogBound.nb 124 0)) = true ∧
        |toReal (mul n (LogBound.nb 124 0)) - toReal n / 4| ≤ 1 / 2 ^ 150 ∧
        toReal (mul n (LogBound.nb 124 0)) ≤ D / 4 := by
      by_cases hN : 2 ^ 2 / 2 ^ 126 ≤ toReal n
      · obtain ⟨S', T', hS'1, hS', hT', rfl⟩ := eq_nb_ge hn 2 hN
        obtain ⟨e', f', v'⟩ := nb_quarter S' T' hS'1 hS' hT'
        rw [e', v', sub_self, abs_zero]
        exact ⟨f', by positivity, by linarith⟩
      · push_neg at hN
        have h4 : |toReal n * toReal (LogBound.nb 124 0)| = toReal n / 4 := by
          rw [v4, abs_mul, abs_of_nonneg hn0, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]; ring
        obtain ⟨f, r⟩ := mul_err n (LogBound.nb 124 0) hn f4 (by
          rw [h4]; unfold overflowThreshold; norm_num at hN ⊢; linarith)
        have := r.abs_of_lt (by rw [h4]; norm_num at hN ⊢; linarith)
        rw [v4, ← div_eq_mul_one_div] at this
        refine ⟨f, this, ?_⟩
        rw [abs_le] at this; norm_num at hN hb this ⊢; linarith
    have hD : (0 : ℝ) < D / 4 := by linarith
    refine ⟨fn2, f2, nonneg_of_gt (by rw [abs_le] at hn2a; norm_num at hn2a ⊢; linarith), hn2b,
      hD, by linarith, ?_⟩
    have e : toReal (mul n (LogBound.nb 124 0)) / (D / 4) - toReal n / D =
        (toReal (mul n (LogBound.nb 124 0)) - toReal n / 4) / (D / 4) := by
      field_simp; try ring
    rw [e, abs_div, abs_of_pos hD, div_le_iff₀ hD]
    calc |toReal (mul n (LogBound.nb 124 0)) - toReal n / 4| ≤ 1 / 2 ^ 150 := hn2a
      _ ≤ 1 / 2 ^ 270 * (2 ^ 126 / 4) := by norm_num
      _ ≤ 1 / 2 ^ 270 * (D / 4) := by gcongr

/-! ## The fold and the quotient -/

/-- `w + w` is exact below `2^126`. -/
theorem add_self_fin {w : BitVec 32} (hw : isFinite w = true) (h : |toReal w| < 2 ^ 126) :
    isFinite (add w w) = true ∧ toReal (add w w) = 2 * toReal w := by
  obtain ⟨j, e, hu, hj, he⟩ := SinCosBound.units_grid w hw
  have hU : units w < 2 ^ 275 := by
    rw [abs_toReal, div_lt_iff₀ (by positivity)] at h
    have : (units w : ℝ) < 2 ^ 275 := by norm_num at h ⊢; linarith
    exact_mod_cast this
  have hS : (signedUnits w + signedUnits w).natAbs = 2 * units w := by
    unfold signedUnits; split <;> omega
  obtain ⟨j', e', h1, h2, h3⟩ : ∃ j' e' : ℕ, (signedUnits w + signedUnits w).natAbs = j' * 2 ^ e' ∧
      j' < 2 ^ 24 ∧ e' ≤ 253 := by
    rcases Nat.lt_or_ge e 253 with he' | he'
    · exact ⟨j, e + 1, by rw [hS, hu, pow_succ]; ring, hj, by omega⟩
    · have he3 : e = 253 := by omega
      subst he3
      have : j < 2 ^ 22 := by
        rw [hu] at hU
        exact Nat.lt_of_mul_lt_mul_right (a := 2 ^ 253) (by rw [← pow_add]; exact hU)
      exact ⟨2 * j, 253, by rw [hS, hu]; ring, by omega, le_refl _⟩
  obtain ⟨hf, hv⟩ := SinCosBound.add_exact_grid w w hw hw j' e' h2 h3 h1
  exact ⟨hf, by rw [hv]; ring⟩

/-- **Sterbenz's lemma**: `a - b` is exact for `b/2 < a ≤ b`. -/
theorem sub_sterbenz {a b : BitVec 32} (ha : isFinite a = true) (hb : isFinite b = true)
    (h1 : toReal b < 2 * toReal a) (h2 : toReal a ≤ toReal b) :
    isFinite (sub a b) = true ∧ toReal (sub a b) = toReal a - toReal b := by
  have hapos : 0 < toReal a := by linarith
  have hsa := signBit_of_pos a hapos
  have hsb := signBit_of_pos b (by linarith)
  rw [toReal_of_signBit a hsa, toReal_of_signBit b hsb] at h1 h2
  rw [div_le_div_iff_of_pos_right (by positivity)] at h2
  have h1' : (units b : ℝ) < 2 * units a := by
    have := mul_lt_mul_of_pos_right h1 (by positivity : (0 : ℝ) < 2 ^ 149)
    field_simp at this; linarith
  have hle : units a ≤ units b := by exact_mod_cast h2
  have hlt : units b < 2 * units a := by exact_mod_cast h1'
  obtain ⟨k, hka, hkb, hk, hk2⟩ : ∃ k, 2 ^ k ∣ units a ∧ 2 ^ k ∣ units b ∧ units a < 2 ^ 24 * 2 ^ k ∧
      k ≤ 253 := by
    by_cases hn : 2 ^ 23 ≤ units a
    · obtain ⟨-, hE2, hF, hu⟩ := LogBound.units_normal a ha hn
      refine ⟨expField a - 1, by rw [hu]; exact Dvd.intro_left _ rfl,
        SinCosBound.units_dvd b _ ?_, ?_, by omega⟩
      · rw [pow_add, mul_comm]
        calc 2 ^ 23 * 2 ^ (expField a - 1) ≤ (2 ^ 23 + fracField a) * 2 ^ (expField a - 1) :=
              Nat.mul_le_mul_right _ (by omega)
          _ ≤ units b := by rw [← hu]; exact hle
      · rw [hu]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    · exact ⟨0, one_dvd _, one_dvd _, by omega, by omega⟩
  obtain ⟨m, hm⟩ := Nat.dvd_sub hkb hka
  have hS : (signedUnits a + signedUnits (neg b)).natAbs = m * 2 ^ k := by
    rw [SinCosBound.signedUnits_neg]; unfold signedUnits; rw [hsa, hsb]
    simp only [Bool.false_eq_true, if_false]
    rw [show m * 2 ^ k = units b - units a by rw [hm]; ring]
    omega
  have hm24 : m < 2 ^ 24 := by
    have : m * 2 ^ k < 2 ^ 24 * 2 ^ k := by
      calc m * 2 ^ k = units b - units a := by rw [hm]; ring
        _ < units a := by omega
        _ < 2 ^ 24 * 2 ^ k := hk
    exact Nat.lt_of_mul_lt_mul_right this
  obtain ⟨hf, hv⟩ := SinCosBound.add_exact_grid a (neg b) ha (by rw [isFinite_neg]; exact hb) m k hm24
    hk2 hS
  refine ⟨hf, ?_⟩
  rw [show sub a b = add a (neg b) from rfl, hv, toReal_neg, toReal_of_signBit a hsa,
    toReal_of_signBit b hsb]
  ring

/-- The fold test `d2 < n2 + n2` is `d2 < 2·n2`. -/
theorem foldB_eq {n2 d2 : BitVec 32} (hn : isFinite n2 = true) (hd : isFinite d2 = true)
    (hN : |toReal n2| < 2 ^ 126) :
    Atan2.foldB rne (n2, d2) = decide (toReal d2 < 2 * toReal n2) := by
  obtain ⟨f, v⟩ := add_self_fin hn hN
  unfold Atan2.foldB
  rw [LogBound.rne_lt, LogBound.rne_add]
  simp only
  rw [lt_real hd f, v]

theorem qVal_eq (st : BitVec 32 × BitVec 32) : Atan2.qVal rne st =
    if Atan2.foldB rne st then div (sub st.1 st.2) (add st.1 st.2) else div st.1 st.2 := by
  unfold Atan2.qVal; split <;> rfl

/-- **The direct quotient**: `n2 / d2` rounded once. -/
theorem q_direct {n2 d2 : BitVec 32} (hn : isFinite n2 = true) (hd : isFinite d2 = true)
    (h0 : 0 ≤ toReal n2) (hd0 : 0 < toReal d2) (hnd : toReal n2 ≤ toReal d2) :
    isFinite (div n2 d2) = true ∧
      |toReal (div n2 d2) - toReal n2 / toReal d2| ≤ u * (toReal n2 / toReal d2) + 1 / 2 ^ 150 := by
  have r0 : 0 ≤ toReal n2 / toReal d2 := div_nonneg h0 hd0.le
  have r1 : toReal n2 / toReal d2 ≤ 1 := (div_le_one hd0).2 hnd
  obtain ⟨f, r⟩ := div_err n2 d2 hn hd hd0.ne' (by
    rw [abs_of_nonneg r0]; unfold overflowThreshold; norm_num; linarith)
  have := r.abs_sub_le
  rw [abs_of_nonneg r0] at this
  exact ⟨f, this⟩

set_option maxHeartbeats 1000000 in
/-- **The folded quotient**: `n2 - d2` is exact, `n2 + d2` and the quotient are rounded, so `q` is
within `2.0001·u·|ρ| + 2^-150` of `ρ = (n2 - d2)/(n2 + d2)`, and `-1/3 < ρ ≤ 0`. -/
theorem q_fold {n2 d2 : BitVec 32} (hn : isFinite n2 = true) (hd : isFinite d2 = true)
    (hf : toReal d2 < 2 * toReal n2) (hnd : toReal n2 ≤ toReal d2) (hd1 : toReal d2 < 2 ^ 126) :
    isFinite (div (sub n2 d2) (add n2 d2)) = true ∧
      |toReal (div (sub n2 d2) (add n2 d2)) - (toReal n2 - toReal d2) / (toReal n2 + toReal d2)| ≤
        20001 / 10000 * u * |(toReal n2 - toReal d2) / (toReal n2 + toReal d2)| + 1 / 2 ^ 150 ∧
      -(1 / 3) < (toReal n2 - toReal d2) / (toReal n2 + toReal d2) ∧
      (toReal n2 - toReal d2) / (toReal n2 + toReal d2) ≤ 0 := by
  obtain ⟨fs, vs⟩ := sub_sterbenz hn hd hf hnd
  have hN : 0 < toReal n2 := by linarith
  set S := toReal n2 + toReal d2 with hSd
  have hS : 0 < S := by linarith
  obtain ⟨fa, va⟩ := SinCosBound.add_rel n2 d2 hn hd (by
    rw [abs_of_pos hS]; unfold overflowThreshold; norm_num; linarith)
  rw [← hSd, abs_of_pos hS] at va
  set Dn := toReal (add n2 d2)
  have hu := u_lt
  have hDn0 : 0 < Dn := by
    rw [abs_le] at va; nlinarith [u_pos]
  set ρ := (toReal n2 - toReal d2) / S with hρd
  have hρ1 : |ρ| ≤ 1 := by
    rw [hρd, abs_div, abs_of_pos hS, div_le_one hS, abs_le]; constructor <;> linarith
  have hthr : (2 : ℝ) < overflowThreshold := by unfold overflowThreshold; norm_num
  have hk : |S / Dn - 1| ≤ u * (S / Dn) := by
    rw [show S / Dn - 1 = (S - Dn) / Dn by field_simp, abs_div, abs_of_pos hDn0, abs_sub_comm,
      div_le_iff₀ hDn0]
    calc |Dn - S| ≤ u * S := va
      _ = u * (S / Dn) * Dn := by field_simp
  have hk0 : 0 < S / Dn := div_pos hS hDn0
  have hk2 : S / Dn ≤ 10000001 / 10000000 := by
    have := (abs_le.1 hk).2; rw [u_val] at this; linarith
  have ht : (toReal n2 - toReal d2) / Dn = ρ * (S / Dn) := by rw [hρd]; field_simp
  obtain ⟨fq, rq⟩ := div_err (sub n2 d2) (add n2 d2) fs fa hDn0.ne' (by
    rw [vs, ht, abs_mul, abs_of_pos hk0]
    have := mul_le_mul hρ1 hk2 hk0.le (by norm_num); linarith)
  have eq := rq.abs_sub_le
  rw [vs, ht, abs_mul, abs_of_pos hk0] at eq
  refine ⟨fq, ?_, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left hk (abs_nonneg ρ)
    have h2 := mul_le_mul_of_nonneg_left hk2 (abs_nonneg ρ)
    have h3 := mul_le_mul_of_nonneg_left h2 u_pos.le
    calc |toReal (div (sub n2 d2) (add n2 d2)) - ρ| =
        |(toReal (div (sub n2 d2) (add n2 d2)) - ρ * (S / Dn)) + ρ * (S / Dn - 1)| := by ring_nf
      _ ≤ |toReal (div (sub n2 d2) (add n2 d2)) - ρ * (S / Dn)| + |ρ| * |S / Dn - 1| := by
        rw [← abs_mul]; exact abs_add _ _
      _ ≤ _ := by
        have h4 : |ρ| * (u * (S / Dn)) = u * (|ρ| * (S / Dn)) := by ring
        rw [h4] at h1
        nlinarith [abs_nonneg ρ, u_pos]
  · rw [hρd, lt_div_iff₀ hS]; linarith
  · exact div_nonpos_of_nonpos_of_nonneg (by linarith) hS.le

/-! ## `arctan` -/

/-- **`arctan` is Lipschitz** with constant `1` (the mean value theorem; its derivative is
`1/(1 + x²)`). -/
theorem arctan_lip (a b : ℝ) : |Real.arctan a - Real.arctan b| ≤ |a - b| := by
  have key : ∀ a b : ℝ, a < b → |Real.arctan b - Real.arctan a| ≤ |b - a| := by
    intro a b h
    obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope Real.arctan (fun x => 1 / (1 + x ^ 2)) h
      Real.continuous_arctan.continuousOn (fun x _ => Real.hasDerivAt_arctan x)
    have hba : 0 < b - a := by linarith
    have e : Real.arctan b - Real.arctan a = (b - a) / (1 + c ^ 2) := by
      rw [div_eq_mul_one_div (b - a), hc]; field_simp
    rw [e, abs_div, abs_of_pos hba, abs_of_pos (by positivity)]
    exact div_le_self hba.le (by nlinarith [sq_nonneg c])
  rcases lt_trichotomy a b with h | rfl | h
  · rw [abs_sub_comm, abs_sub_comm a]; exact key a b h
  · simp
  · exact key b a h

/-- **The Taylor remainder of `arctan`** (`Real.hasSum_arctan`, the terms bounded by a geometric
series): `|arctan x - Σ_{k<N} (-1)^k x^(2k+1)/(2k+1)| ≤ |x|^(2N+1) / ((2N+1)·(1 - x²))`. -/
theorem arctan_tail (x : ℝ) (hx : |x| < 1) (N : ℕ) :
    |Real.arctan x - ∑ k ∈ Finset.range N, (-1) ^ k * x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)| ≤
      |x| ^ (2 * N + 1) / ((2 * N + 1) * (1 - x ^ 2)) := by
  have hs := Real.hasSum_arctan (x := x) (by rwa [Real.norm_eq_abs])
  have htail := (hasSum_nat_add_iff' N).2 hs
  have ht0 : 0 ≤ x ^ 2 := sq_nonneg x
  have ht1 : x ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
  have hg := (hasSum_geometric_of_lt_one ht0 ht1).mul_left (|x| ^ (2 * N + 1) / (2 * N + 1))
  have hb : ∀ k : ℕ, |(-1) ^ (k + N) * x ^ (2 * (k + N) + 1) / ((2 * (k + N) + 1 : ℕ) : ℝ)| ≤
      |x| ^ (2 * N + 1) / (2 * N + 1) * (x ^ 2) ^ k := by
    intro k
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow, Nat.abs_cast,
      div_le_iff₀ (by positivity)]
    have e : |x| ^ (2 * (k + N) + 1) = |x| ^ (2 * N + 1) * (x ^ 2) ^ k := by
      rw [← sq_abs x, ← pow_mul, ← pow_add]; ring_nf
    have h1 : (2 * (N : ℝ) + 1) ≤ ((2 * (k + N) + 1 : ℕ) : ℝ) := by
      push_cast; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    rw [e]
    calc |x| ^ (2 * N + 1) * (x ^ 2) ^ k =
        |x| ^ (2 * N + 1) / (2 * N + 1) * (x ^ 2) ^ k * (2 * N + 1) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hup := hasSum_le (fun k => (abs_le.1 (hb k)).2) htail hg
  have hlo := hasSum_le (fun k => (abs_le.1 (hb k)).1) hg.neg htail
  have e : |x| ^ (2 * N + 1) / (2 * N + 1) * (1 - x ^ 2)⁻¹ =
      |x| ^ (2 * N + 1) / ((2 * N + 1) * (1 - x ^ 2)) := by
    have : (1 - x ^ 2) ≠ 0 := by linarith
    field_simp
  rw [e] at hup hlo
  exact abs_le.2 ⟨by linarith, hup⟩

/-- `|arctan x - x| ≤ |x|³ / (3·(1 - x²))`. -/
theorem arctan_sub_self (x : ℝ) (hx : |x| < 1) : |Real.arctan x - x| ≤ |x| ^ 3 / (3 * (1 - x ^ 2)) := by
  have h := arctan_tail x hx 1
  simp only [Finset.sum_range_one] at h
  norm_num at h
  exact h

/-- `arctan (1/3) ≤ 0.32176` (four terms and the remainder). -/
theorem arctan_third : Real.arctan (1 / 3) ≤ 32176 / 100000 := by
  have h := arctan_tail (1 / 3) (by rw [abs_of_pos (by norm_num)]; norm_num) 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  rw [abs_le, abs_of_pos (show (0 : ℝ) < 1 / 3 by norm_num)] at h
  norm_num at h ⊢
  linarith [h.2]

/-- `|r|·(1 - t/(3(1 - t))) ≤ |arctan r|` for `r² ≤ t ≤ 1/2`. -/
theorem abs_le_arctan (r t : ℝ) (ht : r ^ 2 ≤ t) (ht1 : t ≤ 1 / 2) :
    |r| * (1 - t / (3 * (1 - t))) ≤ |Real.arctan r| := by
  have hr1 : |r| < 1 := by
    have : |r| ^ 2 < 1 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg r]
  have h := arctan_sub_self r hr1
  have hr0 := abs_nonneg r
  have e : |r| ^ 3 / (3 * (1 - r ^ 2)) ≤ |r| * (t / (3 * (1 - t))) := by
    rw [div_le_iff₀ (by nlinarith), show |r| ^ 3 = |r| * r ^ 2 by rw [← sq_abs r]; ring]
    have : r ^ 2 ≤ t / (3 * (1 - t)) * (3 * (1 - r ^ 2)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; nlinarith
    calc |r| * r ^ 2 ≤ |r| * (t / (3 * (1 - t)) * (3 * (1 - r ^ 2))) :=
          mul_le_mul_of_nonneg_left this hr0
      _ = _ := by ring
  have := abs_sub_abs_le_abs_sub r (Real.arctan r)
  rw [abs_sub_comm] at this
  nlinarith

/-- **The fold**: `arctan r = π/4 + arctan ((r - 1)/(r + 1))` for `r > 0` (`Real.arctan_add`). -/
theorem fold_eq (r : ℝ) (hr : 0 < r) :
    Real.arctan r = Real.pi / 4 + Real.arctan ((r - 1) / (r + 1)) := by
  have h : (r - 1) / (r + 1) * 1 < 1 := by rw [mul_one, div_lt_one (by linarith)]; linarith
  have e := Real.arctan_add h
  rw [Real.arctan_one] at e
  have e2 : ((r - 1) / (r + 1) + 1) / (1 - (r - 1) / (r + 1) * 1) = r := by
    rw [show (r - 1) / (r + 1) + 1 = 2 * r / (r + 1) by field_simp; ring,
      show 1 - (r - 1) / (r + 1) * 1 = 2 / (r + 1) by field_simp; ring]
    field_simp
  rw [e2] at e
  linarith

/-! ## The polynomial -/

/-- The binary32 coefficients `fl(1/3), …, fl(1/23)`. -/
theorem coeff_bits : Atan2.coeffs.map (Atan2.litVal rne) = [0x3EAAAAAB, 0x3E4CCCCD, 0x3E124925,
    0x3DE38E39, 0x3DBA2E8C, 0x3D9D89D9, 0x3D888889, 0x3D70F0F1, 0x3D579436, 0x3D430C31,
    0x3D321643] := by
  decide +kernel

theorem c3v : toReal 0x3EAAAAAB = 11184811 / 2 ^ 25 := by
  rw [toReal_bits _ (11184811 * 2 ^ 124) (by decide +kernel) (by decide +kernel)]; norm_num
theorem c5v : toReal 0x3E4CCCCD = 13421773 / 2 ^ 26 := by
  rw [toReal_bits _ (13421773 * 2 ^ 123) (by decide +kernel) (by decide +kernel)]; norm_num
theorem c7v : toReal 0x3E124925 = 9586981 / 2 ^ 26 := by
  rw [toReal_bits _ (9586981 * 2 ^ 123) (by decide +kernel) (by decide +kernel)]; norm_num
theorem c9v : toReal 0x3DE38E39 = 14913081 / 2 ^ 27 := by
  rw [toReal_bits _ (14913081 * 2 ^ 122) (by decide +kernel) (by decide +kernel)]; norm_num
theorem c11v : toReal 0x3DBA2E8C = 3050403 / 2 ^ 25 := by
  rw [toReal_bits _ (3050403 * 2 ^ 124) (by decide +kernel) (by decide +kernel)]; norm_num
theorem c13v : toReal 0x3D9D89D9 = 10324441 / 2 ^ 27 := by
  rw [toReal_bits _ (10324441 * 2 ^ 122) (by decide +kernel) (by decide +kernel)]; norm_num
theorem c15v : toReal 0x3D888889 = 8947849 / 2 ^ 27 := by
  rw [toReal_bits _ (8947849 * 2 ^ 122) (by decide +kernel) (by decide +kernel)]; norm_num
theorem c17v : toReal 0x3D70F0F1 = 15790321 / 2 ^ 28 := by
  rw [toReal_bits _ (15790321 * 2 ^ 121) (by decide +kernel) (by decide +kernel)]; norm_num
theorem c19v : toReal 0x3D579436 = 7064091 / 2 ^ 27 := by
  rw [toReal_bits _ (7064091 * 2 ^ 122) (by decide +kernel) (by decide +kernel)]; norm_num
theorem c21v : toReal 0x3D430C31 = 12782641 / 2 ^ 28 := by
  rw [toReal_bits _ (12782641 * 2 ^ 121) (by decide +kernel) (by decide +kernel)]; norm_num
theorem c23v : toReal 0x3D321643 = 11671107 / 2 ^ 28 := by
  rw [toReal_bits _ (11671107 * 2 ^ 121) (by decide +kernel) (by decide +kernel)]; norm_num

/-- The polynomial of the program in `y = q²` with the binary32 coefficients, exactly. -/
noncomputable def gbin (y : ℝ) : ℝ :=
  11184811 / 2 ^ 25 - y * (13421773 / 2 ^ 26 - y * (9586981 / 2 ^ 26 - y * (14913081 / 2 ^ 27 - y * (3050403 / 2 ^ 25 - y * (10324441 / 2 ^ 27 - y * (8947849 / 2 ^ 27 - y * (15790321 / 2 ^ 28 - y * (7064091 / 2 ^ 27 - y * (12782641 / 2 ^ 28 - y * (11671107 / 2 ^ 28))))))))))

/-- The Taylor polynomial: `arctan q ≈ q - q·(q²·gtay(q²))`. -/
noncomputable def gtay (y : ℝ) : ℝ :=
  1 / 3 - y * (1 / 5 - y * (1 / 7 - y * (1 / 9 - y * (1 / 11 - y * (1 / 13 - y * (1 / 15 - y * (1 / 17 - y * (1 / 19 - y * (1 / 21 - y * (1 / 23))))))))))

theorem taylor_eq (x : ℝ) : ∑ k ∈ Finset.range 12, (-1) ^ k * x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) =
    x - x * (x ^ 2 * gtay (x ^ 2)) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, gtay]; push_cast; ring

/-- The coefficients against `1/3, …, 1/23`: `|gbin s - gtay s| ≤ 1.1107·10^-8` (`0.187·u`). -/
theorem kappa (s : ℝ) (hs : |s| ≤ 2502 / 10000) : |gbin s - gtay s| ≤ 11107 / 10 ^ 12 := by
  have e : gbin s - gtay s = (11184811 / 2 ^ 25 - 1 / 3) - s * ((13421773 / 2 ^ 26 - 1 / 5) - s * ((9586981 / 2 ^ 26 - 1 / 7) - s * ((14913081 / 2 ^ 27 - 1 / 9) - s * ((3050403 / 2 ^ 25 - 1 / 11) - s * ((10324441 / 2 ^ 27 - 1 / 13) - s * ((8947849 / 2 ^ 27 - 1 / 15) - s * ((15790321 / 2 ^ 28 - 1 / 17) - s * ((7064091 / 2 ^ 27 - 1 / 19) - s * ((12782641 / 2 ^ 28 - 1 / 21) - s * ((11671107 / 2 ^ 28 - 1 / 23))))))))))) := by unfold gbin gtay; ring
  rw [e]
  have b0 : |(11671107 / 2 ^ 28 - 1 / 23 : ℝ)| ≤ 8099 / 10 ^ 13 := by
    rw [abs_of_pos (by norm_num)]; norm_num
  have b1 := SinCosBound.step_bound (c := 12782641 / 2 ^ 28 - 1 / 21) hs b0 (by norm_num)
    (B' := 10897 / 10 ^ 13) (by norm_num)
  have b2 := SinCosBound.step_bound (c := 7064091 / 2 ^ 27 - 1 / 19) hs b1 (by norm_num)
    (B' := 831 / 1250000000000) (by norm_num)
  have b3 := SinCosBound.step_bound (c := 15790321 / 2 ^ 28 - 1 / 17) hs b2 (by norm_num)
    (B' := 771 / 2000000000000) (by norm_num)
  have b4 := SinCosBound.step_bound (c := 8947849 / 2 ^ 27 - 1 / 15) hs b3 (by norm_num)
    (B' := 17867 / 5000000000000) (by norm_num)
  have b5 := SinCosBound.step_bound (c := 10324441 / 2 ^ 27 - 1 / 13) hs b4 (by norm_num)
    (B' := 47 / 12500000000) (by norm_num)
  have b6 := SinCosBound.step_bound (c := 3050403 / 2 ^ 25 - 1 / 11) hs b5 (by norm_num)
    (B' := 36501 / 10 ^ 13) (by norm_num)
  have b7 := SinCosBound.step_bound (c := 14913081 / 2 ^ 27 - 1 / 9) hs b6 (by norm_num)
    (B' := 17411 / 10 ^ 13) (by norm_num)
  have b8 := SinCosBound.step_bound (c := 9586981 / 2 ^ 26 - 1 / 7) hs b7 (by norm_num)
    (B' := 3411 / 500000000000) (by norm_num)
  have b9 := SinCosBound.step_bound (c := 13421773 / 2 ^ 26 - 1 / 5) hs b8 (by norm_num)
    (B' := 46871 / 10 ^ 13) (by norm_num)
  have b10 := SinCosBound.step_bound (c := 11184811 / 2 ^ 25 - 1 / 3) hs b9 (by norm_num)
    (B' := 11107 / 10 ^ 12) (by norm_num)
  exact b10

/-- **One step of Horner's form against the exact `q²`**: `SinCosBound.sincos_step`, with the
rounding of `r2 = q·q` (within `u·0.25001 + 2^-150` of `Y0 = q²`) moved into the step, and the
signs of the alternating steps (`0 ≤ c - Y0·Q ≤ c`). -/
theorem step0 {y q c : BitVec 32} (hy : isFinite y = true) (hq : isFinite q = true)
    (hc : isFinite c = true) {Y E B Q E' C Y0 : ℝ} (hyY : |toReal y| ≤ Y) (hY : Y ≤ 1)
    (hqQ : |toReal q - Q| ≤ E) (hQ0 : 0 ≤ Q) (hQ : Q ≤ B) (hBE : B + E ≤ 2) (hcv : toReal c = C)
    (hC1 : C ≤ 1) (hY0 : 0 ≤ Y0) (hY0Y : Y0 ≤ Y) (hYB : Y * B ≤ C)
    (hε : |toReal y - Y0| ≤ u * (25001 / 100000) + 1 / 2 ^ 150)
    (hE' : u * (C + Y * B + (u * (Y * (B + E)) + 1 / 2 ^ 150 + Y * E)) +
      (u * (Y * (B + E)) + 1 / 2 ^ 150 + Y * E) + (u * (25001 / 100000) + 1 / 2 ^ 150) * B ≤ E') :
    isFinite (sub c (mul y q)) = true ∧ |toReal (sub c (mul y q)) - (C - Y0 * Q)| ≤ E' ∧
      0 ≤ C - Y0 * Q ∧ C - Y0 * Q ≤ C := by
  have hB0 : 0 ≤ B := le_trans hQ0 hQ
  have hY0' : 0 ≤ Y := le_trans hY0 hY0Y
  have hYQ : Y0 * Q ≤ Y * B := mul_le_mul hY0Y hQ hQ0 hY0'
  have hC0 : 0 ≤ C := le_trans (mul_nonneg hY0' hB0) hYB
  obtain ⟨hf, hs⟩ := SinCosBound.sincos_step y q c hy hq hc hyY hY hqQ
    (by rw [abs_of_nonneg hQ0]; exact hQ) hBE hcv hC0 hC1
    (E' := E' - (u * (25001 / 100000) + 1 / 2 ^ 150) * B) (by linarith)
  refine ⟨hf, ?_, by nlinarith, by nlinarith⟩
  have h1 : |toReal y * Q - Y0 * Q| ≤ (u * (25001 / 100000) + 1 / 2 ^ 150) * B := by
    rw [← sub_mul, abs_mul, abs_of_nonneg hQ0]
    exact mul_le_mul hε hQ hQ0 (add_nonneg (mul_nonneg u_pos.le (by norm_num)) (by norm_num))
  have h2 := abs_sub_le (toReal (sub c (mul y q))) (C - toReal y * Q) (C - Y0 * Q)
  rw [show C - toReal y * Q - (C - Y0 * Q) = -(toReal y * Q - Y0 * Q) by ring, abs_neg] at h2
  linarith

set_option maxHeartbeats 2000000 in
/-- **Horner's form** of the program, for `|r2| ≤ 0.2502` within `u·0.25001 + 2^-150` of `s`:
within `3.4452·10^-8` (`0.578·u`) of `gbin s`, and `0 ≤ gbin s ≤ fl(1/3)`. -/
theorem horner (y : BitVec 32) (hy : isFinite y = true) (hyY : |toReal y| ≤ 2502 / 10000) (s : ℝ)
    (hs0 : 0 ≤ s) (hs : s ≤ 2502 / 10000)
    (hε : |toReal y - s| ≤ u * (25001 / 100000) + 1 / 2 ^ 150) :
    isFinite (SinCos.hornerAltVal rne y (Atan2.coeffs.map (Atan2.litVal rne))) = true ∧
      |toReal (SinCos.hornerAltVal rne y (Atan2.coeffs.map (Atan2.litVal rne))) - gbin s| ≤
        8613 / 250000000000 ∧ 0 ≤ gbin s ∧ gbin s ≤ 11184811 / 2 ^ 25 := by
  rw [coeff_bits]
  have hY : (2502 / 10000 : ℝ) ≤ 1 := by norm_num
  have h0 : |toReal (0x3D321643 : BitVec 32) - 11671107 / 2 ^ 28| ≤ 0 := by rw [c23v]; simp
  obtain ⟨f0, e0, l0, u0⟩ := step0 hy (by decide) (by decide) hyY hY h0 (by norm_num) le_rfl
    (by norm_num) c21v (by norm_num) hs0 hs (by norm_num) hε (E' := 47831 / 10 ^ 13) (by rw [u_val]; norm_num)
  obtain ⟨f1, e1, l1, u1⟩ := step0 hy f0 (by decide) hyY hY e0 l0 u0
    (by norm_num) c19v (by norm_num) hs0 hs (by norm_num) hε (E' := 101 / 15625000000) (by rw [u_val]; norm_num)
  obtain ⟨f2, e2, l2, u2⟩ := step0 hy f1 (by decide) hyY hY e1 l1 u1
    (by norm_num) c17v (by norm_num) hs0 hs (by norm_num) hε (E' := 3739 / 500000000000) (by rw [u_val]; norm_num)
  obtain ⟨f3, e3, l3, u3⟩ := step0 hy f2 (by decide) hyY hY e2 l2 u2
    (by norm_num) c15v (by norm_num) hs0 hs (by norm_num) hε (E' := 2119 / 250000000000) (by rw [u_val]; norm_num)
  obtain ⟨f4, e4, l4, u4⟩ := step0 hy f3 (by decide) hyY hY e3 l3 u3
    (by norm_num) c13v (by norm_num) hs0 hs (by norm_num) hε (E' := 1211 / 125000000000) (by rw [u_val]; norm_num)
  obtain ⟨f5, e5, l5, u5⟩ := step0 hy f4 (by decide) hyY hY e4 l4 u4
    (by norm_num) c11v (by norm_num) hs0 hs (by norm_num) hε (E' := 2821 / 250000000000) (by rw [u_val]; norm_num)
  obtain ⟨f6, e6, l6, u6⟩ := step0 hy f5 (by decide) hyY hY e5 l5 u5
    (by norm_num) c9v (by norm_num) hs0 hs (by norm_num) hε (E' := 13513 / 10 ^ 12) (by rw [u_val]; norm_num)
  obtain ⟨f7, e7, l7, u7⟩ := step0 hy f6 (by decide) hyY hY e6 l6 u6
    (by norm_num) c7v (by norm_num) hs0 hs (by norm_num) hε (E' := 8433 / 500000000000) (by rw [u_val]; norm_num)
  obtain ⟨f8, e8, l8, u8⟩ := step0 hy f7 (by decide) hyY hY e7 l7 u7
    (by norm_num) c5v (by norm_num) hs0 hs (by norm_num) hε (E' := 22531 / 10 ^ 12) (by rw [u_val]; norm_num)
  obtain ⟨f9, e9, l9, u9⟩ := step0 hy f8 (by decide) hyY hY e8 l8 u8
    (by norm_num) c3v (by norm_num) hs0 hs (by norm_num) hε (E' := 8613 / 250000000000) (by rw [u_val]; norm_num)
  exact ⟨f9, e9, l9, u9⟩

set_option maxHeartbeats 2000000 in
/-- **The polynomial against `arctan`, over the reals**: the roundings of `r2`, `h`, `w = r2·h`,
`tt = q·w` and `p = q - tt`, the coefficients and the Taylor remainder give
`|p - arctan q| ≤ u·|q|·(1.0001 + 2.1·q²)`; below `|q| = 2^-100`, `r2`, `w` and `tt` are zero. -/
theorem poly_real {Q a Yv H W TT P G Gt AT : ℝ} (ha : a = |Q|) (hs1 : a ^ 2 ≤ 2500011 / 10000000)
    (ey : |Yv - a ^ 2| ≤ u * a ^ 2 + 1 / 2 ^ 150) (eh : |H - G| ≤ 8613 / 250000000000)
    (gh0 : 0 ≤ G) (gh1 : G ≤ 11184811 / 2 ^ 25)
    (ew : |W - Yv * H| ≤ u * |Yv * H| + 1 / 2 ^ 150) (et : |TT - Q * W| ≤ u * |Q * W| + 1 / 2 ^ 150)
    (rp : |P - (Q - TT)| ≤ u * |Q - TT|) (hk : |G - Gt| ≤ 11107 / 10 ^ 12)
    (htay : |AT - (Q - Q * (a ^ 2 * Gt))| ≤ a ^ 25 / (25 * (1 - a ^ 2)))
    (hts : |AT - Q| ≤ a ^ 3 / (3 * (1 - a ^ 2)))
    (gY : |Yv| < 1 / 2 ^ 149 → Yv = 0) (gW : |W| < 1 / 2 ^ 149 → W = 0)
    (gT : |TT| < 1 / 2 ^ 149 → TT = 0) :
    |P - AT| ≤ u * a * (10001 / 10000 + 21 / 10 * a ^ 2) := by
  have hu := u_val
  have ha0 : 0 ≤ a := ha ▸ abs_nonneg Q
  have hs0 := sq_nonneg a
  have ha1 : a ≤ 50001 / 100000 := by nlinarith
  have hb2 : (1 : ℝ) / 2 ^ 150 < 1 / 2 ^ 149 := by norm_num
  by_cases hreg : 1 / 2 ^ 100 ≤ a
  · have hη : (1 : ℝ) / 2 ^ 150 ≤ a * (1 / 2 ^ 50) := by
      calc (1 : ℝ) / 2 ^ 150 = 1 / 2 ^ 100 * (1 / 2 ^ 50) := by norm_num
        _ ≤ a * (1 / 2 ^ 50) := mul_le_mul_of_nonneg_right hreg (by norm_num)
    have b1 : |Yv| ≤ a ^ 2 * (1 + u) + 1 / 2 ^ 150 := by
      have := abs_sub_abs_le_abs_sub Yv (a ^ 2); rw [abs_of_nonneg hs0] at this; linarith
    have b2 : |H| ≤ 33334 / 100000 := by
      have := abs_sub_abs_le_abs_sub H G; rw [abs_of_nonneg gh0] at this; norm_num at gh1 ⊢; linarith
    have b3 : |W - a ^ 2 * G| ≤ a ^ 2 * (12448 / 10000 * u) + 1 / 2 ^ 150 * (167 / 100) := by
      have t1 : |Yv * H| ≤ (a ^ 2 * (1 + u) + 1 / 2 ^ 150) * (33334 / 100000) := by
        rw [abs_mul]; exact mul_le_mul b1 b2 (abs_nonneg _) (le_trans (abs_nonneg _) b1)
      have t2 : |(Yv - a ^ 2) * H| ≤ (u * a ^ 2 + 1 / 2 ^ 150) * (33334 / 100000) := by
        rw [abs_mul]; exact mul_le_mul ey b2 (abs_nonneg _) (le_trans (abs_nonneg _) ey)
      have t3 : |a ^ 2 * (H - G)| ≤ a ^ 2 * (8613 / 250000000000) := by
        rw [abs_mul, abs_of_nonneg hs0]; exact mul_le_mul_of_nonneg_left eh hs0
      have t4 := mul_le_mul_of_nonneg_left t1 u_pos.le
      calc |W - a ^ 2 * G| = |(W - Yv * H) + (Yv - a ^ 2) * H + a ^ 2 * (H - G)| := by
            congr 1; ring
        _ ≤ |W - Yv * H| + |(Yv - a ^ 2) * H| + |a ^ 2 * (H - G)| := abs_add_three _ _ _
        _ ≤ _ := by rw [hu] at t4 ew t2 ⊢; linarith
    have hG := mul_le_mul_of_nonneg_left gh1 hs0
    have hG0 := mul_nonneg hs0 gh0
    have b4 : |W| ≤ a ^ 2 * (33335 / 100000) + 1 / 2 ^ 150 * (167 / 100) := by
      have := abs_sub_abs_le_abs_sub W (a ^ 2 * G); rw [abs_of_nonneg hG0] at this
      rw [hu] at b3; norm_num at hG ⊢; linarith
    have hQa : |Q| = a := ha.symm
    have b5 : |TT - Q * (a ^ 2 * G)| ≤ a ^ 3 * (15783 / 10000 * u) + 1 / 2 ^ 150 * (19 / 10) := by
      have t5 := mul_le_mul_of_nonneg_left b4 ha0
      have t6 := mul_le_mul_of_nonneg_left b3 ha0
      have t7 := mul_le_mul_of_nonneg_left t5 u_pos.le
      rw [abs_mul, hQa] at et
      calc |TT - Q * (a ^ 2 * G)| = |(TT - Q * W) + Q * (W - a ^ 2 * G)| := by congr 1; ring
        _ ≤ |TT - Q * W| + a * |W - a ^ 2 * G| := by rw [← hQa, ← abs_mul]; exact abs_add _ _
        _ ≤ _ := by rw [hu] at t6 t7 et ⊢; ring_nf at t6 t7 et ⊢; nlinarith
    have b6 : |Q - TT| ≤ a + a ^ 3 * (15783 / 10000 * u) + 1 / 2 ^ 150 * (19 / 10) := by
      have hg1 : a ^ 2 * G ≤ 1 := by norm_num at hG; nlinarith
      have t8 : |Q * (1 - a ^ 2 * G)| ≤ a := by
        rw [abs_mul, hQa, abs_of_nonneg (by linarith)]; nlinarith
      calc |Q - TT| = |Q * (1 - a ^ 2 * G) - (TT - Q * (a ^ 2 * G))| := by congr 1; ring
        _ ≤ |Q * (1 - a ^ 2 * G)| + |TT - Q * (a ^ 2 * G)| := abs_sub _ _
        _ ≤ _ := by linarith
    have b7 : |Q * (a ^ 2 * (Gt - G))| ≤ a ^ 3 * (11107 / 10 ^ 12) := by
      rw [abs_mul, abs_mul, hQa, abs_of_nonneg hs0, abs_sub_comm]
      calc a * (a ^ 2 * |G - Gt|) ≤ a * (a ^ 2 * (11107 / 10 ^ 12)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk hs0) ha0
        _ = _ := by ring
    have b8 : a ^ 25 / (25 * (1 - a ^ 2)) ≤ a ^ 3 * (2137 / 10000 * u) := by
      have p11 : (a ^ 2) ^ 11 ≤ (2500011 / 10000000) ^ 11 := pow_le_pow_left₀ hs0 hs1 11
      have h3 := pow_nonneg ha0 3
      rw [show a ^ 25 = a ^ 3 * (a ^ 2) ^ 11 by ring, div_le_iff₀ (by nlinarith)]
      calc a ^ 3 * (a ^ 2) ^ 11 ≤ a ^ 3 * (2500011 / 10000000) ^ 11 := mul_le_mul_of_nonneg_left p11 h3
        _ ≤ a ^ 3 * (2137 / 10000 * u * (25 * (1 - 2500011 / 10000000))) :=
          mul_le_mul_of_nonneg_left (by rw [hu]; norm_num) h3
        _ = a ^ 3 * (2137 / 10000 * u) * (25 * (1 - 2500011 / 10000000)) := by ring
        _ ≤ a ^ 3 * (2137 / 10000 * u) * (25 * (1 - a ^ 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg h3 (mul_nonneg (by norm_num) u_pos.le))
    have t9 := mul_le_mul_of_nonneg_left b6 u_pos.le
    calc |P - AT| = |(P - (Q - TT)) - (TT - Q * (a ^ 2 * G)) + Q * (a ^ 2 * (Gt - G)) -
          (AT - (Q - Q * (a ^ 2 * Gt)))| := by congr 1; ring
      _ ≤ |P - (Q - TT)| + |TT - Q * (a ^ 2 * G)| + |Q * (a ^ 2 * (Gt - G))| +
          |AT - (Q - Q * (a ^ 2 * Gt))| := by
        refine le_trans (abs_sub _ _) (add_le_add_right ?_ _)
        exact le_trans (abs_add _ _) (add_le_add_right (abs_sub _ _) _)
      _ ≤ _ := by
        have hT := le_trans htay b8
        rw [show u * a * (10001 / 10000 + 21 / 10 * a ^ 2) =
          u * a * (10001 / 10000) + u * (21 / 10) * a ^ 3 by ring]
        have h3 := pow_nonneg ha0 3
        rw [hu] at t9 rp b5 hT ⊢
        linarith
  · -- `|q| < 2^-100`: `r2`, `w` and `tt` are zero, and `p = q - 0`.
    have hlt : a < 1 / 2 ^ 100 := lt_of_not_le hreg
    have ha2 : a ^ 2 ≤ 1 / 2 ^ 200 := by
      rw [sq]; have := mul_le_mul hlt.le hlt.le ha0 (by norm_num); norm_num at this ⊢; linarith
    have hy0 : Yv = 0 := gY (by
      have := abs_sub_abs_le_abs_sub Yv (a ^ 2); rw [abs_of_nonneg hs0] at this
      rw [hu] at ey; norm_num at ha2 ⊢; linarith)
    have hw0 : W = 0 := gW (by
      rw [hy0, zero_mul, sub_zero, abs_zero, mul_zero, zero_add] at ew; linarith)
    have ht0 : TT = 0 := gT (by
      rw [hw0, mul_zero, sub_zero, abs_zero, mul_zero, zero_add] at et; linarith)
    rw [ht0, sub_zero, ← ha] at rp
    have h3 : a ^ 3 / (3 * (1 - a ^ 2)) ≤ a * (1 / 10000 * u) := by
      rw [div_le_iff₀ (by nlinarith), show a ^ 3 = a * a ^ 2 by ring]
      have : a ^ 2 ≤ 1 / 10000 * u * (3 * (1 - a ^ 2)) := by rw [hu]; norm_num at ha2 ⊢; nlinarith
      calc a * a ^ 2 ≤ a * (1 / 10000 * u * (3 * (1 - a ^ 2))) := mul_le_mul_of_nonneg_left this ha0
        _ = _ := by ring
    have := abs_sub_le P Q AT
    rw [abs_sub_comm Q AT] at this
    have : 0 ≤ u * a * (21 / 10 * a ^ 2) := by have := u_pos; positivity
    nlinarith

set_option maxHeartbeats 1000000 in
/-- **The polynomial** of the program against `arctan`, for `q² ≤ 0.2500011`. -/
theorem poly (q : BitVec 32) (hq : isFinite q = true) (hqa : toReal q ^ 2 ≤ 2500011 / 10000000) :
    isFinite (Atan2.pVal rne q) = true ∧ |toReal (Atan2.pVal rne q) - Real.arctan (toReal q)| ≤
      u * |toReal q| * (10001 / 10000 + 21 / 10 * toReal q ^ 2) := by
  set Q := toReal q
  set a := |Q| with ha
  have hu := u_val
  have hthr : (4 : ℝ) < overflowThreshold := by unfold overflowThreshold; norm_num
  have hs : a ^ 2 = Q ^ 2 := sq_abs Q
  have hs1 : a ^ 2 ≤ 2500011 / 10000000 := hs ▸ hqa
  have hs0 := sq_nonneg a
  have hQ1 : |Q| < 1 := by
    rw [← ha]; nlinarith [abs_nonneg Q]
  -- `r2 = q·q`
  obtain ⟨fr, rr⟩ := mul_err q q hq hq (by
    rw [abs_mul, ← ha, ← sq]; linarith)
  have ey : |toReal (mul q q) - a ^ 2| ≤ u * a ^ 2 + 1 / 2 ^ 150 := by
    have e1 : toReal q * toReal q = a ^ 2 := by rw [ha, sq_abs]; ring
    have := rr.abs_sub_le; rwa [e1, abs_of_nonneg hs0] at this
  set Yv := toReal (mul q q)
  have eY : |Yv - a ^ 2| ≤ u * (25001 / 100000) + 1 / 2 ^ 150 := by
    have : u * a ^ 2 ≤ u * (25001 / 100000) := mul_le_mul_of_nonneg_left (by linarith) u_pos.le
    linarith
  have hY : |Yv| ≤ 2502 / 10000 := by
    have := abs_sub_abs_le_abs_sub Yv (a ^ 2); rw [abs_of_nonneg hs0] at this
    rw [hu] at eY; norm_num at eY ⊢; linarith
  -- `h`
  obtain ⟨fH, eh, gh0, gh1⟩ := horner (mul q q) fr hY (a ^ 2) hs0 (by linarith) eY
  set H := toReal (SinCos.hornerAltVal rne (mul q q) (Atan2.coeffs.map (Atan2.litVal rne)))
  have hH : |H| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub H (gbin (a ^ 2)); rw [abs_of_nonneg gh0] at this
    norm_num at gh1 eh; linarith
  have hYH : |Yv * H| ≤ 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg Yv, abs_nonneg H]
  -- `w = r2·h`
  obtain ⟨fw, rw'⟩ := mul_err (mul q q) _ fr fH (by linarith)
  have ew := rw'.abs_sub_le
  set W := toReal (mul (mul q q) (SinCos.hornerAltVal rne (mul q q) (Atan2.coeffs.map (Atan2.litVal rne))))
  have hW : |W| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub W (Yv * H)
    have : u * |Yv * H| ≤ u := by nlinarith [u_pos]
    rw [hu] at *; norm_num at *; linarith
  have hQW : |Q * W| ≤ 2 := by rw [abs_mul]; nlinarith [abs_nonneg Q, abs_nonneg W]
  -- `tt = q·w`
  obtain ⟨ft, rt⟩ := mul_err q _ hq fw (by linarith)
  have et := rt.abs_sub_le
  set TT := toReal (mul q (mul (mul q q) (SinCos.hornerAltVal rne (mul q q) (Atan2.coeffs.map (Atan2.litVal rne)))))
  have hT : |TT| ≤ 3 := by
    have := abs_sub_abs_le_abs_sub TT (Q * W)
    have : u * |Q * W| ≤ u * 2 := mul_le_mul_of_nonneg_left hQW u_pos.le
    rw [hu] at *; norm_num at *; linarith
  -- `p = q - tt`
  obtain ⟨fp, rp⟩ := SinCosBound.sub_rel' q _ hq ft (by
    have := abs_sub Q TT; linarith)
  have htay := arctan_tail Q hQ1 12
  rw [taylor_eq, ← hs, ← ha, show 2 * 12 + 1 = 25 by norm_num] at htay
  norm_num at htay
  have hts := arctan_sub_self Q hQ1
  rw [← hs, ← ha] at hts
  have hk := kappa (a ^ 2) (by rw [abs_of_nonneg hs0]; linarith)
  unfold Atan2.pVal
  rw [LogBound.rne_sub, LogBound.rne_mul]
  refine ⟨fp, ?_⟩
  rw [← hs]
  exact poly_real ha hs1 ey eh gh0 gh1 ew et rp hk htay hts
    (SinCosBound.toReal_eq_zero _) (SinCosBound.toReal_eq_zero _)
    (SinCosBound.toReal_eq_zero _)

/-! ## The two branches -/

/-- The polynomial's error, the step from `q` to `ρ` and `|ρ| ≤ m·|arctan ρ|`, over the reals. -/
theorem branch_real {P Q ρ φ AQ c m Qm : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 20001 / 10000) (hm0 : 0 ≤ m)
    (hm : m ≤ 9 / 8) (hQ2 : Q ^ 2 ≤ Qm) (hQm : Qm ≤ 1)
    (hK : (10001 / 10000 + 21 / 10 * Qm + c) * m ≤ 33742 / 10000)
    (hp : |P - AQ| ≤ u * |Q| * (10001 / 10000 + 21 / 10 * Q ^ 2)) (hl : |AQ - φ| ≤ |Q - ρ|)
    (hq : |Q - ρ| ≤ c * u * |ρ| + 1 / 2 ^ 150) (hρ : |ρ| ≤ m * |φ|) :
    |P - φ| ≤ 338 / 100 * u * |φ| + 10001 / 10000 / 2 ^ 150 := by
  obtain ⟨L, hLd⟩ : ∃ L : ℝ, L = 10001 / 10000 + 21 / 10 * Qm := ⟨_, rfl⟩
  rw [← hLd] at hK
  have u0 := u_pos.le
  have hL0 : 0 ≤ L := by linarith [le_trans (sq_nonneg Q) hQ2]
  have hL : 10001 / 10000 + 21 / 10 * Q ^ 2 ≤ L := by linarith
  have hL1 : L ≤ 32 / 10 := by linarith
  have hQ : |Q| ≤ (1 + c * u) * |ρ| + 1 / 2 ^ 150 := by
    have := abs_sub_abs_le_abs_sub Q ρ; linarith
  have e1 : u * |Q| * (10001 / 10000 + 21 / 10 * Q ^ 2) ≤ u * ((1 + c * u) * |ρ| + 1 / 2 ^ 150) * L :=
    mul_le_mul (mul_le_mul_of_nonneg_left hQ u0) hL (by nlinarith [sq_nonneg Q, abs_nonneg Q])
      (by positivity)
  have e2 : |ρ| * (L * (1 + c * u) + c) ≤ m * |φ| * (L * (1 + c * u) + c) :=
    mul_le_mul_of_nonneg_right hρ (by positivity)
  have e3 : m * (L * (1 + c * u) + c) ≤ 338 / 100 := by
    have h1 : L * c * m ≤ 32 / 10 * (20001 / 10000) * (9 / 8) :=
      mul_le_mul (mul_le_mul hL1 hc hc0 (by norm_num)) hm hm0 (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left h1 u0
    rw [u_val] at h2 ⊢
    nlinarith
  have e4 : u * (m * |φ| * (L * (1 + c * u) + c)) ≤ u * (338 / 100 * |φ|) := by
    apply mul_le_mul_of_nonneg_left _ u0
    have := mul_le_mul_of_nonneg_left e3 (abs_nonneg φ)
    linarith
  have e5 : u * L * (1 / 2 ^ 150) ≤ 1 / 10000 / 2 ^ 150 := by
    have : u * L ≤ 1 / 10000 := by
      have := mul_le_mul_of_nonneg_left hL1 u0
      rw [u_val] at this ⊢; linarith
    have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ 1 / 2 ^ 150 by norm_num)
    linarith
  have := abs_sub_le P AQ φ
  have e6 : u * ((1 + c * u) * |ρ| + 1 / 2 ^ 150) * L + (c * u * |ρ| + 1 / 2 ^ 150) =
      u * (|ρ| * (L * (1 + c * u) + c)) + u * L * (1 / 2 ^ 150) + 1 / 2 ^ 150 := by ring
  have e7 := mul_le_mul_of_nonneg_left e2 u0
  linarith

/-- **The two branches**: `p` against `φ`, where `arctan(n2/d2) = φ` (no fold, `0 ≤ φ ≤ 1/2`) or
`π/4 + φ` (fold, `-0.32176 ≤ φ ≤ 0`), within `3.38·u·|φ| + 1.0001·2^-150`. -/
theorem branch {n2 d2 : BitVec 32} (hn : isFinite n2 = true) (hd : isFinite d2 = true)
    (h0 : 0 ≤ toReal n2) (hnd : toReal n2 ≤ toReal d2) (hd0 : 0 < toReal d2)
    (hd1 : toReal d2 < 2 ^ 126) :
    isFinite (Atan2.pVal rne (Atan2.qVal rne (n2, d2))) = true ∧ ∃ φ : ℝ,
      Real.arctan (toReal n2 / toReal d2) = (if Atan2.foldB rne (n2, d2) then Real.pi / 4 else 0) + φ ∧
      |toReal (Atan2.pVal rne (Atan2.qVal rne (n2, d2))) - φ| ≤
        338 / 100 * u * |φ| + 10001 / 10000 / 2 ^ 150 ∧
      (if Atan2.foldB rne (n2, d2) then -(32176 / 100000) ≤ φ ∧ φ ≤ 0 else 0 ≤ φ ∧ φ ≤ 1 / 2) := by
  have hu := u_val
  rw [qVal_eq, foldB_eq hn hd (by rw [abs_of_nonneg h0]; linarith)]
  simp only
  by_cases hf : toReal d2 < 2 * toReal n2
  · simp only [hf, decide_true, if_true]
    obtain ⟨fq, eq, l, r⟩ := q_fold hn hd hf hnd hd1
    set ρ := (toReal n2 - toReal d2) / (toReal n2 + toReal d2)
    set Q := toReal (div (sub n2 d2) (add n2 d2))
    have hρ3 : |ρ| ≤ 1 / 3 := by rw [abs_le]; constructor <;> linarith
    have hQ : |Q| ≤ 3333334 / 10000000 := by
      have := abs_sub_abs_le_abs_sub Q ρ
      have : 20001 / 10000 * u * |ρ| ≤ 20001 / 10000 * u * (1 / 3) :=
        mul_le_mul_of_nonneg_left hρ3 (mul_nonneg (by norm_num) u_pos.le)
      rw [hu] at *; norm_num at *; linarith
    have hQ2 : Q ^ 2 ≤ 1111112 / 10000000 := by
      rw [← sq_abs]; nlinarith [abs_nonneg Q]
    obtain ⟨fp, ep⟩ := poly _ fq (by linarith)
    refine ⟨fp, Real.arctan ρ, ?_, ?_, ?_⟩
    · have hN : 0 < toReal n2 := by linarith
      rw [fold_eq _ (div_pos hN hd0)]
      congr 2
      show _ = (toReal n2 - toReal d2) / (toReal n2 + toReal d2)
      field_simp
    · have hm := abs_le_arctan ρ (1 / 9) (by rw [← sq_abs]; nlinarith [abs_nonneg ρ]) (by norm_num)
      refine branch_real (c := 20001 / 10000) (m := 24 / 23) (Qm := 1111112 / 10000000) (by norm_num) le_rfl
        (by norm_num) (by norm_num) hQ2 (by norm_num) (by norm_num) ep (arctan_lip _ _) eq ?_
      norm_num at hm; linarith
    · have := Real.arctan_le_arctan r; rw [Real.arctan_zero] at this
      have h3 := Real.arctan_le_arctan (show -(1 / 3) ≤ ρ by linarith)
      rw [Real.arctan_neg] at h3
      exact ⟨by linarith [arctan_third], this⟩
  · simp only [hf, decide_false, if_false]
    obtain ⟨fq, eq⟩ := q_direct hn hd h0 hd0 hnd
    set ρ := toReal n2 / toReal d2
    set Q := toReal (div n2 d2)
    have hρ0 : 0 ≤ ρ := div_nonneg h0 hd0.le
    have hρ2 : ρ ≤ 1 / 2 := by rw [div_le_iff₀ hd0]; linarith
    have hQ : |Q| ≤ 5000001 / 10000000 := by
      have := abs_sub_abs_le_abs_sub Q ρ
      have : u * ρ ≤ u * (1 / 2) := mul_le_mul_of_nonneg_left hρ2 u_pos.le
      rw [abs_of_nonneg hρ0] at *; rw [hu] at *; norm_num at *; linarith
    have hQ2 : Q ^ 2 ≤ 2500011 / 10000000 := by
      rw [← sq_abs]; nlinarith [abs_nonneg Q]
    obtain ⟨fp, ep⟩ := poly _ fq hQ2
    refine ⟨fp, Real.arctan ρ, by simp, ?_, ?_⟩
    · have hm := abs_le_arctan ρ (1 / 4) (by nlinarith) (by norm_num)
      refine branch_real (c := 1) (m := 9 / 8) (Qm := 2500011 / 10000000) (by norm_num) (by norm_num)
        (by norm_num) le_rfl hQ2 (by norm_num) (by norm_num) ep (arctan_lip _ _)
        (by rw [abs_of_nonneg hρ0, one_mul]; exact eq) ?_
      norm_num at hm; linarith
    · have := Real.arctan_le_arctan hρ0; rw [Real.arctan_zero] at this
      have h3 := arctan_lip ρ 0
      rw [Real.arctan_zero, sub_zero, sub_zero, abs_of_nonneg hρ0, abs_of_nonneg this] at h3
      exact ⟨this, by linarith⟩

/-! ## The angle -/

/-- `arg (X + b·i) = arctan (b/X)` for `X > 0` (`Complex.tan_arg`, `Real.arctan_tan`). -/
theorem arg_right (X b : ℝ) (hX : 0 < X) : Complex.arg ⟨X, b⟩ = Real.arctan (b / X) := by
  have h := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff (z := ⟨X, b⟩) |>.2 (Or.inl hX))
  have e := Complex.tan_arg ⟨X, b⟩
  simp only at e
  rw [← e, Real.arctan_tan h.1 h.2]

/-- `arg (X + b·i) = π/2 - arctan (X/b)` for `b > 0` (`Real.tan_pi_div_two_sub`). -/
theorem arg_up (X b : ℝ) (hb : 0 < b) : Complex.arg ⟨X, b⟩ = Real.pi / 2 - Real.arctan (X / b) := by
  have h0 : 0 ≤ Complex.arg ⟨X, b⟩ := Complex.arg_nonneg_iff.2 hb.le
  have h1 : Complex.arg ⟨X, b⟩ ≠ 0 := fun h => by
    have := (Complex.arg_eq_zero_iff.1 h).2; simp only at this; linarith
  have h2 : Complex.arg ⟨X, b⟩ < Real.pi := Complex.arg_lt_pi_iff.2 (Or.inr (show b ≠ 0 from hb.ne'))
  have e := Complex.tan_arg ⟨X, b⟩
  simp only at e
  have e2 : X / b = Real.tan (Real.pi / 2 - Complex.arg ⟨X, b⟩) := by
    rw [Real.tan_pi_div_two_sub, e, inv_div]
  rw [e2, Real.arctan_tan (by linarith) (by linarith [lt_of_le_of_ne h0 (Ne.symm h1)])]
  ring

/-- **`arg` as an arctangent**, for `b ≥ 0`, by the sign `sx` of `x` and the swap `|X| < b`. -/
theorem arg_eq (X b : ℝ) (hb : 0 ≤ b) (sx : Bool) (hs1 : sx = true → X ≤ 0)
    (hs2 : sx = false → 0 ≤ X) (h0 : ¬(X = 0 ∧ b = 0)) :
    Complex.arg ⟨X, b⟩ = (if |X| < b then Real.pi / 2 else if sx then Real.pi else 0) +
      sgn (sx != decide (|X| < b)) * Real.arctan (if |X| < b then |X| / b else b / |X|) := by
  by_cases hw : |X| < b
  · have hb0 : 0 < b := lt_of_le_of_lt (abs_nonneg X) hw
    rw [arg_up X b hb0]
    cases sx
    · rw [abs_of_nonneg (hs2 rfl)] at hw ⊢; simp [hw, sgn]; ring
    · rw [abs_of_nonpos (hs1 rfl)] at hw ⊢; simp [hw, sgn, neg_div, Real.arctan_neg]; ring
  · cases sx
    · have hX : 0 < X := lt_of_le_of_ne (hs2 rfl) (fun h => h0 ⟨h.symm, by
        rw [← h, abs_zero] at hw; linarith⟩)
      rw [abs_of_pos hX] at hw ⊢; rw [arg_right X b hX]; simp [hw, sgn]
    · have hX : X < 0 := lt_of_le_of_ne (hs1 rfl) (fun h => h0 ⟨h, by
        rw [h, abs_zero] at hw; linarith⟩)
      rw [abs_of_neg hX] at hw ⊢
      simp only [hw, if_false, decide_false, sgn, bne_self_eq_false, Bool.bne_false, if_true]
      rcases hb.lt_or_eq with hb0 | hb0
      · rw [arg_up X b hb0, show X / b = -(b / -X)⁻¹ by field_simp, Real.arctan_neg,
          Real.arctan_inv_of_pos (div_pos hb0 (by linarith))]
        ring
      · subst hb0
        rw [Complex.arg_eq_pi_iff.2 ⟨hX, rfl⟩]; simp

/-- The angle of the statement: `Complex.arg (x + y·i)`, and `-π` for `y = -0`, `x < 0`. -/
noncomputable def theta (y x : BitVec 32) : ℝ :=
  if signBit y = true ∧ toReal y = 0 ∧ toReal x < 0 then -Real.pi
  else Complex.arg ⟨toReal x, toReal y⟩

/-- `theta` is the angle of `(x, |y|)` with the sign bit of `y` (`Complex.arg_conj`). -/
theorem theta_eq (y x : BitVec 32) :
    theta y x = sgn (signBit y) * Complex.arg ⟨toReal x, |toReal y|⟩ := by
  unfold theta
  cases hs : signBit y
  · have : 0 ≤ toReal y := by rw [toReal_of_signBit y hs]; positivity
    simp [sgn, abs_of_nonneg this]
  · have hY : toReal y ≤ 0 := by
      rw [toReal_eq, hs]; simp only [sgn, if_true, neg_one_mul, neg_nonpos]; positivity
    simp only [sgn, if_true, true_and, neg_one_mul]
    rcases hY.lt_or_eq with hY | hY
    · rw [if_neg (by intro h; linarith [h.1]), abs_of_neg hY]
      have e : (⟨toReal x, toReal y⟩ : ℂ) = (starRingEnd ℂ) ⟨toReal x, -toReal y⟩ := by
        apply Complex.ext <;> simp
      rw [e, Complex.arg_conj, if_neg]
      intro h; have := (Complex.arg_eq_pi_iff.1 h).2; simp only at this; linarith
    · rw [hY, abs_zero]
      by_cases hX : toReal x < 0
      · rw [if_pos ⟨rfl, hX⟩, Complex.arg_eq_pi_iff.2 ⟨hX, rfl⟩]
      · rw [if_neg (fun h => hX h.2), Complex.arg_eq_zero_iff.2 ⟨not_lt.1 hX, rfl⟩, neg_zero]

/-! ## The offsets and the reconstruction -/

/-- The offset `K` by the sign of `x`, the swap and the fold. -/
noncomputable def kOf (sx sw fo : Bool) : ℝ :=
  (if sw then Real.pi / 2 else if sx then Real.pi else 0) + sgn (sx != sw) * (if fo then Real.pi / 4 else 0)

set_option maxRecDepth 100000 in
theorem klits : Atan2.litVal rne Atan2.pio4Hi = 0x3F490FDB ∧ Atan2.litVal rne Atan2.pio2Hi = 0x3FC90FDB ∧
    Atan2.litVal rne Atan2.tpio4Hi = 0x4016CBE4 ∧ Atan2.litVal rne Atan2.piHi = 0x40490FDB ∧
    Atan2.litVal rne Atan2.pio4Lo = 0x32BBBD2E ∧ Atan2.litVal rne Atan2.pio2Lo = 0x333BBD2E ∧
    Atan2.litVal rne Atan2.tpio4Lo = 0x31CCDE2E ∧ Atan2.litVal rne Atan2.piLo = 0x33BBBD2E := by
  decide +kernel

theorem kv : toReal 0x3F490FDB = 13176795 / 2 ^ 24 ∧ toReal 0x3FC90FDB = 13176795 / 2 ^ 23 ∧
    toReal 0x4016CBE4 = 9882596 / 2 ^ 22 ∧ toReal 0x40490FDB = 13176795 / 2 ^ 22 ∧
    toReal 0x32BBBD2E = 12303662 / 2 ^ 49 ∧ toReal 0x333BBD2E = 12303662 / 2 ^ 48 ∧
    toReal 0x31CCDE2E = 13426222 / 2 ^ 51 ∧ toReal 0x33BBBD2E = 12303662 / 2 ^ 47 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [toReal_bits _ (13176795 * 2 ^ 125) (by decide +kernel) (by decide +kernel)]; norm_num
  · rw [toReal_bits _ (13176795 * 2 ^ 126) (by decide +kernel) (by decide +kernel)]; norm_num
  · rw [toReal_bits _ (9882596 * 2 ^ 127) (by decide +kernel) (by decide +kernel)]; norm_num
  · rw [toReal_bits _ (13176795 * 2 ^ 127) (by decide +kernel) (by decide +kernel)]; norm_num
  · rw [toReal_bits _ (12303662 * 2 ^ 100) (by decide +kernel) (by decide +kernel)]; norm_num
  · rw [toReal_bits _ (12303662 * 2 ^ 101) (by decide +kernel) (by decide +kernel)]; norm_num
  · rw [toReal_bits _ (13426222 * 2 ^ 98) (by decide +kernel) (by decide +kernel)]; norm_num
  · rw [toReal_bits _ (12303662 * 2 ^ 102) (by decide +kernel) (by decide +kernel)]; norm_num

set_option maxRecDepth 100000 in
/-- **The offsets** `khi` and `klo`: finite, `klo` small, `khi - klo` within `4·10^-15` of `K`
(`π` to 20 digits), and `K ≥ π/4` (fold) or `K ≥ π/2` (no fold), except the first octant. -/
theorem offsets {x : BitVec 32} (hx : isFinite x = true) (sw fo : Bool)
    (h : (signBit x || sw || fo) = true) :
    isFinite (Atan2.offsetV rne x sw fo Atan2.zero Atan2.pio4Hi Atan2.pio2Hi Atan2.tpio4Hi Atan2.piHi) = true ∧
    isFinite (Atan2.offsetV rne x sw fo Atan2.zero Atan2.pio4Lo Atan2.pio2Lo Atan2.tpio4Lo Atan2.piLo) = true ∧
    |toReal (Atan2.offsetV rne x sw fo Atan2.zero Atan2.pio4Lo Atan2.pio2Lo Atan2.tpio4Lo Atan2.piLo)| ≤
      1 / 10 ^ 7 ∧
    |toReal (Atan2.offsetV rne x sw fo Atan2.zero Atan2.pio4Hi Atan2.pio2Hi Atan2.tpio4Hi Atan2.piHi)| ≤ 4 ∧
    |toReal (Atan2.offsetV rne x sw fo Atan2.zero Atan2.pio4Hi Atan2.pio2Hi Atan2.tpio4Hi Atan2.piHi) -
      toReal (Atan2.offsetV rne x sw fo Atan2.zero Atan2.pio4Lo Atan2.pio2Lo Atan2.tpio4Lo Atan2.piLo) -
      kOf (signBit x) sw fo| ≤ 4 / 10 ^ 15 ∧
    (if fo then Real.pi / 4 ≤ kOf (signBit x) sw fo else Real.pi / 2 ≤ kOf (signBit x) sw fo) ∧
    (kOf (signBit x) sw fo ≤ 3 * Real.pi / 4 ∨ (signBit x = true ∧ sw = false ∧ fo = false)) := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := klits
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8⟩ := kv
  have l : ∀ {k : Evidentc.Ir.FExpr} {b : BitVec 32} {r : ℝ}, Atan2.litVal rne k = b → isFinite b = true →
      toReal b = r → isFinite (Atan2.litVal rne k) = true ∧ toReal (Atan2.litVal rne k) = r :=
    fun h1 h2 h3 => h1 ▸ ⟨h2, h3⟩
  obtain ⟨f1, w1⟩ := l k1 (by decide) v1
  obtain ⟨f2, w2⟩ := l k2 (by decide) v2
  obtain ⟨f3, w3⟩ := l k3 (by decide) v3
  obtain ⟨f4, w4⟩ := l k4 (by decide) v4
  obtain ⟨f5, w5⟩ := l k5 (by decide) v5
  obtain ⟨f6, w6⟩ := l k6 (by decide) v6
  obtain ⟨f7, w7⟩ := l k7 (by decide) v7
  obtain ⟨f8, w8⟩ := l k8 (by decide) v8
  obtain ⟨f0, w0⟩ := l lits.1 zero_fin SinCosBound.zerov
  obtain ⟨p1, p2⟩ := SinCosBound.pi_bounds
  unfold Atan2.offsetV
  rw [negV_fin hx, negV_fin hx]
  generalize signBit x = sx at h ⊢
  cases sx <;> cases sw <;> cases fo <;> (try simp at h) <;>
    simp [kOf, sgn, f0, f1, f2, f3, f4, f5, f6, f7, f8, w0, w1, w2, w3, w4, w5, w6, w7, w8, abs_le] <;>
    norm_num at p1 p2 ⊢ <;> (repeat' apply And.intro) <;> linarith

/-- **The reconstruction** `w = khi + (s - klo)`, rounded twice, against `A ≈ K + ψ`. -/
theorem recon_real {A K ψ S V Wv Kh Kl : ℝ}
    (hS : |S - ψ| ≤ 338 / 100 * u * |ψ| + 10001 / 10000 / 2 ^ 150)
    (hV : |V - (S - Kl)| ≤ u * |S - Kl|) (hW : |Wv - (Kh + V)| ≤ u * |Kh + V|)
    (hKl : |Kl| ≤ 1 / 10 ^ 7) (hK : |Kh - Kl - K| ≤ 4 / 10 ^ 15) (hA : |A - (K + ψ)| ≤ 1 / 2 ^ 270)
    (hα : |ψ| ≤ 6941 / 10000 * (K + ψ)) (hA0 : 46 / 100 ≤ K + ψ) :
    |Wv - A| ≤ 41 / 10 * u * A := by
  have u0 := u_pos.le
  have h1 : |S - Kl| ≤ |S - ψ| + |ψ| + |Kl| := by
    have := abs_sub_le S ψ Kl; have := abs_sub (ψ) Kl; linarith
  have e1 := mul_le_mul_of_nonneg_left h1 u0
  have hD : |Kh + V - (K + ψ)| ≤ u * |S - Kl| + 4 / 10 ^ 15 + |S - ψ| := by
    calc |Kh + V - (K + ψ)| = |(V - (S - Kl)) + (Kh - Kl - K) + (S - ψ)| := by congr 1; ring
      _ ≤ |V - (S - Kl)| + |Kh - Kl - K| + |S - ψ| := abs_add_three _ _ _
      _ ≤ _ := by linarith
  have hKV : |Kh + V| ≤ (K + ψ) + |Kh + V - (K + ψ)| := by
    have := abs_sub_abs_le_abs_sub (Kh + V) (K + ψ); rw [abs_of_pos (show (0 : ℝ) < K + ψ by linarith)] at this; linarith
  have e2 := mul_le_mul_of_nonneg_left hKV u0
  have e3 := mul_le_mul_of_nonneg_left hD u0
  have e4 := mul_le_mul_of_nonneg_left hS u0
  have e5 := mul_le_mul_of_nonneg_left e4 u0
  have e6 := mul_le_mul_of_nonneg_left hKl u0
  have h2 := abs_sub_le Wv (Kh + V) A
  rw [abs_sub_comm (Kh + V) A] at h2
  have h3 := abs_sub_le A (K + ψ) (Kh + V)
  rw [abs_sub_comm (K + ψ) (Kh + V)] at h3
  have hA1 := (abs_le.1 hA).1
  rw [u_val] at *
  linarith

/-- The first octant (`w = p`, exactly) over the reals. -/
theorem zero_real {A φ P : ℝ} (hP : |P - φ| ≤ 338 / 100 * u * |φ| + 10001 / 10000 / 2 ^ 150)
    (hφ : 0 ≤ φ) (hA : |A - φ| ≤ 1 / 2 ^ 270) : |P - A| ≤ 41 / 10 * u * A + 1 / 2 ^ 149 := by
  have := abs_sub_le P φ A
  rw [abs_sub_comm φ A, abs_of_nonneg hφ] at *
  have hA1 := (abs_le.1 hA).1
  have e := mul_le_mul_of_nonneg_left (show φ ≤ A + 1 / 2 ^ 270 by linarith) u_pos.le
  rw [u_val] at *
  nlinarith

/-- **The top of the range**: when `K + ψ + 5·u·|ψ| ≤ π`, `khi + v` is at most `π + 10^-13` and
`w` is below `fl(π) + 2^-22`. -/
theorem top_real {K ψ S V Wv Kh Kl : ℝ}
    (hS : |S - ψ| ≤ 338 / 100 * u * |ψ| + 10001 / 10000 / 2 ^ 150)
    (hV : |V - (S - Kl)| ≤ u * |S - Kl|) (hW : |Wv - (Kh + V)| ≤ u * |Kh + V|)
    (hKl : |Kl| ≤ 1 / 10 ^ 7) (hK : |Kh - Kl - K| ≤ 4 / 10 ^ 15) (hψ : |ψ| ≤ 1) (h0 : 0 ≤ K + ψ)
    (hKψ : K + ψ + 5 * u * |ψ| ≤ Real.pi) : Wv < 13176796 / 2 ^ 22 := by
  have u0 := u_pos.le
  have h1 : |S - Kl| ≤ |S - ψ| + |ψ| + |Kl| := by
    have := abs_sub_le S ψ Kl; have := abs_sub (ψ) Kl; linarith
  have e1 := mul_le_mul_of_nonneg_left h1 u0
  have e4 := mul_le_mul_of_nonneg_left hS u0
  have e6 := mul_le_mul_of_nonneg_left hKl u0
  have e7 := mul_le_mul_of_nonneg_left hψ u0
  have := abs_le.1 hV; have := abs_le.1 hK; have := abs_le.1 hS
  have := neg_abs_le ψ; have := le_abs_self ψ
  obtain ⟨p1, p2⟩ := SinCosBound.pi_bounds
  have ht : |Kh + V| ≤ 4 := by
    rw [abs_le]; rw [u_val] at *; norm_num at *; constructor <;> linarith
  have e8 := mul_le_mul_of_nonneg_left ht u0
  have := abs_le.1 hW
  rw [u_val] at *; norm_num at *; linarith

/-- A finite value below `fl(π) + 2^-22` is at most `fl(π)`: above `2` the values are multiples
of `2^-22`. -/
theorem le_flpi {w : BitVec 32} (h : toReal w < 13176796 / 2 ^ 22) :
    toReal w ≤ 13176795 / 2 ^ 22 := by
  by_cases h2 : toReal w < 2
  · linarith
  have hv := toReal_of_signBit w (signBit_of_pos w (by linarith))
  have hu : 2 ^ (127 + 23) ≤ units w := by
    have : (2 : ℝ) ^ 150 ≤ units w := by
      have h2' := not_lt.1 h2
      rw [hv, le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ 149)] at h2'
      linarith [show (2 : ℝ) * 2 ^ 149 = 2 ^ 150 by norm_num]
    exact_mod_cast this
  obtain ⟨k, hk⟩ := SinCosBound.units_dvd w 127 hu
  have e : toReal w = k / 2 ^ 22 := by rw [hv, hk]; push_cast; field_simp; ring
  rw [e] at h ⊢
  have hk' : (k : ℝ) < 13176796 := by rwa [div_lt_div_iff_of_pos_right (by positivity)] at h
  have : k ≤ 13176795 := by
    have : k < 13176796 := by exact_mod_cast hk'
    omega
  exact div_le_div_of_nonneg_right (by exact_mod_cast this) (by positivity)

/-- `0 + v = v`, exactly, for a zero of either sign (as `SinCosBound.zero_sub_exact`). -/
theorem zero_add_exact (z v : BitVec 32) (hz : isFinite z = true) (hv : isFinite v = true)
    (h0 : toReal z = 0) : isFinite (add z v) = true ∧ toReal (add z v) = toReal v := by
  have e : add z v = add v z := by
    simp only [add, addWith, Bool.or_comm, Bool.and_comm, add_comm (signedUnits z)]
    have := not_isNaN_of_isFinite hz
    have := not_isNaN_of_isFinite hv
    have := not_isInf_of_isFinite hz
    have := not_isInf_of_isFinite hv
    simp_all
  rw [e]
  exact SinCosBound.add_zero_exact v z hv hz h0

/-- `|ψ| ≤ 0.6941·(K + ψ)` and `K + ψ ≥ 0.46` from `K ≥ M` and `|ψ| ≤ B`. -/
theorem alpha_bound {K ψ M B : ℝ} (hK : M ≤ K) (hψ : |ψ| ≤ B) (h1 : 16941 * B ≤ 6941 * M)
    (h2 : 46 / 100 + B ≤ M) : |ψ| ≤ 6941 / 10000 * (K + ψ) ∧ 46 / 100 ≤ K + ψ := by
  have := neg_abs_le ψ
  constructor <;> linarith

set_option maxHeartbeats 1000000 in
/-- **The reconstruction** `w = khi + (±p - klo)` against `A = K₀ + σ·(F + φ + ε)`, where
`arctan(n/d) = F + φ + ε` (`F = π/4` with the fold), for each sign of `x`, swap and fold. -/
theorem w_err {x p : BitVec 32} (hx : isFinite x = true) (hp : isFinite p = true) (sw fo : Bool)
    {A φ ε : ℝ} (hA : A = (if sw then Real.pi / 2 else if signBit x then Real.pi else 0) +
      sgn (signBit x != sw) * ((if fo then Real.pi / 4 else 0) + φ + ε))
    (hε : |ε| ≤ 1 / 2 ^ 270) (ep : |toReal p - φ| ≤ 338 / 100 * u * |φ| + 10001 / 10000 / 2 ^ 150)
    (hr : if fo then -(32176 / 100000) ≤ φ ∧ φ ≤ 0 else 0 ≤ φ ∧ φ ≤ 1 / 2) :
    isFinite (Atan2.wVal rne x sw fo p) = true ∧
      |toReal (Atan2.wVal rne x sw fo p) - A| ≤ 41 / 10 * u * A + 1 / 2 ^ 149 ∧
      |toReal (Atan2.wVal rne x sw fo p)| ≤ 13176795 / 2 ^ 22 := by
  have hthr : (16 : ℝ) < overflowThreshold := by unfold overflowThreshold; norm_num
  have hP : |toReal p| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (toReal p) φ
    have : |φ| ≤ 1 / 2 := by split_ifs at hr <;> rw [abs_le] <;> constructor <;> linarith
    have := mul_le_mul_of_nonneg_left this (mul_nonneg (by norm_num : (0 : ℝ) ≤ 338 / 100) u_pos.le)
    rw [u_val] at *; norm_num at *; linarith
  have hsp : isFinite (Atan2.negV rne x (if sw then p else rne.neg p) (if sw then rne.neg p else p)) = true ∧
      toReal (Atan2.negV rne x (if sw then p else rne.neg p) (if sw then rne.neg p else p)) =
        sgn (signBit x != sw) * toReal p := by
    rw [negV_fin hx, rne_neg]
    cases signBit x <;> cases sw <;> simp [sgn, isFinite_neg, toReal_neg, hp]
  unfold Atan2.wVal
  rw [LogBound.rne_add, LogBound.rne_sub]
  by_cases h3 : (signBit x || sw || fo) = true
  · obtain ⟨fkh, fkl, hKl, hKh, hK, hKm, hK3⟩ := offsets hx sw fo h3
    obtain ⟨fsp, vsp⟩ := hsp
    set S := toReal (Atan2.negV rne x (if sw then p else rne.neg p) (if sw then rne.neg p else p))
    set Kl := toReal (Atan2.offsetV rne x sw fo Atan2.zero Atan2.pio4Lo Atan2.pio2Lo Atan2.tpio4Lo Atan2.piLo)
    set Kh := toReal (Atan2.offsetV rne x sw fo Atan2.zero Atan2.pio4Hi Atan2.pio2Hi Atan2.tpio4Hi Atan2.piHi)
    have hS : |S| ≤ 1 := by rw [vsp, abs_sgn_mul]; exact hP
    have hT : |S - Kl| ≤ 2 := by have := abs_sub S Kl; norm_num at hKl; linarith
    obtain ⟨fv, hV⟩ := SinCosBound.sub_rel' _ _ fsp fkl (by linarith)
    obtain ⟨fw, hW⟩ := SinCosBound.add_rel _ _ fkh fv (by
      have hT' := mul_le_mul_of_nonneg_left hT u_pos.le
      have hu1 : u ≤ 1 := by rw [u_val]; norm_num
      have := abs_le.1 hV; have := abs_le.1 hKh; have := abs_le.1 hT
      rw [abs_lt]; constructor <;> linarith)
    refine ⟨fw, ?_⟩
    have hψ : |sgn (signBit x != sw) * φ| = |φ| := abs_sgn_mul _ _
    obtain ⟨p1, -⟩ := SinCosBound.pi_bounds
    norm_num at p1
    have hα : |sgn (signBit x != sw) * φ| ≤ 6941 / 10000 * (kOf (signBit x) sw fo + sgn (signBit x != sw) * φ) ∧
        46 / 100 ≤ kOf (signBit x) sw fo + sgn (signBit x != sw) * φ := by
      cases fo
      · simp only [Bool.false_eq_true, if_false] at hr hKm
        exact alpha_bound (B := 1 / 2) hKm (by rw [hψ, abs_le]; constructor <;> linarith) (by linarith) (by linarith)
      · simp only [if_true] at hr hKm
        exact alpha_bound (B := 32176 / 100000) hKm (by rw [hψ, abs_le]; constructor <;> linarith) (by linarith) (by linarith)
    have e1 : |S - sgn (signBit x != sw) * φ| ≤
        338 / 100 * u * |sgn (signBit x != sw) * φ| + 10001 / 10000 / 2 ^ 150 := by
      rw [vsp, ← mul_sub, abs_sgn_mul, hψ]; exact ep
    have e2 : A - (kOf (signBit x) sw fo + sgn (signBit x != sw) * φ) = sgn (signBit x != sw) * ε := by
      rw [hA, kOf]; ring
    have := recon_real (A := A) e1 hV hW hKl hK (by rw [e2, abs_sgn_mul]; exact hε) hα.1 hα.2
    have hφ1 : |φ| ≤ 1 / 2 := by split_ifs at hr <;> rw [abs_le] <;> constructor <;> linarith
    have hKψ : kOf (signBit x) sw fo + sgn (signBit x != sw) * φ +
        5 * u * |sgn (signBit x != sw) * φ| ≤ Real.pi := by
      rw [hψ]
      have hu5 : 5 * u * |φ| ≤ 5 * u * (1 / 2) := mul_le_mul_of_nonneg_left hφ1 (mul_nonneg (by norm_num) u_pos.le)
      rcases hK3 with hK3 | ⟨hsx, rfl, rfl⟩
      · have := neg_abs_le (sgn (signBit x != sw) * φ); have := le_abs_self (sgn (signBit x != sw) * φ)
        rw [hψ] at *
        have hu' : u ≤ 1 / 10 ^ 7 := by rw [u_val]; norm_num
        linarith
      · simp only [hsx, kOf, sgn, Bool.false_eq_true, if_false, if_true, bne_self_eq_false,
          Bool.bne_false, zero_add, mul_zero, add_zero, neg_one_mul] at hr ⊢
        rw [abs_of_nonneg hr.1]; rw [u_val]; nlinarith
    have hA2 := (abs_le.1 (show |A - (kOf (signBit x) sw fo + sgn (signBit x != sw) * φ)| ≤ 1 / 2 ^ 270 by
      rw [e2, abs_sgn_mul]; exact hε)).1
    have hlo := (abs_le.1 this).1
    have hup := top_real e1 hV hW hKl hK (by rw [hψ]; linarith) (by linarith) hKψ
    refine ⟨by linarith, abs_le.2 ⟨?_, le_flpi hup⟩⟩
    have hA0 : 0 ≤ A := by linarith [hα.2]
    rw [u_val] at hlo; norm_num at hlo ⊢; linarith
  · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h3
    obtain ⟨⟨hsx, hsw⟩, hfo⟩ := h3
    subst hsw hfo
    simp only [Atan2.offsetV, negV_fin hx, hsx, lits.1, Bool.false_eq_true, if_false] at hsp ⊢
    obtain ⟨fsp, vsp⟩ := hsp
    obtain ⟨fv, vv⟩ := SinCosBound.add_zero_exact _ (neg 0x00000000) fsp (by decide)
      (by rw [toReal_neg, SinCosBound.zerov, neg_zero])
    obtain ⟨fw, vw⟩ := zero_add_exact 0x00000000 _ zero_fin fv SinCosBound.zerov
    refine ⟨fw, ?_⟩
    show |toReal (add 0x00000000 (add p (neg 0x00000000))) - A| ≤ _ ∧
      |toReal (add 0x00000000 (add p (neg 0x00000000)))| ≤ _
    rw [vw, vv]
    simp only [hsx, Bool.false_eq_true, if_false] at hr hA
    simp only [sgn, bne_self_eq_false, Bool.false_eq_true, if_false, one_mul, zero_add] at hA
    have hφ : |A - φ| ≤ 1 / 2 ^ 270 := by rw [hA, add_sub_cancel_left]; exact hε
    refine ⟨zero_real ep hr.1 hφ, ?_⟩
    rw [abs_of_nonneg hr.1] at ep
    have := abs_le.1 ep
    have := mul_le_mul_of_nonneg_left hr.2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 338 / 100) u_pos.le)
    rw [abs_le]; rw [u_val] at *; norm_num at *; constructor <;> linarith

/-! ## The error bound -/

set_option maxHeartbeats 2000000 in
/-- **The value of `atan2_f32`** on a pair of finite values that are not both zero: finite,
within `4.1·u·|θ| + 2^-149` of `θ = theta y x`, and at most `fl(π)` in magnitude. -/
theorem atan2_value (y x : BitVec 32) (hy : isFinite y = true) (hx : isFinite x = true)
    (h0 : ¬(toReal y = 0 ∧ toReal x = 0)) :
    isFinite (Atan2.value rne y x) = true ∧
      |toReal (Atan2.value rne y x) - theta y x| ≤ 41 / 10 * u * |theta y x| + 1 / 2 ^ 149 ∧
      |toReal (Atan2.value rne y x)| ≤ 13176795 / 2 ^ 22 := by
  obtain ⟨hsw, fn, fd, vn, vd⟩ := nd_fin hy hx
  have hd0 : 0 < toReal (Atan2.ndVal rne y x).2 := by
    rw [vd]; split_ifs with h
    · exact lt_of_le_of_lt (abs_nonneg _) h
    · refine lt_of_le_of_ne (abs_nonneg _) (fun h1 => h0 ⟨abs_eq_zero.1 ?_, abs_eq_zero.1 h1.symm⟩)
      exact le_antisymm (by linarith) (abs_nonneg _)
  have hn0 : 0 ≤ toReal (Atan2.ndVal rne y x).1 := by rw [vn]; split_ifs <;> exact abs_nonneg _
  have hnd : toReal (Atan2.ndVal rne y x).1 ≤ toReal (Atan2.ndVal rne y x).2 := by
    rw [vn, vd]; split_ifs with h <;> linarith
  obtain ⟨f1, f2, g0, gnd, gd0, gd1, hR⟩ := scale_fin fn fd hn0 hnd hd0
  obtain ⟨fp, φ, hφ, ep, hr⟩ := branch f1 f2 g0 gnd gd0 gd1
  have hst : Atan2.st2 rne y x = Atan2.scale rne ((Atan2.ndVal rne y x).1, (Atan2.ndVal rne y x).2) := by
    unfold Atan2.st2; rw [nd1_fin fd hd0]
  -- the angle of `(x, |y|)`
  have hs1 : signBit x = true → toReal x ≤ 0 := fun h => by
    rw [toReal_eq, h]; simp only [sgn, if_true, neg_one_mul, neg_nonpos]; positivity
  have hs2 : signBit x = false → 0 ≤ toReal x := fun h => by rw [toReal_of_signBit x h]; positivity
  have harg := arg_eq (toReal x) |toReal y| (abs_nonneg _) (signBit x) hs1 hs2
    (fun h => h0 ⟨abs_eq_zero.1 h.2, h.1⟩)
  have hrat : (if |toReal x| < |toReal y| then |toReal x| / |toReal y| else |toReal y| / |toReal x|) =
      toReal (Atan2.ndVal rne y x).1 / toReal (Atan2.ndVal rne y x).2 := by
    rw [vn, vd]; split_ifs <;> rfl
  rw [hrat, ← hsw] at harg
  set ε := Real.arctan (toReal (Atan2.ndVal rne y x).1 / toReal (Atan2.ndVal rne y x).2) -
    Real.arctan (toReal (Atan2.scale rne ((Atan2.ndVal rne y x).1, (Atan2.ndVal rne y x).2)).1 /
      toReal (Atan2.scale rne ((Atan2.ndVal rne y x).1, (Atan2.ndVal rne y x).2)).2) with hεd
  have hε : |ε| ≤ 1 / 2 ^ 270 := by
    rw [hεd, abs_sub_comm]; exact le_trans (arctan_lip _ _) hR
  have hA : Complex.arg ⟨toReal x, |toReal y|⟩ =
      (if Atan2.swapB rne y x then Real.pi / 2 else if signBit x then Real.pi else 0) +
      sgn (signBit x != Atan2.swapB rne y x) *
        ((if Atan2.foldB rne ((Atan2.scale rne ((Atan2.ndVal rne y x).1, (Atan2.ndVal rne y x).2)).1,
          (Atan2.scale rne ((Atan2.ndVal rne y x).1, (Atan2.ndVal rne y x).2)).2)
          then Real.pi / 4 else 0) + φ + ε) := by
    rw [harg, ← hφ, hεd]; simp only [hsw, decide_eq_true_eq]; ring
  obtain ⟨fw, ew, hw⟩ := w_err hx fp _ _ hA hε ep hr
  have hA0 : 0 ≤ Complex.arg ⟨toReal x, |toReal y|⟩ := Complex.arg_nonneg_iff.2 (abs_nonneg _)
  unfold Atan2.value
  rw [guardV_fin hx, guardV_fin hy, negV_fin hy, rne_neg, hst, theta_eq]
  cases signBit y
  · simp only [Bool.false_eq_true, if_false, sgn, one_mul, abs_of_nonneg hA0]
    exact ⟨fw, ew, hw⟩
  · simp only [if_true, sgn, neg_one_mul, isFinite_neg, toReal_neg, abs_neg, abs_of_nonneg hA0,
      neg_sub_neg]
    refine ⟨fw, ?_, hw⟩
    rw [abs_sub_comm]; exact ew

/-- **The error bound of `atan2_f32`**: for every pair of finite `y`, `x` that are not both
zero, `F32Transcendentals.Atan2.program` returns, in the IR's semantics (binary32 with
round-to-nearest-even), a finite `z` with `|z - θ| ≤ 4.1·u·|θ| + 2^-149`, `u = 2^-24`, where
`θ = theta y x` is `Complex.arg (x + y·i)` (and `-π` for `y = -0`, `x < 0`). -/
theorem atan2_f32_error (y x : BitVec 32) (hy : isFinite y = true) (hx : isFinite x = true)
    (h0 : ¬(toReal y = 0 ∧ toReal x = 0)) :
    ∃ z, Atan2.program.eval [.inr y, .inr x] = some z ∧ isFinite z = true ∧
      |toReal z - theta y x| ≤ 41 / 10 * u * |theta y x| + 1 / 2 ^ 149 :=
  ⟨_, Atan2.program_eval y x, (atan2_value y x hy hx h0).1, (atan2_value y x hy hx h0).2.1⟩

end ExpF32.Atan2Bound
