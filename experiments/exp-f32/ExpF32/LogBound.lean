import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Binary32Real.Exp
import F32Transcendentals.Log

/-!
# The error bound of the IR's natural logarithm

`F32Transcendentals.Log.program` computes `ln x` from the IR's operations (see
`F32Transcendentals/Log.lean` in `experiments/f32-transcendentals`, which depends on Lean core
and evidentc only). This file proves, against mathlib's `Real.log`:

**`log_f32_error`**: for every finite `x` with `x ≥ 2^-126` (the positive normal numbers), the
program returns a finite `z` (in the IR's semantics, `Binary32.rne`) with
`|z - ln x| ≤ 5.5·u·|ln x|`, `u = 2^-24`.

The proof follows the program:

* **The exponent** (`reduce`). A positive normal `x` has the bits `nb S T` (biased exponent
  `S + 1`, trailing significand `T`). Multiplying `nb S T` by a power of two `nb K 0`, or
  dividing by one, gives `nb (S + K - 126) T` exactly when the result is normal (`mul_nb`,
  through `roundMag_grid`, and `Binary32.div_eq_mul_of_isReciprocal`); a comparison of two
  such patterns compares `(S, T)` lexicographically (`lt_nb`); a sum of two integers below
  `2^24` is exact (`add_int`). So each level maps `(S, e)` by a function on natural numbers,
  and the kernel decides, for each of the 254 values of `S`, that the seven levels end at
  `S = 126` with `e = S + 2` (`nChain_all`): `y = nb 126 T`, `x = y·2^(S - 126)`. The last
  comparison gives `m = nb 126 T` below the binary32 value `1.41421356`, otherwise
  `m = nb 125 T`, and `k = e - 128` exactly; `k·ln2Hi` is exact (`per_e_all`, decided by the
  kernel for each `e`).
* **The series** (`log_series`). With `σ = (m - 1)/(m + 1)`, `ln m = 2σ·(1 + σ²·Q(σ²) + R)`,
  `Q(t) = 1/3 + t/5 + t²/7 + t³/9`, `0 ≤ R ≤ σ^10 / (11·(1 - σ²))`, from
  `Real.hasSum_log_sub_log_of_abs_lt_one`.
* **The mantissa** (`lm_err`). `m - 1` is exact (`sub_one_exact`), `f + 2` and the quotient
  are rounded once each (`add_err`, `div_err`), so `|s - σ| ≤ 2.000001·u·|σ|` (`s_err`);
  `s + s` is exact (`add_self_exact`); the polynomial in `z = s·s` is rounded step by step
  (`Binary32Real.horner_step`, `p_err`). `ln m` is computed within `3.25·u·|ln m|` (`lm_real`).
* **The reconstruction**. For `k = 0` the two sums add zeros and are exact (`add_zero_exact`).
  Otherwise `|ln m| ≤ 0.34658` (`logM_bounds`), `|ln x| ≥ |k|·ln 2 - |ln m| ≥ 0.34656·|k|`, and
  the two sums and `k·ln2Lo` add about `2·u` relative (`recon_real`); `ln 2` is bounded by
  `Real.log_two_near_10`.

The bound is `5.5·u`; the terms above sum to less than `5.26·u`. It is a bound, not the
largest error; `log_cpu.rs` of `experiments/f32-transcendentals` measures the largest error
on every positive normal input.

Searched before writing (AGENTS.md): mathlib v4.19.0 has the series of `log((1+x)/(1-x))`
(`Real.hasSum_log_sub_log_of_abs_lt_one`, `Mathlib/Analysis/SpecialFunctions/Log/Deriv.lean`),
geometric sums (`hasSum_geometric_of_lt_one`) and `Real.log_two_near_10`, used here; it has no
floating point exponent extraction or exactness of scaling by powers of two (grep for
`binary32`, `exponent`, `Sterbenz`, `scaling`); `experiments/binary32-real` has exactness only
for operations that the kernel decides on concrete operands (`mul_exact`, `add_exact`), so the
lemmas for every significand are written here (`roundMag_grid`, `exactRat_grid`).
-/

set_option exponentiation.threshold 512

-- `2 ^ k` on `ℝ` must not unfold through `npowRec`: see `Binary32Real/Basic.lean`.
attribute [local irreducible] npowRec

namespace ExpF32.LogBound

open Evidentc Evidentc.Binary32 Binary32Real

/-! ## Positive normal bit patterns -/

/-- The positive normal number with biased exponent `S + 1` and trailing significand `T`:
`(2^23 + T)·2^S` units of `2^-149`. -/
def nb (S T : ℕ) : BitVec 32 := BitVec.ofNat 32 ((S + 1) * 2 ^ 23 + T)

theorem nb_toNat (S T : ℕ) (hS : S ≤ 253) (hT : T < 2 ^ 23) :
    (nb S T).toNat = (S + 1) * 2 ^ 23 + T := by
  unfold nb; rw [BitVec.toNat_ofNat]; omega

theorem nb_parts (S T : ℕ) (hS : S ≤ 253) (hT : T < 2 ^ 23) :
    expField (nb S T) = S + 1 ∧ fracField (nb S T) = T ∧ signBit (nb S T) = false ∧
      isFinite (nb S T) = true ∧ units (nb S T) = (2 ^ 23 + T) * 2 ^ S := by
  have ht := nb_toNat S T hS hT
  have hE : expField (nb S T) = S + 1 := by unfold expField; rw [ht]; omega
  have hF : fracField (nb S T) = T := by unfold fracField; rw [ht]; omega
  refine ⟨hE, hF, ?_, ?_, ?_⟩
  · unfold signBit; rw [ht]; simp only [decide_eq_false_iff_not, not_le]; omega
  · simp only [isFinite, hE, bne_iff_ne, ne_eq]; omega
  · unfold units; rw [hE, hF, if_neg (by omega)]; simp

theorem toReal_nb (S T : ℕ) (hS : S ≤ 253) (hT : T < 2 ^ 23) :
    toReal (nb S T) = (2 ^ 23 + T) * 2 ^ S / 2 ^ 149 := by
  obtain ⟨-, -, hs, -, hu⟩ := nb_parts S T hS hT
  rw [toReal_of_signBit _ hs, hu]; push_cast; ring

theorem signedUnits_nb (S T : ℕ) (hS : S ≤ 253) (hT : T < 2 ^ 23) :
    signedUnits (nb S T) = ((2 ^ 23 + T) * 2 ^ S : ℕ) := by
  obtain ⟨-, -, hs, -, hu⟩ := nb_parts S T hS hT
  simp [signedUnits, hs, hu]

/-- Every positive normal number is some `nb S T`. -/
theorem eq_nb (x : BitVec 32) (hx : isFinite x = true) (hpos : 1 / 2 ^ 126 ≤ toReal x) :
    ∃ S T, S ≤ 253 ∧ T < 2 ^ 23 ∧ x = nb S T := by
  have hs := signBit_of_pos x (lt_of_lt_of_le (by positivity) hpos)
  have hxs : x.toNat < 2 ^ 31 := by
    unfold signBit at hs; simpa using hs
  have hE0 : expField x ≠ 0 := by
    intro h0
    have hu : units x = fracField x := by unfold units; rw [if_pos h0]
    have hf : fracField x < 2 ^ 23 := by unfold fracField; omega
    rw [toReal_of_signBit x hs, hu] at hpos
    have : (fracField x : ℝ) < 2 ^ 23 := by exact_mod_cast hf
    have : (fracField x : ℝ) / 2 ^ 149 < 1 / 2 ^ 126 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  have hE : expField x ≠ 255 := by simpa [isFinite] using hx
  refine ⟨expField x - 1, fracField x, ?_, ?_, ?_⟩
  · unfold expField at hE ⊢; omega
  · unfold fracField; omega
  · apply BitVec.eq_of_toNat_eq
    rw [nb_toNat _ _ (by unfold expField at hE ⊢; omega) (by unfold fracField; omega)]
    unfold expField fracField at *; omega

/-! ## Exact roundings on the grid of a binary32 value -/

/-- `m·2^s = N·2^S` with `m` in `[2^23, 2^24]` and `N` in `[2^23, 2^24)` gives the same
magnitude bits `s·2^23 + m = S·2^23 + N` (with `m = 2^24`, `s = S - 1` and `N = 2^23`). -/
theorem grid_unique (s m S N : ℕ) (hm1 : 2 ^ 23 ≤ m) (hm2 : m ≤ 2 ^ 24) (hN1 : 2 ^ 23 ≤ N)
    (hN2 : N < 2 ^ 24) (h : m * 2 ^ s = N * 2 ^ S) : s * 2 ^ 23 + m = S * 2 ^ 23 + N := by
  rcases le_or_gt s S with hle | hlt
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    have h2 : m * 2 ^ s = N * 2 ^ d * 2 ^ s := by rw [h, pow_add]; ring
    have h' : m = N * 2 ^ d := Nat.eq_of_mul_eq_mul_right (by positivity) h2
    rcases d with _ | _ | d
    · simp at h'; omega
    · simp at h'; omega
    · have e4 : 2 ^ (d + 1 + 1) = 2 ^ d * 4 := by rw [pow_succ, pow_succ]; ring
      rw [e4] at h'
      have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      have : N * 4 ≤ N * (2 ^ d * 4) := Nat.mul_le_mul_left _ (by omega)
      omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have h' : m * 2 ^ d * 2 = N := by
      have h2 : m * 2 ^ d * 2 * 2 ^ S = N * 2 ^ S := by
        rw [← h, pow_add, pow_add]; ring
      exact Nat.eq_of_mul_eq_mul_right (by positivity) h2
    have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have : m ≤ m * 2 ^ d := Nat.le_mul_of_pos_right _ (by positivity)
    omega

/-- **Rounding a value of the grid**: `q·N·2^S` over `q`, with `N` in `[2^23, 2^24)` and
`S ≤ 252`, rounds to the magnitude bits `S·2^23 + N`, itself. -/
theorem roundMag_grid (q N S : ℕ) (hq : 0 < q) (hN1 : 2 ^ 23 ≤ N) (hN2 : N < 2 ^ 24)
    (hS : S ≤ 252) : roundMag (q * (N * 2 ^ S)) q = S * 2 ^ 23 + N := by
  have hlo : 2 ^ 23 * q ≤ q * (N * 2 ^ S) := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ (le_trans hN1 (Nat.le_mul_of_pos_right _ (by positivity)))
  have hhi : q * (N * 2 ^ S) < 2 ^ 276 * q := by
    rw [mul_comm (2 ^ 276) q]
    apply Nat.mul_lt_mul_of_pos_left _ hq
    calc N * 2 ^ S < 2 ^ 24 * 2 ^ S := Nat.mul_lt_mul_of_pos_right hN2 (by positivity)
      _ ≤ 2 ^ 24 * 2 ^ 252 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hS)
      _ = 2 ^ 276 := by norm_num
  obtain ⟨s, m, hr, hm1, hm2, -, -, hlo', hdvd⟩ := roundMag_spec _ q hq hlo hhi
  have hsS : s ≤ S := by
    have h1 : 2 ^ 23 * 2 ^ s * q ≤ N * 2 ^ S * q := by
      calc 2 ^ 23 * 2 ^ s * q = 2 ^ 23 * (q * 2 ^ s) := by ring
        _ ≤ q * (N * 2 ^ S) := hlo'
        _ = N * 2 ^ S * q := by ring
    have h2 := Nat.le_of_mul_le_mul_right h1 hq
    have h3 : 2 ^ 23 * 2 ^ s < 2 ^ 24 * 2 ^ S :=
      lt_of_le_of_lt h2 (Nat.mul_lt_mul_of_pos_right hN2 (by positivity))
    rw [← pow_add, ← pow_add] at h3
    have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 h3
    omega
  have hd : q * 2 ^ s ∣ q * (N * 2 ^ S) :=
    Nat.mul_dvd_mul_left _ (Dvd.dvd.mul_left (Nat.pow_dvd_pow 2 hsS) _)
  have he := hdvd hd
  have he' : m * 2 ^ s = N * 2 ^ S := by
    have : (m * 2 ^ s) * q = (N * 2 ^ S) * q := by
      rw [show m * 2 ^ s * q = m * (q * 2 ^ s) by ring, he]; ring
    exact Nat.eq_of_mul_eq_mul_right hq this
  rw [hr]
  exact grid_unique s m S N hm1 hm2 hN1 hN2 he'

/-- `signed false b` is the word `b`. -/
theorem signed_false (b : ℕ) : signed false b = BitVec.ofNat 32 b := rfl

/-- **An exact `ofRat` on the grid**: `N·2^S` units with `N` in `[2^23, 2^24)`, `S ≤ 252`. -/
theorem exactRat_grid (N S : ℕ) (hN1 : 2 ^ 23 ≤ N) (hN2 : N < 2 ^ 24) (hS : S ≤ 252) :
    exactRat (N * 2 ^ S) 1 = true := by
  have hr := roundMag_grid 1 N S (by norm_num) hN1 hN2 hS
  rw [one_mul] at hr
  obtain ⟨hu, -, -, -⟩ := signed_spec false S N hS hN1 (by omega)
  rw [signed_false] at hu
  simp only [exactRat, hr, hu, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, mul_one]
  refine ⟨?_, trivial⟩
  simp only [infMag]
  have : S * 2 ^ 23 ≤ 252 * 2 ^ 23 := Nat.mul_le_mul_right _ hS
  omega

/-- **An exact `ofRat` of a smaller significand**: `N·2^S` units with `1 ≤ N < 2^24`,
`23 ≤ S ≤ 228`. -/
theorem exactRat_small (N S : ℕ) (hN0 : 1 ≤ N) (hN2 : N < 2 ^ 24) (hS1 : 23 ≤ S) (hS2 : S ≤ 228) :
    exactRat (N * 2 ^ S) 1 = true := by
  have hN : N ≠ 0 := by omega
  set L := N.log2 with hL
  have hL2 : L < 24 := (Nat.log2_lt hN).2 hN2
  have hlo : 2 ^ L ≤ N := Nat.log2_self_le hN
  have hhi : N < 2 ^ (L + 1) := Nat.lt_log2_self
  have e : N * 2 ^ S = (N * 2 ^ (23 - L)) * 2 ^ (S - (23 - L)) := by
    rw [mul_assoc, ← pow_add, show 23 - L + (S - (23 - L)) = S by omega]
  rw [e]
  apply exactRat_grid
  · calc 2 ^ 23 = 2 ^ L * 2 ^ (23 - L) := by rw [← pow_add, show L + (23 - L) = 23 by omega]
      _ ≤ N * 2 ^ (23 - L) := Nat.mul_le_mul_right _ hlo
  · calc N * 2 ^ (23 - L) < 2 ^ (L + 1) * 2 ^ (23 - L) :=
          Nat.mul_lt_mul_of_pos_right hhi (by positivity)
      _ = 2 ^ 24 := by rw [← pow_add, show L + 1 + (23 - L) = 24 by omega]
  · omega

/-- The units of a normal value: `(2^23 + T)·2^(E - 1)`. -/
theorem units_normal (w : BitVec 32) (hw : isFinite w = true) (h : 2 ^ 23 ≤ units w) :
    1 ≤ expField w ∧ expField w ≤ 254 ∧ fracField w < 2 ^ 23 ∧
      units w = (2 ^ 23 + fracField w) * 2 ^ (expField w - 1) := by
  have hF : fracField w < 2 ^ 23 := by unfold fracField; omega
  have hE0 : expField w ≠ 0 := by
    intro h0; unfold units at h; rw [if_pos h0] at h; omega
  have hE : expField w ≠ 255 := by simpa [isFinite] using hw
  have hE2 : expField w < 256 := by unfold expField; omega
  refine ⟨by omega, by omega, hF, ?_⟩
  unfold units; rw [if_neg hE0]

/-- A value at least `2^-126` in magnitude has at least `2^23` units. -/
theorem units_ge_of_abs (w : BitVec 32) (h : 1 / 2 ^ 126 ≤ |toReal w|) : 2 ^ 23 ≤ units w := by
  rw [abs_toReal, le_div_iff₀ (by positivity)] at h
  have : ((2 ^ 23 : ℕ) : ℝ) ≤ units w := by push_cast; linarith
  exact_mod_cast this

/-- A value below `1` in magnitude has a biased exponent below `127`. -/
theorem expField_lt_of_abs (w : BitVec 32) (hw : isFinite w = true) (h1 : 1 / 2 ^ 126 ≤ |toReal w|)
    (h : |toReal w| < 1) : expField w ≤ 126 := by
  obtain ⟨hE1, -, -, hu⟩ := units_normal w hw (units_ge_of_abs w h1)
  rw [abs_toReal, div_lt_one (by positivity)] at h
  have hu' : (2 : ℝ) ^ 23 * 2 ^ (expField w - 1) ≤ units w := by
    rw [hu]; push_cast
    exact mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg (fracField w) : (0 : ℝ) ≤ _)])
      (by positivity)
  by_contra hc
  have : (2 : ℝ) ^ 149 ≤ 2 ^ 23 * 2 ^ (expField w - 1) := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

/-- **`w + w` is exact** for a normal `w` below `1` in magnitude. -/
theorem add_self_exact (w : BitVec 32) (hw : isFinite w = true) (h1 : 1 / 2 ^ 126 ≤ |toReal w|)
    (h2 : |toReal w| < 1) : isFinite (add w w) = true ∧ toReal (add w w) = 2 * toReal w := by
  obtain ⟨hE1, -, hF, hu⟩ := units_normal w hw (units_ge_of_abs w h1)
  have hE := expField_lt_of_abs w hw h1 h2
  have h2 : (signedUnits w + signedUnits w).natAbs = 2 * units w := by
    unfold signedUnits; split <;> omega
  have hsu : (signedUnits w + signedUnits w).natAbs =
      (2 ^ 23 + fracField w) * 2 ^ (expField w - 1 + 1) := by
    rw [h2, hu, pow_succ]; ring
  have hne : signedUnits w + signedUnits w ≠ 0 := by
    intro h0; rw [h0] at hsu; simp at hsu
  have hx : addExact w w = true := by
    simp only [addExact, hw, Bool.true_and, if_neg hne, hsu]
    exact exactRat_grid _ _ (by omega) (by omega) (by omega)
  obtain ⟨hf, hv⟩ := add_exact w w hx
  exact ⟨hf, by rw [hv]; ring⟩

/-- **A sum with `+0` is exact** for a normal `w` below `2^126` in magnitude. -/
theorem add_zero_exact (w : BitVec 32) (hw : isFinite w = true) (h1 : 1 / 2 ^ 126 ≤ |toReal w|)
    (h2 : |toReal w| < 2 ^ 126) :
    isFinite (add w 0) = true ∧ toReal (add w 0) = toReal w ∧
      isFinite (add 0 w) = true ∧ toReal (add 0 w) = toReal w := by
  obtain ⟨hE1, -, hF, hu⟩ := units_normal w hw (units_ge_of_abs w h1)
  have hE : expField w ≤ 252 := by
    rw [abs_toReal, div_lt_iff₀ (by positivity)] at h2
    have hu' : (2 : ℝ) ^ 23 * 2 ^ (expField w - 1) ≤ units w := by
      rw [hu]; push_cast
      exact mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg (fracField w) : (0 : ℝ) ≤ _)])
        (by positivity)
    by_contra hc
    have : (2 : ℝ) ^ 275 ≤ 2 ^ 23 * 2 ^ (expField w - 1) := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have : (2 : ℝ) ^ 126 * 2 ^ 149 = 2 ^ 275 := by norm_num
    linarith
  have hz : signedUnits (0 : BitVec 32) = 0 := by decide
  have hsu : (signedUnits w).natAbs = (2 ^ 23 + fracField w) * 2 ^ (expField w - 1) := by
    rw [← hu]; unfold signedUnits; split <;> omega
  have hne : signedUnits w ≠ 0 := by
    intro h0; rw [h0] at hsu; simp at hsu
  have hex : exactRat (signedUnits w).natAbs 1 = true := by
    rw [hsu]; exact exactRat_grid _ _ (by omega) (by omega) (by omega)
  have h0f : isFinite (0 : BitVec 32) = true := by decide
  have hz0 : toReal (0 : BitVec 32) = 0 := by
    rw [show (0 : BitVec 32) = zero false by decide, toReal_zero]
  have hx1 : addExact w 0 = true := by
    simp only [addExact, hw, h0f, Bool.true_and, hz, add_zero, if_neg hne, hex]
  have hx2 : addExact 0 w = true := by
    simp only [addExact, hw, h0f, Bool.true_and, hz, zero_add, if_neg hne, hex]
  obtain ⟨f1, v1⟩ := add_exact w 0 hx1
  obtain ⟨f2, v2⟩ := add_exact 0 w hx2
  rw [hz0] at v1 v2
  exact ⟨f1, by rw [v1, add_zero], f2, by rw [v2, zero_add]⟩

/-! ## Scaling, comparison and integers -/

/-- **A product with a power of two** is exact while the result stays normal:
`nb S T · nb K 0 = nb (S + K - 126) T`. -/
theorem mul_nb (S T K : ℕ) (hS : S ≤ 253) (hT : T < 2 ^ 23) (hK : K ≤ 253) (h1 : 126 ≤ S + K)
    (h2 : S + K ≤ 378) : mul (nb S T) (nb K 0) = nb (S + K - 126) T := by
  obtain ⟨-, -, hs1, hf1, hu1⟩ := nb_parts S T hS hT
  obtain ⟨-, -, hs2, hf2, hu2⟩ := nb_parts K 0 hK (by norm_num)
  have e : mul (nb S T) (nb K 0) =
      ofRat (signBit (nb S T) != signBit (nb K 0)) (units (nb S T) * units (nb K 0)) (2 ^ 149) := by
    simp [mul, mulWith, not_isNaN_of_isFinite hf1, not_isNaN_of_isFinite hf2,
      not_isInf_of_isFinite hf1, not_isInf_of_isFinite hf2]
  have hp : units (nb S T) * units (nb K 0) = 2 ^ 149 * ((2 ^ 23 + T) * 2 ^ (S + K - 126)) := by
    rw [hu1, hu2]
    have : 2 ^ S * (2 ^ 23 * 2 ^ K) = 2 ^ 149 * 2 ^ (S + K - 126) := by
      rw [← pow_add, ← pow_add, ← pow_add, show S + (23 + K) = 149 + (S + K - 126) by omega]
    calc (2 ^ 23 + T) * 2 ^ S * ((2 ^ 23 + 0) * 2 ^ K)
        = (2 ^ 23 + T) * (2 ^ S * (2 ^ 23 * 2 ^ K)) := by ring
      _ = _ := by rw [this]; ring
  rw [e, hs1, hs2, hp]
  simp only [bne_self_eq_false]
  unfold ofRat
  rw [roundMag_grid _ _ _ (Nat.two_pow_pos 149) (by omega) (by omega) (by omega), signed_false]
  unfold nb
  rw [show (S + K - 126) * 2 ^ 23 + (2 ^ 23 + T) = (S + K - 126 + 1) * 2 ^ 23 + T by ring]

/-- `x < y` on positive normal patterns compares the exponents, then the significands. -/
theorem lt_nb (S T K U : ℕ) (hS : S ≤ 253) (hT : T < 2 ^ 23) (hK : K ≤ 253) (hU : U < 2 ^ 23) :
    lt (nb S T) (nb K U) = decide (S < K ∨ (S = K ∧ T < U)) := by
  obtain ⟨-, -, -, hf1, -⟩ := nb_parts S T hS hT
  obtain ⟨-, -, -, hf2, -⟩ := nb_parts K U hK hU
  simp only [lt, not_isNaN_of_isFinite hf1, not_isNaN_of_isFinite hf2, Bool.not_false,
    Bool.true_and, signedUnits_nb S T hS hT, signedUnits_nb K U hK hU, Nat.cast_lt]
  congr 1
  apply propext
  have ha : 0 < 2 ^ S := by positivity
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    rcases Nat.lt_or_ge K S with hKS | hKS
    · have : 2 ^ (K + 1) ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) hKS
      rw [pow_succ] at this
      have : (2 ^ 23 + U) * 2 ^ K < 2 ^ 23 * 2 ^ S := by
        calc (2 ^ 23 + U) * 2 ^ K < 2 ^ 24 * 2 ^ K :=
              Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
          _ = 2 ^ 23 * (2 ^ K * 2) := by ring
          _ ≤ 2 ^ 23 * 2 ^ S := Nat.mul_le_mul_left _ this
      have : 2 ^ 23 * 2 ^ S ≤ (2 ^ 23 + T) * 2 ^ S := Nat.mul_le_mul_right _ (by omega)
      omega
    · have hKS' : K = S := by have := hc.1; omega
      subst hKS'
      have : (2 ^ 23 + U) * 2 ^ K ≤ (2 ^ 23 + T) * 2 ^ K :=
        Nat.mul_le_mul_right _ (by have := hc.2 rfl; omega)
      omega
  · rintro (h | ⟨rfl, h⟩)
    · have : 2 ^ (S + 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) h
      rw [pow_succ] at this
      calc (2 ^ 23 + T) * 2 ^ S < 2 ^ 24 * 2 ^ S :=
            Nat.mul_lt_mul_of_pos_right (by omega) ha
        _ = 2 ^ 23 * (2 ^ S * 2) := by ring
        _ ≤ 2 ^ 23 * 2 ^ K := Nat.mul_le_mul_left _ this
        _ ≤ (2 ^ 23 + U) * 2 ^ K := Nat.mul_le_mul_right _ (by omega)
    · exact Nat.mul_lt_mul_of_pos_right (by omega) ha

/-- The integer `n` as a binary32 value (exact for `1 ≤ n < 2^24`). -/
def intBits (n : ℕ) : BitVec 32 := ofRat false (n * 2 ^ 149) 1

theorem signedUnits_int (n : ℕ) (h1 : 1 ≤ n) (h2 : n < 2 ^ 24) :
    isFinite (intBits n) = true ∧ signedUnits (intBits n) = (n * 2 ^ 149 : ℕ) := by
  obtain ⟨hf, hv⟩ := toReal_ofRat_nat n h1 h2
  refine ⟨hf, ?_⟩
  unfold toReal at hv
  rw [div_eq_iff (by positivity)] at hv
  have : ((signedUnits (intBits n) : ℤ) : ℝ) = (((n * 2 ^ 149 : ℕ) : ℤ) : ℝ) := by
    rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; exact hv
  exact_mod_cast this

/-- **A sum of two integers** below `2^24` is exact. -/
theorem add_int (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (h : a + b < 2 ^ 24) :
    add (intBits a) (intBits b) = intBits (a + b) := by
  obtain ⟨hfa, hsa⟩ := signedUnits_int a ha (by omega)
  obtain ⟨hfb, hsb⟩ := signedUnits_int b hb (by omega)
  simp only [add, addWith, not_isNaN_of_isFinite hfa, not_isNaN_of_isFinite hfb,
    not_isInf_of_isFinite hfa, not_isInf_of_isFinite hfb, Bool.false_or, Bool.false_eq_true,
    if_false, roundSum, hsa, hsb]
  have e : ((a * 2 ^ 149 : ℕ) : ℤ) + ((b * 2 ^ 149 : ℕ) : ℤ) = (((a + b) * 2 ^ 149 : ℕ) : ℤ) := by
    rw [← Nat.cast_add, add_mul]
  have hpos : 0 < (a + b) * 2 ^ 149 := Nat.mul_pos (by omega) (Nat.two_pow_pos 149)
  rw [e, if_neg (by exact_mod_cast hpos.ne'), Int.natAbs_natCast]
  have hd : decide ((((a + b) * 2 ^ 149 : ℕ) : ℤ) < 0) = false :=
    decide_eq_false (not_lt.2 (Int.natCast_nonneg _))
  rw [hd]; rfl

/-! ## The exponent -/

open F32Transcendentals F32Transcendentals.Log

theorem rne_lt : rne.lt = lt := rfl
theorem rne_mul : rne.mul = mul := rfl
theorem rne_div : rne.div = div := rfl
theorem rne_add : rne.add = add := rfl
theorem rne_sub : rne.sub = sub := rfl

/-- The levels and their literals: `2^j` is `nb (126 + j) 0`, its reciprocal `nb (126 - j) 0`,
and `j` is the integer `j`. -/
def levels : List ℕ := [64, 32, 16, 8, 4, 2, 1]

set_option maxRecDepth 100000 in
theorem level_lits : levels.all (fun j =>
    litVal rne (powLit j) == nb (126 + j) 0 && isReciprocal (nb (126 + j) 0) (nb (126 - j) 0) &&
      litVal rne (natLit j) == intBits j) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem start_lits : litVal rne one = nb 126 0 ∧ litVal rne two64 = nb 190 0 ∧
    litVal rne two63 = nb 189 0 ∧ litVal rne (natLit 1) = intBits 1 ∧
    litVal rne bias = intBits 128 := by
  decide +kernel

/-- One level on `(S, e)`. -/
def dStep (j : ℕ) (st : ℕ × ℕ) : ℕ × ℕ := if st.1 < 126 + j then st else (st.1 - j, st.2 + j)

/-- The start on `(S, e)`. -/
def sStart (S : ℕ) : ℕ × ℕ := if S < 126 then (S + 127, 1) else (S, 128)

/-- The seven levels on `(S, e)`. -/
def nChain (S : ℕ) : ℕ × ℕ :=
  dStep 1 (dStep 2 (dStep 4 (dStep 8 (dStep 16 (dStep 32 (dStep 64 (sStart S)))))))

/-- **The levels end at `y` in `[1, 2)`**, with `e = S + 2`, for each of the 254 exponents. -/
theorem nChain_all : (List.range 254).all (fun S => nChain S == (126, S + 2)) = true := by
  decide +kernel

theorem dStep_bounds (j : ℕ) (st : ℕ × ℕ) :
    (dStep j st).1 ≤ st.1 ∧ st.2 ≤ (dStep j st).2 ∧ (dStep j st).2 ≤ st.2 + j := by
  unfold dStep; split
  · simp
  · simp only; omega

/-- One level on bit patterns follows `dStep`. -/
theorem down_nb (j : ℕ) (hj : j ∈ levels) (S T a : ℕ) (hS : S ≤ 253) (hT : T < 2 ^ 23)
    (ha : 1 ≤ a) (ha2 : a + j < 2 ^ 24) :
    down rne j (nb S T, intBits a) = (nb (dStep j (S, a)).1 T, intBits (dStep j (S, a)).2) := by
  have hl := List.all_eq_true.1 level_lits j hj
  simp only [Bool.and_eq_true, beq_iff_eq] at hl
  obtain ⟨⟨hp, hr⟩, hn⟩ := hl
  have hj64 : j ≤ 64 ∧ 1 ≤ j := by
    simp only [levels, List.mem_cons, List.mem_nil_iff, or_false] at hj; omega
  unfold down dStep
  simp only [hp, hn, rne_lt, rne_div, rne_add]
  rw [lt_nb S T (126 + j) 0 hS hT (by omega) (by norm_num)]
  by_cases h : S < 126 + j
  · simp [h]
  · have hdiv : div (nb S T) (nb (126 + j) 0) = mul (nb S T) (nb (126 - j) 0) :=
      div_eq_mul_of_isReciprocal hr _
    simp only [h, false_or, show ¬(S = 126 + j ∧ T < 0) by omega, decide_false,
      Bool.false_eq_true, if_false, hdiv]
    rw [mul_nb S T (126 - j) hS hT (by omega) (by omega) (by omega), add_int a j ha (by omega) ha2,
      show S + (126 - j) - 126 = S - j by omega]

theorem start_nb (S T : ℕ) (hS : S ≤ 253) (hT : T < 2 ^ 23) :
    start rne (nb S T) = (nb (sStart S).1 T, intBits (sStart S).2) := by
  obtain ⟨h1, h64, h63, hi1, hb⟩ := start_lits
  unfold start sStart
  simp only [h1, h64, h63, hi1, hb, rne_lt, rne_mul]
  rw [lt_nb S T 126 0 hS hT (by norm_num) (by norm_num)]
  by_cases h : S < 126
  · simp only [h, true_or, decide_true, if_true]
    rw [mul_nb S T 190 hS hT (by norm_num) (by omega) (by omega),
      mul_nb (S + 190 - 126) T 189 (by omega) hT (by norm_num) (by omega) (by omega),
      show S + 190 - 126 + 189 - 126 = S + 127 by omega]
  · simp [h]

/-- **The exponent of a positive normal number**: the seven levels give `y = nb 126 T` and
`e = S + 2`. -/
theorem chain_nb (S T : ℕ) (hS : S ≤ 253) (hT : T < 2 ^ 23) :
    chain rne (nb S T) = (nb 126 T, intBits (S + 2)) := by
  have hc : nChain S = (126, S + 2) := by
    have := List.all_eq_true.1 nChain_all S (List.mem_range.2 (by omega))
    simpa using this
  unfold chain
  rw [start_nb S T hS hT]
  have s0 : (sStart S).1 ≤ 253 ∧ 1 ≤ (sStart S).2 ∧ (sStart S).2 ≤ 128 := by
    unfold sStart; split <;> simp <;> omega
  have step : ∀ j ∈ levels, ∀ st : ℕ × ℕ, st.1 ≤ 253 → 1 ≤ st.2 → st.2 + j < 2 ^ 24 →
      down rne j (nb st.1 T, intBits st.2) = (nb (dStep j st).1 T, intBits (dStep j st).2) :=
    fun j hj st h1 h2 h3 => down_nb j hj st.1 T st.2 h1 hT h2 h3
  obtain ⟨a1, a2, a3⟩ := s0
  have l : ∀ j, j ∈ levels ↔ j = 64 ∨ j = 32 ∨ j = 16 ∨ j = 8 ∨ j = 4 ∨ j = 2 ∨ j = 1 := by
    intro j; simp [levels]
  have b1 := dStep_bounds 64 (sStart S)
  rw [step 64 ((l 64).2 (by omega)) _ a1 a2 (by omega)]
  have b2 := dStep_bounds 32 (dStep 64 (sStart S))
  rw [step 32 ((l 32).2 (by omega)) _ (by omega) (by omega) (by omega)]
  have b3 := dStep_bounds 16 (dStep 32 (dStep 64 (sStart S)))
  rw [step 16 ((l 16).2 (by omega)) _ (by omega) (by omega) (by omega)]
  have b4 := dStep_bounds 8 (dStep 16 (dStep 32 (dStep 64 (sStart S))))
  rw [step 8 ((l 8).2 (by omega)) _ (by omega) (by omega) (by omega)]
  have b5 := dStep_bounds 4 (dStep 8 (dStep 16 (dStep 32 (dStep 64 (sStart S)))))
  rw [step 4 ((l 4).2 (by omega)) _ (by omega) (by omega) (by omega)]
  have b6 := dStep_bounds 2 (dStep 4 (dStep 8 (dStep 16 (dStep 32 (dStep 64 (sStart S))))))
  rw [step 2 ((l 2).2 (by omega)) _ (by omega) (by omega) (by omega)]
  rw [step 1 ((l 1).2 (by omega)) _ (by omega) (by omega) (by omega)]
  show (nb (nChain S).1 T, intBits (nChain S).2) = _
  rw [hc]

/-! ## `m`, `k` and the exact product `k·ln2Hi` -/

/-- The trailing significand of the binary32 value of `1.41421356`, just below `√2`. -/
def T0 : ℕ := 0x3504F3

set_option maxRecDepth 100000 in
theorem mk_lits : litVal rne sqrt2 = nb 126 T0 ∧ litVal rne half = nb 125 0 ∧
    litVal rne one = intBits 1 ∧ litVal rne bias = intBits 128 := by
  decide +kernel

/-- `m` and `k`: below `1.41421356`, `m = y` and `k = e - 128`; otherwise `m = y / 2` and
`k = e + 1 - 128`. -/
theorem mk_nb (T a : ℕ) (hT : T < 2 ^ 23) (ha : 1 ≤ a) (ha2 : a ≤ 256) :
    mk rne (nb 126 T, intBits a) = if T < T0 then (nb 126 T, sub (intBits a) (intBits 128))
      else (nb 125 T, sub (intBits (a + 1)) (intBits 128)) := by
  obtain ⟨hs, hh, ho, hb⟩ := mk_lits
  unfold mk
  simp only [hs, hh, ho, hb, rne_lt, rne_mul, rne_add, rne_sub]
  rw [lt_nb 126 T 126 T0 (by norm_num) hT (by norm_num) (by unfold T0; norm_num)]
  by_cases h : T < T0
  · simp [h]
  · simp only [h, lt_irrefl, false_or, true_and, decide_false, Bool.false_eq_true, if_false]
    rw [mul_nb 126 T 125 (by norm_num) hT (by norm_num) (by norm_num) (by norm_num),
      add_int a 1 ha (by norm_num) (by omega)]

/-- `k = e - 128` as a binary32 value. -/
def kBits (n : ℕ) : BitVec 32 := sub (intBits n) (intBits 128)

/-- For `e`, `e - 128` is exact (except at `e = 128`, where it is `+0`), and so is
`(e - 128)·ln2Hi`. -/
def perEOk (n : ℕ) : Bool :=
  (n == 128 || subExact (intBits n) (intBits 128)) && mulExact (kBits n) 0x3F317200

set_option maxRecDepth 100000 in
/-- Every `e` from `2` to `256`, decided by the kernel. -/
theorem per_e_all : (List.range' 2 255).all perEOk = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem k_zero : kBits 128 = 0 ∧ mul 0 0x3F317200 = 0 ∧ mul 0 0x35BFBE8E = 0 ∧
    Log.litVal rne Ir.Exp.ln2Hi = 0x3F317200 ∧ Log.litVal rne Ir.Exp.ln2Lo = 0x35BFBE8E := by
  decide +kernel

/-- **The exact steps of the reconstruction**: for `2 ≤ e ≤ 256`, `k = e - 128` exactly and
`k·ln2Hi` is exact. -/
theorem per_e (n : ℕ) (h1 : 2 ≤ n) (h2 : n ≤ 256) :
    isFinite (kBits n) = true ∧ toReal (kBits n) = (n : ℝ) - 128 ∧
      isFinite (mul (kBits n) 0x3F317200) = true ∧
      toReal (mul (kBits n) 0x3F317200) = ((n : ℝ) - 128) * (11629056 / 2 ^ 24) := by
  have hok : perEOk n = true := List.all_eq_true.1 per_e_all n (List.mem_range'_1.2 ⟨h1, by omega⟩)
  simp only [perEOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
  have hk : isFinite (kBits n) = true ∧ toReal (kBits n) = (n : ℝ) - 128 := by
    rcases hok.1 with h | h
    · subst h
      rw [k_zero.1]
      refine ⟨by decide, ?_⟩
      rw [show (0 : BitVec 32) = zero false by decide, toReal_zero]; norm_num
    · obtain ⟨hf, hv⟩ := sub_exact _ _ h
      refine ⟨hf, ?_⟩
      unfold kBits
      rw [hv]; unfold intBits
      rw [(toReal_ofRat_nat n (by omega) (by omega)).2,
        (toReal_ofRat_nat 128 (by norm_num) (by norm_num)).2]
      norm_num
  obtain ⟨hmf, hmv⟩ := mul_exact _ _ hok.2
  exact ⟨hk.1, hk.2, hmf, by rw [hmv, hk.2, c1v]⟩

/-! ## The series -/

/-- **The series of `ln m`** in `σ = (m - 1)/(m + 1)`: for `|σ| < 1`,
`log((1 + σ)/(1 - σ)) = 2σ·(1 + σ²·(1/3 + σ²/5 + σ⁴/7 + σ⁶/9) + R)` with
`0 ≤ R ≤ σ^10/(11·(1 - σ²))` (`Real.hasSum_log_sub_log_of_abs_lt_one`). -/
theorem log_series (σ : ℝ) (h : |σ| < 1) : ∃ R : ℝ, 0 ≤ R ∧ R ≤ (σ ^ 2) ^ 5 / (11 * (1 - σ ^ 2)) ∧
    Real.log (1 + σ) - Real.log (1 - σ) =
      2 * σ * (1 + σ ^ 2 * (1 / 3 + σ ^ 2 / 5 + (σ ^ 2) ^ 2 / 7 + (σ ^ 2) ^ 3 / 9) + R) := by
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one h
  set t := σ ^ 2 with ht
  have ht0 : 0 ≤ t := sq_nonneg σ
  have ht1 : t < 1 := by rw [ht, ← sq_abs]; nlinarith [abs_nonneg σ]
  -- The terms from `k = 5` on are `2σ·g k`, `g k = t^(k+5) / (2(k+5)+1)`.
  set g : ℕ → ℝ := fun k => t ^ (k + 5) / (2 * ((k + 5 : ℕ) : ℝ) + 1) with hg
  have hterm : ∀ k : ℕ, (2 : ℝ) * (1 / (2 * ((k + 5 : ℕ) : ℝ) + 1)) * σ ^ (2 * (k + 5) + 1) =
      2 * σ * g k := by
    intro k
    simp only [hg, ht]
    rw [pow_succ, pow_mul]; ring
  have htail := (hasSum_nat_add_iff' 5).2 hs
  simp only [hterm] at htail
  -- `g` has a sum.
  have hgs : Summable g := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      ((summable_geometric_of_lt_one ht0 ht1).mul_left (t ^ 5))
    simp only [hg]
    rw [div_le_iff₀ (by positivity), pow_add]
    have : (1 : ℝ) ≤ 2 * ((k + 5 : ℕ) : ℝ) + 1 := by push_cast; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    nlinarith [pow_nonneg ht0 k, pow_nonneg ht0 5, mul_nonneg (pow_nonneg ht0 k) (pow_nonneg ht0 5)]
  refine ⟨∑' k, g k, tsum_nonneg (fun k => by positivity), ?_, ?_⟩
  · have hb : HasSum (fun k : ℕ => t ^ 5 / 11 * t ^ k) (t ^ 5 / 11 * (1 - t)⁻¹) :=
      (hasSum_geometric_of_lt_one ht0 ht1).mul_left _
    have hle := hasSum_le (fun k => ?_) hgs.hasSum hb
    · calc ∑' k, g k ≤ t ^ 5 / 11 * (1 - t)⁻¹ := hle
        _ = t ^ 5 / (11 * (1 - t)) := by field_simp
    · simp only [hg]
      rw [div_le_iff₀ (by positivity), pow_add]
      have : (11 : ℝ) ≤ 2 * ((k + 5 : ℕ) : ℝ) + 1 := by push_cast; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
      have h0 : 0 ≤ t ^ k * t ^ 5 := by positivity
      calc t ^ k * t ^ 5 = t ^ 5 / 11 * t ^ k * 11 := by ring
        _ ≤ t ^ 5 / 11 * t ^ k * (2 * ((k + 5 : ℕ) : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left this (by positivity)
  · have h2 := hgs.hasSum.mul_left (2 * σ)
    have e := htail.unique h2
    have hsum : ∑ i ∈ Finset.range 5, (2 : ℝ) * (1 / (2 * (i : ℝ) + 1)) * σ ^ (2 * i + 1) =
        2 * σ * (1 + t * (1 / 3 + t / 5 + t ^ 2 / 7 + t ^ 3 / 9)) := by
      simp [Finset.sum_range_succ, ht]; ring
    rw [hsum] at e
    linarith

/-! ## The mantissa -/

theorem one_v : isFinite 0x3F800000 = true ∧ toReal 0x3F800000 = 1 :=
  ⟨by decide, a0v⟩
theorem two_v : isFinite 0x40000000 = true ∧ toReal 0x40000000 = 2 := by
  refine ⟨by decide, ?_⟩
  rw [toReal_bits _ (2 ^ 150) (by decide +kernel) (by decide +kernel)]; norm_num
theorem v3 : toReal 0x3EAAAAAB = 11184811 / 2 ^ 25 := by
  rw [toReal_bits _ (11184811 * 2 ^ 124) (by decide +kernel) (by decide +kernel)]; norm_num
theorem v5 : toReal 0x3E4CCCCD = 13421773 / 2 ^ 26 := by
  rw [toReal_bits _ (13421773 * 2 ^ 123) (by decide +kernel) (by decide +kernel)]; norm_num
theorem v7 : toReal 0x3E124925 = 9586981 / 2 ^ 26 := by
  rw [toReal_bits _ (9586981 * 2 ^ 123) (by decide +kernel) (by decide +kernel)]; norm_num
theorem v9 : toReal 0x3DE38E39 = 14913081 / 2 ^ 27 := by
  rw [toReal_bits _ (14913081 * 2 ^ 122) (by decide +kernel) (by decide +kernel)]; norm_num

/-- The polynomial `p = z·(1/3 + z·(1/5 + z·(1/7 + z·1/9)))` on bit patterns. -/
def pv (z : BitVec 32) : BitVec 32 :=
  mul z (add 0x3EAAAAAB (mul z (add 0x3E4CCCCD (mul z (add 0x3E124925 (mul z 0x3DE38E39))))))

/-- `s = (m - 1)/((m - 1) + 2)` on bit patterns. -/
def sv (m : BitVec 32) : BitVec 32 := div (sub m 0x3F800000) (add (sub m 0x3F800000) 0x40000000)

set_option maxRecDepth 100000 in
theorem lVal_eq (m : BitVec 32) :
    lVal rne m = add (add (sv m) (sv m)) (mul (add (sv m) (sv m)) (pv (mul (sv m) (sv m)))) := by
  have h : litVal rne one = 0x3F800000 ∧ litVal rne two = 0x40000000 ∧
      litVal rne c3 = 0x3EAAAAAB ∧ litVal rne c5 = 0x3E4CCCCD ∧ litVal rne c7 = 0x3E124925 ∧
      litVal rne c9 = 0x3DE38E39 := by decide +kernel
  obtain ⟨h1, h2, h3, h5, h7, h9⟩ := h
  simp only [lVal, sVal, pVal, h1, h2, h3, h5, h7, h9, rne_add, rne_mul, rne_div, rne_sub, sv, pv]

/-- The threshold of overflow is far above the values here. -/
theorem thr : (300 : ℝ) < overflowThreshold := by unfold overflowThreshold; norm_num

/-- **The quotient**: for `m` in `[√2/2, √2)` (the binary32 bounds) with `m - 1` exact and not
zero, `s` is finite and within `2.000001·u·|σ|` of `σ = (m - 1)/(m + 1)`, and
`2^-26 ≤ |σ| ≤ 0.17158`. -/
theorem s_err (m : BitVec 32) (hA : 11863283 / 2 ^ 24 ≤ toReal m) (hB : toReal m < 11863283 / 2 ^ 23)
    (hff : isFinite (sub m 0x3F800000) = true) (hfv : toReal (sub m 0x3F800000) = toReal m - 1)
    (hF0 : 1 / 2 ^ 24 ≤ |toReal m - 1|) :
    isFinite (sv m) = true ∧
      |toReal (sv m) - (toReal m - 1) / (toReal m + 1)| ≤
        2000001 / 1000000 * u * |(toReal m - 1) / (toReal m + 1)| ∧
      1 / 2 ^ 26 ≤ |(toReal m - 1) / (toReal m + 1)| ∧
      |(toReal m - 1) / (toReal m + 1)| ≤ 17158 / 100000 := by
  set M := toReal m with hM
  have hF2 : 0 < M - 1 + 2 := by linarith
  -- `d = (m - 1) + 2`, rounded once.
  obtain ⟨hdf, hd⟩ := add_err (sub m 0x3F800000) 0x40000000 hff two_v.1 (by
    rw [hfv, two_v.2, abs_of_pos (by linarith)]; linarith [thr])
  rw [hfv, two_v.2] at hd
  obtain ⟨δ1, hδ1, hD⟩ := hd.rel (by rw [abs_of_pos (by linarith)]; linarith)
  set D := toReal (add (sub m 0x3F800000) 0x40000000) with hDd
  have hu : u = 1 / 2 ^ 24 := rfl
  have hδ1' := abs_le.1 hδ1
  have hD0 : 0 < D := by
    rw [hD]; apply mul_pos hF2; rw [hu] at hδ1'; linarith [hδ1'.1]
  -- `s = (m - 1) / d`, rounded once.
  have hFD : (1 : ℝ) / 2 ^ 126 ≤ |(M - 1) / D| := by
    rw [abs_div, abs_of_pos hD0, le_div_iff₀ hD0]
    have : D ≤ 3 := by rw [hD]; rw [hu] at hδ1'; nlinarith [hδ1'.2]
    calc 1 / 2 ^ 126 * D ≤ 1 / 2 ^ 126 * 3 := by linarith
      _ ≤ 1 / 2 ^ 24 := by norm_num
      _ ≤ |M - 1| := hF0
  obtain ⟨hsf, hs⟩ := div_err (sub m 0x3F800000) (add (sub m 0x3F800000) 0x40000000) hff hdf
    hD0.ne' (by
      rw [hfv, abs_div, abs_of_pos hD0, div_lt_iff₀ hD0]
      have : 1 / 2 ≤ D := by rw [hD]; rw [hu] at hδ1'; nlinarith [hδ1'.1]
      have : |M - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      nlinarith [thr])
  rw [hfv] at hs
  obtain ⟨δ2, hδ2, hS⟩ := hs.rel hFD
  set σ := (M - 1) / (M + 1) with hσ
  have hσ' : σ = (M - 1) / (M - 1 + 2) := by rw [hσ]; ring_nf
  have hδ2' := abs_le.1 hδ2
  rw [hu] at hδ1' hδ2'
  have h1d : 0 < 1 + δ1 := by linarith
  have hSv : toReal (sv m) = σ * ((1 + δ2) / (1 + δ1)) := by
    unfold sv; rw [hS, ← hDd, hD, hσ']; field_simp
  refine ⟨hsf, ?_, ?_, ?_⟩
  · rw [hSv]
    have e : σ * ((1 + δ2) / (1 + δ1)) - σ = σ * ((δ2 - δ1) / (1 + δ1)) := by
      field_simp; ring
    rw [e, abs_mul, mul_comm (2000001 / 1000000 * u) _]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [abs_div, abs_of_pos h1d, div_le_iff₀ h1d, hu]
    have : |δ2 - δ1| ≤ 2 / 2 ^ 24 := by rw [abs_le]; constructor <;> linarith
    nlinarith
  · rw [hσ', abs_div, abs_of_pos hF2, le_div_iff₀ hF2]
    calc 1 / 2 ^ 26 * (M - 1 + 2) ≤ 1 / 2 ^ 26 * 4 := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num); linarith
      _ = 1 / 2 ^ 24 := by norm_num
      _ ≤ |M - 1| := hF0
  · rw [hσ', abs_le]
    constructor
    · rw [le_div_iff₀ hF2]; linarith
    · rw [div_le_iff₀ hF2]; linarith

/-- **The polynomial**: for a finite `s` within `2.000001·u·|σ|` of `σ`, with
`2^-26 ≤ |σ| ≤ 0.17158`, `p` in `z = s·s` is finite and within `1.55·10^-7·σ²` of
`σ²·Q(σ²)`, `Q(t) = 1/3 + t/5 + t²/7 + t³/9`. -/
theorem p_err (s : BitVec 32) (σ : ℝ) (hsf : isFinite s = true)
    (hs : |toReal s - σ| ≤ 2000001 / 1000000 * u * |σ|) (hσ1 : 1 / 2 ^ 26 ≤ |σ|)
    (hσ2 : |σ| ≤ 17158 / 100000) :
    isFinite (pv (mul s s)) = true ∧
      |toReal (pv (mul s s)) - σ ^ 2 * (1 / 3 + σ ^ 2 / 5 + (σ ^ 2) ^ 2 / 7 + (σ ^ 2) ^ 3 / 9)| ≤
        155 / 10 ^ 9 * σ ^ 2 := by
  have hu : u = 1 / 2 ^ 24 := rfl
  rw [hu] at hs
  have hσ0 : 0 < |σ| := lt_of_lt_of_le (by norm_num) hσ1
  -- `|s| ≥ |σ|·(1 - es)`, `|s| ≤ |σ|·(1 + es)`.
  have hS1 : |σ| * (1 - 2000001 / 1000000 * (1 / 2 ^ 24)) ≤ |toReal s| := by
    have := abs_sub_abs_le_abs_sub σ (toReal s); rw [abs_sub_comm] at this; linarith
  have hS2 : |toReal s| ≤ |σ| * (1 + 2000001 / 1000000 * (1 / 2 ^ 24)) := by
    have := abs_sub_abs_le_abs_sub (toReal s) σ; linarith
  obtain ⟨hzf, hz⟩ := mul_err s s hsf hsf (by
    rw [abs_mul]; have : |toReal s| ≤ 1 := by linarith
    have := mul_le_mul this this (abs_nonneg _) zero_le_one
    linarith [thr])
  generalize hSd : toReal s = S at hs hz hS1 hS2
  generalize hZd : σ ^ 2 = Z
  have hZσ : Z = |σ| ^ 2 := by rw [← hZd, sq_abs]
  have hZ1 : 1 / 2 ^ 52 ≤ Z := by
    rw [hZσ]; calc (1 : ℝ) / 2 ^ 52 = (1 / 2 ^ 26) ^ 2 := by norm_num
      _ ≤ |σ| ^ 2 := pow_le_pow_left₀ (by norm_num) hσ1 2
  have hZ2 : Z ≤ 29440 / 1000000 := by
    rw [hZσ]; calc |σ| ^ 2 ≤ (17158 / 100000) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hσ2 2
      _ ≤ 29440 / 1000000 := by norm_num
  have hZ0 : 0 ≤ Z := by positivity
  -- `z = s·s`, rounded once.
  have hSS : (1 : ℝ) / 2 ^ 126 ≤ |S * S| := by
    rw [abs_mul]
    have : 1 / 2 ^ 27 ≤ |S| := le_trans (by linarith) hS1
    have := mul_le_mul this this (by norm_num) (abs_nonneg _)
    linarith
  obtain ⟨δ3, hδ3, hZc⟩ := hz.rel hSS
  rw [hu] at hδ3
  have hδ3' := abs_le.1 hδ3
  generalize hZcd : toReal (mul s s) = Zc at hZc
  -- `|z - σ²| ≤ 5.00001·u·σ²`.
  have hSσ : |S * S - Z| ≤ 2000001 / 1000000 * (1 / 2 ^ 24) * (2 + 2000001 / 1000000 * (1 / 2 ^ 24)) * Z := by
    have e : S * S - Z = (S - σ) * (S + σ) := by rw [← hZd]; ring
    rw [e, abs_mul, hZσ]
    have h2 : |S + σ| ≤ (2 + 2000001 / 1000000 * (1 / 2 ^ 24)) * |σ| := by
      calc |S + σ| ≤ |S| + |σ| := abs_add_le _ _
        _ ≤ _ := by linarith
    calc |S - σ| * |S + σ| ≤ (2000001 / 1000000 * (1 / 2 ^ 24) * |σ|) *
          ((2 + 2000001 / 1000000 * (1 / 2 ^ 24)) * |σ|) :=
          mul_le_mul hs h2 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hzZ : |Zc - Z| ≤ 500001 / 100000 * (1 / 2 ^ 24) * Z := by
    have e : Zc - Z = (S * S - Z) * (1 + δ3) + Z * δ3 := by rw [hZc]; ring
    rw [e]
    have a1 : |(S * S - Z) * (1 + δ3)| ≤
        2000001 / 1000000 * (1 / 2 ^ 24) * (2 + 2000001 / 1000000 * (1 / 2 ^ 24)) * Z *
          (1 + 1 / 2 ^ 24) := by
      rw [abs_mul]
      exact mul_le_mul hSσ (by rw [abs_le]; constructor <;> linarith) (abs_nonneg _) (by positivity)
    have a2 : |Z * δ3| ≤ Z * (1 / 2 ^ 24) := by
      rw [abs_mul, abs_of_nonneg hZ0]
      exact mul_le_mul_of_nonneg_left hδ3 hZ0
    have := abs_add_le ((S * S - Z) * (1 + δ3)) (Z * δ3)
    have hn : 2000001 / 1000000 * (1 / 2 ^ 24) * (2 + 2000001 / 1000000 * (1 / 2 ^ 24)) *
        (1 + 1 / 2 ^ 24) + 1 / 2 ^ 24 ≤ (500001 / 100000 * (1 / 2 ^ 24) : ℝ) := by norm_num
    linarith
  have hZc0 : 0 ≤ Zc := by rw [hZc]; exact mul_nonneg (mul_self_nonneg S) (by linarith)
  have hZcR : Zc ≤ 2945 / 100000 := by
    have := (abs_le.1 hzZ).2; linarith
  have hzR : |toReal (mul s s)| ≤ 2945 / 100000 := by rw [hZcd, abs_of_nonneg hZc0]; exact hZcR
  have hR : (2945 / 100000 : ℝ) ≤ 1 := by norm_num
  -- Horner's form, step by step.
  have h9 : |toReal (0x3DE38E39 : BitVec 32) - 14913081 / 2 ^ 27| ≤ 0 := by rw [v9]; simp
  have hB9 : |(14913081 / 2 ^ 27 : ℝ)| ≤ 14913081 / 2 ^ 27 := le_of_eq (abs_of_pos (by norm_num))
  obtain ⟨f3, s3⟩ := horner_step (mul s s) _ 0x3E124925 hzf (by decide) (by decide) hzR hR h9 hB9
    (by norm_num) v7 (by norm_num) (by norm_num) (E' := 9 / 10 ^ 9) (by rw [hu]; norm_num)
  have b3 := horner_bound (c := 9586981 / 2 ^ 26) hzR hB9 (by norm_num) (B' := 14613 / 100000)
    (by norm_num)
  obtain ⟨f2, s2⟩ := horner_step (mul s s) _ 0x3E4CCCCD hzf f3 (by decide) hzR hR s3 b3
    (by norm_num) v5 (by norm_num) (by norm_num) (E' := 13 / 10 ^ 9) (by rw [hu]; norm_num)
  have b2 := horner_bound (c := 13421773 / 2 ^ 26) hzR b3 (by norm_num) (B' := 20431 / 100000)
    (by norm_num)
  obtain ⟨f1, s1⟩ := horner_step (mul s s) _ 0x3EAAAAAB hzf f2 (by decide) hzR hR s2 b2
    (by norm_num) v3 (by norm_num) (by norm_num) (E' := 21 / 10 ^ 9) (by rw [hu]; norm_num)
  -- `p = z·q1`, rounded once.
  obtain ⟨hpf, hp⟩ := mul_err (mul s s) (add 0x3EAAAAAB (mul (mul s s) (add 0x3E4CCCCD
    (mul (mul s s) (add 0x3E124925 (mul (mul s s) 0x3DE38E39)))))) hzf f1 (by
      have hq : |toReal (add 0x3EAAAAAB (mul (mul s s) (add 0x3E4CCCCD
          (mul (mul s s) (add 0x3E124925 (mul (mul s s) 0x3DE38E39))))))| ≤ 1 := by
        have := abs_sub_abs_le_abs_sub (toReal (add 0x3EAAAAAB (mul (mul s s) (add 0x3E4CCCCD
          (mul (mul s s) (add 0x3E124925 (mul (mul s s) 0x3DE38E39))))))) (11184811 / 2 ^ 25 +
            toReal (mul s s) * (13421773 / 2 ^ 26 + toReal (mul s s) *
              (9586981 / 2 ^ 26 + toReal (mul s s) * (14913081 / 2 ^ 27))))
        have hb := horner_bound (c := 11184811 / 2 ^ 25) hzR b2 (by norm_num) (B' := 1 / 2)
          (by norm_num)
        linarith
      rw [abs_mul]
      have := mul_le_mul hzR hq (abs_nonneg _) (by norm_num)
      linarith [thr])
  have ep := hp.abs_sub_le
  refine ⟨hpf, ?_⟩
  show |toReal (mul (mul s s) (add 0x3EAAAAAB (mul (mul s s) (add 0x3E4CCCCD
    (mul (mul s s) (add 0x3E124925 (mul (mul s s) 0x3DE38E39))))))) - _| ≤ _
  generalize toReal (mul (mul s s) (add 0x3EAAAAAB (mul (mul s s) (add 0x3E4CCCCD
    (mul (mul s s) (add 0x3E124925 (mul (mul s s) 0x3DE38E39))))))) = Pc at ep ⊢
  generalize toReal (add 0x3EAAAAAB (mul (mul s s) (add 0x3E4CCCCD
    (mul (mul s s) (add 0x3E124925 (mul (mul s s) 0x3DE38E39)))))) = q1 at ep s1
  rw [hZcd] at ep s1
  rw [hu] at ep
  generalize hQ1d : 11184811 / 2 ^ 25 + Zc * (13421773 / 2 ^ 26 + Zc * (9586981 / 2 ^ 26 +
    Zc * (14913081 / 2 ^ 27))) = Q1 at s1
  have hb1 : |Q1| ≤ 33936 / 100000 := by
    rw [← hQ1d]
    have hzR' : |Zc| ≤ 2945 / 100000 := by rw [abs_of_nonneg hZc0]; exact hZcR
    have b3' := horner_bound (c := 9586981 / 2 ^ 26) hzR' hB9 (by norm_num) (B' := 14613 / 100000)
      (by norm_num)
    have b2' := horner_bound (c := 13421773 / 2 ^ 26) hzR' b3' (by norm_num) (B' := 20431 / 100000)
      (by norm_num)
    exact horner_bound (c := 11184811 / 2 ^ 25) hzR' b2' (by norm_num) (by norm_num)
  have hq1 : |q1| ≤ 33936 / 100000 + 21 / 10 ^ 9 := by
    have := abs_sub_abs_le_abs_sub q1 Q1; linarith
  -- The coefficients and the variable: `Q1 - Q(z)` and `z·Q(z) - Z·Q(Z)`.
  have hc : 0 ≤ Q1 - (1 / 3 + Zc / 5 + Zc ^ 2 / 7 + Zc ^ 3 / 9) ∧
      Q1 - (1 / 3 + Zc / 5 + Zc ^ 2 / 7 + Zc ^ 3 / 9) ≤ 101 / 10 ^ 10 := by
    have e : Q1 - (1 / 3 + Zc / 5 + Zc ^ 2 / 7 + Zc ^ 3 / 9) = 1 / 100663296 +
        Zc * (1 / 335544320) + Zc ^ 2 * (3 / 469762048) + Zc ^ 3 * (1 / 1207959552) := by
      rw [← hQ1d]; ring
    rw [e]
    have p2 : Zc ^ 2 ≤ (2945 / 100000) ^ 2 := pow_le_pow_left₀ hZc0 hZcR 2
    have p3 : Zc ^ 3 ≤ (2945 / 100000) ^ 3 := pow_le_pow_left₀ hZc0 hZcR 3
    constructor
    · positivity
    · linarith
  have hG : Zc * (1 / 3 + Zc / 5 + Zc ^ 2 / 7 + Zc ^ 3 / 9) - Z * (1 / 3 + Z / 5 + Z ^ 2 / 7 + Z ^ 3 / 9) =
      (Zc - Z) * (1 / 3 + (Zc + Z) / 5 + (Zc ^ 2 + Zc * Z + Z ^ 2) / 7 +
        (Zc ^ 3 + Zc ^ 2 * Z + Zc * Z ^ 2 + Z ^ 3) / 9) := by ring
  generalize hGd : 1 / 3 + (Zc + Z) / 5 + (Zc ^ 2 + Zc * Z + Z ^ 2) / 7 +
      (Zc ^ 3 + Zc ^ 2 * Z + Zc * Z ^ 2 + Z ^ 3) / 9 = G at hG
  have hGb : 0 ≤ G ∧ G ≤ 346 / 1000 := by
    rw [← hGd]
    have hZR : Z ≤ 2945 / 100000 := by linarith
    have a1 : Zc * Z ≤ (2945 / 100000) ^ 2 := by
      have := mul_le_mul hZcR hZR hZ0 (by norm_num); linarith
    have a2 : Zc ^ 2 ≤ (2945 / 100000) ^ 2 := pow_le_pow_left₀ hZc0 hZcR 2
    have a3 : Z ^ 2 ≤ (2945 / 100000) ^ 2 := pow_le_pow_left₀ hZ0 hZR 2
    have : Zc ^ 3 ≤ (2945 / 100000) ^ 3 := pow_le_pow_left₀ hZc0 hZcR 3
    have : Z ^ 3 ≤ (2945 / 100000) ^ 3 := pow_le_pow_left₀ hZ0 hZR 3
    have : Zc ^ 2 * Z ≤ (2945 / 100000) ^ 3 := by
      calc Zc ^ 2 * Z ≤ (2945 / 100000) ^ 2 * (2945 / 100000) :=
            mul_le_mul a2 hZR hZ0 (by positivity)
        _ = _ := by ring
    have : Zc * Z ^ 2 ≤ (2945 / 100000) ^ 3 := by
      calc Zc * Z ^ 2 ≤ (2945 / 100000) * (2945 / 100000) ^ 2 :=
            mul_le_mul hZcR a3 (by positivity) (by positivity)
        _ = _ := by ring
    constructor
    · positivity
    · linarith
  have hGe : |(Zc - Z) * G| ≤ 500001 / 100000 * (1 / 2 ^ 24) * Z * (346 / 1000) := by
    rw [abs_mul, abs_of_nonneg hGb.1]
    exact mul_le_mul hzZ hGb.2 hGb.1 (by positivity)
  -- Together.
  have hZcZ : Zc ≤ (1 + 500001 / 100000 * (1 / 2 ^ 24)) * Z := by
    have := (abs_le.1 hzZ).2; linarith
  have t1 : |Zc * (q1 - Q1)| ≤ Zc * (21 / 10 ^ 9) := by
    rw [abs_mul, abs_of_nonneg hZc0]; exact mul_le_mul_of_nonneg_left s1 hZc0
  have t2 : Zc * (Q1 - (1 / 3 + Zc / 5 + Zc ^ 2 / 7 + Zc ^ 3 / 9)) ≤ Zc * (101 / 10 ^ 10) :=
    mul_le_mul_of_nonneg_left hc.2 hZc0
  have t2' : 0 ≤ Zc * (Q1 - (1 / 3 + Zc / 5 + Zc ^ 2 / 7 + Zc ^ 3 / 9)) := mul_nonneg hZc0 hc.1
  have t3 : 1 / 2 ^ 24 * |Zc * q1| ≤ 1 / 2 ^ 24 * (Zc * (33936 / 100000 + 21 / 10 ^ 9)) := by
    rw [abs_mul, abs_of_nonneg hZc0]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq1 hZc0) (by norm_num)
  have split : Pc - Z * (1 / 3 + Z / 5 + Z ^ 2 / 7 + Z ^ 3 / 9) =
      (Pc - Zc * q1) + Zc * (q1 - Q1) + Zc * (Q1 - (1 / 3 + Zc / 5 + Zc ^ 2 / 7 + Zc ^ 3 / 9)) +
        (Zc - Z) * G := by
    rw [← hG]; ring
  have goal_eq : |Pc - Z * (1 / 3 + Z / 5 + Z ^ 2 / 7 + Z ^ 3 / 9)| ≤ 155 / 10 ^ 9 * Z := by
    rw [split]
    have a := abs_add_le ((Pc - Zc * q1) + Zc * (q1 - Q1) +
      Zc * (Q1 - (1 / 3 + Zc / 5 + Zc ^ 2 / 7 + Zc ^ 3 / 9))) ((Zc - Z) * G)
    have b := abs_add_le ((Pc - Zc * q1) + Zc * (q1 - Q1))
      (Zc * (Q1 - (1 / 3 + Zc / 5 + Zc ^ 2 / 7 + Zc ^ 3 / 9)))
    have c := abs_add_le (Pc - Zc * q1) (Zc * (q1 - Q1))
    rw [abs_of_nonneg t2'] at b
    have h150 : (1 : ℝ) / 2 ^ 150 ≤ 1 / 2 ^ 98 * Z := by
      calc (1 : ℝ) / 2 ^ 150 = 1 / 2 ^ 98 * (1 / 2 ^ 52) := by norm_num
        _ ≤ 1 / 2 ^ 98 * Z := mul_le_mul_of_nonneg_left hZ1 (by norm_num)
    have hn : (1 + 500001 / 100000 * (1 / 2 ^ 24)) * (1 / 2 ^ 24 * (33936 / 100000 + 21 / 10 ^ 9) +
        21 / 10 ^ 9 + 101 / 10 ^ 10) + 1 / 2 ^ 98 + 500001 / 100000 * (1 / 2 ^ 24) * (346 / 1000) ≤
        (155 / 10 ^ 9 : ℝ) := by norm_num
    have k1 : Zc * (1 / 2 ^ 24 * (33936 / 100000 + 21 / 10 ^ 9) + 21 / 10 ^ 9 + 101 / 10 ^ 10) ≤
        (1 + 500001 / 100000 * (1 / 2 ^ 24)) * Z *
          (1 / 2 ^ 24 * (33936 / 100000 + 21 / 10 ^ 9) + 21 / 10 ^ 9 + 101 / 10 ^ 10) :=
      mul_le_mul_of_nonneg_right hZcZ (by norm_num)
    have k2 := mul_le_mul_of_nonneg_left hn hZ0
    linarith
  exact goal_eq

/-- The polynomial `Q(Z) = 1/3 + Z/5 + Z²/7 + Z³/9` on `0 ≤ Z ≤ 0.02944`. -/
theorem q_small (Z : ℝ) (h0 : 0 ≤ Z) (h1 : Z ≤ 2944 / 100000) :
    0 ≤ 1 / 3 + Z / 5 + Z ^ 2 / 7 + Z ^ 3 / 9 ∧ 1 / 3 + Z / 5 + Z ^ 2 / 7 + Z ^ 3 / 9 ≤ 3394 / 10000 ∧
      Z * (1 / 3 + Z / 5 + Z ^ 2 / 7 + Z ^ 3 / 9) ≤ 9992 / 10 ^ 6 := by
  have p2 : Z ^ 2 ≤ (2944 / 100000) ^ 2 := pow_le_pow_left₀ h0 h1 2
  have p3 : Z ^ 3 ≤ (2944 / 100000) ^ 3 := pow_le_pow_left₀ h0 h1 3
  have hq0 : 0 ≤ 1 / 3 + Z / 5 + Z ^ 2 / 7 + Z ^ 3 / 9 := by positivity
  have hq1 : 1 / 3 + Z / 5 + Z ^ 2 / 7 + Z ^ 3 / 9 ≤ 3394 / 10000 := by linarith
  refine ⟨hq0, hq1, ?_⟩
  have := mul_le_mul h1 hq1 hq0 (by norm_num)
  linarith

/-- **The error of `ln m`, over ℝ**: from the errors of `s` (the quotient), `p` (the polynomial),
`t = (2s)·p` and `l = 2s + t` (one rounding each), `l` is within `3.25·u` of
`2σ·(1 + σ²·Q(σ²) + R)`, relative. -/
theorem lm_real (σ s P t l R : ℝ) (hσ1 : 1 / 2 ^ 26 ≤ |σ|) (hσ2 : |σ| ≤ 17158 / 100000)
    (hs : |s - σ| ≤ 2000001 / 1000000 * u * |σ|)
    (hP : |P - σ ^ 2 * (1 / 3 + σ ^ 2 / 5 + (σ ^ 2) ^ 2 / 7 + (σ ^ 2) ^ 3 / 9)| ≤ 155 / 10 ^ 9 * σ ^ 2)
    (ht : |t - 2 * s * P| ≤ u * |2 * s * P| + 1 / 2 ^ 150)
    (hl : |l - (2 * s + t)| ≤ u * |2 * s + t| + 1 / 2 ^ 150)
    (hR0 : 0 ≤ R) (hR1 : R ≤ (σ ^ 2) ^ 5 / (11 * (1 - σ ^ 2))) :
    |l - 2 * σ * (1 + σ ^ 2 * (1 / 3 + σ ^ 2 / 5 + (σ ^ 2) ^ 2 / 7 + (σ ^ 2) ^ 3 / 9) + R)| ≤
      13 / 4 * u * |2 * σ * (1 + σ ^ 2 * (1 / 3 + σ ^ 2 / 5 + (σ ^ 2) ^ 2 / 7 + (σ ^ 2) ^ 3 / 9) + R)| := by
  have hu : u = 1 / 2 ^ 24 := rfl
  rw [hu] at hs ht hl ⊢
  have hZa : σ ^ 2 = |σ| ^ 2 := (sq_abs σ).symm
  generalize hZd : σ ^ 2 = Z at hP hR1 hZa ⊢
  generalize ha : |σ| = a at hσ1 hσ2 hs hZa
  have ha0 : 0 ≤ a := le_trans (by norm_num) hσ1
  have hZ0 : 0 ≤ Z := by rw [hZa]; positivity
  have hZ1 : Z ≤ 2944 / 100000 := by
    rw [hZa]; calc a ^ 2 ≤ (17158 / 100000) ^ 2 := pow_le_pow_left₀ ha0 hσ2 2
      _ ≤ 2944 / 100000 := by norm_num
  obtain ⟨hG0, hG1, hZG⟩ := q_small Z hZ0 hZ1
  generalize hGd : 1 / 3 + Z / 5 + Z ^ 2 / 7 + Z ^ 3 / 9 = G at hP hG0 hG1 hZG ⊢
  have hZG0 : 0 ≤ Z * G := mul_nonneg hZ0 hG0
  -- `R ≤ 2.1·10^-9`.
  have hRb : R ≤ 21 / 10 ^ 10 := by
    have hd : (0 : ℝ) < 11 * (1 - Z) := by linarith
    rw [le_div_iff₀ hd] at hR1
    have h5 : Z ^ 5 ≤ (2944 / 100000) ^ 5 := pow_le_pow_left₀ hZ0 hZ1 5
    have : R * (1067 / 100) ≤ R * (11 * (1 - Z)) :=
      mul_le_mul_of_nonneg_left (by linarith) hR0
    linarith
  -- The sizes of `p`, `s` and `2s·p`.
  have hPb : |P| ≤ 101 / 10000 := by
    have := abs_sub_abs_le_abs_sub P (Z * G)
    rw [abs_of_nonneg hZG0] at this
    have : 155 / 10 ^ 9 * Z ≤ 155 / 10 ^ 9 * (2944 / 100000) := mul_le_mul_of_nonneg_left hZ1 (by norm_num)
    linarith
  have hsb : |s| ≤ a * (1 + 2000001 / 1000000 * (1 / 2 ^ 24)) := by
    have := abs_sub_abs_le_abs_sub s σ; rw [ha] at this; linarith
  have h2sP : |2 * s * P| ≤ 2 * (a * (1 + 2000001 / 1000000 * (1 / 2 ^ 24))) * (101 / 10000) := by
    rw [abs_mul, abs_mul, abs_two]
    have := mul_le_mul hsb hPb (abs_nonneg _) (by positivity)
    linarith
  -- The terms of `2s + t - 2σ·A`.
  have e4 : |2 * (s - σ) * P| ≤ 2 * (2000001 / 1000000 * (1 / 2 ^ 24) * a) * (101 / 10000) := by
    rw [abs_mul, abs_mul, abs_two]
    have := mul_le_mul hs hPb (abs_nonneg _) (by positivity)
    linarith
  have e5 : |2 * σ * (P - Z * G)| ≤ 2 * a * (155 / 10 ^ 9 * (2944 / 100000)) := by
    rw [abs_mul, abs_mul, abs_two, ha]
    have : 155 / 10 ^ 9 * Z ≤ 155 / 10 ^ 9 * (2944 / 100000) := mul_le_mul_of_nonneg_left hZ1 (by norm_num)
    have := mul_le_mul_of_nonneg_left (le_trans hP this) (by positivity : (0 : ℝ) ≤ 2 * a)
    linarith
  have e6 : |2 * σ * R| ≤ 2 * a * (21 / 10 ^ 10) := by
    rw [abs_mul, abs_mul, abs_two, ha, abs_of_nonneg hR0]
    exact mul_le_mul_of_nonneg_left hRb (by positivity)
  have e3 : |2 * (s - σ)| ≤ 2 * (2000001 / 1000000 * (1 / 2 ^ 24) * a) := by
    rw [abs_mul, abs_two]; linarith
  have split : 2 * s + t - 2 * σ * (1 + Z * G + R) =
      (t - 2 * s * P) + 2 * (s - σ) + 2 * (s - σ) * P + 2 * σ * (P - Z * G) - 2 * σ * R := by ring
  have hE1 : |2 * s + t - 2 * σ * (1 + Z * G + R)| ≤ |t - 2 * s * P| + |2 * (s - σ)| +
      |2 * (s - σ) * P| + |2 * σ * (P - Z * G)| + |2 * σ * R| := by
    rw [split]
    have := abs_sub ((t - 2 * s * P) + 2 * (s - σ) + 2 * (s - σ) * P + 2 * σ * (P - Z * G)) (2 * σ * R)
    have := abs_add_le ((t - 2 * s * P) + 2 * (s - σ) + 2 * (s - σ) * P) (2 * σ * (P - Z * G))
    have := abs_add_le ((t - 2 * s * P) + 2 * (s - σ)) (2 * (s - σ) * P)
    have := abs_add_le (t - 2 * s * P) (2 * (s - σ))
    linarith
  -- `|L| = 2·|σ|·A ≥ 2·|σ|`.
  have hL : |2 * σ * (1 + Z * G + R)| = 2 * a * (1 + Z * G + R) := by
    rw [abs_mul, abs_mul, abs_two, ha, abs_of_pos (by linarith)]
  have hLa : 2 * a ≤ 2 * a * (1 + Z * G + R) := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 1 + Z * G + R by linarith)
      (by positivity : (0 : ℝ) ≤ 2 * a)
    linarith
  rw [hL]
  have hsum := abs_sub_le l (2 * s + t) (2 * σ * (1 + Z * G + R))
  have h2st := abs_sub_abs_le_abs_sub (2 * s + t) (2 * σ * (1 + Z * G + R))
  rw [hL] at h2st
  have h150 : (1 : ℝ) / 2 ^ 150 ≤ 1 / 2 ^ 124 * a := by
    have := mul_le_mul_of_nonneg_left hσ1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 124)
    linarith
  linarith

/-- **The error of `ln m`**: for `m` in `[√2/2, √2)` (the binary32 bounds) with `m - 1` exact
and not zero, `l = lVal m` is finite and within `3.25·u·|ln m|` of `ln m`. -/
theorem lm_err (m : BitVec 32) (hA : 11863283 / 2 ^ 24 ≤ toReal m) (hB : toReal m < 11863283 / 2 ^ 23)
    (hff : isFinite (sub m 0x3F800000) = true) (hfv : toReal (sub m 0x3F800000) = toReal m - 1)
    (hF0 : 1 / 2 ^ 24 ≤ |toReal m - 1|) :
    isFinite (lVal rne m) = true ∧
      |toReal (lVal rne m) - Real.log (toReal m)| ≤ 13 / 4 * u * |Real.log (toReal m)| := by
  obtain ⟨hsf, hs, hσ1, hσ2⟩ := s_err m hA hB hff hfv hF0
  have hM1 : 0 < toReal m + 1 := by linarith
  have hlog : Real.log (toReal m) = Real.log (1 + (toReal m - 1) / (toReal m + 1)) -
      Real.log (1 - (toReal m - 1) / (toReal m + 1)) := by
    have h1 : 1 + (toReal m - 1) / (toReal m + 1) = 2 * toReal m / (toReal m + 1) := by
      field_simp; ring
    have h2 : 1 - (toReal m - 1) / (toReal m + 1) = 2 / (toReal m + 1) := by
      field_simp; ring
    rw [h1, h2, ← Real.log_div (by positivity) (by positivity)]
    congr 1; field_simp
  rw [hlog, lVal_eq]
  generalize (toReal m - 1) / (toReal m + 1) = σ at hs hσ1 hσ2 ⊢
  have hσ : |σ| < 1 := by linarith
  obtain ⟨R, hR0, hR1, hser⟩ := log_series σ hσ
  rw [hser]
  have hu : u = 1 / 2 ^ 24 := rfl
  -- `s` is normal and below `1`; `w = s + s` is exact.
  have hsb : |σ| * (1 - 2000001 / 1000000 * u) ≤ |toReal (sv m)| ∧
      |toReal (sv m)| ≤ |σ| * (1 + 2000001 / 1000000 * u) := by
    have h1 := abs_sub_abs_le_abs_sub σ (toReal (sv m))
    have h2 := abs_sub_abs_le_abs_sub (toReal (sv m)) σ
    rw [abs_sub_comm] at h1
    constructor <;> linarith
  rw [hu] at hsb
  obtain ⟨hwf, hwv⟩ := add_self_exact (sv m) hsf (by linarith) (by linarith)
  obtain ⟨hpf, hp⟩ := p_err (sv m) σ hsf hs hσ1 hσ2
  -- `|p| ≤ 1`.
  have hZ0 : 0 ≤ σ ^ 2 := sq_nonneg σ
  have hZ1 : σ ^ 2 ≤ 2944 / 100000 := by
    rw [← sq_abs]; calc |σ| ^ 2 ≤ (17158 / 100000) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hσ2 2
      _ ≤ 2944 / 100000 := by norm_num
  obtain ⟨hG0, -, hZG⟩ := q_small (σ ^ 2) hZ0 hZ1
  have hPb : |toReal (pv (mul (sv m) (sv m)))| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (toReal (pv (mul (sv m) (sv m))))
      (σ ^ 2 * (1 / 3 + σ ^ 2 / 5 + (σ ^ 2) ^ 2 / 7 + (σ ^ 2) ^ 3 / 9))
    rw [abs_of_nonneg (mul_nonneg hZ0 hG0)] at this
    linarith
  have hwb : |toReal (add (sv m) (sv m))| ≤ 1 := by
    rw [hwv, abs_mul, abs_two]; linarith
  -- `t = w·p` and `l = w + t`, rounded once each.
  obtain ⟨htf, ht⟩ := mul_err _ _ hwf hpf (by
    rw [abs_mul]
    have := mul_le_mul hwb hPb (abs_nonneg _) zero_le_one
    linarith [thr])
  have ht' := ht.abs_sub_le
  have htb : |toReal (mul (add (sv m) (sv m)) (pv (mul (sv m) (sv m))))| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (toReal (mul (add (sv m) (sv m)) (pv (mul (sv m) (sv m)))))
      (toReal (add (sv m) (sv m)) * toReal (pv (mul (sv m) (sv m))))
    have h1 : |toReal (add (sv m) (sv m)) * toReal (pv (mul (sv m) (sv m)))| ≤ 1 := by
      rw [abs_mul]
      have := mul_le_mul hwb hPb (abs_nonneg _) zero_le_one
      linarith
    have : u * |toReal (add (sv m) (sv m)) * toReal (pv (mul (sv m) (sv m)))| ≤ u :=
      by rw [hu]; nlinarith [abs_nonneg (toReal (add (sv m) (sv m)) * toReal (pv (mul (sv m) (sv m))))]
    have : u ≤ 1 / 4 := by rw [hu]; norm_num
    linarith
  obtain ⟨hlf, hl⟩ := add_err _ _ hwf htf (by
    have := abs_add_le (toReal (add (sv m) (sv m)))
      (toReal (mul (add (sv m) (sv m)) (pv (mul (sv m) (sv m)))))
    linarith [thr])
  have hl' := hl.abs_sub_le
  refine ⟨hlf, ?_⟩
  rw [hwv] at ht' hl'
  exact lm_real σ _ _ _ _ R hσ1 hσ2 hs hp ht' hl' hR0 hR1

/-! ## The reduction -/

/-- `|ln m| ≤ 0.34658` on `[√2/2, √2)` (the binary32 bounds), and `|ln m| ≥ 2^-25` when
`|m - 1| ≥ 2^-24`. -/
theorem logM_bounds (M : ℝ) (hA : 11863283 / 2 ^ 24 ≤ M) (hB : M < 11863283 / 2 ^ 23) :
    |Real.log M| ≤ 34658 / 100000 ∧ (1 / 2 ^ 24 ≤ |M - 1| → 1 / 2 ^ 25 ≤ |Real.log M|) := by
  have hM : 0 < M := lt_of_lt_of_le (by norm_num) hA
  obtain ⟨hl1, hl2⟩ := log_two_bounds
  have hM2 : M ^ 2 < (11863283 / 2 ^ 23) ^ 2 := pow_lt_pow_left₀ hB hM.le (by norm_num)
  have hM2' : (11863283 / 2 ^ 24) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by norm_num) hA 2
  -- `2 ln m - ln 2 = ln(m²/2) ≤ m²/2 - 1 < 0`.
  have hup : 2 * Real.log M - Real.log 2 ≤ M ^ 2 / 2 - 1 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < M ^ 2 / 2)
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow] at this
    push_cast at this; linarith
  -- `2 ln m + ln 2 = ln(2m²) ≥ 1 - 1/(2m²) ≥ -3.6·10^-8`.
  have hlo : -(36 / 10 ^ 9) ≤ 2 * Real.log M + Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by positivity : (0 : ℝ) < 2 * M ^ 2)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at this
    push_cast at this
    have hi : (2 * M ^ 2)⁻¹ ≤ 1 + 36 / 10 ^ 9 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      have : (1 + 36 / 10 ^ 9 : ℝ)⁻¹ ≤ 2 * (11863283 / 2 ^ 24) ^ 2 := by norm_num
      linarith
    linarith
  refine ⟨?_, fun hF => ?_⟩
  · rw [abs_le]; constructor <;> nlinarith
  · rcases le_or_gt M 1 with h | h
    · have := Real.log_le_sub_one_of_pos hM
      rw [abs_of_nonpos (by linarith)] at hF
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have := Real.one_sub_inv_le_log_of_pos hM
      rw [abs_of_pos (by linarith)] at hF
      have hi : M⁻¹ ≤ 1 - 1 / 2 ^ 25 := by
        rw [inv_le_comm₀ hM (by norm_num)]
        have : (1 - 1 / 2 ^ 25 : ℝ)⁻¹ ≤ 1 + 1 / 2 ^ 24 := by norm_num
        linarith
      rw [abs_of_pos (by linarith)]
      linarith

set_option maxRecDepth 100000 in
theorem neg_one_bits : isFinite (neg (0x3F800000 : BitVec 32)) = true ∧
    signedUnits (neg (0x3F800000 : BitVec 32)) = -(2 ^ 149) := by
  decide +kernel

/-- **`m - 1` is exact** for `m = nb 126 T` (`T ≠ 0`) and `m = nb 125 T` (Sterbenz). -/
theorem sub_one_exact (S T : ℕ) (hS : S = 125 ∨ (S = 126 ∧ 1 ≤ T)) (hT : T < 2 ^ 23) :
    isFinite (sub (nb S T) 0x3F800000) = true ∧
      toReal (sub (nb S T) 0x3F800000) = toReal (nb S T) - 1 := by
  have hS' : S ≤ 253 := by omega
  have hx : subExact (nb S T) 0x3F800000 = true := by
    obtain ⟨-, -, -, hf, -⟩ := nb_parts S T hS' hT
    unfold subExact addExact
    rw [signedUnits_nb S T hS' hT, neg_one_bits.2, hf, neg_one_bits.1]
    rcases hS with rfl | ⟨rfl, h1⟩
    · have e : (((2 ^ 23 + T) * 2 ^ 125 : ℕ) : ℤ) + -(2 ^ 149) = -(((2 ^ 23 - T) * 2 ^ 125 : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hT.le]; push_cast; ring
      have hp : 0 < (2 ^ 23 - T) * 2 ^ 125 := Nat.mul_pos (by omega) (Nat.two_pow_pos 125)
      rw [e, if_neg (by simp only [neg_eq_zero]; exact_mod_cast hp.ne'), Int.natAbs_neg,
        Int.natAbs_natCast, Bool.true_and, Bool.true_and]
      exact exactRat_small (2 ^ 23 - T) 125 (by omega) (by omega) (by norm_num) (by norm_num)
    · have e : (((2 ^ 23 + T) * 2 ^ 126 : ℕ) : ℤ) + -(2 ^ 149) = ((T * 2 ^ 126 : ℕ) : ℤ) := by
        push_cast; ring
      have hp : 0 < T * 2 ^ 126 := Nat.mul_pos (by omega) (Nat.two_pow_pos 126)
      rw [e, if_neg (by exact_mod_cast hp.ne'), Int.natAbs_natCast, Bool.true_and, Bool.true_and]
      exact exactRat_small T 126 h1 (by omega) (by norm_num) (by norm_num)
  obtain ⟨hf, hv⟩ := sub_exact _ _ hx
  exact ⟨hf, by rw [hv, a0v]⟩

set_option maxRecDepth 100000 in
theorem one_l : nb 126 0 = 0x3F800000 ∧ lVal rne 0x3F800000 = 0 := by decide +kernel

/-- **The exponent** (`reduce`): a positive normal `x` is `m·2^(n - 128)`, with `m` in
`[√2/2, √2)` (the binary32 bounds) and `2 ≤ n ≤ 256`, and the program's value is the
reconstruction from `k = n - 128` and `l = lVal m`; either `m = 1` and `l = +0`, or `m - 1` is
exact and at least `2^-24` in magnitude. -/
theorem reduce (x : BitVec 32) (hx : isFinite x = true) (hpos : 1 / 2 ^ 126 ≤ toReal x) :
    ∃ n : ℕ, ∃ m : BitVec 32, 2 ≤ n ∧ n ≤ 256 ∧
      value rne x = recon rne (kBits n) (lVal rne m) ∧
      toReal x = toReal m * (2 : ℝ) ^ ((n : ℤ) - 128) ∧
      11863283 / 2 ^ 24 ≤ toReal m ∧ toReal m < 11863283 / 2 ^ 23 ∧
      ((toReal m = 1 ∧ lVal rne m = 0) ∨
        (isFinite (sub m 0x3F800000) = true ∧ toReal (sub m 0x3F800000) = toReal m - 1 ∧
          1 / 2 ^ 24 ≤ |toReal m - 1|)) := by
  obtain ⟨S, T, hS, hT, rfl⟩ := eq_nb x hx hpos
  have hv : value rne (nb S T) = recon rne (mk rne (nb 126 T, intBits (S + 2))).2
      (lVal rne (mk rne (nb 126 T, intBits (S + 2))).1) := by
    unfold value; rw [chain_nb S T hS hT]
  rw [mk_nb T (S + 2) hT (by omega) (by omega)] at hv
  have hx' := toReal_nb S T hS hT
  have hT' : (T : ℝ) < 2 ^ 23 := by exact_mod_cast hT
  have hT0 : (0 : ℝ) ≤ T := T.cast_nonneg
  by_cases h : T < T0
  · rw [if_pos h] at hv
    have hT0' : (T : ℝ) < 3474675 := by exact_mod_cast (show T < 3474675 from h)
    have hm := toReal_nb 126 T (by norm_num) hT
    refine ⟨S + 2, nb 126 T, by omega, by omega, hv, ?_, ?_, ?_, ?_⟩
    · rw [hx', hm]
      have : (2 : ℝ) ^ S = 2 ^ 126 * (2 : ℝ) ^ (((S + 2 : ℕ) : ℤ) - 128) := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ two_ne_zero]; congr 1; push_cast; ring
      rw [this]; ring
    · rw [hm]; rw [le_div_iff₀ (by norm_num)]; nlinarith
    · rw [hm]; rw [div_lt_iff₀ (by norm_num)]; nlinarith
    · rcases Nat.eq_zero_or_pos T with h0 | h0
      · subst h0; left; rw [one_l.1]; exact ⟨a0v, one_l.2⟩
      · right
        obtain ⟨hf, hfv⟩ := sub_one_exact 126 T (Or.inr ⟨rfl, h0⟩) hT
        refine ⟨hf, hfv, ?_⟩
        rw [hm]
        have : (1 : ℝ) ≤ T := by exact_mod_cast h0
        rw [show (2 ^ 23 + (T : ℝ)) * 2 ^ 126 / 2 ^ 149 - 1 = T / 2 ^ 23 by ring,
          abs_of_nonneg (by positivity)]
        rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith
  · rw [if_neg h] at hv
    have hT0' : (3474675 : ℝ) ≤ T := by exact_mod_cast (show 3474675 ≤ T by unfold T0 at h; omega)
    have hm := toReal_nb 125 T (by norm_num) hT
    refine ⟨S + 3, nb 125 T, by omega, by omega, by rw [hv]; rfl, ?_, ?_, ?_, ?_⟩
    · rw [hx', hm]
      have : (2 : ℝ) ^ S = 2 ^ 125 * (2 : ℝ) ^ (((S + 3 : ℕ) : ℤ) - 128) := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ two_ne_zero]; congr 1; push_cast; ring
      rw [this]; ring
    · rw [hm]; rw [le_div_iff₀ (by norm_num)]; nlinarith
    · rw [hm]; rw [div_lt_iff₀ (by norm_num)]; nlinarith
    · right
      obtain ⟨hf, hfv⟩ := sub_one_exact 125 T (Or.inl rfl) hT
      refine ⟨hf, hfv, ?_⟩
      rw [hm]
      rw [show (2 ^ 23 + (T : ℝ)) * 2 ^ 125 / 2 ^ 149 - 1 = -((2 ^ 23 - T) / 2 ^ 24) by ring,
        abs_neg, abs_of_nonneg (div_nonneg (by linarith) (by norm_num))]
      have : (1 : ℝ) ≤ 2 ^ 23 - T := by
        have : T + 1 ≤ 2 ^ 23 := hT
        have : (T : ℝ) + 1 ≤ 2 ^ 23 := by exact_mod_cast this
        linarith
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith

/-! ## The reconstruction -/

/-- **The reconstruction, over ℝ**: for `|K| ≥ 1`, `l` within
`3.25·u·|L|` of `L` (`|L| ≤ 0.34658`), and one rounding each for `lo = K·ln2Lo`,
`inner = l + lo` and `z = K·ln2Hi + inner` (`K·ln2Hi` exact), `z` is within `5.5·u` of
`K·ln 2 + L`, relative. -/
theorem recon_real (K L l lo inner z : ℝ) (hK1 : 1 ≤ |K|) (hL : |L| ≤ 34658 / 100000)
    (hl : |l - L| ≤ 13 / 4 * u * |L|)
    (hlo : |lo - K * (12566158 / 2 ^ 43)| ≤ u * |K * (12566158 / 2 ^ 43)| + 1 / 2 ^ 150)
    (hin : |inner - (l + lo)| ≤ u * |l + lo| + 1 / 2 ^ 150)
    (hz : |z - (K * (11629056 / 2 ^ 24) + inner)| ≤ u * |K * (11629056 / 2 ^ 24) + inner| + 1 / 2 ^ 150) :
    |z - (K * Real.log 2 + L)| ≤ 11 / 2 * u * |K * Real.log 2 + L| := by
  have hu : u = 1 / 2 ^ 24 := rfl
  rw [hu] at hl hlo hin hz ⊢
  obtain ⟨hl1, hl2⟩ := log_two_bounds
  -- `|K·(ln2Hi + ln2Lo - ln 2)| ≤ 1.03·10^-10·|K|`.
  have hc : |K * (11629056 / 2 ^ 24 + 12566158 / 2 ^ 43 - Real.log 2)| ≤ |K| * (103 / 10 ^ 12) := by
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [abs_le]; constructor <;> norm_num <;> linarith
  have hKc2 : |K * (12566158 / 2 ^ 43)| = |K| * (12566158 / 2 ^ 43) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12566158 / 2 ^ 43)]
  rw [hKc2] at hlo
  -- `|K·ln 2 + L| ≥ |K|·ln 2 - |L| ≥ 0.34656·|K|`.
  have hKl : |K * Real.log 2| = |K| * Real.log 2 := by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < Real.log 2 by linarith)]
  have hT : 34656 / 100000 * |K| ≤ |K * Real.log 2 + L| := by
    have h1 := abs_sub_abs_le_abs_sub (K * Real.log 2) (-L)
    rw [sub_neg_eq_add, abs_neg, hKl] at h1
    have : |K| * (6931471 / 10000000) ≤ |K| * Real.log 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    linarith
  generalize hTd : |K * Real.log 2 + L| = T at hT ⊢
  -- The parts of the error.
  have split : z - (K * Real.log 2 + L) = (z - (K * (11629056 / 2 ^ 24) + inner)) +
      (inner - (l + lo)) + (l - L) + (lo - K * (12566158 / 2 ^ 43)) +
      K * (11629056 / 2 ^ 24 + 12566158 / 2 ^ 43 - Real.log 2) := by ring
  have hsplit := abs_add_le ((z - (K * (11629056 / 2 ^ 24) + inner)) + (inner - (l + lo)) + (l - L) +
      (lo - K * (12566158 / 2 ^ 43))) (K * (11629056 / 2 ^ 24 + 12566158 / 2 ^ 43 - Real.log 2))
  have h2 := abs_add_le ((z - (K * (11629056 / 2 ^ 24) + inner)) + (inner - (l + lo)) + (l - L))
    (lo - K * (12566158 / 2 ^ 43))
  have h3 := abs_add_le ((z - (K * (11629056 / 2 ^ 24) + inner)) + (inner - (l + lo))) (l - L)
  have h4 := abs_add_le (z - (K * (11629056 / 2 ^ 24) + inner)) (inner - (l + lo))
  -- `|K·ln2Hi + inner| ≤ T + (the other errors)`.
  have e2 : K * (11629056 / 2 ^ 24) + inner - (K * Real.log 2 + L) = (inner - (l + lo)) + (l - L) +
      (lo - K * (12566158 / 2 ^ 43)) + K * (11629056 / 2 ^ 24 + 12566158 / 2 ^ 43 - Real.log 2) := by
    ring
  have g1 := abs_sub_abs_le_abs_sub (K * (11629056 / 2 ^ 24) + inner) (K * Real.log 2 + L)
  rw [hTd, e2] at g1
  have g2 := abs_add_le ((inner - (l + lo)) + (l - L) + (lo - K * (12566158 / 2 ^ 43)))
    (K * (11629056 / 2 ^ 24 + 12566158 / 2 ^ 43 - Real.log 2))
  have g3 := abs_add_le ((inner - (l + lo)) + (l - L)) (lo - K * (12566158 / 2 ^ 43))
  have g4 := abs_add_le (inner - (l + lo)) (l - L)
  -- `|l + lo| ≤ |L| + |l - L| + |K|·ln2Lo + |lo - K·ln2Lo|`.
  have f1 : l + lo = L + (l - L) + K * (12566158 / 2 ^ 43) + (lo - K * (12566158 / 2 ^ 43)) := by ring
  have f2 : |l + lo| ≤ |L| + |l - L| + |K| * (12566158 / 2 ^ 43) + |lo - K * (12566158 / 2 ^ 43)| := by
    rw [f1, ← hKc2]
    have := abs_add_le (L + (l - L) + K * (12566158 / 2 ^ 43)) (lo - K * (12566158 / 2 ^ 43))
    have := abs_add_le (L + (l - L)) (K * (12566158 / 2 ^ 43))
    have := abs_add_le L (l - L)
    linarith
  rw [split]
  have hL0 := abs_nonneg L
  linarith

set_option maxRecDepth 100000 in
theorem zero_sum : add (0 : BitVec 32) (add 0 0) = 0 ∧ isFinite (0 : BitVec 32) = true := by
  decide +kernel

/-- **The error bound of the IR's natural logarithm**: for every finite `x` with `x ≥ 2^-126`
(the positive normal numbers), `F32Transcendentals.Log.program` returns, in the IR's
semantics, a finite `z` with `|z - ln x| ≤ 5.5·u·|ln x|`, `u = 2^-24`. -/
theorem log_f32_error (x : BitVec 32) (hx : isFinite x = true) (hpos : 1 / 2 ^ 126 ≤ toReal x) :
    ∃ z, Log.program.eval [.inr x] = some z ∧ isFinite z = true ∧
      |toReal z - Real.log (toReal x)| ≤ 11 / 2 * u * |Real.log (toReal x)| := by
  refine ⟨value rne x, program_eval x, ?_⟩
  obtain ⟨n, m, hn1, hn2, hv, hxm, hA, hB, hcase⟩ := reduce x hx hpos
  have hM : 0 < toReal m := lt_of_lt_of_le (by norm_num) hA
  have hlog : Real.log (toReal x) = ((n : ℝ) - 128) * Real.log 2 + Real.log (toReal m) := by
    rw [hxm, Real.log_mul hM.ne' (zpow_ne_zero _ two_ne_zero), Real.log_zpow]; push_cast; ring
  have hz0 : toReal (0 : BitVec 32) = 0 := by
    rw [show (0 : BitVec 32) = zero false by decide, toReal_zero]
  obtain ⟨hLb, hLlow⟩ := logM_bounds _ hA hB
  have hu : u = 1 / 2 ^ 24 := rfl
  -- `l` and its error (`lm_err`; `l = +0` at `m = 1`).
  have hlm : isFinite (lVal rne m) = true ∧
      |toReal (lVal rne m) - Real.log (toReal m)| ≤ 13 / 4 * u * |Real.log (toReal m)| := by
    rcases hcase with ⟨h1, h0⟩ | ⟨hf, hfv, hF0⟩
    · rw [h0, h1, Real.log_one, hz0]; exact ⟨zero_sum.2, by simp⟩
    · exact lm_err m hA hB hf hfv hF0
  obtain ⟨hlf, hl⟩ := hlm
  have hlb : |toReal (lVal rne m)| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (toReal (lVal rne m)) (Real.log (toReal m))
    have : 13 / 4 * u * |Real.log (toReal m)| ≤ 13 / 4 * u * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) (by rw [hu]; norm_num)
    linarith [le_of_eq hu]
  rw [hv, hlog]
  have hr : ∀ k l, recon rne k l = add (mul k 0x3F317200) (add l (mul k 0x35BFBE8E)) := by
    intro k l; simp only [recon, k_zero.2.2.2.1, k_zero.2.2.2.2, rne_add, rne_mul]
  rw [hr]
  generalize lVal rne m = l at hcase hlf hl hlb
  by_cases h128 : n = 128
  · -- `k = 0`: the sums add zeros.
    subst h128
    rw [k_zero.1, k_zero.2.1, k_zero.2.2.1]
    norm_num
    rcases hcase with ⟨h1, h0⟩ | ⟨-, -, hF0⟩
    · rw [h0, zero_sum.1, h1, Real.log_one, hz0]; exact ⟨zero_sum.2, by simp⟩
    · have hL := hLlow hF0
      have hl1 : 1 / 2 ^ 126 ≤ |toReal l| := by
        have := abs_sub_abs_le_abs_sub (Real.log (toReal m)) (toReal l)
        rw [abs_sub_comm] at this
        have : 13 / 4 * u * |Real.log (toReal m)| ≤ 1 / 2 * |Real.log (toReal m)| :=
          mul_le_mul_of_nonneg_right (by rw [hu]; norm_num) (abs_nonneg _)
        linarith
      obtain ⟨f1, v1, -, -⟩ := add_zero_exact l hlf hl1 (by linarith)
      obtain ⟨-, -, f2, v2⟩ := add_zero_exact (add l 0) f1 (by rw [v1]; exact hl1)
        (by rw [v1]; linarith)
      refine ⟨f2, ?_⟩
      rw [v2, v1]
      have : 13 / 4 * u * |Real.log (toReal m)| ≤ 11 / 2 * u * |Real.log (toReal m)| :=
        mul_le_mul_of_nonneg_right (by rw [hu]; norm_num) (abs_nonneg _)
      linarith
  · -- `k ≠ 0`.
    obtain ⟨kf, kv, Hf, Hv⟩ := per_e n hn1 hn2
    have hK1 : 1 ≤ |(n : ℝ) - 128| := by
      rcases Nat.lt_or_gt_of_ne h128 with h | h
      · have : (n : ℝ) ≤ 127 := by exact_mod_cast (show n ≤ 127 by omega)
        rw [abs_of_neg (by linarith)]; linarith
      · have : (129 : ℝ) ≤ n := by exact_mod_cast h
        rw [abs_of_pos (by linarith)]; linarith
    have hK2 : |(n : ℝ) - 128| ≤ 128 := by
      have : (n : ℝ) ≤ 256 := by exact_mod_cast hn2
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn1
      rw [abs_le]; constructor <;> linarith
    have c2f : isFinite (0x35BFBE8E : BitVec 32) = true := by decide
    obtain ⟨lof, lo⟩ := mul_err (kBits n) 0x35BFBE8E kf c2f (by
      rw [kv, c2v, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12566158 / 2 ^ 43)]
      have := mul_le_mul_of_nonneg_right hK2 (by norm_num : (0 : ℝ) ≤ 12566158 / 2 ^ 43)
      linarith [thr])
    have lo' := lo.abs_sub_le
    rw [kv, c2v] at lo'
    have hlob : |toReal (mul (kBits n) 0x35BFBE8E)| ≤ 1 := by
      have := abs_sub_abs_le_abs_sub (toReal (mul (kBits n) 0x35BFBE8E)) (((n : ℝ) - 128) * (12566158 / 2 ^ 43))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12566158 / 2 ^ 43)] at this lo'
      have := mul_le_mul_of_nonneg_right hK2 (by norm_num : (0 : ℝ) ≤ 12566158 / 2 ^ 43)
      rw [hu] at lo'
      linarith
    obtain ⟨inf, inn⟩ := add_err l _ hlf lof (by
      have := abs_add_le (toReal l) (toReal (mul (kBits n) 0x35BFBE8E)); linarith [thr])
    have inn' := inn.abs_sub_le
    have hinb : |toReal (add l (mul (kBits n) 0x35BFBE8E))| ≤ 3 := by
      have := abs_sub_abs_le_abs_sub (toReal (add l (mul (kBits n) 0x35BFBE8E)))
        (toReal l + toReal (mul (kBits n) 0x35BFBE8E))
      have := abs_add_le (toReal l) (toReal (mul (kBits n) 0x35BFBE8E))
      rw [hu] at inn'
      linarith
    obtain ⟨zf, zz⟩ := add_err _ _ Hf inf (by
      rw [Hv]
      have := abs_add_le (((n : ℝ) - 128) * (11629056 / 2 ^ 24)) (toReal (add l (mul (kBits n) 0x35BFBE8E)))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 11629056 / 2 ^ 24)] at this
      have := mul_le_mul_of_nonneg_right hK2 (by norm_num : (0 : ℝ) ≤ 11629056 / 2 ^ 24)
      linarith [thr])
    have zz' := zz.abs_sub_le
    rw [Hv] at zz'
    exact ⟨zf, recon_real _ _ _ _ _ _ hK1 hLb hl lo' inn' zz'⟩

end ExpF32.LogBound
