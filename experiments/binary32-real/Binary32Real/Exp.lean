import Mathlib.Analysis.Complex.ExponentialBounds
import Binary32Real.Convert
import Evidentc.Ir.Exp

/-!
# The error bound of the IR's exponential function

`Evidentc.Ir.Exp.program` (in the shared library) computes `e^x` from the IR's operations: a
reduction `x = k·ln 2 + r` with an integer `k` (`t = x·log₂e + 127.5`, `k = trunc(t) - 127`,
`r = (x - k·ln2Hi) - k·ln2Lo`), the Taylor polynomial of degree 7 of `e^r` in Horner's form,
and the scaling by `2^k`, whose bit pattern is `u32(t) << 23`. This file proves, against
mathlib's `Real.exp`:

**`exp_f32_error`**: for every finite `x` with `|x| ≤ 87`, the program returns a finite `z`
(in the IR's semantics, `Binary32.rne`) with `|z - e^x| ≤ 6·u·e^x`, `u = 2^-24`.

The proof follows the program:

* **Literals.** The binary32 values of the literals are decided by the kernel (`lit_bits`,
  `coeff_bits`) and read as rationals.
* **Reduction** (`reduce`). `x·log₂e` and `+ 127.5` are rounded under the standard model with
  underflow (`mul_err`, `add_err`), so `t` lies in `[1.97, 253.03]` and is within `2.3·10^-5`
  of `x·log₂e + 127.5`. `trunc(t)` and `u32(t)` are then the integer `kᵢ = ⌊t⌋` between `1`
  and `253` (`trunc_of_pos`, `toU32_of_pos`, `floor_units`), and with `k = kᵢ - 127`,
  `|x - k·ln 2| ≤ 0.3466`, from the bounds on `ln 2` of mathlib (`Real.log_two_near_10`).
* **Exact steps** (`per_k`). For each of the 253 values of `kᵢ`, the kernel decides that
  `trunc(t) - 127` and `k·ln2Hi` are exact (`Binary32.subExact`, `Binary32.mulExact`;
  `per_k_all`), so `k` is the integer `kᵢ - 127` and `k·ln2Hi` has no rounding error
  (`sub_exact`, `mul_exact`). For `kᵢ = 127` the difference is `+0`.
* **Reduced argument** (`reduced`). The two remaining subtractions and `k·ln2Lo` are rounded
  once each: `r` is within `5.5·10^-8` of `x - k·ln 2`.
* **Polynomial** (`horner_step`, `poly`). Each step of Horner's form, `c + r·q`, adds at most
  the rounding of a product and of a sum to the error of `q`; seven steps give at most
  `1.43·10^-7`. The binary32 coefficients differ from `1/i!` by less than `2.3·10^-10` in all,
  and the Taylor polynomial of degree 7 from `e^r` by less than `5.9·10^-9` on `|r| ≤ 0.34661`
  (`Real.exp_bound`).
* **Scaling** (`ofBits_shift`). `u32(t) << 23` read as `f32` is `2^kᵢ / 2^127 = 2^k`, exactly,
  and `e^x = e^(x - k·ln 2)·2^k`. The last product is rounded once, to a normal number (`e^-87`
  is above `2^-126`), so with relative error at most `u`.

The bound is `6·u`; the sum of the terms above is below `5.46·u`. It is a bound, not the
largest error; the largest error that the tests of `experiments/exp-f32` observe is smaller.

Searched before writing (AGENTS.md): mathlib v4.19.0 has the Taylor bound of `Real.exp`
(`Real.exp_bound`, `Mathlib/Data/Complex/Exponential.lean`), `|e^x - 1 - x| ≤ x²`
(`Real.abs_exp_sub_one_sub_id_le`) and bounds on `ln 2` (`Real.log_two_near_10`,
`Mathlib/Data/Complex/ExponentialBounds.lean`), used here; it has no floating point argument
reduction or Horner error bound (grep for `Horner`, `horner`, `argument reduction`,
`Cody`), and the `Polynomial` library's `Polynomial.eval` is exact.
-/

set_option exponentiation.threshold 512

-- `2 ^ k` on `ℝ` must not unfold through `npowRec`: see `Binary32Real/Basic.lean`.
attribute [local irreducible] npowRec

namespace Binary32Real

open Evidentc Evidentc.Binary32 Evidentc.Ir.Exp

/-! ## Literals -/

/-- The bit patterns of the literals of the reduction. -/
theorem lit_bits : litVal rne log2e = 0x3FB8AA3B ∧ litVal rne shift = 0x42FF0000 ∧
    litVal rne bias = 0x42FE0000 ∧ litVal rne ln2Hi = 0x3F317200 ∧
    litVal rne ln2Lo = 0x35BFBE8E := by
  decide +kernel

/-- The bit patterns of the coefficients `1/i!`. -/
theorem coeff_bits : coeffs.map (litVal rne) = [0x3F800000, 0x3F800000, 0x3F000000, 0x3E2AAAAB,
    0x3D2AAAAB, 0x3C088889, 0x3AB60B61, 0x39500D01] := by
  decide +kernel

/-- The value of a bit pattern with the sign bit clear, from its units. -/
theorem toReal_bits (b : BitVec 32) (n : ℕ) (hs : signBit b = false) (hu : units b = n) :
    toReal b = n / 2 ^ 149 := by
  rw [toReal_of_signBit b hs, hu]

theorem lv : toReal 0x3FB8AA3B = 12102203 / 2 ^ 23 := by
  rw [toReal_bits _ (12102203 * 2 ^ 126) (by decide +kernel) (by decide +kernel)]; norm_num
theorem sv : toReal 0x42FF0000 = 1275 / 10 := by
  rw [toReal_bits _ (16711680 * 2 ^ 132) (by decide +kernel) (by decide +kernel)]; norm_num
theorem bv : toReal 0x42FE0000 = 127 := by
  rw [toReal_bits _ (16646144 * 2 ^ 132) (by decide +kernel) (by decide +kernel)]; norm_num
theorem c1v : toReal 0x3F317200 = 11629056 / 2 ^ 24 := by
  rw [toReal_bits _ (11629056 * 2 ^ 125) (by decide +kernel) (by decide +kernel)]; norm_num
theorem c2v : toReal 0x35BFBE8E = 12566158 / 2 ^ 43 := by
  rw [toReal_bits _ (12566158 * 2 ^ 106) (by decide +kernel) (by decide +kernel)]; norm_num
theorem a0v : toReal 0x3F800000 = 1 := by
  rw [toReal_bits _ (2 ^ 149) (by decide +kernel) (by decide +kernel)]; norm_num
theorem a2v : toReal 0x3F000000 = 1 / 2 := by
  rw [toReal_bits _ (2 ^ 148) (by decide +kernel) (by decide +kernel)]; norm_num
theorem a3v : toReal 0x3E2AAAAB = 11184811 / 2 ^ 26 := by
  rw [toReal_bits _ (11184811 * 2 ^ 123) (by decide +kernel) (by decide +kernel)]; norm_num
theorem a4v : toReal 0x3D2AAAAB = 11184811 / 2 ^ 28 := by
  rw [toReal_bits _ (11184811 * 2 ^ 121) (by decide +kernel) (by decide +kernel)]; norm_num
theorem a5v : toReal 0x3C088889 = 8947849 / 2 ^ 30 := by
  rw [toReal_bits _ (8947849 * 2 ^ 119) (by decide +kernel) (by decide +kernel)]; norm_num
theorem a6v : toReal 0x3AB60B61 = 11930465 / 2 ^ 33 := by
  rw [toReal_bits _ (11930465 * 2 ^ 116) (by decide +kernel) (by decide +kernel)]; norm_num
theorem a7v : toReal 0x39500D01 = 13634817 / 2 ^ 36 := by
  rw [toReal_bits _ (13634817 * 2 ^ 113) (by decide +kernel) (by decide +kernel)]; norm_num

/-- `ln 2` to ten digits (`Real.log_two_near_10`). -/
theorem log_two_bounds : 287209 / 414355 - 1 / 10 ^ 10 ≤ Real.log 2 ∧
    Real.log 2 ≤ 287209 / 414355 + 1 / 10 ^ 10 := by
  have := Real.log_two_near_10
  rw [abs_le] at this
  constructor <;> linarith [this.1, this.2]

/-! ## The exact steps, for each `k` -/

/-- `trunc(t) - 127` for `trunc(t) = kᵢ`. -/
def kBitsOf (ki : ℕ) : BitVec 32 := sub (ofRat false (ki * 2 ^ 149) 1) 0x42FE0000

/-- For `kᵢ`, `kᵢ - 127` is exact (except at `kᵢ = 127`, where it is `+0`), and so is
`(kᵢ - 127) · ln2Hi`. -/
def perKOk (ki : ℕ) : Bool :=
  (ki == 127 || subExact (ofRat false (ki * 2 ^ 149) 1) 0x42FE0000) &&
    mulExact (kBitsOf ki) 0x3F317200

set_option maxRecDepth 100000 in
/-- Every `kᵢ` from `1` to `253`, decided by the kernel. -/
theorem per_k_all : (List.range' 1 253).all perKOk = true := by
  decide +kernel

theorem k127 : kBitsOf 127 = 0 := by decide +kernel

/-- **The exact steps**: for `1 ≤ kᵢ ≤ 253`, `k = trunc(t) - 127` is `kᵢ - 127` and
`k·ln2Hi` is exact. -/
theorem per_k (ki : ℕ) (h1 : 1 ≤ ki) (h2 : ki ≤ 253) :
    isFinite (kBitsOf ki) = true ∧ toReal (kBitsOf ki) = (ki : ℝ) - 127 ∧
      isFinite (mul (kBitsOf ki) 0x3F317200) = true ∧
      toReal (mul (kBitsOf ki) 0x3F317200) = ((ki : ℝ) - 127) * (11629056 / 2 ^ 24) := by
  have hok : perKOk ki = true := by
    have := List.all_eq_true.1 per_k_all ki (List.mem_range'_1.2 ⟨h1, by omega⟩)
    exact this
  simp only [perKOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
  have hk : isFinite (kBitsOf ki) = true ∧ toReal (kBitsOf ki) = (ki : ℝ) - 127 := by
    rcases hok.1 with h | h
    · subst h
      rw [k127]
      refine ⟨by decide, ?_⟩
      have : (0 : BitVec 32) = zero false := by decide
      rw [this, toReal_zero]; norm_num
    · obtain ⟨hf, hv⟩ := sub_exact _ _ h
      refine ⟨hf, ?_⟩
      unfold kBitsOf
      rw [hv, (toReal_ofRat_nat ki h1 (by omega)).2, bv]
  obtain ⟨hmf, hmv⟩ := mul_exact _ _ hok.2
  exact ⟨hk.1, hk.2, hmf, by rw [hmv, hk.2, c1v]⟩

/-! ## The reduction -/

theorem tVal_eq (x : BitVec 32) : tVal rne x = add (mul x 0x3FB8AA3B) 0x42FF0000 := by
  simp only [tVal, lit_bits.1, lit_bits.2.1]; rfl

theorem u_val : u = 1 / 2 ^ 24 := rfl

/-- `|t| ≤ c` as two linear inequalities. -/
theorem abs_le_iff' {t c : ℝ} : |t| ≤ c ↔ -c ≤ t ∧ t ≤ c := abs_le

/-- **The reduction**: for a finite `x` with `|x| ≤ 87`, `trunc(t)` and `u32(t)` are an integer
`kᵢ` between `1` and `253`, and `x - (kᵢ - 127)·ln 2` is at most `0.3466` in magnitude. -/
theorem reduce (x : BitVec 32) (hx : isFinite x = true) (h87 : |toReal x| ≤ 87) :
    ∃ ki : ℕ, 1 ≤ ki ∧ ki ≤ 253 ∧ trunc (tVal rne x) = ofRat false (ki * 2 ^ 149) 1 ∧
      toU32 (tVal rne x) = some (BitVec.ofNat 32 ki) ∧
      |toReal x - ((ki : ℝ) - 127) * Real.log 2| ≤ 3466 / 10000 := by
  have hη : (1 : ℝ) / 2 ^ 150 ≤ 1 / 10 ^ 40 := by norm_num
  have hXL : |toReal x * (12102203 / 2 ^ 23)| ≤ 87 * (12102203 / 2 ^ 23) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12102203 / 2 ^ 23)]
    exact mul_le_mul_of_nonneg_right h87 (by norm_num)
  have hthr : (300 : ℝ) < overflowThreshold := by unfold overflowThreshold; norm_num
  obtain ⟨hm0f, hm0⟩ := mul_err x 0x3FB8AA3B hx (by decide) (by
    rw [lv]; exact lt_of_le_of_lt hXL (by linarith))
  rw [lv] at hm0
  have em := hm0.abs_sub_le
  rw [u_val] at em
  have hM0b : |toReal (mul x 0x3FB8AA3B)| ≤ 126 := by
    have := abs_sub_abs_le_abs_sub (toReal (mul x 0x3FB8AA3B)) (toReal x * (12102203 / 2 ^ 23))
    linarith
  obtain ⟨htf, ht⟩ := add_err (mul x 0x3FB8AA3B) 0x42FF0000 hm0f (by decide) (by
    rw [sv]; refine lt_of_le_of_lt (abs_add_le _ _) ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1275 / 10)]
    linarith)
  rw [sv] at ht
  have et := ht.abs_sub_le
  rw [u_val] at et
  rw [← tVal_eq] at htf et
  have hut : |toReal (mul x 0x3FB8AA3B) + 1275 / 10| ≤ 254 := by
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1275 / 10)]; linarith
  -- `t` is within `2.3·10^-5` of `x·L + 127.5`.
  have heT : |toReal (tVal rne x) - (toReal x * (12102203 / 2 ^ 23) + 1275 / 10)| ≤
      23 / 10 ^ 6 := by
    calc |toReal (tVal rne x) - (toReal x * (12102203 / 2 ^ 23) + 1275 / 10)|
        = |(toReal (tVal rne x) - (toReal (mul x 0x3FB8AA3B) + 1275 / 10)) +
            (toReal (mul x 0x3FB8AA3B) - toReal x * (12102203 / 2 ^ 23))| := by ring_nf
      _ ≤ |toReal (tVal rne x) - (toReal (mul x 0x3FB8AA3B) + 1275 / 10)| +
            |toReal (mul x 0x3FB8AA3B) - toReal x * (12102203 / 2 ^ 23)| := abs_add_le _ _
      _ ≤ 23 / 10 ^ 6 := by nlinarith
  rw [abs_le] at heT hXL
  have hTpos : 0 < toReal (tVal rne x) := by linarith
  have hs := signBit_of_pos _ hTpos
  obtain ⟨hk1, hk2⟩ := floor_units (tVal rne x) hs
  have hki1 : 1 ≤ units (tVal rne x) / 2 ^ 149 := by
    by_contra hc
    have h0 : units (tVal rne x) / 2 ^ 149 = 0 := by omega
    rw [h0] at hk2; push_cast at hk2; linarith
  have hki2 : units (tVal rne x) / 2 ^ 149 ≤ 253 := by
    have : ((units (tVal rne x) / 2 ^ 149 : ℕ) : ℝ) < 254 := by linarith
    exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
  have hu181 : units (tVal rne x) < 2 ^ 181 := by
    have h := toReal_of_signBit _ hs
    have : (units (tVal rne x) : ℝ) < 2 ^ 181 := by
      have e : (units (tVal rne x) : ℝ) = toReal (tVal rne x) * 2 ^ 149 := by
        rw [h]; field_simp
      have h254 : toReal (tVal rne x) < 254 := by linarith
      rw [e]
      calc toReal (tVal rne x) * 2 ^ 149 < 254 * 2 ^ 149 :=
            mul_lt_mul_of_pos_right h254 (by positivity)
        _ ≤ 2 ^ 181 := by norm_num
    exact_mod_cast this
  refine ⟨units (tVal rne x) / 2 ^ 149, hki1, hki2, trunc_of_pos _ htf hs,
    toU32_of_pos _ htf hs hu181, ?_⟩
  set ki := units (tVal rne x) / 2 ^ 149
  set X := toReal x
  -- `x - k·ln 2 = x·(1 - L·ln 2) + (x·L - k)·ln 2`.
  obtain ⟨hl1, hl2⟩ := log_two_bounds
  have hlpos : 0 < Real.log 2 := by linarith
  have hd : |1 - 12102203 / 2 ^ 23 * Real.log 2| ≤ 2 / 10 ^ 8 := by
    rw [abs_le]; constructor <;> linarith
  have hA : |X * (1 - 12102203 / 2 ^ 23 * Real.log 2)| ≤ 87 * (2 / 10 ^ 8) := by
    have := mul_le_mul h87 hd (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 87)
    rw [abs_mul]; linarith
  have hK : |X * (12102203 / 2 ^ 23) - ((ki : ℝ) - 127)| ≤ 1 / 2 + 23 / 10 ^ 6 := by
    rw [abs_le]; constructor <;> linarith
  have hB : |(X * (12102203 / 2 ^ 23) - ((ki : ℝ) - 127)) * Real.log 2| ≤
      (1 / 2 + 23 / 10 ^ 6) * (287209 / 414355 + 1 / 10 ^ 10) := by
    rw [abs_mul, abs_of_pos hlpos]
    exact mul_le_mul hK hl2 hlpos.le (by norm_num)
  calc |X - ((ki : ℝ) - 127) * Real.log 2|
      = |X * (1 - 12102203 / 2 ^ 23 * Real.log 2) +
          (X * (12102203 / 2 ^ 23) - ((ki : ℝ) - 127)) * Real.log 2| := by ring_nf
    _ ≤ |X * (1 - 12102203 / 2 ^ 23 * Real.log 2)| +
          |(X * (12102203 / 2 ^ 23) - ((ki : ℝ) - 127)) * Real.log 2| := abs_add_le _ _
    _ ≤ 3466 / 10000 := by
      have : 87 * (2 / 10 ^ 8) + (1 / 2 + 23 / 10 ^ 6) * (287209 / 414355 + 1 / 10 ^ 10)
          ≤ (3466 / 10000 : ℝ) := by norm_num
      linarith

/-! ## The reduced argument -/

theorem rVal_eq (x k : BitVec 32) :
    rVal rne x k = sub (sub x (mul k 0x3F317200)) (mul k 0x35BFBE8E) := by
  simp only [rVal, lit_bits.2.2.2.1, lit_bits.2.2.2.2]; rfl

/-- **The reduced argument**: `r = (x - k·ln2Hi) - k·ln2Lo` is finite and within `5.5·10^-8` of
`x - k·ln 2`, where `k = kᵢ - 127`. -/
theorem reduced (x : BitVec 32) (hx : isFinite x = true) (ki : ℕ) (h1 : 1 ≤ ki) (h2 : ki ≤ 253)
    (hρ : |toReal x - ((ki : ℝ) - 127) * Real.log 2| ≤ 3466 / 10000) :
    isFinite (rVal rne x (kBitsOf ki)) = true ∧
      |toReal (rVal rne x (kBitsOf ki)) - (toReal x - ((ki : ℝ) - 127) * Real.log 2)| ≤
        55 / 10 ^ 9 := by
  obtain ⟨hkf, hkv, hm1f, hm1v⟩ := per_k ki h1 h2
  have hthr : (300 : ℝ) < overflowThreshold := by unfold overflowThreshold; norm_num
  have hK : |(ki : ℝ) - 127| ≤ 126 := by
    have a : (1 : ℝ) ≤ ki := by exact_mod_cast h1
    have b : (ki : ℝ) ≤ 253 := by exact_mod_cast h2
    rw [abs_le]; constructor <;> linarith
  obtain ⟨hl1, hl2⟩ := log_two_bounds
  -- `|x - k·ln2Hi| ≤ 0.3468`.
  have hd1 : |toReal x - ((ki : ℝ) - 127) * (11629056 / 2 ^ 24)| ≤ 3468 / 10000 := by
    have hc : |((ki : ℝ) - 127) * (Real.log 2 - 11629056 / 2 ^ 24)| ≤
        126 * (287209 / 414355 + 1 / 10 ^ 10 - 11629056 / 2 ^ 24) := by
      rw [abs_mul]
      have : |Real.log 2 - 11629056 / 2 ^ 24| ≤ 287209 / 414355 + 1 / 10 ^ 10 - 11629056 / 2 ^ 24 := by
        rw [abs_le]; constructor <;> linarith
      exact mul_le_mul hK this (abs_nonneg _) (by norm_num)
    calc |toReal x - ((ki : ℝ) - 127) * (11629056 / 2 ^ 24)|
        = |(toReal x - ((ki : ℝ) - 127) * Real.log 2) +
            ((ki : ℝ) - 127) * (Real.log 2 - 11629056 / 2 ^ 24)| := by ring_nf
      _ ≤ |toReal x - ((ki : ℝ) - 127) * Real.log 2| +
            |((ki : ℝ) - 127) * (Real.log 2 - 11629056 / 2 ^ 24)| := abs_add_le _ _
      _ ≤ 3468 / 10000 := by
        have : (3466 / 10000 : ℝ) + 126 * (287209 / 414355 + 1 / 10 ^ 10 - 11629056 / 2 ^ 24)
            ≤ 3468 / 10000 := by norm_num
        linarith
  rw [← hm1v] at hd1
  rw [← hkv] at hK
  obtain ⟨hr1f, hr1⟩ := sub_err x _ hx hm1f (lt_of_le_of_lt hd1 (by linarith))
  have e1 := hr1.abs_sub_le
  have hKC2 : |toReal (kBitsOf ki) * toReal (0x35BFBE8E : BitVec 32)| ≤ 126 * (12566158 / 2 ^ 43) := by
    rw [abs_mul, c2v, abs_of_pos (by norm_num : (0 : ℝ) < 12566158 / 2 ^ 43)]
    exact mul_le_mul_of_nonneg_right hK (by norm_num)
  obtain ⟨hm2f, hm2⟩ := mul_err (kBitsOf ki) 0x35BFBE8E hkf (by decide)
    (lt_of_le_of_lt hKC2 (by linarith))
  have e2 := hm2.abs_sub_le
  rw [u_val] at e1 e2
  have he1 : (1 / 2 ^ 24 : ℝ) * |toReal x - toReal (mul (kBitsOf ki) 0x3F317200)| ≤
      1 / 2 ^ 24 * (3468 / 10000) := mul_le_mul_of_nonneg_left hd1 (by norm_num)
  have he2 : (1 / 2 ^ 24 : ℝ) * |toReal (kBitsOf ki) * toReal (0x35BFBE8E : BitVec 32)| ≤
      1 / 2 ^ 24 * (126 * (12566158 / 2 ^ 43)) := mul_le_mul_of_nonneg_left hKC2 (by norm_num)
  set R1 := toReal (sub x (mul (kBitsOf ki) 0x3F317200))
  set M2 := toReal (mul (kBitsOf ki) 0x35BFBE8E)
  have hR1M2 : |R1 - M2| ≤ 3470 / 10000 := by
    have a := abs_sub_abs_le_abs_sub R1 (toReal x - toReal (mul (kBitsOf ki) 0x3F317200))
    have b := abs_sub_abs_le_abs_sub M2 (toReal (kBitsOf ki) * toReal (0x35BFBE8E : BitVec 32))
    have c := abs_sub R1 M2
    have : (1 / 2 ^ 24 : ℝ) * (3468 / 10000) + 1 / 2 ^ 150 + 3468 / 10000 +
        (1 / 2 ^ 24 * (126 * (12566158 / 2 ^ 43)) + 1 / 2 ^ 150 + 126 * (12566158 / 2 ^ 43))
        ≤ 3470 / 10000 := by norm_num
    linarith
  obtain ⟨hrf, hr⟩ := sub_err _ _ hr1f hm2f (lt_of_le_of_lt hR1M2 (by linarith))
  have e3 := hr.abs_sub_le
  rw [u_val] at e3
  have he3 : (1 / 2 ^ 24 : ℝ) * |R1 - M2| ≤ 1 / 2 ^ 24 * (3470 / 10000) :=
    mul_le_mul_of_nonneg_left hR1M2 (by norm_num)
  rw [rVal_eq]
  refine ⟨hrf, ?_⟩
  have hK0 : |(ki : ℝ) - 127| ≤ 126 := by rw [← hkv]; exact hK
  -- The low part of `ln 2` and its error.
  have hc : |((ki : ℝ) - 127) * (Real.log 2 - 11629056 / 2 ^ 24 - 12566158 / 2 ^ 43)| ≤
      126 * (|287209 / 414355 - 11629056 / 2 ^ 24 - 12566158 / 2 ^ 43| + 1 / 10 ^ 10) := by
    rw [abs_mul]
    have : |Real.log 2 - 11629056 / 2 ^ 24 - 12566158 / 2 ^ 43| ≤
        |287209 / 414355 - 11629056 / 2 ^ 24 - 12566158 / 2 ^ 43| + 1 / 10 ^ 10 := by
      have := abs_sub_abs_le_abs_sub (Real.log 2 - 11629056 / 2 ^ 24 - 12566158 / 2 ^ 43)
        (287209 / 414355 - 11629056 / 2 ^ 24 - 12566158 / 2 ^ 43)
      have h' : |Real.log 2 - 11629056 / 2 ^ 24 - 12566158 / 2 ^ 43 -
          (287209 / 414355 - 11629056 / 2 ^ 24 - 12566158 / 2 ^ 43)| ≤ 1 / 10 ^ 10 := by
        rw [abs_le]; constructor <;> linarith
      linarith
    exact mul_le_mul hK0 this (abs_nonneg _) (by norm_num)
  have hnum : (1 / 2 ^ 24 : ℝ) * (3470 / 10000) + 1 / 2 ^ 150 +
      (1 / 2 ^ 24 * (3468 / 10000) + 1 / 2 ^ 150) +
      (1 / 2 ^ 24 * (126 * (12566158 / 2 ^ 43)) + 1 / 2 ^ 150) +
      126 * (|287209 / 414355 - 11629056 / 2 ^ 24 - 12566158 / 2 ^ 43| + 1 / 10 ^ 10)
      ≤ 55 / 10 ^ 9 := by norm_num [abs_of_pos, abs_of_neg]
  set M1 := toReal (mul (kBitsOf ki) 0x3F317200)
  set KC := toReal (kBitsOf ki) * toReal (0x35BFBE8E : BitVec 32)
  set ρ := toReal (sub (sub x (mul (kBitsOf ki) 0x3F317200)) (mul (kBitsOf ki) 0x35BFBE8E))
  have hsplit : ρ - (toReal x - ((ki : ℝ) - 127) * Real.log 2) =
      (ρ - (R1 - M2)) + (R1 - (toReal x - M1)) - (M2 - KC) +
        ((ki : ℝ) - 127) * (Real.log 2 - 11629056 / 2 ^ 24 - 12566158 / 2 ^ 43) := by
    have hKC : KC = ((ki : ℝ) - 127) * (12566158 / 2 ^ 43) := by
      simp only [KC]; rw [hkv, c2v]
    rw [hm1v, hKC]; ring
  calc |ρ - (toReal x - ((ki : ℝ) - 127) * Real.log 2)|
      = |(ρ - (R1 - M2)) + (R1 - (toReal x - M1)) - (M2 - KC) +
          ((ki : ℝ) - 127) * (Real.log 2 - 11629056 / 2 ^ 24 - 12566158 / 2 ^ 43)| := by
        rw [hsplit]
    _ ≤ |ρ - (R1 - M2)| + |R1 - (toReal x - M1)| + |M2 - KC| +
          |((ki : ℝ) - 127) * (Real.log 2 - 11629056 / 2 ^ 24 - 12566158 / 2 ^ 43)| := by
      refine le_trans (abs_add_le _ _) ?_
      refine add_le_add_right (le_trans (abs_sub _ _) ?_) _
      exact add_le_add_right (abs_add_le _ _) _
    _ ≤ 55 / 10 ^ 9 := by linarith

/-! ## The polynomial -/

/-- **One step of Horner's form**: if `q` is within `E` of `Q`, with `|Q| ≤ B`, and
`|r| ≤ R`, then `c + r·q`, with its product and its sum each rounded once, is within `E'` of
`c + r·Q`. -/
theorem horner_step (r q c : BitVec 32) (hr : isFinite r = true) (hq : isFinite q = true)
    (hc : isFinite c = true) {R E B Q E' C : ℝ} (hρ : |toReal r| ≤ R) (hR : R ≤ 1)
    (hqQ : |toReal q - Q| ≤ E) (hQ : |Q| ≤ B) (hBE : B + E ≤ 2) (hcv : toReal c = C)
    (hC0 : 0 ≤ C) (hC1 : C ≤ 1)
    (hE' : u * (C + R * B + (u * (R * (B + E)) + 1 / 2 ^ 150) + R * E) + 1 / 2 ^ 150 +
      (u * (R * (B + E)) + 1 / 2 ^ 150) + R * E ≤ E') :
    isFinite (add c (mul r q)) = true ∧
      |toReal (add c (mul r q)) - (C + toReal r * Q)| ≤ E' := by
  have hC : |toReal c| ≤ 1 := by rw [hcv, abs_of_nonneg hC0]; exact hC1
  have hcC : |toReal c| = C := by rw [hcv, abs_of_nonneg hC0]
  rw [← hcv]
  rw [← hcC] at hE'
  have hthr : (300 : ℝ) < overflowThreshold := by unfold overflowThreshold; norm_num
  have hR0 : 0 ≤ R := le_trans (abs_nonneg _) hρ
  have hE0 : 0 ≤ E := le_trans (abs_nonneg _) hqQ
  have hq' : |toReal q| ≤ B + E := by
    have := abs_sub_abs_le_abs_sub (toReal q) Q
    linarith
  have hrq : |toReal r * toReal q| ≤ R * (B + E) := by
    rw [abs_mul]; exact mul_le_mul hρ hq' (abs_nonneg _) hR0
  have hRBE : R * (B + E) ≤ 2 := by
    have := mul_le_mul hR hBE (by linarith [le_trans (abs_nonneg _) hQ]) (by norm_num); linarith
  obtain ⟨hmf, hm⟩ := mul_err r q hr hq (by linarith)
  have em := hm.abs_sub_le
  have hum : u * |toReal r * toReal q| ≤ u * (R * (B + E)) := mul_le_mul_of_nonneg_left hrq u_pos.le
  have hrE : |toReal r * (toReal q - Q)| ≤ R * E := by
    rw [abs_mul]; exact mul_le_mul hρ hqQ (abs_nonneg _) hR0
  have hrQ : |toReal r * Q| ≤ R * B := by
    rw [abs_mul]; exact mul_le_mul hρ hQ (abs_nonneg _) hR0
  set M := toReal (mul r q)
  -- `|M - r·Q| ≤ u·R·(B + E) + 2^-150 + R·E`.
  have hMQ : |M - toReal r * Q| ≤ u * (R * (B + E)) + 1 / 2 ^ 150 + R * E := by
    calc |M - toReal r * Q| = |(M - toReal r * toReal q) + toReal r * (toReal q - Q)| := by ring_nf
      _ ≤ |M - toReal r * toReal q| + |toReal r * (toReal q - Q)| := abs_add_le _ _
      _ ≤ _ := by linarith
  have hcM : |toReal c + M| ≤ |toReal c| + R * B + (u * (R * (B + E)) + 1 / 2 ^ 150) + R * E := by
    calc |toReal c + M| = |toReal c + toReal r * Q + (M - toReal r * Q)| := by ring_nf
      _ ≤ |toReal c + toReal r * Q| + |M - toReal r * Q| := abs_add_le _ _
      _ ≤ |toReal c| + |toReal r * Q| + |M - toReal r * Q| := by
        have := abs_add_le (toReal c) (toReal r * Q); linarith
      _ ≤ _ := by linarith
  have hsmall : u * (R * (B + E)) + 1 / 2 ^ 150 ≤ 1 := by
    have : u * (R * (B + E)) ≤ u * 2 := mul_le_mul_of_nonneg_left hRBE u_pos.le
    have : u * 2 ≤ 1 / 2 := by rw [u_val]; norm_num
    have : (1 : ℝ) / 2 ^ 150 ≤ 1 / 2 := by norm_num
    linarith
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) hQ
  have hRE : R * E ≤ 2 := by
    have := mul_le_mul hR (show E ≤ 2 by linarith) hE0 (by norm_num); linarith
  obtain ⟨haf, ha⟩ := add_err c (mul r q) hc hmf (by
    refine lt_of_le_of_lt hcM ?_
    have : R * B ≤ 2 := by
      have := mul_le_mul hR (show B ≤ 2 by linarith) hB0 (by norm_num); linarith
    linarith)
  have ea := ha.abs_sub_le
  have hua : u * |toReal c + M| ≤
      u * (|toReal c| + R * B + (u * (R * (B + E)) + 1 / 2 ^ 150) + R * E) :=
    mul_le_mul_of_nonneg_left hcM u_pos.le
  refine ⟨haf, ?_⟩
  calc |toReal (add c (mul r q)) - (toReal c + toReal r * Q)|
      = |(toReal (add c (mul r q)) - (toReal c + M)) + (M - toReal r * Q)| := by ring_nf
    _ ≤ |toReal (add c (mul r q)) - (toReal c + M)| + |M - toReal r * Q| := abs_add_le _ _
    _ ≤ E' := by linarith

/-- `|c + ρ·Q| ≤ c + R·B` for `c ≥ 0`. -/
theorem horner_bound {c ρ Q R B B' : ℝ} (hρ : |ρ| ≤ R) (hQ : |Q| ≤ B) (hc : 0 ≤ c)
    (h : c + R * B ≤ B') : |c + ρ * Q| ≤ B' := by
  have hR0 : 0 ≤ R := le_trans (abs_nonneg _) hρ
  have : |ρ * Q| ≤ R * B := by rw [abs_mul]; exact mul_le_mul hρ hQ (abs_nonneg _) hR0
  have := abs_add_le c (ρ * Q)
  rw [abs_of_nonneg hc] at this
  linarith

/-- The polynomial with the binary32 values of the coefficients, in Horner's form, exactly. -/
noncomputable def polyReal (ρ : ℝ) : ℝ :=
  1 + ρ * (1 + ρ * (1 / 2 + ρ * (11184811 / 2 ^ 26 + ρ * (11184811 / 2 ^ 28 +
    ρ * (8947849 / 2 ^ 30 + ρ * (11930465 / 2 ^ 33 + ρ * (13634817 / 2 ^ 36)))))))

theorem pVal_eq (r : BitVec 32) : pVal rne r = add 0x3F800000 (mul r (add 0x3F800000 (mul r
    (add 0x3F000000 (mul r (add 0x3E2AAAAB (mul r (add 0x3D2AAAAB (mul r (add 0x3C088889
    (mul r (add 0x3AB60B61 (mul r 0x39500D01))))))))))))) := by
  simp only [pVal, coeff_bits]; rfl

/-- **The rounding of Horner's form**: for a finite `r` with `|r| ≤ 0.34661`, the polynomial is
finite and within `1.43·10^-7` of `polyReal r`. -/
theorem poly (r : BitVec 32) (hr : isFinite r = true) (hρ : |toReal r| ≤ 34661 / 100000) :
    isFinite (pVal rne r) = true ∧
      |toReal (pVal rne r) - polyReal (toReal r)| ≤ 71367 / 500000000000 := by
  have hR : (34661 / 100000 : ℝ) ≤ 1 := by norm_num
  have h7 : |toReal (0x39500D01 : BitVec 32) - 13634817 / 2 ^ 36| ≤ 0 := by rw [a7v]; simp
  have hB7 : |(13634817 / 2 ^ 36 : ℝ)| ≤ 13634817 / 2 ^ 36 := le_of_eq (abs_of_pos (by norm_num))
  obtain ⟨f6, s6⟩ := horner_step r _ 0x3AB60B61 hr (by decide) (by decide) hρ hR h7 hB7
    (by norm_num) a6v (by norm_num) (by norm_num) (E' := 91 / 10 ^ 12) (by rw [u_val]; norm_num)
  have b6 := horner_bound (c := 11930465 / 2 ^ 33) hρ hB7 (by norm_num) (B' := 729 / 500000)
    (by norm_num)
  obtain ⟨f5, s5⟩ := horner_step r _ 0x3C088889 hr f6 (by decide) hρ hR s6 b6
    (by norm_num) a5v (by norm_num) (by norm_num) (E' := 589 / 10 ^ 12) (by rw [u_val]; norm_num)
  have b5 := horner_bound (c := 8947849 / 2 ^ 30) hρ b6 (by norm_num) (B' := 8839 / 1000000)
    (by norm_num)
  obtain ⟨f4, s4⟩ := horner_step r _ 0x3D2AAAAB hr f5 (by decide) hρ hR s5 b5
    (by norm_num) a4v (by norm_num) (by norm_num) (E' := 3053 / 10 ^ 12) (by rw [u_val]; norm_num)
  have b4 := horner_bound (c := 11184811 / 2 ^ 28) hρ b5 (by norm_num) (B' := 44731 / 1000000)
    (by norm_num)
  obtain ⟨f3, s3⟩ := horner_step r _ 0x3E2AAAAB hr f4 (by decide) hρ hR s4 b4
    (by norm_num) a3v (by norm_num) (by norm_num) (E' := 12841 / 10 ^ 12) (by rw [u_val]; norm_num)
  have b3 := horner_bound (c := 11184811 / 2 ^ 26) hρ b4 (by norm_num) (B' := 182171 / 1000000)
    (by norm_num)
  obtain ⟨f2, s2⟩ := horner_step r _ 0x3F000000 hr f3 (by decide) hρ hR s3 b3
    (by norm_num) a2v (by norm_num) (by norm_num) (E' := 41781 / 10 ^ 12) (by rw [u_val]; norm_num)
  have b2 := horner_bound (c := 1 / 2) hρ b3 (by norm_num) (B' := 563143 / 1000000)
    (by norm_num)
  obtain ⟨f1, s1⟩ := horner_step r _ 0x3F800000 hr f2 (by decide) hρ hR s2 b2
    (by norm_num) a0v (by norm_num) (by norm_num) (E' := 97355 / 10 ^ 12) (by rw [u_val]; norm_num)
  have b1 := horner_bound (c := 1) hρ b2 (by norm_num) (B' := 1195191 / 1000000)
    (by norm_num)
  obtain ⟨f0, s0⟩ := horner_step r _ 0x3F800000 hr f1 (by decide) hρ hR s1 b1
    (by norm_num) a0v (by norm_num) (by norm_num) (E' := 71367 / 500000000000)
    (by rw [u_val]; norm_num)
  rw [pVal_eq]
  exact ⟨f0, s0⟩

/-- **The polynomial against `exp`**: on `|ρ| ≤ 0.34661`, `polyReal`, the Taylor polynomial of
degree 7 with the binary32 coefficients, is within `6.1·10^-9` of `e^ρ`: the coefficients
`1/i!` rounded to binary32 add less than `2.3·10^-10`, and the Taylor remainder is below
`5.9·10^-9` (`Real.exp_bound`). -/
theorem approx (ρ : ℝ) (h : |ρ| ≤ 34661 / 100000) :
    |polyReal ρ - Real.exp ρ| ≤ 61 / 10 ^ 10 := by
  have ht := Real.exp_bound (x := ρ) (by linarith) (n := 8) (by norm_num)
  have hS : ∑ m ∈ Finset.range 8, ρ ^ m / (m.factorial : ℝ) =
      1 + ρ + ρ ^ 2 / 2 + ρ ^ 3 / 6 + ρ ^ 4 / 24 + ρ ^ 5 / 120 + ρ ^ 6 / 720 + ρ ^ 7 / 5040 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hS] at ht
  have h8 : |ρ| ^ 8 ≤ (34661 / 100000) ^ 8 := pow_le_pow_left₀ (abs_nonneg _) h 8
  have htay : |Real.exp ρ - (1 + ρ + ρ ^ 2 / 2 + ρ ^ 3 / 6 + ρ ^ 4 / 24 + ρ ^ 5 / 120 +
      ρ ^ 6 / 720 + ρ ^ 7 / 5040)| ≤ (34661 / 100000) ^ 8 * (9 / (40320 * 8)) := by
    have hc8 : ((Nat.succ 8 : ℕ) : ℝ) / (((Nat.factorial 8 : ℕ) : ℝ) * ((8 : ℕ) : ℝ)) =
        9 / (40320 * 8) := by norm_num [Nat.factorial]
    rw [hc8] at ht
    exact le_trans ht (mul_le_mul_of_nonneg_right h8 (by norm_num))
  have hd : polyReal ρ - (1 + ρ + ρ ^ 2 / 2 + ρ ^ 3 / 6 + ρ ^ 4 / 24 + ρ ^ 5 / 120 +
      ρ ^ 6 / 720 + ρ ^ 7 / 5040) =
      (11184811 / 2 ^ 26 - 1 / 6) * ρ ^ 3 + (11184811 / 2 ^ 28 - 1 / 24) * ρ ^ 4 +
      (8947849 / 2 ^ 30 - 1 / 120) * ρ ^ 5 + (11930465 / 2 ^ 33 - 1 / 720) * ρ ^ 6 +
      (13634817 / 2 ^ 36 - 1 / 5040) * ρ ^ 7 := by
    unfold polyReal; ring
  have term : ∀ (d : ℝ) (i : ℕ), |d * ρ ^ i| ≤ |d| * (34661 / 100000) ^ i := fun d i => by
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h i) (abs_nonneg _)
  have t3 := term (11184811 / 2 ^ 26 - 1 / 6) 3
  have t4 := term (11184811 / 2 ^ 28 - 1 / 24) 4
  have t5 := term (8947849 / 2 ^ 30 - 1 / 120) 5
  have t6 := term (11930465 / 2 ^ 33 - 1 / 720) 6
  have t7 := term (13634817 / 2 ^ 36 - 1 / 5040) 7
  have hc : |polyReal ρ - (1 + ρ + ρ ^ 2 / 2 + ρ ^ 3 / 6 + ρ ^ 4 / 24 + ρ ^ 5 / 120 +
      ρ ^ 6 / 720 + ρ ^ 7 / 5040)| ≤ 23 / 10 ^ 11 := by
    rw [hd]
    have a1 := abs_add_le ((11184811 / 2 ^ 26 - 1 / 6) * ρ ^ 3 + (11184811 / 2 ^ 28 - 1 / 24) * ρ ^ 4 +
      (8947849 / 2 ^ 30 - 1 / 120) * ρ ^ 5 + (11930465 / 2 ^ 33 - 1 / 720) * ρ ^ 6)
      ((13634817 / 2 ^ 36 - 1 / 5040) * ρ ^ 7)
    have a2 := abs_add_le ((11184811 / 2 ^ 26 - 1 / 6) * ρ ^ 3 + (11184811 / 2 ^ 28 - 1 / 24) * ρ ^ 4 +
      (8947849 / 2 ^ 30 - 1 / 120) * ρ ^ 5) ((11930465 / 2 ^ 33 - 1 / 720) * ρ ^ 6)
    have a3 := abs_add_le ((11184811 / 2 ^ 26 - 1 / 6) * ρ ^ 3 + (11184811 / 2 ^ 28 - 1 / 24) * ρ ^ 4)
      ((8947849 / 2 ^ 30 - 1 / 120) * ρ ^ 5)
    have a4 := abs_add_le ((11184811 / 2 ^ 26 - 1 / 6) * ρ ^ 3) ((11184811 / 2 ^ 28 - 1 / 24) * ρ ^ 4)
    have hn : |(11184811 / 2 ^ 26 - 1 / 6 : ℝ)| * (34661 / 100000) ^ 3 +
        |(11184811 / 2 ^ 28 - 1 / 24 : ℝ)| * (34661 / 100000) ^ 4 +
        |(8947849 / 2 ^ 30 - 1 / 120 : ℝ)| * (34661 / 100000) ^ 5 +
        |(11930465 / 2 ^ 33 - 1 / 720 : ℝ)| * (34661 / 100000) ^ 6 +
        |(13634817 / 2 ^ 36 - 1 / 5040 : ℝ)| * (34661 / 100000) ^ 7 ≤ 23 / 10 ^ 11 := by
      rw [abs_of_pos (by norm_num), abs_of_pos (by norm_num), abs_of_pos (by norm_num),
        abs_of_pos (by norm_num), abs_of_pos (by norm_num)]
      norm_num
    linarith
  calc |polyReal ρ - Real.exp ρ|
      = |(polyReal ρ - (1 + ρ + ρ ^ 2 / 2 + ρ ^ 3 / 6 + ρ ^ 4 / 24 + ρ ^ 5 / 120 + ρ ^ 6 / 720 +
          ρ ^ 7 / 5040)) - (Real.exp ρ - (1 + ρ + ρ ^ 2 / 2 + ρ ^ 3 / 6 + ρ ^ 4 / 24 +
          ρ ^ 5 / 120 + ρ ^ 6 / 720 + ρ ^ 7 / 5040))| := by ring_nf
    _ ≤ _ := abs_sub _ _
    _ ≤ 61 / 10 ^ 10 := by
      have : (23 / 10 ^ 11 : ℝ) + (34661 / 100000) ^ 8 * (9 / (40320 * 8)) ≤ 61 / 10 ^ 10 := by
        norm_num
      linarith

/-! ## The bound -/

theorem kVal_eq (ki : ℕ) (x : BitVec 32) (h : trunc (tVal rne x) = ofRat false (ki * 2 ^ 149) 1) :
    kVal rne (tVal rne x) = kBitsOf ki := by
  show sub (trunc (tVal rne x)) (litVal rne bias) = _
  rw [h, lit_bits.2.2.1]; rfl

/-- `2^n = e^(n·ln 2)`. -/
theorem two_pow_exp (n : ℕ) : (2 : ℝ) ^ n = Real.exp (n * Real.log 2) := by
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]

/-- `e^((kᵢ - 127)·ln 2) = 2^kᵢ / 2^127`. -/
theorem exp_k (ki : ℕ) : Real.exp (((ki : ℝ) - 127) * Real.log 2) = 2 ^ ki / 2 ^ 127 := by
  rw [two_pow_exp ki, two_pow_exp 127, ← Real.exp_sub]
  congr 1; push_cast; ring

/-- The program's value, once the reduction has given `kᵢ`. -/
theorem value_eq (x : BitVec 32) (ki : ℕ) (h1 : 1 ≤ ki) (h2 : ki ≤ 253)
    (htr : trunc (tVal rne x) = ofRat false (ki * 2 ^ 149) 1)
    (hu32 : toU32 (tVal rne x) = some (BitVec.ofNat 32 ki)) :
    Ir.Exp.program.eval [.inr x] =
      some (mul (pVal rne (rVal rne x (kBitsOf ki))) (BitVec.ofNat 32 ki <<< 23)) := by
  have hsb := (ofBits_shift ki h1 (by omega)).1
  have hs : sVal rne (tVal rne x) = some (BitVec.ofNat 32 ki <<< 23) := by
    show (toU32 (tVal rne x)).bind (fun w => ofBits (w <<< 23)) = _
    rw [hu32]; exact hsb
  rw [program_eval]; unfold value; rw [hs, kVal_eq ki x htr]; rfl

/-- `|e^ρ - e^ρt| ≤ e^ρt·(d + d²)` for `|ρ - ρt| ≤ d = 5.5·10^-8`. -/
theorem exp_close (ρ ρt : ℝ) (hd : |ρ - ρt| ≤ 55 / 10 ^ 9) :
    |Real.exp ρ - Real.exp ρt| ≤ Real.exp ρt * (55 / 10 ^ 9 + (55 / 10 ^ 9) ^ 2) := by
  have hEpos := Real.exp_pos ρt
  have e : Real.exp ρ - Real.exp ρt = Real.exp ρt * (Real.exp (ρ - ρt) - 1) := by
    rw [mul_sub, ← Real.exp_add]; ring_nf
  rw [e, abs_mul, abs_of_pos hEpos]
  refine mul_le_mul_of_nonneg_left ?_ hEpos.le
  have hq := Real.abs_exp_sub_one_sub_id_le (x := ρ - ρt) (by linarith)
  have hsq : (ρ - ρt) ^ 2 ≤ (55 / 10 ^ 9) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2
  have h3 := abs_sub_abs_le_abs_sub (Real.exp (ρ - ρt) - 1) (ρ - ρt)
  have h4 : |Real.exp (ρ - ρt) - 1| ≤ |ρ - ρt| + (ρ - ρt) ^ 2 := by linarith
  calc |Real.exp (ρ - ρt) - 1| ≤ |ρ - ρt| + (ρ - ρt) ^ 2 := h4
    _ ≤ 55 / 10 ^ 9 + (55 / 10 ^ 9) ^ 2 := add_le_add hd hsq

/-- `2^-126 ≤ (1 - 283·10^-9)·e^-87`: on `|x| ≤ 87`, `e^x` is far enough above the smallest
normal number. -/
theorem normal_margin : (1 : ℝ) / 2 ^ 126 ≤ (1 - 283 / 10 ^ 9) * Real.exp (-87) := by
  obtain ⟨hl1, -⟩ := log_two_bounds
  have h03 : Real.exp (-(3 / 10)) ≤ 10 / 13 := by
    have := Real.add_one_le_exp (3 / 10)
    have e : Real.exp (-(3 / 10)) = (Real.exp (3 / 10))⁻¹ := Real.exp_neg _
    rw [e, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have h126 : (1 : ℝ) / 2 ^ 126 ≤ Real.exp (-87) * (10 / 13) := by
    rw [two_pow_exp 126, one_div, ← Real.exp_neg]
    calc Real.exp (-((126 : ℕ) * Real.log 2)) ≤ Real.exp (-87 + -(3 / 10)) := by
          apply Real.exp_le_exp.2; push_cast; linarith
      _ = Real.exp (-87) * Real.exp (-(3 / 10)) := Real.exp_add _ _
      _ ≤ Real.exp (-87) * (10 / 13) :=
          mul_le_mul_of_nonneg_left h03 (Real.exp_pos _).le
  have h0 := (Real.exp_pos (-87)).le
  nlinarith

/-- `e^x` on `|x| ≤ 0.34661` is at most `3`. -/
theorem exp_le_three (ρ : ℝ) (h : |ρ| ≤ 34661 / 100000) : Real.exp ρ ≤ 3 := by
  have := Real.exp_one_lt_d9
  have : Real.exp ρ ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith [(abs_le.1 h).2])
  linarith

/-- **The error bound of the IR's exponential function**: for every finite `x` with
`|x| ≤ 87`, `Evidentc.Ir.Exp.program` returns, in the IR's semantics (binary32 with
round-to-nearest-even), a finite `z` with `|z - e^x| ≤ 6·u·e^x`, `u = 2^-24`. -/
theorem exp_f32_error (x : BitVec 32) (hx : isFinite x = true) (h87 : |toReal x| ≤ 87) :
    ∃ z, Ir.Exp.program.eval [.inr x] = some z ∧ isFinite z = true ∧
      |toReal z - Real.exp (toReal x)| ≤ 6 * u * Real.exp (toReal x) := by
  obtain ⟨ki, h1, h2, htr, hu32, hρt⟩ := reduce x hx h87
  obtain ⟨hrf, hr⟩ := reduced x hx ki h1 h2 hρt
  have hval := value_eq x ki h1 h2 htr hu32
  generalize hrd : rVal rne x (kBitsOf ki) = r at hrf hr hval
  generalize hρtd : toReal x - ((ki : ℝ) - 127) * Real.log 2 = ρt at hρt hr
  have hρ : |toReal r| ≤ 34661 / 100000 := by
    have := abs_sub_abs_le_abs_sub (toReal r) ρt; linarith
  obtain ⟨hpf, hp⟩ := poly r hrf hρ
  have ha := approx (toReal r) hρ
  have hexpdiff := exp_close (toReal r) ρt hr
  obtain ⟨-, hsf, hsv⟩ := ofBits_shift ki h1 (by omega)
  generalize hpd : pVal rne r = p at hpf hp hval
  generalize hsbd : BitVec.ofNat 32 ki <<< 23 = sb at hsf hsv hval
  -- `e^x = e^(x - k·ln 2)·2^k`.
  generalize hSd : toReal sb = S at hsv
  have hSpos : 0 < S := by rw [hsv]; positivity
  have hexp : Real.exp (toReal x) = Real.exp ρt * S := by
    rw [hsv, ← exp_k, ← Real.exp_add, ← hρtd, sub_add_cancel]
  have hEpos : 0 < Real.exp ρt := Real.exp_pos _
  rw [abs_le] at hρt
  have hlow : 6534 / 10000 ≤ Real.exp ρt := by
    have := Real.add_one_le_exp ρt; linarith
  -- The polynomial's value against `e^(x - k·ln 2)`: relative error at most `283·10^-9`.
  generalize hPd : toReal p = P at hp
  have hsum : |P - Real.exp ρt| ≤ 71367 / 500000000000 + 61 / 10 ^ 10 +
      Real.exp ρt * (55 / 10 ^ 9 + (55 / 10 ^ 9) ^ 2) := by
    calc |P - Real.exp ρt| = |(P - polyReal (toReal r)) + (polyReal (toReal r) -
          Real.exp (toReal r)) + (Real.exp (toReal r) - Real.exp ρt)| := by ring_nf
      _ ≤ |P - polyReal (toReal r)| + |polyReal (toReal r) - Real.exp (toReal r)| +
          |Real.exp (toReal r) - Real.exp ρt| :=
        le_trans (abs_add_le _ _) (add_le_add_right (abs_add_le _ _) _)
      _ ≤ _ := by linarith
  have hc : (71367 / 500000000000 + 61 / 10 ^ 10 : ℝ) ≤
      (71367 / 500000000000 + 61 / 10 ^ 10) / (6534 / 10000) * Real.exp ρt := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left hlow (by norm_num)
  have hPe : |P - Real.exp ρt| ≤ 283 / 10 ^ 9 * Real.exp ρt := by
    have hn : (71367 / 500000000000 + 61 / 10 ^ 10) / (6534 / 10000) +
        (55 / 10 ^ 9 + (55 / 10 ^ 9) ^ 2) ≤ (283 / 10 ^ 9 : ℝ) := by norm_num
    have := mul_le_mul_of_nonneg_right hn hEpos.le
    linarith
  rw [abs_le] at hPe
  -- The product is a normal number: `p·2^k ≥ (1 - 283·10^-9)·e^-87 ≥ 2^-126`.
  have hX87 : -87 ≤ toReal x := (abs_le.1 h87).1
  have hm : (1 - 283 / 10 ^ 9) * Real.exp (toReal x) ≤ P * S := by
    rw [hexp, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hSpos.le
  have he87 : Real.exp (-87) ≤ Real.exp (toReal x) := Real.exp_le_exp.2 hX87
  have hPS : 1 / 2 ^ 126 ≤ P * S := by
    have := mul_le_mul_of_nonneg_left he87 (by norm_num : (0 : ℝ) ≤ 1 - 283 / 10 ^ 9)
    linarith [normal_margin]
  -- The product is below the overflow threshold.
  have hPS3 : |P * S| < overflowThreshold := by
    have hS126 : S ≤ 2 ^ 126 := by
      rw [hsv, div_le_iff₀ (by positivity), ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hEr := exp_le_three (toReal r) hρ
    have hP3 : |P| ≤ 3 + 1 / 10 ^ 6 := by
      have e1 := abs_sub_abs_le_abs_sub P (polyReal (toReal r))
      have e2 := abs_sub_abs_le_abs_sub (polyReal (toReal r)) (Real.exp (toReal r))
      rw [abs_of_pos (Real.exp_pos _)] at e2
      linarith
    rw [abs_mul, abs_of_pos hSpos]
    calc |P| * S ≤ (3 + 1 / 10 ^ 6) * 2 ^ 126 :=
          mul_le_mul hP3 hS126 hSpos.le (by norm_num)
      _ < overflowThreshold := by unfold overflowThreshold; norm_num
  rw [← hPd, ← hSd] at hPS3 hPS
  obtain ⟨hzf, hz⟩ := mul_err p sb hpf hsf hPS3
  obtain ⟨δ, hδ, hzv⟩ := hz.rel (by
    rw [abs_of_pos (lt_of_lt_of_le (by positivity) hPS)]; exact hPS)
  refine ⟨mul p sb, hval, hzf, ?_⟩
  rw [hzv, hexp, hPd, hSd]
  rw [hPd, hSd] at hPS
  have hPpos : 0 ≤ P * S := le_trans (by positivity) hPS
  have hPS' : P * S ≤ (1 + 283 / 10 ^ 9) * (Real.exp ρt * S) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) hSpos.le
  have hdiff : |P * S - Real.exp ρt * S| ≤ 283 / 10 ^ 9 * (Real.exp ρt * S) := by
    rw [← sub_mul, abs_mul, abs_of_pos hSpos, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hSpos.le
  have hδPS : |P * S * δ| ≤ u * ((1 + 283 / 10 ^ 9) * (Real.exp ρt * S)) := by
    rw [abs_mul, abs_of_nonneg hPpos, mul_comm]
    exact mul_le_mul hδ hPS' hPpos u_pos.le
  have hES : 0 < Real.exp ρt * S := mul_pos hEpos hSpos
  have hn : (283 / 10 ^ 9 : ℝ) + u * (1 + 283 / 10 ^ 9) ≤ 6 * u := by rw [u_val]; norm_num
  calc |P * S * (1 + δ) - Real.exp ρt * S|
      = |(P * S - Real.exp ρt * S) + P * S * δ| := by ring_nf
    _ ≤ |P * S - Real.exp ρt * S| + |P * S * δ| := abs_add_le _ _
    _ ≤ 283 / 10 ^ 9 * (Real.exp ρt * S) + u * ((1 + 283 / 10 ^ 9) * (Real.exp ρt * S)) :=
        add_le_add hdiff hδPS
    _ = (283 / 10 ^ 9 + u * (1 + 283 / 10 ^ 9)) * (Real.exp ρt * S) := by ring
    _ ≤ 6 * u * (Real.exp ρt * S) := mul_le_mul_of_nonneg_right hn hES.le

end Binary32Real
