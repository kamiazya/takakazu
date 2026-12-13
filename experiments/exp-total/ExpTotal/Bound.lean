import Binary32Real.Exp
import ExpF32.SinCosBound
import ExpTotal.Total
import ExpTotal.Mutants

/-!
# The statements over ℝ (H4–H9)

With mathlib, through `experiments/binary32-real` (`Binary32Real.exp_f32_error`,
`Binary32Real.reduce`, `Binary32Real.mul_err`) and `experiments/exp-f32`
(`ExpF32.SinCosBound.zero_sub_exact`, `signedUnits_eq`, `units_grid`, `exactRat_grid`):

* **H5** `exp_value_some`: `Exp.value rne x` has a finite value within `6u·e^x` on `|x| ≤ 87`.
* **H6** `accepts_iff_bits`, `accepts_iff`, `guardVal_some`: the guard accepts exactly the finite
  `x` with `|x| ≤ 87`, the bit patterns whose magnitude is at most that of `87`, and
  `Exp.value rne` of its value always has a finite value.
* **H4** `agree`: where the guard accepts, the program returns `Exp.value`.
* **H7** `error_normal`, **H8** `error_upper`, `overflow_boundary`, **H9** `error_lower`, `flush`:
  the error bounds of each range, and that the `+∞` and `+0` of H3 are the correctly rounded
  values.
* Control 2, real half: `hLow_refuted`.

The tools: `<` is the order of the real values (`lt_iff`); `0 - x` is exact (`nx_exact`); `units`
is strictly increasing in the magnitude bits (`units_lt_of_mag_lt`), which gives the neighbours
of a constant; `x · 0.5` is exact for `|x| ≥ 2^-125` (`half_exact`); the square of a value within
`6u` is within `13.0001u` after one more rounding (`square_err`); and four inequalities on `e^x` at
constants, from `ln 2` to ten digits (`Binary32Real.log_two_bounds`).

Searched before writing (AGENTS.md): mathlib v4.19.0 has `Real.add_one_le_exp`,
`Real.exp_lt_exp`, `Real.exp_add`, `Real.exp_nat_mul` and `Real.log_two_near_10` (through
`Binary32Real.log_two_bounds`); it has no floating point order or rounding lemma. The lemmas on
bit patterns are about this repository's `Evidentc.Binary32` and are stated here.
-/

set_option exponentiation.threshold 512

-- `2 ^ k` on `ℝ` must not unfold through `npowRec`: see `Binary32Real/Basic.lean`.
attribute [local irreducible] npowRec

namespace ExpTotal.Bound

open Evidentc Evidentc.Binary32 Binary32Real ExpTotal
open Evidentc.Ir.Exp (litVal tVal kVal rVal pVal sVal)

/-! ## Order, negation, the magnitude bits -/

theorem lt_iff {a b : BitVec 32} (ha : isNaN a = false) (hb : isNaN b = false) :
    lt a b = true ↔ toReal a < toReal b := by
  have e1 := ExpF32.SinCosBound.signedUnits_eq a
  have e2 := ExpF32.SinCosBound.signedUnits_eq b
  simp only [lt, ha, hb, Bool.not_false, Bool.true_and, decide_eq_true_eq]
  constructor
  · intro h
    have : (signedUnits a : ℝ) < signedUnits b := by exact_mod_cast h
    rw [e1, e2] at this
    exact lt_of_mul_lt_mul_right this (by positivity)
  · intro h
    have : toReal a * 2 ^ 149 < toReal b * 2 ^ 149 := mul_lt_mul_of_pos_right h (by positivity)
    rw [← e1, ← e2] at this
    exact_mod_cast this

theorem toReal_zero' : toReal (0x00000000 : BitVec 32) = 0 := by
  rw [toReal, show signedUnits (0x00000000 : BitVec 32) = 0 by decide]; simp

/-- `0 - x` is `-x`, exactly. -/
theorem nx_exact {x : BitVec 32} (hx : isFinite x = true) :
    isFinite (nxVal rne x) = true ∧ toReal (nxVal rne x) = -toReal x := by
  show isFinite (sub (litVal rne zeroLit) x) = true ∧ toReal (sub (litVal rne zeroLit) x) = _
  rw [lit_bits.2.2.2.1]
  exact ExpF32.SinCosBound.zero_sub_exact _ x (by decide) hx toReal_zero'

/-- The magnitude bits. -/
def mag (x : BitVec 32) : ℕ := x.toNat % 2 ^ 31

theorem expField_mag (x : BitVec 32) : expField x = mag x / 2 ^ 23 := by
  have := x.isLt; unfold expField mag; omega

theorem fracField_mag (x : BitVec 32) : fracField x = mag x % 2 ^ 23 := by
  have := x.isLt; unfold fracField mag; omega

theorem units_mag (x : BitVec 32) :
    units x = if mag x / 2 ^ 23 = 0 then mag x % 2 ^ 23
      else (2 ^ 23 + mag x % 2 ^ 23) * 2 ^ (mag x / 2 ^ 23 - 1) := by
  rw [units, expField_mag, fracField_mag]

/-- The units of a magnitude `e·2^23 + f` increase with it. -/
theorem unitsOf_lt (ea fa eb fb : ℕ) (hfa : fa < 2 ^ 23) (hfb : fb < 2 ^ 23)
    (h : ea * 2 ^ 23 + fa < eb * 2 ^ 23 + fb) :
    (if ea = 0 then fa else (2 ^ 23 + fa) * 2 ^ (ea - 1)) <
      (if eb = 0 then fb else (2 ^ 23 + fb) * 2 ^ (eb - 1)) := by
  rcases lt_trichotomy ea eb with hl | rfl | hg
  · have hb1 : eb ≠ 0 := by omega
    rw [if_neg hb1]
    have hR : 2 ^ 23 * 2 ^ (eb - 1) ≤ (2 ^ 23 + fb) * 2 ^ (eb - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    split_ifs with ha
    · have : 2 ^ 23 ≤ 2 ^ 23 * 2 ^ (eb - 1) := Nat.le_mul_of_pos_right _ (by positivity)
      omega
    · have h1 : (2 ^ 23 + fa) * 2 ^ (ea - 1) < 2 ^ 24 * 2 ^ (ea - 1) :=
        Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      have h2 : 2 ^ 24 * 2 ^ (ea - 1) ≤ 2 ^ 23 * 2 ^ (eb - 1) := by
        rw [show 2 ^ 24 * 2 ^ (ea - 1) = 2 ^ 23 * 2 ^ (ea - 1 + 1) by ring]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      omega
  · have : fa < fb := by omega
    split_ifs
    · exact this
    · exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  · exfalso
    have : (eb + 1) * 2 ^ 23 ≤ ea * 2 ^ 23 := Nat.mul_le_mul_right _ hg
    omega

theorem units_lt_of_mag_lt {a b : BitVec 32} (h : mag a < mag b) : units a < units b := by
  rw [units_mag, units_mag]
  have ha : mag a = mag a / 2 ^ 23 * 2 ^ 23 + mag a % 2 ^ 23 := by omega
  have hb : mag b = mag b / 2 ^ 23 * 2 ^ 23 + mag b % 2 ^ 23 := by omega
  exact unitsOf_lt _ _ _ _ (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) (by omega)

theorem units_eq_of_mag_eq {a b : BitVec 32} (h : mag a = mag b) : units a = units b := by
  rw [units_mag, units_mag, h]

theorem units_lt_iff {a b : BitVec 32} : units a < units b ↔ mag a < mag b := by
  constructor
  · intro h
    by_contra hc
    rcases (Nat.not_lt.1 hc).lt_or_eq with h' | h'
    · exact absurd (units_lt_of_mag_lt h') (by omega)
    · exact absurd (units_eq_of_mag_eq h') (by omega)
  · exact units_lt_of_mag_lt

theorem units_le_iff {a b : BitVec 32} : units a ≤ units b ↔ mag a ≤ mag b := by
  rw [← Nat.not_lt, ← Nat.not_lt, units_lt_iff]

theorem isFinite_of_mag {x : BitVec 32} (h : mag x < 0x7F800000) : isFinite x = true := by
  simp only [isFinite, expField_mag, bne_iff_ne, ne_eq]; omega

theorem isNaN_of_mag {x : BitVec 32} (h : 0x7F800000 < mag x) : isNaN x = true := by
  have := x.isLt
  simp only [isNaN, expField_mag, fracField_mag, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
  unfold mag at *; omega

/-- A non-NaN value whose magnitude is that of `+∞` is `+∞` or `-∞`. -/
theorem eq_inf_of_mag {x : BitVec 32} (h : mag x = 0x7F800000) :
    x = 0x7F800000 ∨ x = 0xFF800000 := by
  have := x.isLt
  unfold mag at h
  rcases Nat.lt_or_ge x.toNat (2 ^ 31) with hl | hl
  · left; apply BitVec.eq_of_toNat_eq; simp; omega
  · right; apply BitVec.eq_of_toNat_eq; simp; omega

theorem abs_toReal' (x : BitVec 32) : |toReal x| = units x / 2 ^ 149 := abs_toReal x

/-! ## Constants -/

theorem vP : toReal 0x42AE0001 = 11403265 / 2 ^ 17 := by
  rw [toReal_bits _ (11403265 * 2 ^ 132) (by decide +kernel) (by decide +kernel)]; norm_num
theorem v87 : toReal 0x42AE0000 = 87 := by
  rw [toReal_bits _ (11403264 * 2 ^ 132) (by decide +kernel) (by decide +kernel)]; norm_num
theorem vH : toReal 0x42B17218 = 11629080 / 2 ^ 17 := by
  rw [toReal_bits _ (11629080 * 2 ^ 132) (by decide +kernel) (by decide +kernel)]; norm_num
theorem vH1 : toReal 0x42B17217 = 11629079 / 2 ^ 17 := by
  rw [toReal_bits _ (11629079 * 2 ^ 132) (by decide +kernel) (by decide +kernel)]; norm_num
theorem vLm : toReal 0x42CFF1B4 = 13627828 / 2 ^ 17 := by
  rw [toReal_bits _ (13627828 * 2 ^ 132) (by decide +kernel) (by decide +kernel)]; norm_num
theorem vL : toReal 0xC2CFF1B4 = -(13627828 / 2 ^ 17) := by
  rw [toReal_eq, show signBit (0xC2CFF1B4 : BitVec 32) = true by decide,
    show units (0xC2CFF1B4 : BitVec 32) = 13627828 * 2 ^ 132 by decide +kernel]
  simp [sgn]; norm_num
theorem vL1 : toReal 0xC2CFF1B5 = -(13627829 / 2 ^ 17) := by
  rw [toReal_eq, show signBit (0xC2CFF1B5 : BitVec 32) = true by decide,
    show units (0xC2CFF1B5 : BitVec 32) = 13627829 * 2 ^ 132 by decide +kernel]
  simp [sgn]; norm_num

/-! ## `e^x` at the thresholds -/

theorem exp_eq_two_pow (v : ℝ) (n : ℕ) : Real.exp v = 2 ^ n * Real.exp (v - n * Real.log 2) := by
  rw [two_pow_exp n, ← Real.exp_add]; congr 1; ring

theorem exp_eq_two_zpow (v : ℝ) (n : ℕ) : Real.exp v = Real.exp (v + n * Real.log 2) / 2 ^ n := by
  rw [two_pow_exp n, ← Real.exp_sub]; congr 1; ring

/-- Below `H`: `e^x·(1 + 6u)² < T` at the predecessor of `H`. -/
theorem exp_below_H : Real.exp (11629079 / 2 ^ 17) * (1 + 6 * u) ^ 2 < overflowThreshold := by
  obtain ⟨hl, -⟩ := log_two_bounds
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = 128 * Real.log 2 - 11629079 / 2 ^ 17 := ⟨_, rfl⟩
  have hd0 : (7 / 10 ^ 6 : ℝ) ≤ d := by
    have : (7 / 10 ^ 6 : ℝ) ≤ 128 * (287209 / 414355 - 1 / 10 ^ 10) - 11629079 / 2 ^ 17 := by norm_num
    rw [hd]; linarith
  have he : Real.exp (11629079 / 2 ^ 17) = 2 ^ 128 / Real.exp d := by
    rw [exp_eq_two_pow _ 128, hd, show (11629079 / 2 ^ 17 : ℝ) - ((128 : ℕ) : ℝ) * Real.log 2 =
      -(128 * Real.log 2 - 11629079 / 2 ^ 17) by push_cast; ring, Real.exp_neg]; ring
  have hed : 1 + 7 / 10 ^ 6 ≤ Real.exp d := by linarith [Real.add_one_le_exp d]
  have hT : (0 : ℝ) < 2 ^ 128 - 2 ^ 103 := by norm_num
  have h1 : (2 : ℝ) ^ 128 * (1 + 6 * (1 / 2 ^ 24)) ^ 2 < (2 ^ 128 - 2 ^ 103) * (1 + 7 / 10 ^ 6) := by
    norm_num
  have h2 := mul_le_mul_of_nonneg_left hed hT.le
  rw [he, div_mul_eq_mul_div, div_lt_iff₀ (Real.exp_pos d), overflowThreshold, u]
  linarith

/-- From `H` up, `e^x ≥ 2^128 > T`. -/
theorem exp_from_H (v : ℝ) (hv : 11629080 / 2 ^ 17 ≤ v) : overflowThreshold < Real.exp v := by
  obtain ⟨-, hl⟩ := log_two_bounds
  rw [exp_eq_two_pow v 128]
  have h0 : 0 ≤ v - ((128 : ℕ) : ℝ) * Real.log 2 := by
    push_cast
    have : (11629080 / 2 ^ 17 : ℝ) - 128 * (287209 / 414355 + 1 / 10 ^ 10) ≥ 0 := by norm_num
    linarith
  have : 1 ≤ Real.exp (v - ((128 : ℕ) : ℝ) * Real.log 2) := Real.one_le_exp h0
  unfold overflowThreshold
  nlinarith [show (0 : ℝ) < 2 ^ 103 by positivity]

/-- Below `L`: `e^x < 2^-150` at the predecessor of `L`. -/
theorem exp_below_L (v : ℝ) (hv : v ≤ -(13627829 / 2 ^ 17)) : Real.exp v < 1 / 2 ^ 150 := by
  obtain ⟨-, hl⟩ := log_two_bounds
  rw [exp_eq_two_zpow v 150]
  have h0 : v + ((150 : ℕ) : ℝ) * Real.log 2 < 0 := by
    push_cast
    have : -(13627829 / 2 ^ 17 : ℝ) + 150 * (287209 / 414355 + 1 / 10 ^ 10) < 0 := by norm_num
    linarith
  have := Real.exp_lt_exp.2 h0
  rw [Real.exp_zero] at this
  rw [div_lt_div_iff_of_pos_right (by positivity)]
  linarith

/-- At `L`: `2^-150 < e^L`. -/
theorem exp_at_L : 1 / 2 ^ 150 < Real.exp (-(13627828 / 2 ^ 17)) := by
  obtain ⟨hl, -⟩ := log_two_bounds
  rw [exp_eq_two_zpow _ 150]
  have h0 : 0 < -(13627828 / 2 ^ 17 : ℝ) + ((150 : ℕ) : ℝ) * Real.log 2 := by
    push_cast
    have : 0 < -(13627828 / 2 ^ 17 : ℝ) + 150 * (287209 / 414355 - 1 / 10 ^ 10) := by norm_num
    linarith
  have := Real.exp_lt_exp.2 h0
  rw [Real.exp_zero] at this
  rw [div_lt_div_iff_of_pos_right (by positivity)]
  linarith

/-! ## Halving and squaring -/

/-- `x · 0.5` is `x / 2`, exactly, for a finite `x` with at least `2^24` units. -/
theorem half_exact {x : BitVec 32} (hx : isFinite x = true) (hbig : 2 ^ 24 ≤ units x) :
    isFinite (mul x 0x3F000000) = true ∧ toReal (mul x 0x3F000000) = toReal x / 2 := by
  obtain ⟨j, e, hu, hj, he⟩ := ExpF32.SinCosBound.units_grid x hx
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := by
    rcases Nat.eq_zero_or_pos e with h0 | h0
    · subst h0
      rw [pow_zero, Nat.mul_one] at hu
      omega
    · exact ⟨e - 1, by omega⟩
  have h1 : units (0x3F000000 : BitVec 32) = 2 ^ 148 := by decide +kernel
  have hg := ExpF32.SinCosBound.exactRat_grid j k hj (by omega)
  have hp : units x * units (0x3F000000 : BitVec 32) = j * 2 ^ k * 2 ^ 149 := by
    rw [hu, h1, pow_succ]; ring
  have hr : roundMag (j * 2 ^ k * 2 ^ 149) (2 ^ 149) = roundMag (j * 2 ^ k) 1 := by
    have := roundMag_mul_right (j * 2 ^ k) 1 (2 ^ 149) (by positivity)
    rwa [Nat.one_mul] at this
  have hex : exactRat (units x * units (0x3F000000 : BitVec 32)) (2 ^ 149) = true := by
    rw [hp]
    unfold exactRat at hg ⊢
    dsimp only at hg ⊢
    rw [hr]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.mul_one] at hg ⊢
    exact ⟨hg.1, by rw [hg.2]⟩
  have hm := mul_exact x 0x3F000000 (by
    rw [mulExact, hx, show isFinite (0x3F000000 : BitVec 32) = true by decide, hex]; rfl)
  have hh : toReal (0x3F000000 : BitVec 32) = 1 / 2 := by
    rw [toReal_bits _ (2 ^ 148) (by decide +kernel) (by decide +kernel)]; norm_num
  refine ⟨hm.1, ?_⟩
  rw [hm.2, hh]; ring

/-- One more rounding of the square of a value within `6u` of `A`. -/
theorem square_err (e A s η : ℝ) (hA : 0 < A) (he : |e - A| ≤ 6 * u * A)
    (hs : |s - e * e| ≤ u * (e * e) + η) : |s - A * A| ≤ 13.0001 * u * (A * A) + η := by
  have hu0 := u_pos
  have hu1 : u ≤ 1 / 2 ^ 24 := le_of_eq rfl
  rw [abs_le] at he
  have h1 : |e * e - A * A| ≤ (12 * u + 36 * u ^ 2) * (A * A) := by
    rw [show e * e - A * A = (e - A) * (e + A) by ring, abs_mul]
    have : |e + A| ≤ (2 + 6 * u) * A := by rw [abs_le]; constructor <;> nlinarith
    calc |e - A| * |e + A| ≤ (6 * u * A) * ((2 + 6 * u) * A) :=
          mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) this (abs_nonneg _) (by positivity)
      _ = (12 * u + 36 * u ^ 2) * (A * A) := by ring
  have h2 : e * e ≤ (1 + 6 * u) ^ 2 * (A * A) := by nlinarith
  have h3 : |s - A * A| ≤ |s - e * e| + |e * e - A * A| := by
    have := abs_add_le (s - e * e) (e * e - A * A); rwa [show s - e * e + (e * e - A * A) = s - A * A by ring] at this
  have h4 : u * (e * e) ≤ u * ((1 + 6 * u) ^ 2 * (A * A)) := mul_le_mul_of_nonneg_left h2 hu0.le
  have hc : (12 * u + 36 * u ^ 2) + u * (1 + 6 * u) ^ 2 ≤ 13.0001 * u := by
    have : u * (48 * u + 36 * u ^ 2) ≤ u * 0.0001 :=
      mul_le_mul_of_nonneg_left (by rw [u] at hu1 ⊢; norm_num) hu0.le
    nlinarith
  have hAA : 0 ≤ A * A := by positivity
  nlinarith

/-- The product of a finite value with itself is the square rounded, nonnegative. -/
theorem mul_self_nonneg' {e : BitVec 32} (he : isFinite e = true) : 0 ≤ toReal (mul e e) := by
  have hm : mul e e = ofRat false (units e * units e) (2 ^ 149) := by
    simp [mul, mulWith, not_isNaN_of_isFinite he, not_isInf_of_isFinite he]
  rw [hm, toReal_eq]
  have hb : roundMag (units e * units e) (2 ^ 149) < 2 ^ 31 := by
    have : roundMag (units e * units e) (2 ^ 149) ≤ infMag := Nat.min_le_right _ _
    simp only [infMag] at this; omega
  rw [show ofRat false (units e * units e) (2 ^ 149) = signed false (roundMag _ _) from rfl,
    (Binary32Real.signed_units false _ hb).2.1]
  simp [sgn]; positivity

/-! ## H5, H6 -/

/-- **H5** (issue's (B)): `Exp.value rne x` has a finite value within `6u·e^x` on `|x| ≤ 87`. -/
theorem exp_value_some (x : BitVec 32) (hx : isFinite x = true) (h87 : |toReal x| ≤ 87) :
    ∃ z, Ir.Exp.value rne x = some z ∧ isFinite z = true ∧
      |toReal z - Real.exp (toReal x)| ≤ 6 * u * Real.exp (toReal x) := by
  obtain ⟨z, hz, hf, hb⟩ := exp_f32_error x hx h87
  rw [Ir.Exp.program_eval] at hz
  exact ⟨z, hz, hf, hb⟩

/-- The clamped splice is `Exp.value` on `|x| ≤ 87`. -/
theorem expC_eq (a : BitVec 32) (ha : isFinite a = true) (h87 : |toReal a| ≤ 87) :
    expC rne a = Ir.Exp.value rne a := by
  obtain ⟨ki, h1, h2, -, hu, -⟩ := reduce a ha h87
  exact expC_eq_value h1 h2 hu

theorem mag_87 : mag 0x42AE0000 = 0x42AE0000 := by decide
theorem mag_P : mag 0x42AE0001 = 0x42AE0001 := by decide

/-- For finite `x`: `|x| ≤ 87` exactly when its magnitude is at most that of `87`. -/
theorem abs_le_87_iff {x : BitVec 32} : |toReal x| ≤ 87 ↔ mag x ≤ 0x42AE0000 := by
  rw [abs_toReal', ← v87, toReal_of_signBit _ (by decide), div_le_div_iff_of_pos_right (by positivity),
    Nat.cast_le, units_le_iff, mag_87]

theorem accepts_finite {x : BitVec 32} (hx : isFinite x = true) :
    accepts rne x = true ↔ mag x ≤ 0x42AE0000 := by
  obtain ⟨hnf, hnv⟩ := nx_exact hx
  have hn := not_isNaN_of_isFinite hx
  have hnn := not_isNaN_of_isFinite hnf
  have hP : isNaN (0x42AE0001 : BitVec 32) = false := by decide
  simp only [accepts, rne_lt, lit_bits.1, Bool.and_eq_true]
  rw [lt_iff hn hP, lt_iff hnn hP, hnv, vP]
  have : (|toReal x| < 11403265 / 2 ^ 17) ↔ mag x ≤ 0x42AE0000 := by
    rw [abs_toReal', ← vP, toReal_of_signBit _ (by decide),
      div_lt_div_iff_of_pos_right (by positivity), Nat.cast_lt, units_lt_iff, mag_P]
    constructor <;> intro h <;> omega
  rw [← this, abs_lt]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2, by linarith⟩

/-- **H6 (b)**: the guard accepts exactly the bit patterns whose magnitude is at most that of
`87`. -/
theorem accepts_iff_bits (x : BitVec 32) :
    accepts rne x = true ↔ (x &&& 0x7FFFFFFF).toNat ≤ 0x42AE0000 := by
  have hm : (x &&& 0x7FFFFFFF).toNat = mag x := by
    rw [BitVec.toNat_and, show (0x7FFFFFFF : BitVec 32).toNat = 2 ^ 31 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]; rfl
  rw [hm]
  rcases lt_trichotomy (mag x) 0x7F800000 with h | h | h
  · exact accepts_finite (isFinite_of_mag h)
  · rcases eq_inf_of_mag h with rfl | rfl <;> decide +kernel
  · have hn := isNaN_of_mag h
    simp only [accepts, rne_lt, lt_of_isNaN_left hn, Bool.false_and, Bool.false_eq_true, false_iff]
    omega

/-- **H6 (a)**: the guard accepts exactly the finite `x` with `|x| ≤ 87`. -/
theorem accepts_iff (x : BitVec 32) :
    accepts rne x = true ↔ isFinite x = true ∧ |toReal x| ≤ 87 := by
  constructor
  · intro h
    have hb := (accepts_iff_bits x).1 h
    have hm : (x &&& 0x7FFFFFFF).toNat = mag x := by
      rw [BitVec.toNat_and, show (0x7FFFFFFF : BitVec 32).toNat = 2 ^ 31 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod]; rfl
    rw [hm] at hb
    exact ⟨isFinite_of_mag (by omega), abs_le_87_iff.2 hb⟩
  · rintro ⟨hf, h87⟩
    exact (accepts_finite hf).2 (abs_le_87_iff.1 h87)

/-- **H6 (c)**: `Exp.value rne` of the guard's value has a finite value on every bit pattern. -/
theorem guardVal_some (x : BitVec 32) :
    ∃ z, Ir.Exp.value rne (guardVal rne x) = some z ∧ isFinite z = true := by
  by_cases ha : accepts rne x = true
  · have hg : guardVal rne x = x := by
      have h' := ha
      simp only [accepts, Bool.and_eq_true] at h'
      unfold guardVal; rw [if_pos h'.1, if_pos h'.2]
    obtain ⟨hf, h87⟩ := (accepts_iff x).1 ha
    obtain ⟨z, hz, hzf, -⟩ := exp_value_some x hf h87
    exact ⟨z, by rw [hg]; exact hz, hzf⟩
  · have hg : guardVal rne x = litVal rne zeroLit := by
      simp only [accepts, Bool.and_eq_true, not_and] at ha
      unfold guardVal
      by_cases h1 : rne.lt x (litVal rne pLit) = true
      · rw [if_pos h1, if_neg (ha h1)]
      · rw [if_neg h1]
    rw [hg, lit_bits.2.2.2.1]
    exact ⟨0x3F800000, by decide +kernel, by decide⟩

/-! ## H4, H7 -/

/-- **H4**: where the guard accepts, the program returns `Exp.value`. -/
theorem agree (x : BitVec 32) (ha : accepts rne x = true) :
    program.eval [.inr x] = Ir.Exp.value rne x := by
  obtain ⟨hf, h87⟩ := (accepts_iff x).1 ha
  simp only [accepts, Bool.and_eq_true, rne_lt, lit_bits.1] at ha
  obtain ⟨hxP, hnxP⟩ := ha
  obtain ⟨hnf, hnv⟩ := nx_exact hf
  have hL : lt 0x42CFF1B4 (nxVal rne x) = false := by
    cases h : lt 0x42CFF1B4 (nxVal rne x)
    · rfl
    · have h1 := (lt_iff (by decide) (not_isNaN_of_isFinite hnf)).1 h
      rw [hnv, vLm] at h1
      have := (abs_le.1 h87).1; linarith
  have harg : argVal rne x = x := by
    unfold argVal; rw [rne_lt, lit_bits.1, hxP, if_pos rfl, hnxP, if_pos rfl]
  have hpick : ∀ e, pick rne x e = e := fun e => by
    unfold pick
    rw [rne_lt, lit_bits.2.2.1, hL, if_neg Bool.false_ne_true, lit_bits.1, hxP, if_pos rfl,
      hnxP, if_pos rfl]
  rw [program_eval, value, harg, expC_eq x hf h87, show pick rne x = id from funext hpick]
  cases Ir.Exp.value rne x <;> rfl

/-- **H7**: on `|x| ≤ 87` the program returns a finite value within `6u·e^x`. -/
theorem error_normal (x : BitVec 32) (hx : isFinite x = true) (h87 : |toReal x| ≤ 87) :
    ∃ z, program.eval [.inr x] = some z ∧ isFinite z = true ∧
      |toReal z - Real.exp (toReal x)| ≤ 6 * u * Real.exp (toReal x) := by
  rw [agree x ((accepts_iff x).2 ⟨hx, h87⟩)]
  exact exp_value_some x hx h87

/-! ## H8, H9: the square at `x / 2` -/

/-- The branch of the square: where the guard does not accept and `pick` takes `sq`, the program
returns the rounded square of `Exp.value` at `x / 2`, which is within `13.0001u·e^x + η`. -/
theorem square_branch (x : BitVec 32) (hx : isFinite x = true) (hbig : 87 < |toReal x|)
    (hsmall : |toReal x| ≤ 13627828 / 2 ^ 17)
    (harg : argVal rne x = mul x 0x3F000000)
    (hpick : ∀ e, pick rne x e = mul e e) :
    ∃ e z, program.eval [.inr x] = some z ∧ z = mul e e ∧ isFinite e = true ∧
      |toReal e - Real.exp (toReal x / 2)| ≤ 6 * u * Real.exp (toReal x / 2) := by
  have hu : 2 ^ 24 ≤ units x := by
    have : (87 : ℝ) < units x / 2 ^ 149 := by rw [← abs_toReal']; exact hbig
    rw [lt_div_iff₀ (by positivity)] at this
    have : ((2 ^ 24 : ℕ) : ℝ) < units x := by push_cast; nlinarith
    exact_mod_cast this.le
  obtain ⟨hhf, hhv⟩ := half_exact hx hu
  have hh87 : |toReal (mul x 0x3F000000)| ≤ 87 := by
    rw [hhv, abs_div, abs_two]; linarith
  obtain ⟨e, he, hef, heb⟩ := exp_value_some _ hhf hh87
  refine ⟨e, mul e e, ?_, rfl, hef, by rw [← hhv]; exact heb⟩
  rw [program_eval, value, harg, expC_eq _ hhf hh87, he, Option.map_some, hpick]

theorem exp_half_sq (v : ℝ) : Real.exp (v / 2) * Real.exp (v / 2) = Real.exp v := by
  rw [← Real.exp_add]; congr 1; ring

/-- **H8**: on `87 < x < H` the program returns a finite value within `13.0001u·e^x`. -/
theorem error_upper (x : BitVec 32) (hx : isFinite x = true) (h87 : 87 < toReal x)
    (hH : lt x 0x42B17218 = true) :
    ∃ z, program.eval [.inr x] = some z ∧ isFinite z = true ∧
      |toReal z - Real.exp (toReal x)| ≤ 13.0001 * u * Real.exp (toReal x) := by
  have hn := not_isNaN_of_isFinite hx
  obtain ⟨hnf, hnv⟩ := nx_exact hx
  have hnn := not_isNaN_of_isFinite hnf
  have hpos : 0 < toReal x := by linarith
  -- `x ≥ P` and `x ≤ H⁻`, from the magnitude bits.
  have hs : signBit x = false := Binary32Real.signBit_of_pos x hpos
  have hxr : toReal x = units x / 2 ^ 149 := toReal_of_signBit x hs
  have hxP : lt x 0x42AE0001 = false := by
    have : mag 0x42AE0000 < mag x := by
      apply units_lt_iff.1
      have : (units (0x42AE0000 : BitVec 32) : ℝ) / 2 ^ 149 < units x / 2 ^ 149 := by
        rw [← toReal_of_signBit _ (by decide), ← hxr, v87]; exact h87
      exact_mod_cast (div_lt_div_iff_of_pos_right (by positivity)).1 this
    have : units (0x42AE0001 : BitVec 32) ≤ units x := units_le_iff.2 (by rw [mag_P]; rw [mag_87] at this; omega)
    cases h : lt x 0x42AE0001
    · rfl
    · exfalso
      have h' := (lt_iff hn (by decide)).1 h
      rw [hxr, toReal_of_signBit _ (by decide : signBit (0x42AE0001 : BitVec 32) = false),
        div_lt_div_iff_of_pos_right (by positivity)] at h'
      have : (units x : ℝ) < units (0x42AE0001 : BitVec 32) := h'
      have : units x < units (0x42AE0001 : BitVec 32) := by exact_mod_cast this
      omega
  have hle : toReal x ≤ 11629079 / 2 ^ 17 := by
    have h1 := (lt_iff hn (by decide)).1 hH
    rw [hxr, toReal_of_signBit _ (by decide : signBit (0x42B17218 : BitVec 32) = false),
      div_lt_div_iff_of_pos_right (by positivity)] at h1
    have h2 : units x < units (0x42B17218 : BitVec 32) := by exact_mod_cast h1
    have h3 : mag x ≤ mag 0x42B17217 := by
      have := units_lt_iff.1 h2
      rw [show mag 0x42B17218 = 0x42B17218 by decide] at this
      rw [show mag 0x42B17217 = 0x42B17217 by decide]; omega
    have h4 : (units x : ℝ) ≤ units (0x42B17217 : BitVec 32) := by exact_mod_cast units_le_iff.2 h3
    rw [hxr, ← vH1, toReal_of_signBit _ (by decide)]
    exact div_le_div_of_nonneg_right h4 (by positivity)
  have hLnx : lt 0x42CFF1B4 (nxVal rne x) = false := by
    cases h : lt 0x42CFF1B4 (nxVal rne x)
    · rfl
    · have := (lt_iff (by decide) hnn).1 h
      rw [hnv, vLm] at this; linarith
  have harg : argVal rne x = mul x 0x3F000000 := by
    unfold argVal; rw [rne_lt, lit_bits.1, hxP, if_neg Bool.false_ne_true, lit_bits.2.2.2.2.1]; rfl
  have hpick : ∀ e, pick rne x e = mul e e := fun e => by
    unfold pick
    rw [rne_lt, lit_bits.2.2.1, hLnx, if_neg Bool.false_ne_true, lit_bits.1, hxP,
      if_neg Bool.false_ne_true, lit_bits.2.1, hH, if_pos rfl]; rfl
  have habs : 87 < |toReal x| := by rw [abs_of_pos hpos]; exact h87
  have hsm : |toReal x| ≤ 13627828 / 2 ^ 17 := by rw [abs_of_pos hpos]; linarith
  obtain ⟨e, z, hz, rfl, hef, heb⟩ := square_branch x hx habs hsm harg hpick
  set A := Real.exp (toReal x / 2)
  have hA : 0 < A := Real.exp_pos _
  have hA1 : 1 ≤ A := Real.one_le_exp (by linarith)
  have hAA : A * A = Real.exp (toReal x) := exp_half_sq _
  rw [abs_le] at heb
  have hu0 := u_pos
  have hu1 : u < 1 / 1000 := u_lt
  have hepos : 0 < toReal e := by nlinarith
  -- Below the overflow threshold.
  have hT : |toReal e * toReal e| < overflowThreshold := by
    rw [abs_of_pos (by positivity)]
    have h1 : toReal e * toReal e ≤ (1 + 6 * u) ^ 2 * (A * A) := by nlinarith
    have h2 : A * A ≤ Real.exp (11629079 / 2 ^ 17) := by rw [hAA]; exact Real.exp_le_exp.2 hle
    have h3 := exp_below_H
    have : (1 + 6 * u) ^ 2 * (A * A) ≤ Real.exp (11629079 / 2 ^ 17) * (1 + 6 * u) ^ 2 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right h2 (by positivity)
    linarith
  obtain ⟨hzf, hr⟩ := mul_err e e hef hef hT
  have hnorm : 1 / 2 ^ 126 ≤ |toReal e * toReal e| := by
    rw [abs_of_pos (by positivity)]
    have h0 : 0 ≤ 1 - 6 * u := by linarith
    have h1 : 1 - 6 * u ≤ toReal e := by nlinarith [mul_le_mul_of_nonneg_right hA1 h0]
    have h2 := mul_self_le_mul_self h0 h1
    have : (1 / 2 ^ 126 : ℝ) ≤ (1 - 6 * u) * (1 - 6 * u) := by unfold u; norm_num
    linarith
  obtain ⟨δ, hδ, hzv⟩ := hr.rel hnorm
  refine ⟨mul e e, hz, hzf, ?_⟩
  rw [← hAA]
  have := square_err (toReal e) A (toReal (mul e e)) 0 hA (abs_le.2 ⟨by linarith, by linarith⟩) (by
    rw [hzv, show toReal e * toReal e * (1 + δ) - toReal e * toReal e = toReal e * toReal e * δ by ring,
      abs_mul, abs_of_pos (by positivity : 0 < toReal e * toReal e), add_zero, mul_comm u]
    exact mul_le_mul_of_nonneg_left hδ (by positivity))
  simpa using this

/-- **H8**: no finite `x` below `H` has `e^x ≥ T`, and every finite `x` from `H` up has `e^x > T`:
the `+∞` of `value_of_not_lt_H` is the correctly rounded value. -/
theorem overflow_boundary (x : BitVec 32) (hx : isFinite x = true) :
    (lt x 0x42B17218 = true → Real.exp (toReal x) < overflowThreshold) ∧
      (lt x 0x42B17218 = false → overflowThreshold < Real.exp (toReal x)) := by
  have hn := not_isNaN_of_isFinite hx
  constructor
  · intro hH
    rcases le_or_gt (toReal x) 0 with h0 | hpos
    · have : Real.exp (toReal x) ≤ 1 := Real.exp_le_one_iff.2 h0
      unfold overflowThreshold; linarith
    have hs : signBit x = false := Binary32Real.signBit_of_pos x hpos
    have hxr : toReal x = units x / 2 ^ 149 := toReal_of_signBit x hs
    have h1 := (lt_iff hn (by decide)).1 hH
    rw [hxr, toReal_of_signBit _ (by decide : signBit (0x42B17218 : BitVec 32) = false),
      div_lt_div_iff_of_pos_right (by positivity)] at h1
    have h2 : units x < units (0x42B17218 : BitVec 32) := by exact_mod_cast h1
    have h3 : mag x ≤ mag 0x42B17217 := by
      have := units_lt_iff.1 h2
      rw [show mag 0x42B17218 = 0x42B17218 by decide] at this
      rw [show mag 0x42B17217 = 0x42B17217 by decide]; omega
    have h4 : (units x : ℝ) ≤ units (0x42B17217 : BitVec 32) := by exact_mod_cast units_le_iff.2 h3
    have hle : toReal x ≤ 11629079 / 2 ^ 17 := by
      rw [hxr, ← vH1, toReal_of_signBit _ (by decide)]
      exact div_le_div_of_nonneg_right h4 (by positivity)
    have := exp_below_H
    have : Real.exp (toReal x) ≤ Real.exp (11629079 / 2 ^ 17) := Real.exp_le_exp.2 hle
    have h5 : Real.exp (11629079 / 2 ^ 17) ≤ Real.exp (11629079 / 2 ^ 17) * (1 + 6 * u) ^ 2 :=
      le_mul_of_one_le_right (Real.exp_pos _).le (by nlinarith [u_pos])
    linarith
  · intro hH
    apply exp_from_H
    rw [← vH]
    have : ¬ toReal x < toReal 0x42B17218 := fun h => by
      rw [(lt_iff hn (by decide)).2 h] at hH; exact Bool.noConfusion hH
    linarith

/-- **H9**: on `L ≤ x < -87` the program returns a finite, nonnegative value within
`13.0001u·e^x + 2^-150`. -/
theorem error_lower (x : BitVec 32) (hx : isFinite x = true) (hL : lt x 0xC2CFF1B4 = false)
    (h87 : toReal x < -87) :
    ∃ z, program.eval [.inr x] = some z ∧ isFinite z = true ∧ 0 ≤ toReal z ∧
      |toReal z - Real.exp (toReal x)| ≤ 13.0001 * u * Real.exp (toReal x) + 1 / 2 ^ 150 := by
  have hn := not_isNaN_of_isFinite hx
  obtain ⟨hnf, hnv⟩ := nx_exact hx
  have hnn := not_isNaN_of_isFinite hnf
  have hge : toReal 0xC2CFF1B4 ≤ toReal x := by
    by_contra hc
    rw [(lt_iff hn (by decide)).2 (lt_of_not_ge hc)] at hL; exact Bool.noConfusion hL
  rw [vL] at hge
  have hnpos : 0 < toReal (nxVal rne x) := by rw [hnv]; linarith
  have hns : signBit (nxVal rne x) = false := Binary32Real.signBit_of_pos _ hnpos
  have hLnx : lt 0x42CFF1B4 (nxVal rne x) = false := by
    cases h : lt 0x42CFF1B4 (nxVal rne x)
    · rfl
    · have := (lt_iff (by decide) hnn).1 h
      rw [hnv, vLm] at this; linarith
  have hxP : lt x 0x42AE0001 = true := (lt_iff hn (by decide)).2 (by rw [vP]; linarith)
  have hnxP : lt (nxVal rne x) 0x42AE0001 = false := by
    cases h : lt (nxVal rne x) 0x42AE0001
    · rfl
    · exfalso
      have h1 := (lt_iff hnn (by decide)).1 h
      have hr := toReal_of_signBit _ hns
      rw [hr, toReal_of_signBit _ (by decide : signBit (0x42AE0001 : BitVec 32) = false),
        div_lt_div_iff_of_pos_right (by positivity)] at h1
      have h2 : units (nxVal rne x) < units (0x42AE0001 : BitVec 32) := by exact_mod_cast h1
      have h3 := units_lt_iff.1 h2
      rw [mag_P] at h3
      have h4 : units (nxVal rne x) ≤ units (0x42AE0000 : BitVec 32) :=
        units_le_iff.2 (by rw [mag_87]; omega)
      have h5 : toReal (nxVal rne x) ≤ 87 := by
        rw [hr, ← v87, toReal_of_signBit _ (by decide)]
        exact div_le_div_of_nonneg_right (by exact_mod_cast h4) (by positivity)
      rw [hnv] at h5; linarith
  have harg : argVal rne x = mul x 0x3F000000 := by
    unfold argVal
    rw [rne_lt, lit_bits.1, hxP, if_pos rfl, hnxP, if_neg Bool.false_ne_true, lit_bits.2.2.2.2.1]; rfl
  have hpick : ∀ e, pick rne x e = mul e e := fun e => by
    unfold pick
    rw [rne_lt, lit_bits.2.2.1, hLnx, if_neg Bool.false_ne_true, lit_bits.1, hxP, if_pos rfl,
      hnxP, if_neg Bool.false_ne_true]; rfl
  have hneg : toReal x < 0 := by linarith
  have habs : 87 < |toReal x| := by rw [abs_of_neg hneg]; linarith
  have hsm : |toReal x| ≤ 13627828 / 2 ^ 17 := by rw [abs_of_neg hneg]; linarith
  obtain ⟨e, z, hz, rfl, hef, heb⟩ := square_branch x hx habs hsm harg hpick
  set A := Real.exp (toReal x / 2)
  have hA : 0 < A := Real.exp_pos _
  have hA1 : A ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hAA : A * A = Real.exp (toReal x) := exp_half_sq _
  rw [abs_le] at heb
  have hu0 := u_pos
  have hu1 : u < 1 / 1000 := u_lt
  have hT : |toReal e * toReal e| < overflowThreshold := by
    have : |toReal e| ≤ 2 := by rw [abs_le]; constructor <;> nlinarith
    rw [abs_mul]
    have : |toReal e| * |toReal e| ≤ 4 := by nlinarith [abs_nonneg (toReal e)]
    exact lt_of_le_of_lt this (by unfold overflowThreshold; norm_num)
  obtain ⟨hzf, hr⟩ := mul_err e e hef hef hT
  refine ⟨mul e e, hz, hzf, mul_self_nonneg' hef, ?_⟩
  rw [← hAA]
  apply square_err (toReal e) A _ _ hA (abs_le.2 ⟨by linarith, by linarith⟩)
  have := hr.abs_sub_le
  rwa [abs_of_nonneg (mul_self_nonneg (toReal e))] at this

/-- **H9**: below `L`, `e^x < 2^-150 < e^L`, so the `+0` of `value_of_lt_nx` is the correctly
rounded value, within `e^L`; and every finite `x < L` takes that branch. -/
theorem flush (x : BitVec 32) (hx : isFinite x = true) (hL : lt x 0xC2CFF1B4 = true) :
    program.eval [.inr x] = some 0x00000000 ∧ Real.exp (toReal x) < 1 / 2 ^ 150 ∧
      1 / 2 ^ 150 < Real.exp (toReal 0xC2CFF1B4) := by
  have hn := not_isNaN_of_isFinite hx
  obtain ⟨hnf, hnv⟩ := nx_exact hx
  have hnn := not_isNaN_of_isFinite hnf
  have hlt := (lt_iff hn (by decide)).1 hL
  rw [vL] at hlt
  refine ⟨?_, ?_, by rw [vL]; exact exp_at_L⟩
  · rw [program_eval]
    apply value_of_lt_nx
    right
    exact ⟨hx, (lt_iff (by decide) hnn).2 (by rw [hnv, vLm]; linarith)⟩
  · apply exp_below_L
    have hneg : toReal x < 0 := by linarith
    have hs : signBit x = true := by
      cases h : signBit x
      · have := toReal_of_signBit x h
        have : (0 : ℝ) ≤ toReal x := by rw [this]; positivity
        linarith
      · rfl
    have hxr : toReal x = -(units x / 2 ^ 149) := by rw [toReal_eq, hs]; simp [sgn]
    rw [hxr] at hlt ⊢
    have h1 : (units (0x42CFF1B4 : BitVec 32) : ℝ) < units x := by
      have : (13627828 / 2 ^ 17 : ℝ) < units x / 2 ^ 149 := by linarith
      rw [← vLm, toReal_of_signBit _ (by decide), div_lt_div_iff_of_pos_right (by positivity)] at this
      exact this
    have h2 : units (0x42CFF1B4 : BitVec 32) < units x := by exact_mod_cast h1
    have h3 := units_lt_iff.1 h2
    rw [show mag 0x42CFF1B4 = 0x42CFF1B4 by decide] at h3
    have h4 : units (0x42CFF1B5 : BitVec 32) ≤ units x :=
      units_le_iff.2 (by rw [show mag 0x42CFF1B5 = 0x42CFF1B5 by decide]; omega)
    have h5 : (13627829 / 2 ^ 17 : ℝ) ≤ units x / 2 ^ 149 := by
      have := toReal_bits (0x42CFF1B5 : BitVec 32) (13627829 * 2 ^ 132) (by decide)
        (by decide +kernel)
      have hv : (units (0x42CFF1B5 : BitVec 32) : ℝ) / 2 ^ 149 = 13627829 / 2 ^ 17 := by
        rw [← toReal_of_signBit _ (by decide), this]; norm_num
      rw [← hv]
      exact div_le_div_of_nonneg_right (by exact_mod_cast h4) (by positivity)
    linarith

/-! ## Control 2, the real half -/

/-- Control 2: with `H` one ulp lower, `0x42B17217`, which is in the domain of H8
(`87 < x`, `x < H`), gives `+∞` although `e^x < T`: H8 fails for the mutant. -/
theorem hLow_refuted : 87 < toReal 0x42B17217 ∧ lt 0x42B17217 0x42B17218 = true ∧
    Real.exp (toReal 0x42B17217) < overflowThreshold ∧
    ¬ ∃ z, Mutants.hLow.eval [.inr 0x42B17217] = some z ∧ isFinite z = true := by
  refine ⟨by rw [vH1]; norm_num, by decide, ?_, ?_⟩
  · rw [vH1]
    have := exp_below_H
    have h5 : Real.exp (11629079 / 2 ^ 17) ≤ Real.exp (11629079 / 2 ^ 17) * (1 + 6 * u) ^ 2 :=
      le_mul_of_one_le_right (Real.exp_pos _).le (by nlinarith [u_pos])
    linarith
  · rintro ⟨z, hz, hf⟩
    rw [Mutants.hLow_inf] at hz
    cases hz
    exact absurd hf (by decide)

end ExpTotal.Bound
