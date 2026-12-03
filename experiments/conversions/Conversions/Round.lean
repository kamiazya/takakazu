import Evidentc.Target.Binary32

/-!
# Rounding a natural number of units to binary32

`Evidentc.Binary32.roundMag p 1` rounds `p` units of `2^-149` to the magnitude bits of the
nearest binary32 value, ties to even. This module proves, in `ℕ` and with Lean core only, what
those bits are for `2^23 ≤ p < 2^276` (every value from the smallest normal binade up to the
overflow threshold): the bits are `s * 2^23 + m` with `2^23 ≤ m ≤ 2^24` and
`s = log2 p - 23`, their value is `m * 2^s` units (`units_ofNat_mag`), within half a unit in the
last place `2^s` of `p` (`roundMag_one`), and equal to `p` exactly when `2^s` divides `p`.

`magDir up p` is the same rounding with the neighbour of an inexact result chosen by a function
`up` of the quotient, the remainder and the spacing (`true`: the upper neighbour). Every choice
is within one unit in the last place, and every choice is exact where `p` is representable
(`magDir_spec`): this is the rounding that WGSL allows for a conversion to `f32` (WGSL § 15.7.6:
either neighbour, and different instances of a conversion may choose differently).
Round to nearest, ties to even is one of the choices (`roundMag_eq_magDir`, with `rneUp`);
rounding toward zero (`towardZeroUp`) and to nearest with ties away from zero (`tiesAwayUp`) are
two others, used as negative controls in `Conversions.Examples`.

Searched before writing (AGENTS.md): Lean core v4.19.0 has the characterisation of `Nat.log2`
(`Nat.le_log2`, `Nat.log2_lt`, `Nat.log2_self_le`, `Nat.lt_log2_self`) and nothing about binary32
encodings; `experiments/binary32-real` proves the decoding of `s * 2^23 + m` and the relative
error of `ofRat` over `ℝ` with mathlib (`Binary32Real.signed_spec`, `Binary32Real.ofRat_rel`),
which this package does not depend on. The statements here are in `ℕ`, so no mathlib is needed.
-/

set_option exponentiation.threshold 512

namespace Conversions

open Evidentc.Binary32

/-- The bits `s * 2^23 + m`, with `2^23 ≤ m ≤ 2^24` and `s ≤ 252`, are a finite value of
`m * 2^s` units (biased exponent `s + 1`, or `s + 2` with a zero significand when `m = 2^24`). -/
theorem units_ofNat_mag (s m : Nat) (hm1 : 2 ^ 23 ≤ m) (hm2 : m ≤ 2 ^ 24) (hs : s ≤ 252) :
    units (BitVec.ofNat 32 (s * 2 ^ 23 + m)) = m * 2 ^ s := by
  have ht : (BitVec.ofNat 32 (s * 2 ^ 23 + m)).toNat = s * 2 ^ 23 + m := by
    rw [BitVec.toNat_ofNat]; omega
  unfold units expField fracField
  rw [ht]
  by_cases hm : m < 2 ^ 24
  · rw [if_neg (by omega), show (s * 2 ^ 23 + m) / 2 ^ 23 % 2 ^ 8 - 1 = s by omega,
      show (s * 2 ^ 23 + m) % 2 ^ 23 = m - 2 ^ 23 by omega,
      show 2 ^ 23 + (m - 2 ^ 23) = m by omega]
  · have hm' : m = 2 ^ 24 := by omega
    subst hm'
    rw [if_neg (by omega), show (s * 2 ^ 23 + 2 ^ 24) / 2 ^ 23 % 2 ^ 8 - 1 = s + 1 by omega,
      show (s * 2 ^ 23 + 2 ^ 24) % 2 ^ 23 = 0 by omega, Nat.add_zero,
      show 2 ^ (s + 1) = 2 ^ s * 2 from Nat.pow_succ 2 s, Nat.mul_comm (2 ^ s) 2, ← Nat.mul_assoc]

/-- The bits `s * 2^23 + m` of `units_ofNat_mag` are finite. -/
theorem mag_lt_infMag (s m : Nat) (hm2 : m ≤ 2 ^ 24) (hs : s ≤ 252) :
    s * 2 ^ 23 + m < infMag := by
  unfold infMag; omega

/-- `signed neg b`, for magnitude bits `b < 2^31`, has the units of `b` and the sign `neg`. -/
theorem units_signed (neg : Bool) (b : Nat) (hb : b < 2 ^ 31) :
    units (signed neg b) = units (BitVec.ofNat 32 b) ∧ signBit (signed neg b) = neg := by
  have h1 : (BitVec.ofNat 32 b).toNat = b := by rw [BitVec.toNat_ofNat]; omega
  have h2 : (signed neg b).toNat = if neg then 2 ^ 31 + b else b := by
    unfold signed; rw [BitVec.toNat_ofNat]; split <;> omega
  have hE : expField (signed neg b) = expField (BitVec.ofNat 32 b) := by
    unfold expField; rw [h1, h2]; split <;> omega
  have hF : fracField (signed neg b) = fracField (BitVec.ofNat 32 b) := by
    unfold fracField; rw [h1, h2]; split <;> omega
  constructor
  · unfold units; rw [hE, hF]
  · unfold signBit; rw [h2]; cases neg <;> simp <;> omega

/-- `signed neg b` is finite for magnitude bits below `infMag`. -/
theorem isFinite_signed (neg : Bool) (b : Nat) (hb : b < infMag) :
    isFinite (signed neg b) = true := by
  unfold infMag at hb
  have h2 : (signed neg b).toNat = if neg then 2 ^ 31 + b else b := by
    unfold signed; rw [BitVec.toNat_ofNat]; split <;> omega
  unfold isFinite expField
  rw [h2]
  simp only [bne_iff_ne, ne_eq]
  split <;> omega

/-- The binade of `p`: `2^s * 2^23 ≤ p < 2^s * 2^24` with `s = log2 p - 23`, for `2^23 ≤ p`. -/
theorem binade (p : Nat) (hlo : 2 ^ 23 ≤ p) :
    2 ^ (p.log2 - 23) * 2 ^ 23 ≤ p ∧ p < 2 ^ (p.log2 - 23) * 2 ^ 24 := by
  have hp0 : p ≠ 0 := by omega
  have hL : 23 ≤ p.log2 := (Nat.le_log2 hp0).2 hlo
  have h1 : 2 ^ (p.log2 - 23) * 2 ^ 23 = 2 ^ p.log2 := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hL]
  have h2 : 2 ^ (p.log2 - 23) * 2 ^ 24 = 2 ^ (p.log2 + 1) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [h1, h2]
  exact ⟨Nat.log2_self_le hp0, Nat.lt_log2_self⟩

/-- **Round to nearest, ties to even, of `p` units** (`2^23 ≤ p < 2^276`): `roundMag p 1` is
the bits `s * 2^23 + m` of `m * 2^s` units, with `s = log2 p - 23` and `2^23 ≤ m ≤ 2^24`; this
value is within half a unit in the last place, `2^s / 2`, of `p`, and equal to `p` exactly
when `2^s` divides `p`. -/
theorem roundMag_one (p : Nat) (hlo : 2 ^ 23 ≤ p) (hhi : p < 2 ^ 276) :
    ∃ m, roundMag p 1 = (p.log2 - 23) * 2 ^ 23 + m ∧ 2 ^ 23 ≤ m ∧ m ≤ 2 ^ 24 ∧
      p.log2 - 23 ≤ 252 ∧
      2 * (m * 2 ^ (p.log2 - 23)) ≤ 2 * p + 2 ^ (p.log2 - 23) ∧
      2 * p ≤ 2 * (m * 2 ^ (p.log2 - 23)) + 2 ^ (p.log2 - 23) ∧
      (m * 2 ^ (p.log2 - 23) = p ↔ p % 2 ^ (p.log2 - 23) = 0) := by
  have hp0 : p ≠ 0 := by omega
  have hL2 : p.log2 < 276 := (Nat.log2_lt hp0).2 hhi
  obtain ⟨hb1, hb2⟩ := binade p hlo
  have hround : roundMag p 1 = min ((p.log2 - 23) * 2 ^ 23 +
      (if 2 ^ (p.log2 - 23) < 2 * (p % 2 ^ (p.log2 - 23)) ∨
          (2 * (p % 2 ^ (p.log2 - 23)) = 2 ^ (p.log2 - 23) ∧ p / 2 ^ (p.log2 - 23) % 2 = 1)
        then p / 2 ^ (p.log2 - 23) + 1 else p / 2 ^ (p.log2 - 23))) infMag := by
    simp only [roundMag, Nat.div_one, log2_eq, Nat.one_mul]
  rw [hround]
  generalize hs : p.log2 - 23 = s at hb1 hb2 ⊢
  have hs252 : s ≤ 252 := by omega
  have hd : 0 < 2 ^ s := Nat.pow_pos (by decide)
  have hq1 : 2 ^ 23 ≤ p / 2 ^ s := (Nat.le_div_iff_mul_le hd).2 (by rw [Nat.mul_comm]; exact hb1)
  have hq2 : p / 2 ^ s < 2 ^ 24 := (Nat.div_lt_iff_lt_mul hd).2 (by rw [Nat.mul_comm]; exact hb2)
  have hdm := Nat.div_add_mod p (2 ^ s)
  have hr := Nat.mod_lt p hd
  by_cases hc : 2 ^ s < 2 * (p % 2 ^ s) ∨ (2 * (p % 2 ^ s) = 2 ^ s ∧ p / 2 ^ s % 2 = 1)
  · rw [if_pos hc, Nat.min_eq_left (Nat.le_of_lt (mag_lt_infMag s _ (by omega) hs252))]
    have hm : (p / 2 ^ s + 1) * 2 ^ s = 2 ^ s * (p / 2 ^ s) + 2 ^ s := by
      rw [Nat.succ_mul, Nat.mul_comm]
    refine ⟨p / 2 ^ s + 1, rfl, by omega, by omega, hs252, ?_, ?_, ?_⟩ <;> rw [hm] <;> omega
  · rw [if_neg hc, Nat.min_eq_left (Nat.le_of_lt (mag_lt_infMag s _ (by omega) hs252))]
    have hm : p / 2 ^ s * 2 ^ s = 2 ^ s * (p / 2 ^ s) := Nat.mul_comm _ _
    refine ⟨p / 2 ^ s, rfl, hq1, by omega, hs252, ?_, ?_, ?_⟩ <;> rw [hm] <;> omega

/-- The magnitude bits of `p` units rounded to the lower (`up` false) or the upper (`up` true)
neighbour, multiples of `2^s` with `s = log2 p - 23`; `up` is consulted only when `p` is not such a
multiple, with the quotient, the remainder and `2^s`. No overflow to infinity: this is used for
`p < 2^276` only (`magDir_spec`). -/
def magDir (up : Nat → Nat → Nat → Bool) (p : Nat) : Nat :=
  let s := log2 p - 23
  let d := 2 ^ s
  s * 2 ^ 23 + (if p % d != 0 && up (p / d) (p % d) d then p / d + 1 else p / d)

/-- Round to nearest, ties to even, as a choice of neighbour (the test of `roundMag`). -/
def rneUp (q r d : Nat) : Bool := decide (d < 2 * r ∨ (2 * r = d ∧ q % 2 = 1))

/-- Round toward zero: always the lower neighbour of a magnitude. -/
def towardZeroUp (_ _ _ : Nat) : Bool := false

/-- Round to nearest, ties away from zero. -/
def tiesAwayUp (_ r d : Nat) : Bool := decide (d ≤ 2 * r)

/-- **Every choice of neighbour** (`2^23 ≤ p < 2^276`): `magDir up p` is the bits of `m * 2^s`
units, `s = log2 p - 23`, `2^23 ≤ m ≤ 2^24`, within one unit in the last place `2^s` of `p` (not
equal to it: strictly within), and equal to `p` exactly when `2^s` divides `p`, whatever `up`
is. -/
theorem magDir_spec (up : Nat → Nat → Nat → Bool) (p : Nat) (hlo : 2 ^ 23 ≤ p)
    (hhi : p < 2 ^ 276) :
    ∃ m, magDir up p = (p.log2 - 23) * 2 ^ 23 + m ∧ 2 ^ 23 ≤ m ∧ m ≤ 2 ^ 24 ∧
      p.log2 - 23 ≤ 252 ∧
      m * 2 ^ (p.log2 - 23) < p + 2 ^ (p.log2 - 23) ∧
      p < m * 2 ^ (p.log2 - 23) + 2 ^ (p.log2 - 23) ∧
      (m * 2 ^ (p.log2 - 23) = p ↔ p % 2 ^ (p.log2 - 23) = 0) := by
  have hp0 : p ≠ 0 := by omega
  have hL2 : p.log2 < 276 := (Nat.log2_lt hp0).2 hhi
  obtain ⟨hb1, hb2⟩ := binade p hlo
  have hdir : magDir up p = (p.log2 - 23) * 2 ^ 23 +
      (if p % 2 ^ (p.log2 - 23) != 0 &&
          up (p / 2 ^ (p.log2 - 23)) (p % 2 ^ (p.log2 - 23)) (2 ^ (p.log2 - 23))
        then p / 2 ^ (p.log2 - 23) + 1 else p / 2 ^ (p.log2 - 23)) := by
    simp only [magDir, log2_eq]
  rw [hdir]
  generalize hs : p.log2 - 23 = s at hb1 hb2 ⊢
  have hs252 : s ≤ 252 := by omega
  have hd : 0 < 2 ^ s := Nat.pow_pos (by decide)
  have hq1 : 2 ^ 23 ≤ p / 2 ^ s := (Nat.le_div_iff_mul_le hd).2 (by rw [Nat.mul_comm]; exact hb1)
  have hq2 : p / 2 ^ s < 2 ^ 24 := (Nat.div_lt_iff_lt_mul hd).2 (by rw [Nat.mul_comm]; exact hb2)
  have hdm := Nat.div_add_mod p (2 ^ s)
  have hr := Nat.mod_lt p hd
  by_cases hc : (p % 2 ^ s != 0 && up (p / 2 ^ s) (p % 2 ^ s) (2 ^ s)) = true
  · rw [if_pos hc]
    have hnz : p % 2 ^ s ≠ 0 := by
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc; exact hc.1
    have hm : (p / 2 ^ s + 1) * 2 ^ s = 2 ^ s * (p / 2 ^ s) + 2 ^ s := by
      rw [Nat.succ_mul, Nat.mul_comm]
    refine ⟨p / 2 ^ s + 1, rfl, by omega, by omega, hs252, ?_, ?_, ?_⟩ <;> rw [hm] <;> omega
  · rw [if_neg hc]
    have hm : p / 2 ^ s * 2 ^ s = 2 ^ s * (p / 2 ^ s) := Nat.mul_comm _ _
    refine ⟨p / 2 ^ s, rfl, hq1, by omega, hs252, ?_, ?_, ?_⟩ <;> rw [hm] <;> omega

/-- Round to nearest, ties to even, is the choice `rneUp`: `roundMag p 1 = magDir rneUp p` on
`2^23 ≤ p < 2^276`. -/
theorem roundMag_eq_magDir (p : Nat) (hlo : 2 ^ 23 ≤ p) (hhi : p < 2 ^ 276) :
    roundMag p 1 = magDir rneUp p := by
  have hp0 : p ≠ 0 := by omega
  have hL2 : p.log2 < 276 := (Nat.log2_lt hp0).2 hhi
  obtain ⟨hb1, hb2⟩ := binade p hlo
  simp only [roundMag, magDir, rneUp, Nat.div_one, log2_eq, Nat.one_mul]
  generalize hs : p.log2 - 23 = s at hb1 hb2 ⊢
  have hs252 : s ≤ 252 := by omega
  have hd : 0 < 2 ^ s := Nat.pow_pos (by decide)
  have hq2 : p / 2 ^ s < 2 ^ 24 := (Nat.div_lt_iff_lt_mul hd).2 (by rw [Nat.mul_comm]; exact hb2)
  have hr := Nat.mod_lt p hd
  have hc : (2 ^ s < 2 * (p % 2 ^ s) ∨ 2 * (p % 2 ^ s) = 2 ^ s ∧ p / 2 ^ s % 2 = 1) ↔
      (p % 2 ^ s != 0 && decide (2 ^ s < 2 * (p % 2 ^ s) ∨
        2 * (p % 2 ^ s) = 2 ^ s ∧ p / 2 ^ s % 2 = 1)) = true := by
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
    constructor
    · intro h; exact ⟨by omega, h⟩
    · exact fun h => h.2
  by_cases h : 2 ^ s < 2 * (p % 2 ^ s) ∨ 2 * (p % 2 ^ s) = 2 ^ s ∧ p / 2 ^ s % 2 = 1
  · rw [if_pos h, if_pos (hc.1 h)]
    exact Nat.min_eq_left (Nat.le_of_lt (mag_lt_infMag s _ (by omega) hs252))
  · rw [if_neg h, if_neg (fun h' => h (hc.2 h'))]
    exact Nat.min_eq_left (Nat.le_of_lt (mag_lt_infMag s _ (by omega) hs252))

end Conversions
