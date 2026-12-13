import Conversions.Round
import Conversions.Kinds

/-!
# Integers to binary32

A binary32 value is read as its signed number of units of `2^-149`
(`Evidentc.Binary32.signedUnits`), and an integer `n` as `n * 2^149` units.

* `u32` to `f32` is `Evidentc.Binary32.ofU32` (round to nearest, ties to even: Rust's `as`);
  `i32` to `f32` is `ofI32` below, the magnitude rounded the same way with the sign of the
  integer (`+0` for `0`).
* Both are rounded with a relative error of at most `2^-24` (`ofU32_rounded`, `ofI32_rounded`)
  and at most half a unit in the last place, `2^(log2 |n| - 24)` (`ofU32_spec`, `ofI32_spec`).
* They are exact exactly when the integer's significant bits fit in 24 bits:
  `|n| % 2^(log2 |n| - 23) = 0`, which is `FitsIn24 |n|`, `|n| = m * 2^e` for some `m < 2^24`
  (`fitsIn24_iff`). Every integer with `|n| ≤ 2^24` is one (`fitsIn24_of_le`); `2^24 + 1` is the
  smallest positive one that is not.
* WGSL lets an inexact conversion take either neighbour (§ 15.7.6). `wgslOfU32 up` is the
  conversion with the choice `up`; for every choice it is within one unit in the last place, and
  exact on the same integers (`wgslOfU32_spec`), and `ofU32` is one of the choices
  (`ofU32_eq_wgsl`).
-/

set_option exponentiation.threshold 512

namespace Conversions

open Evidentc.Binary32

/-- `log2 (a * 2^k) = log2 a + k` for `a ≠ 0`. -/
theorem log2_mul_pow (a k : Nat) (ha : a ≠ 0) : (a * 2 ^ k).log2 = a.log2 + k := by
  have hp : a * 2 ^ k ≠ 0 := Nat.mul_ne_zero ha (Nat.pos_iff_ne_zero.1 (Nat.pow_pos (by decide)))
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    apply (Nat.log2_lt hp).2
    rw [Nat.succ_eq_add_one, show a.log2 + k + 1 = (a.log2 + 1) + k by omega, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (Nat.pow_pos (by decide))
  · apply (Nat.le_log2 hp).2
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.log2_self_le ha)

/-- `a * 2^k` is divisible by `2^(log2 (a * 2^k) - 23)` exactly when `a` is divisible by
`2^(log2 a - 23)`, for `k ≥ 23`. -/
theorem mod_scaled_iff (a k : Nat) (ha : a ≠ 0) (hk : 23 ≤ k) :
    a * 2 ^ k % 2 ^ ((a * 2 ^ k).log2 - 23) = 0 ↔ a % 2 ^ (a.log2 - 23) = 0 := by
  rw [log2_mul_pow a k ha]
  by_cases hL : 23 ≤ a.log2
  · rw [show a.log2 + k - 23 = (a.log2 - 23) + k by omega, Nat.pow_add,
      Nat.mul_mod_mul_right, Nat.mul_eq_zero]
    have : 2 ^ k ≠ 0 := Nat.pos_iff_ne_zero.1 (Nat.pow_pos (by decide))
    simp [this]
  · rw [show a.log2 - 23 = 0 by omega, Nat.pow_zero, Nat.mod_one]
    simp only [iff_true]
    apply Nat.mod_eq_zero_of_dvd
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (Nat.dvd_mul_left _ _)

/-- **Rounding `a * 2^k` units to binary32** (`1 ≤ a`, `23 ≤ k`, `a * 2^k < 2^276`), round to
nearest, ties to even, with the sign `neg`: the result `x` is finite with that sign, its units
`u` are within half a unit in the last place `2^(log2 a + k - 23)` of `a * 2^k` and within the
relative error `2^-24`, and `u = a * 2^k` exactly when `a % 2^(log2 a - 23) = 0`. -/
theorem ofRat_scaled (neg : Bool) (a k : Nat) (ha : 0 < a) (hk : 23 ≤ k)
    (hhi : a * 2 ^ k < 2 ^ 276) :
    isFinite (ofRat neg (a * 2 ^ k) 1) = true ∧ signBit (ofRat neg (a * 2 ^ k) 1) = neg ∧
      2 * units (ofRat neg (a * 2 ^ k) 1) ≤ 2 * (a * 2 ^ k) + 2 ^ (a.log2 + k - 23) ∧
      2 * (a * 2 ^ k) ≤ 2 * units (ofRat neg (a * 2 ^ k) 1) + 2 ^ (a.log2 + k - 23) ∧
      2 ^ 24 * ((units (ofRat neg (a * 2 ^ k) 1) : Int) - (a * 2 ^ k : Nat)).natAbs ≤ a * 2 ^ k ∧
      (units (ofRat neg (a * 2 ^ k) 1) = a * 2 ^ k ↔ a % 2 ^ (a.log2 - 23) = 0) := by
  have ha0 : a ≠ 0 := by omega
  have hlo : 2 ^ 23 ≤ a * 2 ^ k :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) hk) (Nat.le_mul_of_pos_left _ ha)
  obtain ⟨m, hr, hm1, hm2, hs, hb1, hb2, hex⟩ := roundMag_one (a * 2 ^ k) hlo hhi
  obtain ⟨hbin, _⟩ := binade (a * 2 ^ k) hlo
  have hlt := mag_lt_infMag _ m hm2 hs
  have hb31 : (a * 2 ^ k).log2 - 23 = a.log2 + k - 23 := by rw [log2_mul_pow a k ha0]
  have hx : ofRat neg (a * 2 ^ k) 1 = signed neg (((a * 2 ^ k).log2 - 23) * 2 ^ 23 + m) := by
    rw [ofRat, hr]
  obtain ⟨hu, hsg⟩ := units_signed neg (((a * 2 ^ k).log2 - 23) * 2 ^ 23 + m)
    (by unfold infMag at hlt; omega)
  rw [units_ofNat_mag _ m hm1 hm2 hs] at hu
  rw [hx, hu]
  refine ⟨isFinite_signed _ _ hlt, hsg, ?_, ?_, ?_, ?_⟩
  · rw [← hb31]; exact hb1
  · rw [← hb31]; exact hb2
  · generalize 2 ^ ((a * 2 ^ k).log2 - 23) = D at hb1 hb2 hbin
    generalize m * D = u at hb1 hb2
    omega
  · rw [hex]; exact mod_scaled_iff a k ha0 (by omega)

/-! ## Representable integers -/

/-- The significant bits of `a` fit in 24 bits: `a = m * 2^e` with `m < 2^24`. -/
def FitsIn24 (a : Nat) : Prop := ∃ m e, m < 2 ^ 24 ∧ a = m * 2 ^ e

/-- `FitsIn24 a` is the test of the theorems above: `a % 2^(log2 a - 23) = 0`. -/
theorem fitsIn24_iff (a : Nat) : FitsIn24 a ↔ a % 2 ^ (a.log2 - 23) = 0 := by
  constructor
  · rintro ⟨m, e, hm, rfl⟩
    by_cases hm0 : m = 0
    · subst hm0; simp
    have hL : m.log2 < 24 := (Nat.log2_lt hm0).2 hm
    rw [log2_mul_pow m e hm0]
    apply Nat.mod_eq_zero_of_dvd
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (Nat.dvd_mul_left _ _)
  · intro h
    refine ⟨a / 2 ^ (a.log2 - 23), a.log2 - 23, ?_, ?_⟩
    · by_cases ha : a = 0
      · subst ha; simp
      apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).2
      rw [← Nat.pow_add]
      exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega))
    · have := Nat.div_add_mod a (2 ^ (a.log2 - 23))
      rw [h, Nat.add_zero] at this
      rw [Nat.mul_comm]; exact this.symm

/-- Every `a ≤ 2^24` fits in 24 bits. -/
theorem fitsIn24_of_le (a : Nat) (h : a ≤ 2 ^ 24) : FitsIn24 a := by
  by_cases h' : a = 2 ^ 24
  · exact ⟨2 ^ 23, 1, by decide, by rw [h']⟩
  · exact ⟨a, 0, by omega, by simp⟩

/-! ## `u32` to `f32` -/

/-- The value of `ofU32 n` (Rust's `n as f32`), for `n ≠ 0`: finite, positive, within half a unit
in the last place (`2^(log2 n + 126)` units is one unit in the last place) and the relative error
`2^-24` of `n * 2^149` units, and equal to it exactly when `n` fits in 24 bits. `ofU32 0` is `+0`
(`ofU32_zero`). -/
theorem ofU32_spec (n : BitVec 32) (hn : n.toNat ≠ 0) :
    isFinite (ofU32 n) = true ∧ signBit (ofU32 n) = false ∧
      2 * ((units (ofU32 n) : Int) - (n.toNat * 2 ^ 149 : Nat)).natAbs ≤
        2 ^ (n.toNat.log2 + 126) ∧
      2 ^ 24 * ((units (ofU32 n) : Int) - (n.toNat * 2 ^ 149 : Nat)).natAbs ≤ n.toNat * 2 ^ 149 ∧
      (units (ofU32 n) = n.toNat * 2 ^ 149 ↔ FitsIn24 n.toNat) := by
  have hlt := n.isLt
  have hhi : n.toNat * 2 ^ 149 < 2 ^ 276 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos (by decide))) (by decide)
  obtain ⟨hf, hs, h1, h2, h3, h4⟩ := ofRat_scaled false n.toNat 149 (by omega) (by decide) hhi
  have he : n.toNat.log2 + 149 - 23 = n.toNat.log2 + 126 := by omega
  rw [he] at h1 h2
  have hdef : ofU32 n = ofRat false (n.toNat * 2 ^ 149) 1 := rfl
  rw [hdef]
  refine ⟨hf, hs, by omega, h3, ?_⟩
  rw [fitsIn24_iff]; exact h4

theorem ofU32_zero : ofU32 0 = 0x00000000 := by decide +kernel

/-- **`u32` to `f32` is rounded** with the relative error `2^-24`, in units of `2^-149`. -/
theorem ofU32_rounded :
    IsRounded (fun _ : BitVec 32 => True) (fun n => ((n.toNat * 2 ^ 149 : Nat) : Int))
      signedUnits (fun n => n.toNat * 2 ^ 149 / 2 ^ 24) ofU32 := by
  intro n _
  by_cases hn : n.toNat = 0
  · have : n = 0 := BitVec.eq_of_toNat_eq (by rw [hn]; rfl)
    subst this; decide +kernel
  · obtain ⟨_, hs, _, h, _⟩ := ofU32_spec n hn
    simp only [signedUnits, hs, Bool.false_eq_true, if_false]
    exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).2 (by rw [Nat.mul_comm]; exact h)

/-- **`u32` to `f32` is exact on the integers that fit in 24 bits**, among them every `n ≤ 2^24`. -/
theorem ofU32_exact_iff (n : BitVec 32) :
    signedUnits (ofU32 n) = ((n.toNat * 2 ^ 149 : Nat) : Int) ↔ FitsIn24 n.toNat := by
  by_cases hn : n.toNat = 0
  · have : n = 0 := BitVec.eq_of_toNat_eq (by rw [hn]; rfl)
    subst this
    exact ⟨fun _ => ⟨0, 0, by decide, by decide⟩, fun _ => by decide +kernel⟩
  · obtain ⟨_, hs, _, _, h⟩ := ofU32_spec n hn
    simp only [signedUnits, hs, Bool.false_eq_true, if_false, Int.ofNat_inj]
    exact h

/-! ## `i32` to `f32` -/

/-- `i32` to `f32`, round to nearest, ties to even (Rust's `n as f32`): the magnitude rounded with
the sign of the integer; `0` gives `+0`. -/
def ofI32 (w : BitVec 32) : BitVec 32 :=
  ofRat (decide (w.toInt < 0)) (w.toInt.natAbs * 2 ^ 149) 1

/-- The value of `ofI32 w` for `w ≠ 0`: finite, with the sign of `w`, within half a unit in the
last place and the relative error `2^-24` of `w * 2^149` units, and equal to it exactly when
`|w|` fits in 24 bits. -/
theorem ofI32_spec (w : BitVec 32) (hw : w.toInt ≠ 0) :
    isFinite (ofI32 w) = true ∧ signBit (ofI32 w) = decide (w.toInt < 0) ∧
      2 * (signedUnits (ofI32 w) - w.toInt * 2 ^ 149).natAbs ≤ 2 ^ (w.toInt.natAbs.log2 + 126) ∧
      2 ^ 24 * (signedUnits (ofI32 w) - w.toInt * 2 ^ 149).natAbs ≤
        w.toInt.natAbs * 2 ^ 149 ∧
      (signedUnits (ofI32 w) = w.toInt * 2 ^ 149 ↔ FitsIn24 w.toInt.natAbs) := by
  have hlo := BitVec.le_toInt w
  have hhi := BitVec.toInt_lt (x := w)
  have ha : w.toInt.natAbs ≤ 2 ^ 31 := by omega
  have hbig : w.toInt.natAbs * 2 ^ 149 < 2 ^ 276 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ ha) (by decide)
  obtain ⟨hf, hs, h1, h2, h3, h4⟩ :=
    ofRat_scaled (decide (w.toInt < 0)) w.toInt.natAbs 149 (by omega) (by decide) hbig
  have he : w.toInt.natAbs.log2 + 149 - 23 = w.toInt.natAbs.log2 + 126 := by omega
  rw [he] at h1 h2
  have hdef : ofI32 w = ofRat (decide (w.toInt < 0)) (w.toInt.natAbs * 2 ^ 149) 1 := rfl
  have hsu : signedUnits (ofRat (decide (w.toInt < 0)) (w.toInt.natAbs * 2 ^ 149) 1) =
      if w.toInt < 0 then -(units (ofRat (decide (w.toInt < 0)) (w.toInt.natAbs * 2 ^ 149) 1) : Int)
      else (units (ofRat (decide (w.toInt < 0)) (w.toInt.natAbs * 2 ^ 149) 1) : Int) := by
    simp only [signedUnits, hs, decide_eq_true_eq]
  rw [hdef, hsu, fitsIn24_iff, ← h4]
  refine ⟨hf, hs, ?_⟩
  generalize units (ofRat (decide (w.toInt < 0)) (w.toInt.natAbs * 2 ^ 149) 1) = u at *
  generalize 2 ^ (w.toInt.natAbs.log2 + 126) = D at *
  refine ⟨?_, ?_, ?_⟩ <;> split <;> omega

/-- **`i32` to `f32` is rounded** with the relative error `2^-24`, in units of `2^-149`. -/
theorem ofI32_rounded :
    IsRounded (fun _ : BitVec 32 => True) (fun w => w.toInt * 2 ^ 149)
      signedUnits (fun w => w.toInt.natAbs * 2 ^ 149 / 2 ^ 24) ofI32 := by
  intro w _
  by_cases hw : w.toInt = 0
  · have : w = 0 := BitVec.eq_of_toInt_eq (by rw [hw]; rfl)
    subst this; decide +kernel
  · obtain ⟨_, _, _, h, _⟩ := ofI32_spec w hw
    exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).2 (by rw [Nat.mul_comm]; exact h)

/-! ## WGSL: either neighbour -/

/-- `u32` to `f32` as WGSL § 15.7.6 allows it: an inexact value is rounded to the neighbour that
`up` chooses. A model of the specification's text, not of an implementation. -/
def wgslOfU32 (up : Nat → Nat → Nat → Bool) (n : BitVec 32) : BitVec 32 :=
  if n.toNat = 0 then 0 else signed false (magDir up (n.toNat * 2 ^ 149))

/-- **Every choice that WGSL allows** gives a finite positive value within one unit in the last
place of `n` (strictly), equal to `n` exactly when `n` fits in 24 bits. -/
theorem wgslOfU32_spec (up : Nat → Nat → Nat → Bool) (n : BitVec 32) (hn : n.toNat ≠ 0) :
    isFinite (wgslOfU32 up n) = true ∧ signBit (wgslOfU32 up n) = false ∧
      ((units (wgslOfU32 up n) : Int) - (n.toNat * 2 ^ 149 : Nat)).natAbs <
        2 ^ (n.toNat.log2 + 126) ∧
      (units (wgslOfU32 up n) = n.toNat * 2 ^ 149 ↔ FitsIn24 n.toNat) := by
  -- `Nat.log2` is a structural recursion in Lean v4.36 (a well-founded one, irreducible, in
  -- v4.19), so a default-transparency unification that meets `(n.toNat * 2 ^ 149).log2` can
  -- unfold it into `Nat.mul _ (2 ^ 149)` one unit at a time, past the heartbeat limit. So the
  -- statement is first put in terms of `p = n.toNat * 2 ^ 149` and `s = log2 p - 23`, and the
  -- rest of the proof is about `p`, `s` and `m` only.
  have hlt := n.isLt
  have hlo : 2 ^ 23 ≤ n.toNat * 2 ^ 149 :=
    Nat.le_trans (by decide) (Nat.le_mul_of_pos_left _ (by omega))
  have hhi : n.toNat * 2 ^ 149 < 2 ^ 276 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos (by decide))) (by decide)
  have hb31 : (n.toNat * 2 ^ 149).log2 - 23 = n.toNat.log2 + 126 := by
    rw [log2_mul_pow _ _ hn]; omega
  have hfit : n.toNat * 2 ^ 149 % 2 ^ ((n.toNat * 2 ^ 149).log2 - 23) = 0 ↔ FitsIn24 n.toNat := by
    rw [fitsIn24_iff, ← mod_scaled_iff _ 149 hn (by decide)]
  have hx : wgslOfU32 up n = signed false (magDir up (n.toNat * 2 ^ 149)) := by
    rw [wgslOfU32, if_neg hn]
  rw [hx, ← hb31, ← hfit]
  clear hx hb31 hfit
  generalize n.toNat * 2 ^ 149 = p at hlo hhi ⊢
  obtain ⟨m, hr, hm1, hm2, hs, hb1, hb2, hex⟩ := magDir_spec up p hlo hhi
  rw [hr]
  generalize p.log2 - 23 = s at hs hb1 hb2 hex ⊢
  have hlt' := mag_lt_infMag s m hm2 hs
  obtain ⟨hu, hsg⟩ := units_signed false (s * 2 ^ 23 + m)
    (Nat.lt_of_lt_of_le hlt' (by unfold infMag; decide))
  rw [units_ofNat_mag s m hm1 hm2 hs] at hu
  rw [hu]
  refine ⟨isFinite_signed _ _ hlt', hsg, ?_, hex⟩
  clear hu hsg hex hr hlo hhi hlt
  generalize 2 ^ s = D at hb1 hb2 ⊢
  generalize m * D = u at hb1 hb2 ⊢
  omega

/-- Rust's conversion (round to nearest, ties to even) is one of the choices WGSL allows. -/
theorem ofU32_eq_wgsl (n : BitVec 32) : ofU32 n = wgslOfU32 rneUp n := by
  by_cases hn : n.toNat = 0
  · have : n = 0 := BitVec.eq_of_toNat_eq (by rw [hn]; rfl)
    subst this; decide +kernel
  · have hlt := n.isLt
    have hlo : 2 ^ 23 ≤ n.toNat * 2 ^ 149 :=
      Nat.le_trans (by decide) (Nat.le_mul_of_pos_left _ (by omega))
    have hhi : n.toNat * 2 ^ 149 < 2 ^ 276 :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos (by decide))) (by decide)
    rw [wgslOfU32, if_neg hn, ← roundMag_eq_magDir _ hlo hhi]
    rfl

end Conversions
