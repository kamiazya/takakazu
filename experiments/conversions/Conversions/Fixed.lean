import Conversions.ToFloat
import Conversions.FloatInt

/-!
# A fixed-point format: Q15.16

A minimal fixed-point format, defined here for the conversions only (no arithmetic): a Q15.16
number is an `i32` word `r`, whose value is `r.toInt / 2^16`. It is read in units of `2^-16`
(`r.toInt`), or in units of `2^-149` (`r.toInt * 2^133`) when it is compared with binary32.
The names follow `experiments/fixed-point`, which does not count the sign bit: Q15.16 is its
`FixedPoint.Format` signed, of width 32 with 16 fractional bits, and Q7.8 the one of width 16
with 8. That experiment's `FixedPoint.rescale` (with `rescale_widen`) covers conversions between
fixed-point formats on `Int`; it has no conversion to or from binary32, and importing it would
add a second Lake path dependency on another experiment, so this file does not use it. The
conversions between integers and Q15.16 here are stated on `BitVec` words and proven directly;
no theorem relates them to `FixedPoint.rescale` (not proven).

* Widening to Q15.16 is exact: an `i16` integer `n` is the word `n * 2^16` (`fixOfI16_exact`), a
  Q7.8 number (an `i16` word `q`, value `q / 2^8`) is the word `q * 2^8` (`fixOfQ7_8_exact`).
* Q15.16 to an integer, `r >> 16` (arithmetic shift), rounds toward negative infinity, within one
  unit, and always fits in `i16` (`fixFloor_spec`, `fixFloor_rounded`).
* Q15.16 to binary32 is rounded with the relative error `2^-24`, and exact exactly when `|r|`
  fits in 24 bits (`fixToF32_spec`, `fixToF32_rounded`); this is Rust's `r as f32 * 2^-16`, whose
  multiplication by a power of two is exact (an assumption of the prototype, tested, not proven).
* Binary32 to Q15.16 truncates `x * 2^16` toward zero (`truncScaled 133`), within `2^-16`
  (`f32ToFix_rounded`); the checked form fails on NaN, the infinities and out of range
  (`f32ToFixChecked_isChecked`); Rust's `(x * 65536.0) as i32` is the saturating form.
* A Q15.16 number that fits in 24 bits survives the round trip through binary32
  (`fix_roundtrip`), and so does an `i32` (`i32_roundtrip`).
-/

set_option exponentiation.threshold 512

namespace Conversions

open Evidentc.Binary32 OverflowPolicy

/-- `i16` to Q15.16: the word `n * 2^16`. -/
def fixOfI16 (n : BitVec 16) : BitVec 32 := BitVec.ofInt 32 (n.toInt * 2 ^ 16)

/-- Q7.8 (an `i16` word, value `q / 2^8`) to Q15.16: the word `q * 2^8`. -/
def fixOfQ7_8 (q : BitVec 16) : BitVec 32 := BitVec.ofInt 32 (q.toInt * 2 ^ 8)

/-- **`i16` to Q15.16 is exact** (values in units of `2^-16`). -/
theorem fixOfI16_exact :
    IsExact (fun n : BitVec 16 => n.toInt * 2 ^ 16) (fun r : BitVec 32 => r.toInt) fixOfI16 := by
  intro n
  have h1 := BitVec.le_toInt n
  have h2 := BitVec.toInt_lt (x := n)
  show (BitVec.ofInt 32 (n.toInt * 2 ^ 16)).toInt = n.toInt * 2 ^ 16
  rw [BitVec.toInt_ofInt]
  apply Int.bmod_eq_self_of_le <;> simp only [Nat.reducePow, Nat.reduceSub, Int.reducePow] at * <;>
    omega

/-- **Q7.8 to Q15.16 is exact** (values in units of `2^-16`). -/
theorem fixOfQ7_8_exact :
    IsExact (fun q : BitVec 16 => q.toInt * 2 ^ 8) (fun r : BitVec 32 => r.toInt) fixOfQ7_8 := by
  intro q
  have h1 := BitVec.le_toInt q
  have h2 := BitVec.toInt_lt (x := q)
  show (BitVec.ofInt 32 (q.toInt * 2 ^ 8)).toInt = q.toInt * 2 ^ 8
  rw [BitVec.toInt_ofInt]
  apply Int.bmod_eq_self_of_le <;> simp only [Nat.reducePow, Nat.reduceSub, Int.reducePow] at * <;>
    omega

/-- Q15.16 to an integer, rounding toward negative infinity (Rust's `r >> 16` on `i32`). -/
def fixFloor (r : BitVec 32) : Int := r.toInt / 2 ^ 16

/-- `fixFloor r` is `⌊r / 2^16⌋`, and in the range of `i16`. -/
theorem fixFloor_spec (r : BitVec 32) :
    fixFloor r * 2 ^ 16 ≤ r.toInt ∧ r.toInt < (fixFloor r + 1) * 2 ^ 16 ∧ SInRange 16 (fixFloor r) := by
  have h1 := BitVec.le_toInt r
  have h2 := BitVec.toInt_lt (x := r)
  simp only [fixFloor, SInRange, Nat.reducePow, Nat.reduceSub, Int.reducePow] at *
  omega

/-- **Q15.16 to an integer is rounded** within one unit (`2^16 - 1` units of `2^-16`). -/
theorem fixFloor_rounded :
    IsRounded (fun _ : BitVec 32 => True) (fun r => r.toInt) (fun t => t * 2 ^ 16)
      (fun _ => 2 ^ 16 - 1) fixFloor := by
  intro r _
  have := fixFloor_spec r
  simp only [Nat.reducePow, Int.reducePow] at *
  omega

/-- Q15.16 to `f32`, round to nearest, ties to even. -/
def fixToF32 (r : BitVec 32) : BitVec 32 :=
  ofRat (decide (r.toInt < 0)) (r.toInt.natAbs * 2 ^ 133) 1

/-- The value of `fixToF32 r` for `r ≠ 0`: finite, with the sign of `r`, within the relative
error `2^-24` of `r * 2^133` units, and equal to it exactly when `|r|` fits in 24 bits. -/
theorem fixToF32_spec (r : BitVec 32) (hr : r.toInt ≠ 0) :
    isFinite (fixToF32 r) = true ∧ signBit (fixToF32 r) = decide (r.toInt < 0) ∧
      2 ^ 24 * (signedUnits (fixToF32 r) - r.toInt * 2 ^ 133).natAbs ≤ r.toInt.natAbs * 2 ^ 133 ∧
      (signedUnits (fixToF32 r) = r.toInt * 2 ^ 133 ↔ FitsIn24 r.toInt.natAbs) := by
  have hlo := BitVec.le_toInt r
  have hhi := BitVec.toInt_lt (x := r)
  have ha : r.toInt.natAbs ≤ 2 ^ 31 := by
    simp only [Nat.reducePow, Nat.reduceSub, Int.reducePow] at *; omega
  have hbig : r.toInt.natAbs * 2 ^ 133 < 2 ^ 276 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ ha) (by decide)
  obtain ⟨hf, hs, _, _, h3, h4⟩ :=
    ofRat_scaled (decide (r.toInt < 0)) r.toInt.natAbs 133 (by omega) (by decide) hbig
  have hdef : fixToF32 r = ofRat (decide (r.toInt < 0)) (r.toInt.natAbs * 2 ^ 133) 1 := rfl
  have hsu : signedUnits (ofRat (decide (r.toInt < 0)) (r.toInt.natAbs * 2 ^ 133) 1) =
      if r.toInt < 0 then -(units (ofRat (decide (r.toInt < 0)) (r.toInt.natAbs * 2 ^ 133) 1) : Int)
      else (units (ofRat (decide (r.toInt < 0)) (r.toInt.natAbs * 2 ^ 133) 1) : Int) := by
    simp only [signedUnits, hs, decide_eq_true_eq]
  rw [hdef, hsu, fitsIn24_iff, ← h4]
  refine ⟨hf, hs, ?_⟩
  generalize units (ofRat (decide (r.toInt < 0)) (r.toInt.natAbs * 2 ^ 133) 1) = u at *
  refine ⟨?_, ?_⟩ <;> split <;> omega

/-- **Q15.16 to `f32` is rounded** with the relative error `2^-24`, in units of `2^-149`. -/
theorem fixToF32_rounded :
    IsRounded (fun _ : BitVec 32 => True) (fun r => r.toInt * 2 ^ 133) signedUnits
      (fun r => r.toInt.natAbs * 2 ^ 133 / 2 ^ 24) fixToF32 := by
  intro r _
  by_cases hr : r.toInt = 0
  · have : r = 0 := BitVec.eq_of_toInt_eq (by rw [hr]; rfl)
    subst this; decide +kernel
  · obtain ⟨_, _, h, _⟩ := fixToF32_spec r hr
    exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).2 (by rw [Nat.mul_comm]; exact h)

/-- `f32` to Q15.16, truncating `x * 2^16` toward zero. -/
def f32ToFix (x : BitVec 32) : Int := truncScaled 133 x

/-- `f32` to Q15.16, checked: `none` for a NaN, an infinity, or a value whose truncated
`x * 2^16` is outside the range of `i32`. -/
def f32ToFixChecked (x : BitVec 32) : Option Int :=
  if isFinite x = true ∧ I32.InRange (f32ToFix x) then some (f32ToFix x) else none

/-- **`f32` to Q15.16 is rounded** within `2^-16` (`2^133 - 1` units of `2^-149`), toward zero. -/
theorem f32ToFix_rounded :
    IsRounded (fun x => isFinite x = true) signedUnits (fun t => t * 2 ^ 133)
      (fun _ => 2 ^ 133 - 1) f32ToFix :=
  truncScaled_rounded 133

/-- `f32` to Q15.16, saturating: Rust's `(x * 65536.0) as i32` (assumed: the product is exact or
an infinity of the same sign, so the cast sees `x * 2^16`; tested by the prototype). -/
def f32ToFixSaturating (x : BitVec 32) : Int :=
  if isNaN x then 0
  else if isInf x then (if signBit x then I32.min else I32.max)
  else sSaturating 32 (f32ToFix x)

theorem f32ToFixChecked_isChecked :
    IsChecked (fun x => isFinite x = true ∧ I32.InRange (f32ToFix x)) f32ToFix f32ToFixChecked :=
  fun _ => ⟨fun h => if_pos h, fun h => if_neg h⟩

/-- A value of exactly `v * 2^k` units truncates, at the scale `2^k`, to `v`. -/
theorem truncScaled_of_exact (k : Nat) (x : BitVec 32) (v : Int) (h : signedUnits x = v * 2 ^ k) :
    truncScaled k x = v := by
  have hk : (2 : Int) ^ k ≠ 0 := Int.ne_of_gt (Int.pow_pos (by decide))
  have hc : ((2 ^ k : Nat) : Int) = (2 : Int) ^ k := by rw [Int.natCast_pow]; rfl
  unfold signedUnits at h
  unfold truncScaled
  split at h <;> rename_i hs <;> simp only [hs, if_true, Bool.false_eq_true, if_false] <;>
    rw [Int.ofNat_ediv, hc]
  · rw [show ((units x : Nat) : Int) = -(v * 2 ^ k) by omega, Int.neg_mul_eq_neg_mul,
      Int.mul_ediv_cancel _ hk, Int.neg_neg]
  · rw [h, Int.mul_ediv_cancel _ hk]

/-- **Round trip of Q15.16 through `f32`**: a number whose `|r|` fits in 24 bits (every `|r| ≤
2^24`, that is every value of magnitude at most 256) comes back unchanged. -/
theorem fix_roundtrip (r : BitVec 32) (h : FitsIn24 r.toInt.natAbs) :
    f32ToFix (fixToF32 r) = r.toInt := by
  by_cases hr : r.toInt = 0
  · have : r = 0 := BitVec.eq_of_toInt_eq (by rw [hr]; rfl)
    subst this; decide +kernel
  · exact truncScaled_of_exact 133 _ _ ((fixToF32_spec r hr).2.2.2.mpr h)

/-- **Round trip of `i32` through `f32`**: an integer whose `|w|` fits in 24 bits comes back
unchanged (Rust's `(w as f32) as i32`). -/
theorem i32_roundtrip (w : BitVec 32) (h : FitsIn24 w.toInt.natAbs) :
    truncInt (ofI32 w) = w.toInt := by
  by_cases hw : w.toInt = 0
  · have : w = 0 := BitVec.eq_of_toInt_eq (by rw [hw]; rfl)
    subst this; decide +kernel
  · exact truncScaled_of_exact 149 _ _ ((ofI32_spec w hw).2.2.2.2.mpr h)

end Conversions
