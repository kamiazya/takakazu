import Conversions.Integer
import Evidentc.Target.Binary32

/-!
# Binary32 to integers

Every conversion here truncates toward zero: `truncScaled e x` is `⌊|x| * 2^(149 - e)⌋` with
the sign of `x`, in `ℤ`, for a finite `x` (`truncInt = truncScaled 149` is the integer part;
`Conversions.Fixed` uses `truncScaled 133`, the integer part of `x * 2^16`). It is rounded within
one unit (`truncScaled_rounded`) and toward zero (`truncScaled_spec`). The targets differ in
what they do where the truncated value is not in the target type, and on NaN and infinities:

* **checked** (`toI32Checked`, `toU32Checked`): `none` for a NaN, an infinity and a finite value
  whose truncation is out of range (`toI32Checked_none_iff`). This is IEEE 754-2019 § 5.8
  convertToIntegerTowardZero with its invalid operation exception (§ 7.2) read as `none`; the
  inexact exception of convertToIntegerExactTowardZero is not modelled.
* **Rust's `as`** (`rustAsI32`, `rustAsU32`): the Rust reference (Numeric cast,
  `expr.as.numeric.float-as-int`): truncation toward zero, a NaN gives `0`, and a value out of
  range, the infinities included, saturates to the minimum or maximum of the type.
* **WGSL's `i32(x)` and `u32(x)`** (`wgslToI32`, `wgslToU32`), modelled from the text of WGSL
  § 15.7.6 and § 17.1.2.5, § 17.1.2.16 (this is a model of the specification, an assumption about
  any implementation): a NaN gives an indeterminate value; a finite value is clamped to the
  integers of the type that are also binary32 values and truncated, so the largest results are
  `2^31 - 128` and `2^32 - 256`, not `2^31 - 1` and `2^32 - 1`; an infinity is not a value under
  the Finite Math Assumption (§ 15.7.2), so the model gives `none` for NaN and the infinities
  (no value is claimed).

Where the checked conversion succeeds, Rust's `as` and WGSL give its value
(`rust_wgsl_agree_i32`, `rust_wgsl_agree_u32`); they differ above the range
(`rust_wgsl_above_i32`, `rust_wgsl_above_u32`), and on NaN and the infinities. The `u32`
conversion of the shared library, `Evidentc.Binary32.toU32`, is defined where the two agree, and
agrees with both (`toU32_agrees`).
-/

set_option exponentiation.threshold 512

namespace Conversions

open Evidentc.Binary32 OverflowPolicy

/-- `⌊|x| / 2^(e - 149)⌋`, that is `⌊units x / 2^e⌋`, with the sign of `x`. For a finite `x` and
`e = 149` this is the integer part of `x`, truncated toward zero. -/
def truncScaled (e : Nat) (x : BitVec 32) : Int :=
  if signBit x then -((units x / 2 ^ e : Nat) : Int) else ((units x / 2 ^ e : Nat) : Int)

/-- The integer part of `x`, truncated toward zero (`-0.5` gives `0`). -/
def truncInt (x : BitVec 32) : Int := truncScaled 149 x

/-- **Truncation toward zero**: `|t| * 2^e ≤ |x| < (|t| + 1) * 2^e` in units, `t` has the sign of
`x` unless it is zero, and so `t * 2^e` is within `2^e - 1` units of `x`. -/
theorem truncScaled_spec (e : Nat) (x : BitVec 32) :
    (truncScaled e x).natAbs * 2 ^ e ≤ units x ∧ units x < ((truncScaled e x).natAbs + 1) * 2 ^ e ∧
      (truncScaled e x = 0 ∨ (truncScaled e x < 0 ↔ signBit x = true)) ∧
      (truncScaled e x * 2 ^ e - signedUnits x).natAbs ≤ 2 ^ e - 1 := by
  have hd : 0 < 2 ^ e := Nat.pow_pos (by decide)
  have hdm := Nat.div_add_mod (units x) (2 ^ e)
  have hr := Nat.mod_lt (units x) hd
  have hm0 : units x / 2 ^ e * 2 ^ e = 2 ^ e * (units x / 2 ^ e) := Nat.mul_comm _ _
  have hm1 : (units x / 2 ^ e + 1) * 2 ^ e = 2 ^ e * (units x / 2 ^ e) + 2 ^ e := by
    rw [Nat.succ_mul, Nat.mul_comm]
  have hP : ((units x / 2 ^ e : Nat) : Int) * 2 ^ e = ((2 ^ e * (units x / 2 ^ e) : Nat) : Int) := by
    rw [Int.natCast_mul, Int.natCast_pow, Int.mul_comm]; rfl
  have hnat : (truncScaled e x).natAbs = units x / 2 ^ e := by
    unfold truncScaled
    split <;> first
      | (simp; done)
      | (simp only [Int.natAbs_neg, Int.natAbs_ofNat]; done)
      | (simp only [Int.natAbs_neg, Int.natAbs_cast]; done)
      | rfl
      | (simp only [Int.natAbs_neg]; rfl)
      | (simp only [Int.natAbs_neg]; omega)
  have hmul : truncScaled e x * 2 ^ e =
      if signBit x then -((2 ^ e * (units x / 2 ^ e) : Nat) : Int)
      else ((2 ^ e * (units x / 2 ^ e) : Nat) : Int) := by
    unfold truncScaled; split <;> simp only [Int.neg_mul, hP]
  have hsgn : truncScaled e x = 0 ∨ (truncScaled e x < 0 ↔ signBit x = true) := by
    unfold truncScaled
    cases signBit x <;> simp only [if_true, Bool.false_eq_true, if_false, iff_true, iff_false] <;>
      omega
  rw [hnat, hm0, hm1, hmul]
  refine ⟨by omega, by omega, hsgn, ?_⟩
  unfold signedUnits
  generalize 2 ^ e * (units x / 2 ^ e) = P at *
  split <;> omega

/-- **Truncation is rounded** within one unit (`2^e - 1` units of `2^-149`) on finite values. -/
theorem truncScaled_rounded (e : Nat) :
    IsRounded (fun x => isFinite x = true) signedUnits (fun t => t * 2 ^ e) (fun _ => 2 ^ e - 1)
      (truncScaled e) :=
  fun x _ => (truncScaled_spec e x).2.2.2

/-! ## Policies to `i32` -/

/-- `x` to `i32`, checked: the truncation where `x` is finite and it is in the range of `i32`,
`none` elsewhere. -/
def toI32Checked (x : BitVec 32) : Option Int :=
  if isFinite x = true ∧ I32.InRange (truncInt x) then some (truncInt x) else none

/-- Rust's `x as i32`. -/
def rustAsI32 (x : BitVec 32) : Int :=
  if isNaN x then 0
  else if isInf x then (if signBit x then I32.min else I32.max)
  else sSaturating 32 (truncInt x)

/-- The largest `i32` that is a binary32 value, `2^31 - 128`. -/
def wgslI32Max : Int := 2 ^ 31 - 128

/-- WGSL's `i32(x)`, as § 15.7.6 states it; `none` where no value is specified (NaN) or where an
implementation may assume there is no such input (an infinity, § 15.7.2). -/
def wgslToI32 (x : BitVec 32) : Option Int :=
  if isFinite x then some (Max.max I32.min (Min.min (truncInt x) wgslI32Max)) else none

theorem toI32Checked_isChecked :
    IsChecked (fun x => isFinite x = true ∧ I32.InRange (truncInt x)) truncInt toI32Checked :=
  fun _ => ⟨fun h => if_pos h, fun h => if_neg h⟩

/-- A bit pattern that is not finite is a NaN or an infinity. -/
theorem not_isFinite_iff (x : BitVec 32) :
    isFinite x = false ↔ isNaN x = true ∨ isInf x = true := by
  simp only [isFinite, isNaN, isInf, bne_eq_false_iff_eq, beq_iff_eq, Bool.and_eq_true,
    bne_iff_ne, ne_eq]
  by_cases h : fracField x = 0 <;> simp [h]

/-- **The checked conversion to `i32` fails** exactly on a NaN, an infinity, or a finite value
whose truncation is outside `[-2^31, 2^31 - 1]`. -/
theorem toI32Checked_none_iff (x : BitVec 32) :
    toI32Checked x = none ↔
      isNaN x = true ∨ isInf x = true ∨ (isFinite x = true ∧ ¬ I32.InRange (truncInt x)) := by
  rw [toI32Checked_isChecked.none_iff]
  cases h : isFinite x
  · have := (not_isFinite_iff x).1 h
    simp only [Bool.false_eq_true, false_and, not_false_eq_true, true_iff]
    rcases this with h' | h' <;> simp [h']
  · simp [not_isNaN_of_isFinite h, not_isInf_of_isFinite h]

/-- A finite value below `2^(149 + j)` units truncates to at most `2^j - 2^(j - 24)`: the
largest binary32 value below `2^j` is `2^j - 2^(j - 24)` (for `j = 31` and `j = 32`). -/
theorem units_div_le (x : BitVec 32) (j : Nat) (hj : j = 31 ∨ j = 32)
    (h : units x < 2 ^ (149 + j)) : units x / 2 ^ 149 ≤ 2 ^ j - 2 ^ (j - 24) := by
  have hF : fracField x < 2 ^ 23 := Nat.mod_lt _ (by decide)
  unfold units at h ⊢
  split at h
  · rw [if_pos ‹_›]; rcases hj with rfl | rfl <;> omega
  · rw [if_neg ‹_›]
    have hlo : 2 ^ 23 * 2 ^ (expField x - 1) ≤ (2 ^ 23 + fracField x) * 2 ^ (expField x - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have hhi : (2 ^ 23 + fracField x) * 2 ^ (expField x - 1) ≤ (2 ^ 24 - 1) * 2 ^ (expField x - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    by_cases hE : expField x - 1 ≤ 125 + j
    · have hP : 2 ^ (expField x - 1) ≤ 2 ^ (125 + j) := Nat.pow_le_pow_right (by decide) hE
      generalize (2 ^ 23 + fracField x) * 2 ^ (expField x - 1) = u at *
      generalize 2 ^ (expField x - 1) = P at *
      rcases hj with rfl | rfl <;> omega
    · have hP : 2 ^ (126 + j) ≤ 2 ^ (expField x - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      generalize (2 ^ 23 + fracField x) * 2 ^ (expField x - 1) = u at *
      generalize 2 ^ (expField x - 1) = P at *
      rcases hj with rfl | rfl <;> omega

/-- **Rust and WGSL agree where the checked conversion succeeds**: on a finite `x` whose
truncation is in the range of `i32`, both give the truncation. -/
theorem rust_wgsl_agree_i32 (x : BitVec 32) (hf : isFinite x = true)
    (hr : I32.InRange (truncInt x)) :
    rustAsI32 x = truncInt x ∧ wgslToI32 x = some (truncInt x) ∧
      toI32Checked x = some (truncInt x) := by
  have hn := not_isNaN_of_isFinite hf
  have hi := not_isInf_of_isFinite hf
  simp only [I32.InRange, I32.min, I32.max] at hr
  have hle : truncInt x ≤ wgslI32Max := by
    have hr2 := hr.2
    unfold truncInt truncScaled wgslI32Max at *
    split
    · omega
    · rename_i hs
      rw [if_neg hs] at hr2
      have hlt : units x < 2 ^ (149 + 31) := by omega
      have := units_div_le x 31 (Or.inl rfl) hlt
      omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [rustAsI32, hn, hi, Bool.false_eq_true, if_false, sSaturating]; omega
  · simp only [wgslToI32, hf, if_true, I32.min, Option.some.injEq]; omega
  · exact if_pos ⟨hf, by simp only [I32.InRange, I32.min, I32.max]; exact hr⟩

/-- **Above the range they differ**: a finite `x` that truncates above `2^31 - 1` gives
`2^31 - 1` in Rust and `2^31 - 128` in WGSL, and no value checked. -/
theorem rust_wgsl_above_i32 (x : BitVec 32) (hf : isFinite x = true)
    (h : I32.max < truncInt x) :
    rustAsI32 x = I32.max ∧ wgslToI32 x = some wgslI32Max ∧ toI32Checked x = none := by
  have hn := not_isNaN_of_isFinite hf
  have hi := not_isInf_of_isFinite hf
  simp only [I32.max] at h
  refine ⟨?_, ?_, ?_⟩
  · simp only [rustAsI32, hn, hi, Bool.false_eq_true, if_false, sSaturating, I32.max]; omega
  · simp only [wgslToI32, hf, if_true, I32.min, wgslI32Max, Option.some.injEq]; omega
  · exact if_neg (fun ⟨_, h'⟩ => by simp only [I32.InRange, I32.max] at h'; omega)

/-! ## Policies to `u32` -/

/-- `x` to `u32`, checked. -/
def toU32Checked (x : BitVec 32) : Option Int :=
  if isFinite x = true ∧ 0 ≤ truncInt x ∧ truncInt x < 2 ^ 32 then some (truncInt x) else none

/-- Rust's `x as u32`. -/
def rustAsU32 (x : BitVec 32) : Nat :=
  if isNaN x then 0
  else if isInf x then (if signBit x then 0 else 2 ^ 32 - 1)
  else uSaturating 32 (truncInt x).toNat

/-- The largest `u32` that is a binary32 value, `2^32 - 256`. -/
def wgslU32Max : Nat := 2 ^ 32 - 256

/-- WGSL's `u32(x)`, as § 15.7.6 states it (see `wgslToI32`). -/
def wgslToU32 (x : BitVec 32) : Option Nat :=
  if isFinite x then some (Nat.min (truncInt x).toNat wgslU32Max) else none

theorem toU32Checked_isChecked :
    IsChecked (fun x => isFinite x = true ∧ 0 ≤ truncInt x ∧ truncInt x < 2 ^ 32) truncInt
      toU32Checked :=
  fun _ => ⟨fun h => if_pos h, fun h => if_neg h⟩

/-- **The checked conversion to `u32` fails** exactly on a NaN, an infinity, or a finite value
whose truncation is negative or at least `2^32` (`-0.5` truncates to `0` and succeeds). -/
theorem toU32Checked_none_iff (x : BitVec 32) :
    toU32Checked x = none ↔ isNaN x = true ∨ isInf x = true ∨
      (isFinite x = true ∧ ¬ (0 ≤ truncInt x ∧ truncInt x < 2 ^ 32)) := by
  rw [toU32Checked_isChecked.none_iff]
  cases h : isFinite x
  · have := (not_isFinite_iff x).1 h
    simp only [Bool.false_eq_true, false_and, not_false_eq_true, true_iff]
    rcases this with h' | h' <;> simp [h']
  · simp [not_isNaN_of_isFinite h, not_isInf_of_isFinite h]

/-- **Rust and WGSL agree where the checked conversion succeeds** (`u32`). -/
theorem rust_wgsl_agree_u32 (x : BitVec 32) (hf : isFinite x = true) (h0 : 0 ≤ truncInt x)
    (h1 : truncInt x < 2 ^ 32) :
    (rustAsU32 x : Int) = truncInt x ∧ (wgslToU32 x).map (fun n : Nat => (n : Int)) = some (truncInt x) ∧
      toU32Checked x = some (truncInt x) := by
  have hn := not_isNaN_of_isFinite hf
  have hi := not_isInf_of_isFinite hf
  have hle : truncInt x ≤ wgslU32Max := by
    unfold truncInt truncScaled wgslU32Max at *
    split
    · omega
    · rename_i hs
      rw [if_neg hs] at h1
      have hlt : units x < 2 ^ (149 + 32) := by omega
      have := units_div_le x 32 (Or.inr rfl) hlt
      omega
  refine ⟨?_, ?_, if_pos ⟨hf, h0, h1⟩⟩
  · simp only [rustAsU32, hn, hi, Bool.false_eq_true, if_false, uSaturating, Nat.min_def]
    simp only [wgslU32Max] at hle
    split <;> omega
  · simp only [wgslToU32, hf, if_true, Option.map_some, Option.some.injEq, wgslU32Max,
      Nat.min_def] at hle ⊢
    split <;> omega

/-- **Above the range they differ** (`u32`): `2^32 - 1` in Rust, `2^32 - 256` in WGSL. -/
theorem rust_wgsl_above_u32 (x : BitVec 32) (hf : isFinite x = true) (h : 2 ^ 32 ≤ truncInt x) :
    rustAsU32 x = 2 ^ 32 - 1 ∧ wgslToU32 x = some wgslU32Max ∧ toU32Checked x = none := by
  have hn := not_isNaN_of_isFinite hf
  have hi := not_isInf_of_isFinite hf
  refine ⟨?_, ?_, if_neg (fun ⟨_, _, h'⟩ => by omega)⟩
  · simp only [rustAsU32, hn, hi, Bool.false_eq_true, if_false, uSaturating, Nat.min_def]
    split <;> omega
  · simp only [wgslToU32, hf, if_true, Option.some.injEq, wgslU32Max, Nat.min_def]
    split <;> omega

/-- **The shared library's `toU32` agrees with Rust and WGSL** wherever it has a value. -/
theorem toU32_agrees (x : BitVec 32) (w : BitVec 32) (h : toU32 x = some w) :
    rustAsU32 x = w.toNat ∧ wgslToU32 x = some w.toNat := by
  unfold toU32 at h
  by_cases hf : isFinite x = true
  · have hn := not_isNaN_of_isFinite hf
    have hi := not_isInf_of_isFinite hf
    simp only [hf, Bool.not_true, Bool.false_eq_true, if_false] at h
    simp only [rustAsU32, wgslToU32, hn, hi, hf, Bool.false_eq_true, if_false, if_true,
      uSaturating, wgslU32Max, truncInt, truncScaled, Option.some.injEq, Nat.min_def]
    by_cases hs : signBit x = true
    · rw [if_pos hs] at h
      cases h
      simp [hs]
      try (constructor <;> split <;> (try rw [Int.toNat_eq_zero]) <;> omega)
    · rw [if_neg hs] at h
      split at h
      · cases h
        have := units_div_le x 32 (Or.inr rfl) ‹_›
        simp only [hs, Bool.false_eq_true, if_false, Int.toNat_natCast, BitVec.toNat_ofNat]
        constructor <;> split <;> omega
      · cases h
  · simp only [Bool.not_eq_true] at hf
    simp [hf] at h

end Conversions
