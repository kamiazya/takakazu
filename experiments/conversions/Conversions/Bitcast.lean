import Conversions.Kinds
import Evidentc.Target.Binary32

/-!
# Bitcasts

A bitcast keeps bits, not values. The model carries a binary32 value as its bit pattern
(`BitVec 32`, as `Evidentc.Binary32` does), so the bitcasts between `f32` and `u32` (Rust's
`f32::to_bits` and `f32::from_bits`, WGSL's `bitcast<u32>` and `bitcast<f32>`) are the identity
on words, and `f32_bitcast` (a bijection with its inverse, every pattern included: both zeros,
subnormals, infinities and every NaN payload) holds by definition. Its content is the
assumption that the targets keep every bit, which is recorded in the manifest (`bitcast_bits`):
Rust documents `from_bits` as a transmutation; WGSL § 17.2.1 reinterprets the bits, but may flush
a subnormal result to zero (§ 15.7.2) and gives an indeterminate value for an infinity or a NaN
under the Finite Math Assumption (§ 15.7.2).

What the bitcast does not keep is the value: the word `1` is the number `1` as `u32` and the
number `2^-149` as `f32` (`bitcast_not_value`); and bit equality is not the equality of values
(`feq`, IEEE 754 § 5.11): `+0` and `-0` are equal values with different bits, and a NaN is not
equal to itself although its bits are (`feq_not_bits`). The bitcast between `u32` and `i32`
keeps the word too; its value changes exactly from `2^31` up (`u32_i32_bitcast_value`; the
wrapping conversion of `experiments/overflow-policy`, `OverflowPolicy.U32.toI32Wrapping_toNat`).
-/

namespace Conversions

open Evidentc.Binary32

/-- `f32` to `u32`, bitcast (`f32::to_bits`, `bitcast<u32>`). -/
def f32ToBits (x : BitVec 32) : BitVec 32 := x

/-- `u32` to `f32`, bitcast (`f32::from_bits`, `bitcast<f32>`). -/
def f32FromBits (w : BitVec 32) : BitVec 32 := w

/-- **The bitcasts between `f32` and `u32` keep the bits and are inverse to each other**, on every
pattern. In this model it holds by definition (see the module documentation). -/
theorem f32_bitcast :
    IsBitcast (fun x : BitVec 32 => x) (fun w : BitVec 32 => w) f32ToBits f32FromBits :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- **A bitcast is not a value conversion**: reading the word as `u32` and its bitcast as `f32`
gives different numbers (on the word `1`: `1` and `2^-149`). -/
theorem bitcast_not_value :
    ¬ IsExact (fun w : BitVec 32 => ((w.toNat * 2 ^ 149 : Nat) : Int)) signedUnits f32FromBits :=
  fun h => absurd (h 1) (by decide +kernel)

/-- The equality of binary32 values (IEEE 754 § 5.11, compareQuietEqual): false when either is a
NaN, and otherwise the equality of the signed magnitudes (the infinities have magnitudes above
every finite one, in `Binary32.units`), so `+0` equals `-0`. -/
def feq (x y : BitVec 32) : Bool := !isNaN x && !isNaN y && signedUnits x == signedUnits y

/-- **Bits and values are different equalities**: `+0` and `-0` have equal values and different
bits; the NaN `0x7FC00000` has equal bits and is not equal to itself. -/
theorem feq_not_bits :
    feq 0x00000000 0x80000000 = true ∧ (0x00000000 : BitVec 32) ≠ 0x80000000 ∧
      feq 0x7FC00000 0x7FC00000 = false := by
  decide +kernel

/-- **The `u32`–`i32` bitcast** keeps the word; the value is kept exactly below `2^31`. -/
theorem u32_i32_bitcast_value (w : BitVec 32) : w.toInt = (w.toNat : Int) ↔ w.toNat < 2 ^ 31 := by
  have := w.isLt
  rw [BitVec.toInt_eq_toNat_cond]
  split <;> omega

end Conversions
