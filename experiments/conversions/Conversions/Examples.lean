import Conversions.Fixed
import Conversions.Bitcast

/-!
# Boundary values, exceptional inputs and negative controls

Every statement here is about finitely many concrete inputs and is decided by the kernel
(`decide +kernel`, which does not trust `Lean.ofReduceBool`; `Evidentc.Binary32.log2` is defined
so that the kernel can evaluate it). The general theorems are in the other modules; these pin
the values at the boundaries that the issue names (`-0`, subnormals, NaN payloads, the
infinities, `2^24 + 1`, `2^31`, `-2^31`, `u32::MAX`) and show that each confusion of kinds or
policies gives a different result somewhere.
-/

set_option exponentiation.threshold 512

namespace Conversions

open Evidentc.Binary32 OverflowPolicy

/-! ## Integers to `f32` -/

/-- `u32` to `f32` (round to nearest, ties to even) at the boundaries: exact up to `2^24`;
`2^24 + 1` rounds down to `2^24` (a tie, to the even significand), `2^24 + 3` up to `2^24 + 4`;
`2^31` is exact; `2^32 - 129` rounds down, `2^32 - 128` (a tie) and `u32::MAX` round up to
`2^32`, which is not a `u32`. -/
theorem ofU32_boundaries :
    ofU32 0x00000000 = 0x00000000 ∧ ofU32 0x00000001 = 0x3F800000 ∧
    ofU32 0x00FFFFFF = 0x4B7FFFFF ∧ ofU32 0x01000000 = 0x4B800000 ∧
    ofU32 0x01000001 = 0x4B800000 ∧ ofU32 0x01000002 = 0x4B800001 ∧
    ofU32 0x01000003 = 0x4B800002 ∧ ofU32 0x80000000 = 0x4F000000 ∧
    ofU32 0xFFFFFF7F = 0x4F7FFFFF ∧ ofU32 0xFFFFFF80 = 0x4F800000 ∧
    ofU32 0xFFFFFFFF = 0x4F800000 := by
  decide +kernel

/-- `i32` to `f32` at the boundaries: `-2^31` is exact, `2^31 - 1` rounds up to `2^31` (not an
`i32`), `-1` and `0` (to `+0`) are exact, `-(2^24 + 1)` rounds to `-2^24`. -/
theorem ofI32_boundaries :
    ofI32 0x80000000 = 0xCF000000 ∧ ofI32 0x7FFFFFFF = 0x4F000000 ∧
    ofI32 0xFFFFFFFF = 0xBF800000 ∧ ofI32 0x00000000 = 0x00000000 ∧
    ofI32 0xFEFFFFFF = 0xCB800000 := by
  decide +kernel

/-- `2^24 + 1` is the smallest positive integer that does not fit in 24 bits; `2^24 + 2` does. -/
theorem fitsIn24_boundary : ¬ FitsIn24 (2 ^ 24 + 1) ∧ FitsIn24 (2 ^ 24 + 2) := by
  rw [fitsIn24_iff, fitsIn24_iff, ← log2_eq, ← log2_eq]
  decide +kernel

/-! ## `f32` to integers -/

/-- `f32` to `i32` at the boundaries, as (Rust's `as`, WGSL, checked): `2^31` gives
(`2^31 - 1`, `2^31 - 128`, none); `2^31 - 128` and `-2^31` are exact in all three; `-2^31 - 256`
gives (`-2^31`, `-2^31`, none); `-0`, the smallest subnormals of both signs and `-0.99999994`
give `0` in all three; `1.9999999` gives `1` and `-3.0` gives `-3`. -/
theorem toI32_boundaries :
    (rustAsI32 0x4F000000, wgslToI32 0x4F000000, toI32Checked 0x4F000000) =
      (2147483647, some 2147483520, none) ∧
    (rustAsI32 0x4EFFFFFF, wgslToI32 0x4EFFFFFF, toI32Checked 0x4EFFFFFF) =
      (2147483520, some 2147483520, some 2147483520) ∧
    (rustAsI32 0xCF000000, wgslToI32 0xCF000000, toI32Checked 0xCF000000) =
      (-2147483648, some (-2147483648), some (-2147483648)) ∧
    (rustAsI32 0xCF000001, wgslToI32 0xCF000001, toI32Checked 0xCF000001) =
      (-2147483648, some (-2147483648), none) ∧
    [0x80000000, 0x00000001, 0x80000001, 0xBF7FFFFF].all (fun x : BitVec 32 =>
      rustAsI32 x == 0 && wgslToI32 x == some 0 && toI32Checked x == some 0) ∧
    (rustAsI32 0x3FFFFFFF, toI32Checked 0x3FFFFFFF) = (1, some 1) ∧
    (rustAsI32 0xC0400000, toI32Checked 0xC0400000) = (-3, some (-3)) := by
  decide +kernel

/-- Exceptional inputs to `i32`: every NaN (the quiet NaN `0x7FC00000`, the signalling NaN
`0x7F800001` and the negative NaN with every payload bit set `0xFFFFFFFF`) gives `0` in Rust and
no value in WGSL (indeterminate) and checked; `+∞` and `-∞` give `2^31 - 1` and `-2^31` in Rust
and no value in the WGSL model and checked. -/
theorem toI32_exceptional :
    [0x7FC00000, 0x7F800001, 0xFFFFFFFF].all (fun x : BitVec 32 =>
      rustAsI32 x == 0 && wgslToI32 x == none && toI32Checked x == none) ∧
    (rustAsI32 0x7F800000, wgslToI32 0x7F800000, toI32Checked 0x7F800000) =
      (2147483647, none, none) ∧
    (rustAsI32 0xFF800000, wgslToI32 0xFF800000, toI32Checked 0xFF800000) =
      (-2147483648, none, none) := by
  decide +kernel

/-- `f32` to `u32` at the boundaries, as (Rust's `as`, WGSL, checked): `2^32` gives
(`u32::MAX`, `2^32 - 256`, none); `2^32 - 256` is exact; `-1.0` gives (`0`, `0`, none); `-0.5`
gives `0` in all three; a NaN gives (`0`, none, none) and `-∞` (`0`, none, none). -/
theorem toU32_boundaries :
    (rustAsU32 0x4F800000, wgslToU32 0x4F800000, toU32Checked 0x4F800000) =
      (4294967295, some 4294967040, none) ∧
    (rustAsU32 0x4F7FFFFF, wgslToU32 0x4F7FFFFF, toU32Checked 0x4F7FFFFF) =
      (4294967040, some 4294967040, some 4294967040) ∧
    (rustAsU32 0xBF800000, wgslToU32 0xBF800000, toU32Checked 0xBF800000) = (0, some 0, none) ∧
    (rustAsU32 0xBF000000, wgslToU32 0xBF000000, toU32Checked 0xBF000000) =
      (0, some 0, some 0) ∧
    (rustAsU32 0x7FC00000, wgslToU32 0x7FC00000, toU32Checked 0x7FC00000) = (0, none, none) ∧
    (rustAsU32 0xFF800000, wgslToU32 0xFF800000, toU32Checked 0xFF800000) = (0, none, none) := by
  decide +kernel

/-- The model of WGSL gives the values of the examples in WGSL § 15.7.6: `3.9f` to `u32` is `3`,
`-1f` to `u32` is `0`, `1e20f` to `u32` is `4294967040`, `-3.9f` to `i32` is `-3`, `1e20f` to
`i32` is `2147483520` and `-1e20f` to `i32` is `-2147483648` (`0x4079999A`, `0xBF800000`,
`0x60AD78EC`, `0xC079999A`, `0xE0AD78EC` are the binary32 values of these literals). -/
theorem wgsl_spec_examples :
    wgslToU32 0x4079999A = some 3 ∧ wgslToU32 0xBF800000 = some 0 ∧
    wgslToU32 0x60AD78EC = some 4294967040 ∧ wgslToI32 0xC079999A = some (-3) ∧
    wgslToI32 0x60AD78EC = some 2147483520 ∧ wgslToI32 0xE0AD78EC = some (-2147483648) ∧
    ofDecimal 39 1 = 0x4079999A ∧ ofDecimal 100000000000000000000 0 = 0x60AD78EC := by
  decide +kernel

/-! ## Fixed point -/

/-- Q15.16 at the boundaries: the largest number, `2^15 - 2^-16`, rounds to `2^15` in `f32`;
`(2^24 + 1) * 2^-16` rounds to `256`; `-0.5` floors to `-1`; `2^15` in `f32` is out of range
checked (its `x * 2^16` is `2^31`) and saturates to the largest word; `2^-16` and `-2^-16` are
the smallest steps and `2^-17` truncates to `0`; the ends of `i16` widen to the ends of the
integer part. -/
theorem fixed_boundaries :
    fixToF32 0x7FFFFFFF = 0x47000000 ∧ fixToF32 0x01000001 = 0x43800000 ∧
    fixFloor 0xFFFF8000 = -1 ∧
    (f32ToFixChecked 0x47000000, f32ToFixSaturating 0x47000000) = (none, 2147483647) ∧
    (f32ToFix 0x37800000, f32ToFix 0xB7800000, f32ToFix 0x37000000) = (1, -1, 0) ∧
    fixOfI16 0x8000 = 0x80000000 ∧ fixOfI16 0x7FFF = 0x7FFF0000 ∧
    fixOfQ7_8 0x8000 = 0xFF800000 := by
  decide +kernel

/-! ## Bitcasts -/

/-- The bitcast keeps every NaN payload and both zeros, where a value conversion maps every
NaN to one result and both zeros to `0`. -/
theorem bitcast_boundaries :
    [0x7F800001, 0x7FC00000, 0xFFFFFFFF, 0x80000000, 0x00000001, 0x7F800000].all
      (fun w : BitVec 32 => f32ToBits (f32FromBits w) == w) ∧
    [0x7F800001, 0x7FC00000, 0xFFFFFFFF].all (fun w : BitVec 32 => isNaN w && rustAsI32 w == 0) ∧
    rustAsI32 0x80000000 = rustAsI32 0x00000000 := by
  decide +kernel

/-! ## Negative controls -/

/-- **A "widening" that narrows loses information**: keeping 16 bits of a `u32` is not exact
(`0x10000` becomes `0`). -/
theorem narrowing_not_exact :
    ¬ IsExact (fun w : BitVec 32 => w.toNat) (fun w : BitVec 16 => w.toNat) (BitVec.setWidth 16) :=
  fun h => absurd (h 0x10000) (by decide)

/-- **Zero extension is not a widening of a signed integer**: the `i16` `-1` becomes `65535`. -/
theorem zeroExtend_i16_wrong :
    ¬ IsExact (fun w : BitVec 16 => w.toInt) (fun w : BitVec 32 => w.toInt) (BitVec.setWidth 32) :=
  fun h => absurd (h 0xFFFF) (by decide)

/-- **Rounding directions differ**: at `2^24 + 1` (a tie) round to nearest, ties to even, and
toward zero both give `2^24`, but ties away from zero gives `2^24 + 2`; at `2^24 + 3` toward zero
gives `2^24 + 2` where ties to even gives `2^24 + 4`. So `2^24 + 1` alone does not tell
truncation from ties to even. -/
theorem rounding_modes_differ :
    signed false (magDir towardZeroUp ((2 ^ 24 + 1) * 2 ^ 149)) = 0x4B800000 ∧
    signed false (magDir tiesAwayUp ((2 ^ 24 + 1) * 2 ^ 149)) = 0x4B800001 ∧
    ofU32 0x01000001 = 0x4B800000 ∧
    signed false (magDir towardZeroUp ((2 ^ 24 + 3) * 2 ^ 149)) = 0x4B800001 ∧
    ofU32 0x01000003 = 0x4B800002 := by
  decide +kernel

/-- **Saturating is not wrapping at a boundary**: `70000` to `u16` is `65535` saturating and
`4464` wrapping; `2^31` in `f32` to `i32` is `2^31 - 1` with Rust's saturating `as` and `-2^31`
when its truncation is wrapped (as a cast through `i64` would). -/
theorem saturating_not_wrapping :
    uSaturating 16 70000 = 65535 ∧ uWrapping 16 70000 = 4464 ∧
    rustAsI32 0x4F000000 = 2147483647 ∧ sWrapping 32 (truncInt 0x4F000000) = -2147483648 ∧
    sSaturating 16 (-40000) = -32768 ∧ sWrapping 16 (-40000) = 25536 := by
  decide +kernel

/-- **Rust's `as` is not WGSL's conversion**: they differ at `2^31` (`i32`) and `2^32` (`u32`),
and Rust's value for a NaN, `0`, is one value WGSL does not promise. -/
theorem rust_not_wgsl :
    some (rustAsI32 0x4F000000) ≠ wgslToI32 0x4F000000 ∧
    some (rustAsU32 0x4F800000) ≠ wgslToU32 0x4F800000 ∧
    wgslToI32 0x7FC00000 = none := by
  decide +kernel

/-- **Floor is not truncation**: `-0.5` in Q15.16 floors to `-1` (`r >> 16`) and truncates to `0`
(`r / 65536` in Rust, `Int.tdiv`). -/
theorem floor_not_trunc : fixFloor 0xFFFF8000 = -1 ∧ Int.tdiv (0xFFFF8000 : BitVec 32).toInt 65536 = 0 := by
  decide +kernel

/-- **A bitcast is not a numeric conversion**: `u32` `1` converted is `1.0` (`0x3F800000`),
bitcast it is `2^-149` (`0x00000001`). -/
theorem bitcast_not_convert : ofU32 1 = 0x3F800000 ∧ f32FromBits 1 = 0x00000001 := by
  decide +kernel

end Conversions
