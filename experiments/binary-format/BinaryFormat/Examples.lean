import BinaryFormat.Agree

/-!
# Boundary values and negative controls

Every statement here is about concrete values and is decided by the kernel
(`decide +kernel`). The boundary values show the three formats giving the
bit patterns of IEEE 754; the negative controls show that the hypotheses and the parameters
matter: a format with `emin` off by one is not binary32, binary16 and binary32 round the same
number differently, the rounding directions differ, and the encoding theorems fail without
their hypotheses.
-/

set_option exponentiation.threshold 2100

namespace BinaryFormat

open Evidentc

/-- The pattern that the rational `±P / Q` rounds to. -/
def bitsOf (F : Format) (mode : Mode) (neg : Bool) (P Q : Nat) : Nat :=
  encode F (roundRat F mode neg P Q)

/-! ## Boundary values -/

/-- binary16: `1`, `1/3`, `0.1`, the largest finite value, the overflow threshold `65520`
(a tie, which rounds to the even significand `2^11` and overflows), the value just below it,
the smallest subnormal `2^-24`, half of it (a tie, to the even significand `0`), and just above
half of it. -/
theorem binary16_boundaries :
    bitsOf binary16 .nearestEven false 1 1 = 0x3C00 ∧
    bitsOf binary16 .nearestEven false 1 3 = 0x3555 ∧
    bitsOf binary16 .nearestEven false 1 10 = 0x2E66 ∧
    bitsOf binary16 .nearestEven false 65504 1 = 0x7BFF ∧
    bitsOf binary16 .nearestEven false 65520 1 = 0x7C00 ∧
    bitsOf binary16 .nearestEven false 65519 1 = 0x7BFF ∧
    bitsOf binary16 .nearestEven false 1 (2 ^ 24) = 0x0001 ∧
    bitsOf binary16 .nearestEven false 1 (2 ^ 25) = 0x0000 ∧
    bitsOf binary16 .nearestEven true 1 (2 ^ 25) = 0x8000 ∧
    bitsOf binary16 .nearestEven false 3 (2 ^ 26) = 0x0001 ∧
    decode binary16 0x7C00 = .inf false ∧ decode binary16 0xFE01 = .nan ∧
    decode binary16 0x03FF = .fin false 1023 0 ∧ decode binary16 0x0400 = .fin false 1024 0 ∧
    decode binary16 0x7BFF = .fin false 2047 29 := by
  decide +kernel

/-- binary32, by the generic model: the same kinds of boundary. -/
theorem binary32_boundaries :
    bitsOf binary32 .nearestEven false 1 1 = 0x3F800000 ∧
    bitsOf binary32 .nearestEven false 1 3 = 0x3EAAAAAB ∧
    bitsOf binary32 .nearestEven false 1 10 = 0x3DCCCCCD ∧
    bitsOf binary32 .nearestEven false (2 ^ 24 + 1) 1 = 0x4B800000 ∧
    bitsOf binary32 .nearestEven false (2 ^ 24 + 3) 1 = 0x4B800002 ∧
    bitsOf binary32 .nearestEven false (2 ^ 128 - 2 ^ 103) 1 = 0x7F800000 ∧
    bitsOf binary32 .nearestEven false (2 ^ 128 - 2 ^ 103 - 1) 1 = 0x7F7FFFFF ∧
    bitsOf binary32 .nearestEven false 1 (2 ^ 149) = 0x00000001 ∧
    bitsOf binary32 .nearestEven false 1 (2 ^ 150) = 0x00000000 := by
  decide +kernel

/-- binary64: `1`, `1/3`, `0.1`, `2^53 + 1` (a tie, to even), the largest finite value, the
overflow threshold, the smallest subnormal `2^-1074` and half of it. -/
theorem binary64_boundaries :
    bitsOf binary64 .nearestEven false 1 1 = 0x3FF0000000000000 ∧
    bitsOf binary64 .nearestEven false 1 3 = 0x3FD5555555555555 ∧
    bitsOf binary64 .nearestEven false 1 10 = 0x3FB999999999999A ∧
    bitsOf binary64 .nearestEven false (2 ^ 53 + 1) 1 = 0x4340000000000000 ∧
    bitsOf binary64 .nearestEven false (2 ^ 53 + 3) 1 = 0x4340000000000002 ∧
    bitsOf binary64 .nearestEven false (2 ^ 1024 - 2 ^ 971) 1 = 0x7FEFFFFFFFFFFFFF ∧
    bitsOf binary64 .nearestEven false (2 ^ 1024 - 2 ^ 970) 1 = 0x7FF0000000000000 ∧
    bitsOf binary64 .nearestEven false 1 (2 ^ 1074) = 0x0000000000000001 ∧
    bitsOf binary64 .nearestEven false 1 (2 ^ 1075) = 0x0000000000000000 := by
  decide +kernel

/-- The directed rounding directions on `±1/3`, on an overflow and on an underflow, in
binary16: toward zero and toward negative truncate `1/3`, toward positive takes the next value;
for `-1/3` the two directed ones are exchanged; `65520` overflows to the largest finite value
toward zero and toward negative and to `+∞` toward positive; a positive value below the
smallest subnormal gives `+0` or the smallest subnormal. -/
theorem directed_examples :
    bitsOf binary16 .towardZero false 1 3 = 0x3555 ∧
    bitsOf binary16 .towardNegative false 1 3 = 0x3555 ∧
    bitsOf binary16 .towardPositive false 1 3 = 0x3556 ∧
    bitsOf binary16 .towardZero true 1 3 = 0xB555 ∧
    bitsOf binary16 .towardNegative true 1 3 = 0xB556 ∧
    bitsOf binary16 .towardPositive true 1 3 = 0xB555 ∧
    bitsOf binary16 .towardZero false 65520 1 = 0x7BFF ∧
    bitsOf binary16 .towardNegative false 65520 1 = 0x7BFF ∧
    bitsOf binary16 .towardPositive false 65520 1 = 0x7C00 ∧
    bitsOf binary16 .towardNegative true 65520 1 = 0xFC00 ∧
    bitsOf binary16 .towardPositive false 1 (2 ^ 30) = 0x0001 ∧
    bitsOf binary16 .towardZero false 1 (2 ^ 30) = 0x0000 := by
  decide +kernel

/-- The sign of an exact zero sum (IEEE 754 § 6.3): `1 + (-1)` is `+0` under roundTiesToEven,
roundTowardZero and roundTowardPositive, and `-0` under roundTowardNegative; `(-0) + (-0)` is
`-0`. -/
theorem zero_sum_sign :
    add binary16 .nearestEven (decode binary16 0x3C00) (decode binary16 0xBC00) = .fin false 0 0 ∧
    add binary16 .towardZero (decode binary16 0x3C00) (decode binary16 0xBC00) = .fin false 0 0 ∧
    add binary16 .towardPositive (decode binary16 0x3C00) (decode binary16 0xBC00) =
      .fin false 0 0 ∧
    add binary16 .towardNegative (decode binary16 0x3C00) (decode binary16 0xBC00) =
      .fin true 0 0 ∧
    add binary16 .towardPositive (decode binary16 0x8000) (decode binary16 0x8000) =
      .fin true 0 0 := by
  decide +kernel

/-- Conversions between formats: binary16 `1/3` widens to binary32 and binary64 exactly and
comes back; binary64 `1/3` narrows to the binary32 and the binary16 values of `1/3`. -/
theorem convert_examples :
    encode binary32 (convert binary16 binary32 .nearestEven (decode binary16 0x3555)) =
      0x3EAAA000 ∧
    encode binary64 (convert binary16 binary64 .nearestEven (decode binary16 0x3555)) =
      0x3FD5540000000000 ∧
    encode binary16 (convert binary64 binary16 .nearestEven (decode binary64 0x3FD5540000000000))
      = 0x3555 ∧
    encode binary32 (convert binary64 binary32 .nearestEven (decode binary64 0x3FD5555555555555))
      = 0x3EAAAAAB ∧
    encode binary16 (convert binary64 binary16 .nearestEven (decode binary64 0x3FD5555555555555))
      = 0x3555 := by
  decide +kernel

/-- A format whose unit is more than one: 3 significand bits and exponents 4 and 5, so one
unit is `2^2 = 4`. The three standard formats all have a unit below one. -/
def coarse : Format := ⟨3, 4, 5, 2⟩

/-- **A unit above one.** In `coarse` a unit is `4 / 1`. The number `4` is one unit; its
square `16` is four units, the smallest normal value; `16 / 4` is one unit again; `4` converts
to the binary16 pattern of `4.0` and back; and `1` is a quarter of a unit, which rounds to
zero to nearest and to one unit toward positive. Each of these would be different if
`unitNum` were `1` or stood on the other side of a fraction in `roundRat`, `mul`, `div` or
`convert`. -/
theorem coarse_examples :
    coarse.Valid ∧ coarse.unitNum = 4 ∧ coarse.unitDen = 1 ∧
    roundRat coarse .nearestEven false 4 1 = .fin false 1 0 ∧
    roundRat coarse .nearestEven false 16 1 = .fin false 4 0 ∧
    roundRat coarse .nearestEven false 1 1 = .fin false 0 0 ∧
    roundRat coarse .towardPositive false 1 1 = .fin false 1 0 ∧
    mul coarse .nearestEven (.fin false 1 0) (.fin false 1 0) = .fin false 4 0 ∧
    div coarse .nearestEven (.fin false 4 0) (.fin false 1 0) = .fin false 1 0 ∧
    encode binary16 (convert coarse binary16 .nearestEven (.fin false 1 0)) = 0x4400 ∧
    convert binary16 coarse .nearestEven (decode binary16 0x4400) = .fin false 1 0 := by
  decide +kernel

/-! ## Negative controls -/

/-- binary32 with `emin` and `emax` one too large: a valid format with the same encoding
widths. -/
def offByOne : Format := ⟨24, -125, 128, 8⟩

/-- binary32 with only `emin` one too large: not a valid format, because the 8-bit exponent
field then has one more code than there are binades. -/
def shortRange : Format := ⟨24, -125, 127, 8⟩

/-- **An off-by-one `emin` breaks the agreement with `Evidentc.Binary32` on a subnormal.**
`offByOne` is valid and decodes the pattern `0x00000001` to one unit, as binary32 does, but its
unit is `2^-148`, so the value is not the `2^-149` of `Evidentc.Binary32.units` (the two values
compared as fractions); and its product of that subnormal with the pattern of `2.0` is the
pattern `0x00000004`, where `Evidentc.Binary32.mul` gives `0x00000002`. The same statements
with `binary32` hold (`binary32_unit`, `mul_agrees`). `shortRange` is not a valid format. -/
theorem emin_off_by_one :
    offByOne.Valid ∧ ¬ shortRange.Valid ∧
    decode offByOne 0x00000001 = .fin false 1 0 ∧
    offByOne.unitDen = 2 ^ 148 ∧
    (decode offByOne 0x00000001).units * offByOne.unitNum * 2 ^ 149 ≠
      Binary32.units 0x00000001 * offByOne.unitDen ∧
    (decode binary32 0x00000001).units * binary32.unitNum * 2 ^ 149 =
      Binary32.units 0x00000001 * binary32.unitDen ∧
    BitVec.ofNat 32 (encode offByOne (mul offByOne .nearestEven
      (decode offByOne 0x00000001) (decode offByOne 0x40000000))) = 0x00000004#32 ∧
    Binary32.mul 0x00000001 0x40000000 = 0x00000002#32 := by
  decide +kernel

/-- **binary16 and binary32 round the same number differently.** `1 + 2^-20` is a binary32
value (`0x3F800008`, exact) and rounds to `1` in binary16 (`0x3C00`); the binary16 result
converted to binary32 is not the binary32 result. And `65520` is finite in binary32 and
overflows in binary16. -/
theorem binary16_differs_from_binary32 :
    bitsOf binary32 .nearestEven false (2 ^ 20 + 1) (2 ^ 20) = 0x3F800008 ∧
    bitsOf binary16 .nearestEven false (2 ^ 20 + 1) (2 ^ 20) = 0x3C00 ∧
    convert binary16 binary32 .nearestEven (roundRat binary16 .nearestEven false (2 ^ 20 + 1)
      (2 ^ 20)) ≠ roundRat binary32 .nearestEven false (2 ^ 20 + 1) (2 ^ 20) ∧
    roundRat binary16 .nearestEven false 65520 1 = .inf false ∧
    roundRat binary32 .nearestEven false 65520 1 = .fin false 16773120 141 := by
  decide +kernel

/-- **The encoding theorems need their hypotheses.** A NaN pattern with a payload or a sign
does not come back from its value (`encode_decode` excludes NaNs); a representation that is not
canonical, here `1 * 2^5` units, does not come back from its encoding (`decode_encode` requires
`Canonical`); and a pattern of 33 bits does not come back either. -/
theorem encoding_hypotheses_needed :
    encode binary32 (decode binary32 0x7F800001) ≠ 0x7F800001 ∧
    encode binary32 (decode binary32 0xFFC00000) ≠ 0xFFC00000 ∧
    decode binary32 (encode binary32 (.fin false 1 5)) ≠ .fin false 1 5 ∧
    encode binary32 (decode binary32 0x100000000) ≠ 0x100000000 := by
  decide +kernel

/-- **A wrong tie rule is told apart.** `2^24 + 1` is a tie in binary32: ties to even gives
`2^24`, as toward zero does, but `2^24 + 3`, also a tie, gives `2^24 + 4` where toward zero
gives `2^24 + 2`; so the generic rounding in the direction `towardZero` does not agree with
`Evidentc.Binary32.ofRat`, which `ofRat_agrees` proves `nearestEven` does. -/
theorem directions_differ :
    enc (round binary32 .towardZero false ((2 ^ 24 + 3) * 2 ^ 149) 1) ≠
      Binary32.ofRat false ((2 ^ 24 + 3) * 2 ^ 149) 1 ∧
    enc (round binary32 .nearestEven false ((2 ^ 24 + 3) * 2 ^ 149) 1) =
      Binary32.ofRat false ((2 ^ 24 + 3) * 2 ^ 149) 1 := by
  decide +kernel

end BinaryFormat
