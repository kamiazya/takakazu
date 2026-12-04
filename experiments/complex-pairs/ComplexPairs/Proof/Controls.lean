import ComplexPairs.Defs

/-!
# Counterexamples and controls on concrete binary32 bit patterns

Each theorem decides a statement about concrete bit patterns in the kernel
(`decide +kernel`, no `Lean.ofReduceBool`), in `Evidentc.Binary32.rne`.

Properties of `ℂ` that the binary32 pairs do not have:

| Theorem | Property that fails | Operands | Result |
|---|---|---|---|
| `mul_re_cancels` | a relative error bound with a constant below 1 for the real part of a product | `(1 + 2^-12, 1) · (1 + 2^-12, 1 + 2^-11)` | computed real part `+0`, exact real part `2^-24` |
| `add_not_assoc` | associativity of `+` | `(1, 0)`, `(2^-24, 0)`, `(2^-24, 0)` | `1` and `1 + 2^-23` |
| `mul_not_assoc` | associativity of `·` | `(3, 1 + 2^-23)`, `(2, 7)`, `(2, 0.1)` | the imaginary parts differ in the last bit |
| `mul_not_distrib` | distributivity | `(0.1, 0.1) · ((1/3, −3) + (5, 2))` | both parts differ |
| `conj_mul_zero_sign` | `conj (z · w) = conj z · conj w`, bit for bit | `(1, 1) · (1, −1)` | imaginary part `−0` against `+0` |

Division (`divNaive` is the textbook formula, `divSmith32` Smith's algorithm):

| Theorem | Operands | `divNaive` | `divSmith32` |
|---|---|---|---|
| `naive_overflows` | `(2^70, 2^70) / (2^70, 2^70)` | `c·c = +∞`, result `(NaN, NaN)` | `(1, +0)`, the exact quotient |
| `naive_underflows` | `(2^-80, 2^-80) / (2^-80, 2^-80)` | `c·c = +0`, result `(NaN, NaN)` | `(1, +0)`, the exact quotient |
| `smith_ratio_underflows` | `(0, 2^120) / (2^60, 2^-100)` | `(2^-100, +∞)`: `b·c` overflows | `(+0, 2^60)`: `d / c` underflows; the exact real part is above `2^-101` |
| `div_by_zero` | `(1, 1) / (0, 0)` | `(NaN, NaN)` | `(NaN, NaN)` |

Controls for the mutations of the model:

* `inverted_breaks`: Smith's algorithm with the branch condition inverted returns NaNs on
  `(1, 1) / (2^100, 2^-100)`, where `divSmith32` returns `(2^-100, 2^-100)`.
* `wrong_sign_breaks`: the product with `a·c + b·d` for the real part gives `11` for
  `(1, 2) · (3, 4)`, whose real part is `−5`.

This module depends on Lean core and evidentc only.
-/

set_option exponentiation.threshold 512

namespace ComplexPairs

open Evidentc Evidentc.Binary32

/-- **No relative error bound with a constant below 1 for the real part of a product.** For
`z = (1 + 2^-12, 1)` and `w = (1 + 2^-12, 1 + 2^-11)`, all four finite, the computed real part
of `z · w` is `+0`, while the exact real part `a·c − b·d` is `2^-24` (`2^274` in units of
`2^-298`): `a·c` rounds to `1 + 2^-11 = b·d`. The relative error of the real part is `1`. -/
theorem mul_re_cancels :
    (mul rne (0x3F800800, 0x3F800000) (0x3F800800, 0x3F801000)).1 = 0x00000000 ∧
      signedUnits 0x3F800800 * signedUnits 0x3F800800 -
        signedUnits 0x3F800000 * signedUnits 0x3F801000 = 2 ^ 274 := by
  decide +kernel

/-- `+` of binary32 pairs is not associative: `((1, 0) + (2^-24, 0)) + (2^-24, 0) = (1, 0)` and
`(1, 0) + ((2^-24, 0) + (2^-24, 0)) = (1 + 2^-23, 0)`. -/
theorem add_not_assoc :
    add rne (add rne (0x3F800000, 0) (0x33800000, 0)) (0x33800000, 0) = (0x3F800000, 0) ∧
      add rne (0x3F800000, 0) (add rne (0x33800000, 0) (0x33800000, 0)) = (0x3F800001, 0) := by
  decide +kernel

/-- `·` of binary32 pairs is not associative. -/
theorem mul_not_assoc :
    mul rne (mul rne (0x40400000, 0x3F800001) (0x40000000, 0x40E00000)) (0x40000000, 0x3DCCCCCD) =
        (0xC089999E, 0x4237999A) ∧
      mul rne (0x40400000, 0x3F800001) (mul rne (0x40000000, 0x40E00000) (0x40000000, 0x3DCCCCCD)) =
        (0xC089999E, 0x42379999) := by
  decide +kernel

/-- `·` does not distribute over `+` on binary32 pairs. -/
theorem mul_not_distrib :
    mul rne (0x3DCCCCCD, 0x3DCCCCCD) (add rne (0x3EAAAAAB, 0xC0400000) (0x40A00000, 0x40000000)) =
        (0x3F222223, 0x3EDDDDDF) ∧
      add rne (mul rne (0x3DCCCCCD, 0x3DCCCCCD) (0x3EAAAAAB, 0xC0400000))
          (mul rne (0x3DCCCCCD, 0x3DCCCCCD) (0x40A00000, 0x40000000)) =
        (0x3F222222, 0x3EDDDDDD) := by
  decide +kernel

/-- `conj (z · w) = conj z · conj w` fails bit for bit: for `z = (1, 1)`, `w = (1, −1)` the
imaginary part `a·d + b·c` is an exact zero sum of `−1` and `1`, which is `+0`; its conjugate
is `−0`, while the product of the conjugates has the zero sum of `1` and `−1`, `+0`. -/
theorem conj_mul_zero_sign :
    conj32 (mul rne (0x3F800000, 0x3F800000) (0x3F800000, 0xBF800000)) = (0x40000000, 0x80000000) ∧
      mul rne (conj32 (0x3F800000, 0x3F800000)) (conj32 (0x3F800000, 0xBF800000)) =
        (0x40000000, 0x00000000) := by
  decide +kernel

/-- **The textbook division overflows in an intermediate where Smith's does not.** For
`z = w = (2^70, 2^70)`, whose quotient is `1`: `c·c` is `+∞` and `divNaive` returns two NaNs;
`divSmith32` returns `(1, +0)`. -/
theorem naive_overflows :
    Binary32.mul 0x62800000 0x62800000 = inf false ∧
      divNaive rne (0x62800000, 0x62800000) (0x62800000, 0x62800000) = (nan, nan) ∧
      divSmith32 (0x62800000, 0x62800000) (0x62800000, 0x62800000) = (0x3F800000, 0x00000000) := by
  decide +kernel

/-- **The textbook division underflows in an intermediate where Smith's does not.** For
`z = w = (2^-80, 2^-80)`: `c·c` is `+0`, the denominator is `+0` and `divNaive` returns two
NaNs; `divSmith32` returns `(1, +0)`. -/
theorem naive_underflows :
    Binary32.mul 0x17800000 0x17800000 = zero false ∧
      divNaive rne (0x17800000, 0x17800000) (0x17800000, 0x17800000) = (nan, nan) ∧
      divSmith32 (0x17800000, 0x17800000) (0x17800000, 0x17800000) = (0x3F800000, 0x00000000) := by
  decide +kernel

/-- Smith's algorithm with the branch condition inverted breaks: on `(1, 1) / (2^100, 2^-100)`
the ratio `c / d = 2^200` overflows and the result is two NaNs, where `divSmith32` returns
`(2^-100, 2^-100)`. -/
theorem inverted_breaks :
    divSmithInverted rne absLe (0x3F800000, 0x3F800000) (0x71800000, 0x0D800000) = (nan, nan) ∧
      divSmith32 (0x3F800000, 0x3F800000) (0x71800000, 0x0D800000) = (0x0D800000, 0x0D800000) := by
  decide +kernel

/-- The product with the sign of `b·d` wrong breaks: `(1, 2) · (3, 4) = (−5, 10)`, and the
wrong sign gives `(11, 10)`. -/
theorem wrong_sign_breaks :
    mul rne (0x3F800000, 0x40000000) (0x40400000, 0x40800000) = (0xC0A00000, 0x41200000) ∧
      mulWrongSign rne (0x3F800000, 0x40000000) (0x40400000, 0x40800000) =
        (0x41300000, 0x41200000) := by
  decide +kernel

/-- **Smith's algorithm loses a component when its ratio underflows.** For `z = (0, 2^120)` and
`w = (2^60, 2^-100)`, all finite: the ratio `d / c = 2^-160` rounds to `+0`, and `divSmith32`
returns the real part `+0`. The exact real part `(a·c + b·d) / (c·c + d·d)` is above `2^-101`,
a normal binary32 magnitude (in units of `2^-298`: `2^101·(a·c + b·d) > c·c + d·d`). On the
same operands `divNaive` returns `(2^-100, +∞)`: its real part is the rounded quotient, and
`b·c = 2^180` overflows in its imaginary part, where Smith's returns `2^60`. -/
theorem smith_ratio_underflows :
    Binary32.div 0x0D800000 0x5D800000 = zero false ∧
      divSmith32 (0x00000000, 0x7B800000) (0x5D800000, 0x0D800000) = (0x00000000, 0x5D800000) ∧
      divNaive rne (0x00000000, 0x7B800000) (0x5D800000, 0x0D800000) = (0x0D800000, inf false) ∧
      2 ^ 101 * (signedUnits 0x00000000 * signedUnits 0x5D800000 +
          signedUnits 0x7B800000 * signedUnits 0x0D800000) >
        signedUnits 0x5D800000 * signedUnits 0x5D800000 +
          signedUnits 0x0D800000 * signedUnits 0x0D800000 := by
  decide +kernel

/-- **Division by `(0, 0)`** returns NaNs in binary32 by both algorithms, for `z = (1, 1)`: the
textbook formula divides `1·0 + 1·0 = +0` by `0·0 + 0·0 = +0`, and Smith's ratio is `0 / 0`.
Over exact scalars Lean's `x / 0 = 0` makes both results `(0, 0)`, which is also mathlib's
`z / 0`; that is a convention of the proof assistant, not a property of a target, and the
theorems of `ComplexPairs.Proof.Algebra` exclude the divisor `(0, 0)`. -/
theorem div_by_zero :
    divNaive rne (0x3F800000, 0x3F800000) (0x00000000, 0x00000000) = (nan, nan) ∧
      divSmith32 (0x3F800000, 0x3F800000) (0x00000000, 0x00000000) = (nan, nan) := by
  decide +kernel

end ComplexPairs
