import Decimal.Dyadic
import Decimal.Float
import Decimal.Kernel

/-!
# Concrete instances

Each statement is decided by the kernel. They show that the hypotheses of the theorems of
`Decimal.Fixed` and `Decimal.Float` are satisfiable, fix the behaviour at ties and at the ends
of the ranges, and show that the rounding modes and the overflow check are distinguishable
(a specification with another mode, or without the check, gives other values here).
-/

namespace Decimal

open FixedPoint (Mode)

/-- Tenths in an `i32`. -/
def dec1 : Format := ⟨32, 1⟩

/-- Tenths are exact in scale 1: `0.1 + 0.2 = 0.3`, `0.3 + 0.4 = 0.7` and `0.1 + 0.6 = 0.7` as
values, where `tenth_not_dyadic` shows that no binary format holds any of the operands. -/
theorem tenths_exact :
    dec1.add 1 2 = some 3 ∧ dec1.add 3 4 = some 7 ∧ dec1.add 1 6 = some 7 ∧
      dec1.ofNumeral false [1, 0] = some 1 := by
  decide +kernel

/-- Addition at the ends of the `i32` range: the largest sum, and the first failures. -/
theorem add_boundaries :
    dec2.add 2147483646 1 = some 2147483647 ∧ dec2.add 2147483647 1 = none ∧
      dec2.add (-2147483647) (-1) = some (-2147483648) ∧ dec2.add (-2147483648) (-1) = none ∧
      dec2.sub (-2147483648) 1 = none ∧ dec2.sub 0 (-2147483647) = some 2147483647 := by
  decide +kernel

/-- Ties of the product in scale 2: `0.05 · 0.10 = 0.005` rounds to `0.00`, `0.15 · 0.10` to
`0.02` and `0.25 · 0.10` to `0.02` with `nearestEven`, symmetrically for negative products;
`trunc` gives `0.01` and `-0.01`, and `floor` gives `0.01` and `-0.02`. -/
theorem mul_ties :
    dec2.mul .nearestEven 5 10 = some 0 ∧ dec2.mul .nearestEven 15 10 = some 2 ∧
      dec2.mul .nearestEven 25 10 = some 2 ∧ dec2.mul .nearestEven (-15) 10 = some (-2) ∧
      dec2.mul .nearestEven (-25) 10 = some (-2) ∧
      dec2.mul .trunc 15 10 = some 1 ∧ dec2.mul .trunc (-15) 10 = some (-1) ∧
      dec2.mul .floor 15 10 = some 1 ∧ dec2.mul .floor (-15) 10 = some (-2) := by
  decide +kernel

/-- The product at the ends of the range: `21474836.47 · 1.00` is the largest value, and
`21474836.47 · 1.01` fails; `-21474836.48 · 1.00` is the least value and `· -1.00` fails. The
hypotheses of `Format.mul_of_bound` hold for the first. -/
theorem mul_boundaries :
    dec2.mul .nearestEven 2147483647 100 = some 2147483647 ∧
      dec2.mul .nearestEven 2147483647 101 = none ∧
      dec2.mul .nearestEven (-2147483648) 100 = some (-2147483648) ∧
      dec2.mul .nearestEven (-2147483648) (-100) = none ∧
      (dec2.lo * pow10 dec2.scale ≤ 2147483647 * 100 ∧
        (2147483647 : Int) * 100 ≤ dec2.hi * pow10 dec2.scale) := by
  decide +kernel

/-- Rescaling: `214748.36` to scale 4 is exact and `214748.37` fails; `0.0150` and `0.0250` to
scale 2 both round to `0.02` with `nearestEven`, and `trunc` gives `0.01` and `0.02`. -/
theorem rescale_examples :
    Format.rescale 2 dec4 .nearestEven 21474836 = some 2147483600 ∧
      Format.rescale 2 dec4 .nearestEven 21474837 = none ∧
      Format.rescale 2 dec4 .nearestEven (-21474837) = none ∧
      Format.rescale 4 dec2 .nearestEven 150 = some 2 ∧
      Format.rescale 4 dec2 .nearestEven 250 = some 2 ∧
      Format.rescale 4 dec2 .nearestEven (-150) = some (-2) ∧
      Format.rescale 4 dec2 .trunc 150 = some 1 ∧ Format.rescale 4 dec2 .trunc 250 = some 2 := by
  decide +kernel

/-- Conversions: `12.34` and `-0.05` from their digits; the nine-digit numeral `9999999.99`
(the hypotheses of `Format.ofNumeral_exact` hold for nine digits and `w = 32`); the ten-digit
numeral `21474836.48` fails; integers up to `21474836` convert and `21474837` fails; the
numeral of `-1234` is the sign and the digits `4, 3, 2, 1`. -/
theorem conversion_examples :
    dec2.ofNumeral false [4, 3, 2, 1] = some 1234 ∧ dec2.ofNumeral true [5] = some (-5) ∧
      dec2.ofNumeral false [9, 9, 9, 9, 9, 9, 9, 9, 9] = some 999999999 ∧
      (10 : Int) ^ 9 ≤ 2 ^ (dec2.width - 1) ∧
      dec2.ofNumeral false [8, 4, 6, 3, 8, 4, 7, 4, 1, 2] = none ∧
      dec2.ofInt 21474836 = some 2147483600 ∧ dec2.ofInt 21474837 = none ∧
      Format.toNumeral (-1234) = (true, [4, 3, 2, 1]) := by
  decide +kernel

/-- A format with the precision and exponent range of the coefficients of IEEE 754-2008
decimal32 (seven digits, exponents of the integer coefficient from `-101` to `90`); only the
set of finite numbers is taken from the standard, not its encoding or its other rules. -/
def d7 : Ctx := ⟨7, -101, 90⟩

/-- Decimal floating point with seven digits: `0.1 + 0.2 = 0.3` exactly; adding `1` to
`9999999` fails (eight digits); `12345675` and `12345665` are ties and round to the even
coefficients `1234568` and `1234566` with the exponent `1`; `99999995` carries to
`1000000 · 10^2`; the same coefficient at the exponent `89` overflows; `0.1 · 3 = 0.3`
exactly. -/
theorem float_examples :
    d7.add ⟨1, -1⟩ ⟨2, -1⟩ = some ⟨3, -1⟩ ∧ d7.add ⟨1, 0⟩ ⟨5, -1⟩ = some ⟨15, -1⟩ ∧
      d7.add ⟨9999999, 0⟩ ⟨1, 0⟩ = none ∧
      d7.round ⟨12345675, 0⟩ = some ⟨1234568, 1⟩ ∧ d7.round ⟨12345665, 0⟩ = some ⟨1234566, 1⟩ ∧
      d7.round ⟨-12345675, 0⟩ = some ⟨-1234568, 1⟩ ∧
      d7.round ⟨99999995, 0⟩ = some ⟨1000000, 2⟩ ∧ d7.round ⟨99999995, 89⟩ = none ∧
      d7.round ⟨1234567, 0⟩ = some ⟨1234567, 0⟩ ∧
      d7.mul ⟨1, -1⟩ ⟨3, 0⟩ = some ⟨3, -1⟩ ∧
      d7.mul ⟨1234567, 0⟩ ⟨1234567, 0⟩ = some ⟨1524156, 6⟩ := by
  decide +kernel

end Decimal
