import LimbFloat.Agree

/-!
# Concrete instances and negative controls

Every statement here is about fixed bit patterns and is decided by the kernel
(`decide +kernel`). Each pins the 64 bits that `mulBits` computes, and, outside the domain, the
64 bits of the model's product next to them.

* `in_domain`: products in the domain, among them the cases of the rounding that a wrong
  implementation gets wrong: ties with an even and with an odd quotient, a remainder of half a
  unit plus bits in the lowest word only or in the middle bits only, a remainder just below
  half, a rounding that carries from the lower into the upper word of the significand, and a
  significand that rounds up to `2^53`; each for products of 105 bits and of 106 bits where
  both exist. The operands were found by a search outside this package; `in_domain` states
  the products and `in_domain_kinds` states which case each is.
* `outside_domain_differs`: operands outside the domain on which `mulBits` is not the model's
  product: a zero, a subnormal number, an infinity, an overflow, an underflow, and a product
  just below the smallest normal number that the model rounds up to it.
* `outside_domain_agrees`: operands outside the domain on which `mulBits` is the model's
  product all the same, so `InDomain` is sufficient for agreement and not necessary.
-/

namespace LimbFloat.Controls

open BinaryFormat

/-- The 64 bits of the model's product of two bit patterns, rounded to nearest-even. -/
def modelBits (a b : BitVec 64) : Nat := encode binary64 (mul binary64 .nearestEven (dec a) (dec b))

/-- Products in the domain, as `(a, b, mulBits a b)`. In order: `1.5 · 1.5 = 2.25`, exact, with
the three combinations of signs; `(1 + 2^-52)^2`, which rounds down to `1 + 2^-51`;
`2^-511 · 2^-511 = 2^-1022`, the smallest result of the domain; the largest finite number
times `1`; then, for a product of the significands of 105 bits and of 106 bits each, a tie with
an even quotient (rounded down), a tie with an odd quotient (rounded up), half a unit plus bits
in the lowest word only (rounded up), half a unit plus bits in bits 32 to 51 only (rounded up),
two units of the last word below half (rounded down), and a rounding up that carries from the
lower word `0xFFFFFFFF` into the upper word; and last a product of 105 bits whose significand
rounds up to `2^53`, which is `2.0`. -/
def inDomainCases : List (BitVec 64 × BitVec 64 × BitVec 64) := [
  (0x3FF8000000000000, 0x3FF8000000000000, 0x4002000000000000),
  (0xBFF8000000000000, 0x3FF8000000000000, 0xC002000000000000),
  (0xBFF8000000000000, 0xBFF8000000000000, 0x4002000000000000),
  (0x3FF0000000000001, 0x3FF0000000000001, 0x3FF0000000000002),
  (0x2000000000000000, 0x2000000000000000, 0x0010000000000000),
  (0x7FEFFFFFFFFFFFFF, 0x3FF0000000000000, 0x7FEFFFFFFFFFFFFF),
  (0x3FF3243F6A8885A3, 0x3FF8000000000000, 0x3FFCB65F1FCCC874),
  (0x3FF3243F6A8885A5, 0x3FF8000000000000, 0x3FFCB65F1FCCC878),
  (0x3FFCECB57BC1C110, 0x3FF04342291D9A1D, 0x3FFD664C4E78AF99),
  (0x3FF2C4AB80000000, 0x3FF6806C64534F4B, 0x3FFA65105134891D),
  (0x3FF85D3185634087, 0x3FF4C05DF39E7AC9, 0x3FFF996B49A5425B),
  (0x3FF0000155555555, 0x3FF8000000000000, 0x3FF8000200000000),
  (0x3FF9921FB54442DC, 0x3FFC000000000000, 0x40065FDBBE9BBA80),
  (0x3FF9921FB54442D4, 0x3FFC000000000000, 0x40065FDBBE9BBA7A),
  (0x3FF951943E95DA0E, 0x3FFAFDADB6E21ACF, 0x40055AFEE0A4E4CB),
  (0x3FFC5FEE00000000, 0x3FF3E2F3FFEFE391, 0x4001A2332C4876D3),
  (0x3FFDBE8BE5FF595A, 0x3FFF0242E0C568DB, 0x400CD2B1997B9AB1),
  (0x3FF8000124924924, 0x3FFC000000000000, 0x4005000100000000),
  (0x3FF6A09E667F3BCC, 0x3FF6A09E667F3BCD, 0x4000000000000000)]

/-- Each case of `inDomainCases` is in the domain, and `mulBits` computes the stated bits,
which are the model's. -/
theorem in_domain :
    inDomainCases.all (fun (a, b, r) =>
      decide (InDomain a b) && mulBits a b == r && modelBits a b == r.toNat) = true := by
  decide +kernel

/-- What the rounding of the product of two bit patterns meets, as six numbers: `n`, `1` when
the product `P` of the significands has 106 bits; the parity of the truncated quotient `q` of
`P` by `2^(52 + n)`; `1` when the lower word of `q` is `0xFFFFFFFF`; the half bit, `1` when the
remainder is at least half of the divisor; `1` when the lowest word of the normalized product
`P · 2^(1 - n)` is not zero; and `1` when its bits 32 to 51 are not all zero. -/
def kind (a b : BitVec 64) : List Nat :=
  let P := sigProd a b
  let D := P * 2 ^ (1 - topBit P)
  [topBit P, D / 2 ^ 53 % 2, if D / 2 ^ 53 % 2 ^ 32 = 2 ^ 32 - 1 then 1 else 0,
    D / 2 ^ 52 % 2, if D % 2 ^ 32 = 0 then 0 else 1, if D / 2 ^ 32 % 2 ^ 20 = 0 then 0 else 1]

/-- The cases 7 to 19 of `inDomainCases` are what its description says: for a product of 105
bits, then of 106 bits, a tie with an even quotient, a tie with an odd quotient, half a unit
plus bits of the lowest word only (even quotient), half a unit plus bits 32 to 51 only (even
quotient), a remainder below half with lower bits set, and a tie with an odd quotient whose
lower word is `0xFFFFFFFF`; and the last case, of 105 bits, has `carryOut = 1` (its quotient
is `2^53 - 1` and is rounded up). -/
theorem in_domain_kinds :
    (inDomainCases.drop 6).map (fun (a, b, _) => kind a b) =
      [[0, 0, 0, 1, 0, 0], [0, 1, 0, 1, 0, 0], [0, 0, 0, 1, 1, 0], [0, 0, 0, 1, 0, 1],
        [0, 1, 0, 0, 1, 1], [0, 1, 1, 1, 0, 0],
        [1, 0, 0, 1, 0, 0], [1, 1, 0, 1, 0, 0], [1, 0, 0, 1, 1, 0], [1, 0, 0, 1, 0, 1],
        [1, 1, 0, 0, 1, 1], [1, 1, 1, 1, 0, 0],
        [0, 1, 1, 1, 1, 1]] ∧
      carryOut (sigProd 0x3FF6A09E667F3BCC 0x3FF6A09E667F3BCD) = 1 := by
  decide +kernel

/-- Operands outside the domain on which `mulBits` is not the model's product, as
`(a, b, mulBits a b, modelBits a b)`. In order: `0 · 1.5` (the model gives `0`; `mulBits` reads
the zero as `2^-1023` and returns a subnormal pattern); the smallest subnormal number times
`2`; `∞ · 1.5` (`mulBits` returns the bits of a NaN); `∞ · 0` (the model gives a NaN);
the largest finite number times `2` (the model overflows to `∞`; `mulBits` returns the bits of
a NaN); `2^-1022 · 0.5` (the model gives the subnormal `2^-1023`; `mulBits` returns `0`); and
`(1 - 2^-53) · 2^-1022`, exactly halfway between the largest subnormal number and the smallest
normal number, which the model rounds to the normal one and `mulBits` returns as the
subnormal one. -/
def outsideCases : List (BitVec 64 × BitVec 64 × BitVec 64 × Nat) := [
  (0x0000000000000000, 0x3FF8000000000000, 0x0008000000000000, 0x0000000000000000),
  (0x0000000000000001, 0x4000000000000000, 0x0010000000000001, 0x0000000000000002),
  (0x7FF0000000000000, 0x3FF8000000000000, 0x7FF8000000000000, 0x7FF0000000000000),
  (0x7FF0000000000000, 0x0000000000000000, 0x4000000000000000, 0x7FF8000000000000),
  (0x7FEFFFFFFFFFFFFF, 0x4000000000000000, 0x7FFFFFFFFFFFFFFF, 0x7FF0000000000000),
  (0x0010000000000000, 0x3FE0000000000000, 0x0000000000000000, 0x0008000000000000),
  (0x3FEFFFFFFFFFFFFF, 0x0010000000000000, 0x000FFFFFFFFFFFFF, 0x0010000000000000)]

theorem outside_domain_differs :
    outsideCases.all (fun (a, b, r, m) =>
      !decide (InDomain a b) && mulBits a b == r && modelBits a b == m && r.toNat != m) = true := by
  decide +kernel

/-- Operands outside the domain on which `mulBits` is the model's product all the same, as
`(a, b, mulBits a b)`: `0 · 1`, `∞ · 1` and the quiet NaN times `1` (the fraction field of the
other operand is `0`, so the fields pass through), and a product below `2^-1022` whose
significand rounds up to `2^53`, which both give as `2^-1022`. -/
def agreeingOutsideCases : List (BitVec 64 × BitVec 64 × BitVec 64) := [
  (0x0000000000000000, 0x3FF0000000000000, 0x0000000000000000),
  (0x7FF0000000000000, 0x3FF0000000000000, 0x7FF0000000000000),
  (0x7FF8000000000000, 0x3FF0000000000000, 0x7FF8000000000000),
  (0x3FE6A09E667F3BCC, 0x0016A09E667F3BCD, 0x0010000000000000)]

theorem outside_domain_agrees :
    agreeingOutsideCases.all (fun (a, b, r) =>
      !decide (InDomain a b) && mulBits a b == r && modelBits a b == r.toNat) = true := by
  decide +kernel

end LimbFloat.Controls
