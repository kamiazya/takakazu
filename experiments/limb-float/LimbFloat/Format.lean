import FixedPoint.Round

/-!
# A finite binary format with 53 significant bits, and its multiplication

This is the specification side. It mentions no limb and no word operation.

A value is a sign, a significand and an exponent (`Fp`): `⟨s, m, e⟩` denotes the rational
`(-1)^s · m · 2^e`. `decode` reads a binary64 bit pattern whose exponent field is neither `0`
nor `2047` (`IsNormal`) as such a value, with `2^52 ≤ m < 2^53` and `-1074 ≤ e ≤ 971`.

`roundSig N k` rounds the positive value `N · 2^k` to 53 significant bits, to nearest, ties to
even, with an unbounded exponent: for `N` with `53 + d` bits (`d = log2 N - 52 > 0`), the
significand is the integer quotient `N / 2^d` rounded to nearest-even, and the exponent is
`k + d`. The rounded quotient is `FixedPoint.divRound .nearestEven` of experiments/fixed-point,
whose theorems (`FixedPoint.divRound_err`, `FixedPoint.divRound_nearestEven_tie`) state that
it is within half a unit and even on a tie; `roundSig_spec` restates them for the significand.
A quotient that rounds up to `2^53` is written `2^52` with the exponent one higher, which is
the same value.

`mulSpec` is the product: the signs are combined, the significands are multiplied exactly as
natural numbers, the exponents are added, and the exact product is rounded once by `roundSig`.

This local model covers what one operation on normal values needs. It has no zero, no
subnormal, no infinity and no NaN, no exception flags and no other rounding direction, and it
is fixed to 53 bits. A parameterized finite floating-point semantics of the repository, once
there is one, should replace it; the statements here are written so that only `Fp`, `decode`,
`roundSig` and `mulSpec` would change.

Searched before defining it: `Evidentc.Binary32` (binary32 only: its `roundMag` is written for
24 bits and the binary32 exponent range, not parameterized), experiments/binary32-real (binary32
over the reals, needs mathlib), experiments/float-float and experiments/two-sum (binary32),
experiments/fixed-point (`divRound`, reused here), and Lean core (`Float` is opaque: no theorem
about its operations).
-/

namespace LimbFloat

open FixedPoint

/-- `⟨s, m, e⟩` denotes `(-1)^s · m · 2^e`. -/
structure Fp where
  sign : Bool
  m : Nat
  e : Int
  deriving DecidableEq, Repr

/-- The exponent field of a binary64 bit pattern: bits 52 to 62. -/
def expField (x : BitVec 64) : Nat := x.toNat / 2 ^ 52 % 2 ^ 11

/-- The fraction field: bits 0 to 51. -/
def fracField (x : BitVec 64) : Nat := x.toNat % 2 ^ 52

/-- The sign: bit 63. -/
def signBit (x : BitVec 64) : Bool := decide (2 ^ 63 ≤ x.toNat)

/-- A normal number: the exponent field is neither `0` (zeros and subnormals) nor `2047`
(infinities and NaNs). -/
def IsNormal (x : BitVec 64) : Prop := 1 ≤ expField x ∧ expField x ≤ 2046

instance (x : BitVec 64) : Decidable (IsNormal x) := inferInstanceAs (Decidable (_ ∧ _))

/-- The value of a bit pattern, read as a normal number: the significand is the fraction with
the implicit leading bit, and the exponent is that of its last bit. -/
def decode (x : BitVec 64) : Fp := ⟨signBit x, 2 ^ 52 + fracField x, (expField x : Int) - 1075⟩

/-- A significand of exactly 53 bits and an exponent of the normal range of binary64: the values
that `decode` returns on normal bit patterns (`decode_canonical`). -/
def Fp.Canonical (r : Fp) : Prop := 2 ^ 52 ≤ r.m ∧ r.m < 2 ^ 53 ∧ -1074 ≤ r.e ∧ r.e ≤ 971

instance (r : Fp) : Decidable r.Canonical := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

theorem decode_canonical {x : BitVec 64} (h : IsNormal x) : (decode x).Canonical := by
  simp only [IsNormal, expField] at h
  simp only [Fp.Canonical, decode, fracField, expField]
  omega

/-- A bit pattern is determined by its sign, significand and exponent. -/
theorem decode_inj {x y : BitVec 64} (h : decode x = decode y) : x = y := by
  simp only [decode, Fp.mk.injEq, signBit, fracField, expField, decide_eq_decide] at h
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  have := y.isLt
  omega

/-- `N · 2^k` rounded to 53 significant bits, to nearest, ties to even, with an unbounded
exponent, as a significand and an exponent. For `N < 2^53` the value is representable and is
returned as it is (not normalized to 53 bits). -/
def roundSig (N : Nat) (k : Int) : Nat × Int :=
  if N < 2 ^ 53 then (N, k)
  else
    let d := N.log2 - 52
    let q := (divRound .nearestEven N (2 ^ d)).toNat
    if q = 2 ^ 53 then (2 ^ 52, k + d + 1) else (q, k + d)

/-- The product of two values: the exact product, rounded once. -/
def mulSpec (a b : Fp) : Fp :=
  let r := roundSig (a.m * b.m) (a.e + b.e)
  ⟨a.sign != b.sign, r.1, r.2⟩

/-- What `roundSig` computes for `N ≥ 2^53`, with `d = log2 N - 52`: `N` has `53 + d` bits; the
rounded quotient `q` of `N` by `2^d` has 53 bits or is `2^53`; `q · 2^d` is within half of
`2^d` of `N` (half a unit in the last place of the 53-bit significand); and when it is exactly
half away, `q` is even. -/
theorem roundSig_spec {N : Nat} (hN : 2 ^ 53 ≤ N) :
    let d := N.log2 - 52
    let q := divRound .nearestEven N (2 ^ d)
    2 ^ 52 * 2 ^ d ≤ N ∧ N < 2 ^ 53 * 2 ^ d ∧ 2 ^ 52 ≤ q ∧ q ≤ 2 ^ 53 ∧
      2 * ((N : Int) - q * (2 ^ d : Nat)).natAbs ≤ 2 ^ d ∧
      (2 * ((N : Int) - q * (2 ^ d : Nat)).natAbs = 2 ^ d → q % 2 = 0) := by
  intro d q
  have hN0 : N ≠ 0 := by omega
  have hlog : 53 ≤ N.log2 := (Nat.le_log2 hN0).2 hN
  have hd : 52 + d = N.log2 := by omega
  have hlo : 2 ^ 52 * 2 ^ d ≤ N := by rw [← Nat.pow_add, hd]; exact Nat.log2_self_le hN0
  have hhi : N < 2 ^ 53 * 2 ^ d := by
    rw [← Nat.pow_add, show 53 + d = N.log2 + 1 by omega]; exact Nat.lt_log2_self
  have hD : 0 < 2 ^ d := Nat.two_pow_pos d
  have herr : 2 * ((N : Int) - q * (2 ^ d : Nat)).natAbs ≤ 2 ^ d := by
    have := divRound_err .nearestEven (N : Int) hD
    simpa only [Mode.halves, Nat.one_mul] using this
  have htie : 2 * ((N : Int) - q * (2 ^ d : Nat)) = (2 ^ d : Nat) ∨
      2 * ((N : Int) - q * (2 ^ d : Nat)) = -((2 ^ d : Nat) : Int) → q % 2 = 0 :=
    divRound_nearestEven_tie (N : Int) hD
  refine ⟨hlo, hhi, ?_, ?_, herr, ?_⟩
  · -- q · D ≥ N - D/2 > (2^52 - 1) · D
    have h : (2 ^ 52 - 1 : Int) * (2 ^ d : Nat) < q * (2 ^ d : Nat) := by omega
    have := Int.lt_of_mul_lt_mul_right h (by omega)
    omega
  · have h : q * (2 ^ d : Nat) < (2 ^ 53 + 1 : Int) * (2 ^ d : Nat) := by omega
    have := Int.lt_of_mul_lt_mul_right h (by omega)
    omega
  · intro h
    apply htie
    omega

end LimbFloat
