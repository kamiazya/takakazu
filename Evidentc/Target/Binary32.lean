/-!
# Binary32 arithmetic: an interface, a finite model with round-to-nearest-even, and decimal literal text

`Binary32Ops F` is an interface to the `f32` operations that the IR and the target ASTs
use: a carrier type `F` and one function per operation. The `f32` parts of the IR
(`Evidentc.Ir`) and of the Rust and WGSL ASTs (`Evidentc.Target.Rust`,
`Evidentc.Target.Wgsl`) are given a semantics over every `Binary32Ops`, so a lowering
theorem stated for every instance holds for whichever one a target implements, provided
its operations are functions of their operands.

`Binary32.rne` is the instance the IR's semantics is stated against: a finite model of
IEEE 754-2019 binary32 on bit patterns (`BitVec 32`), with round-to-nearest-even
(roundTiesToEven, IEEE 754 § 4.3.1) for `+`, `-`, `*`, `/`, the conversion from `u32`, and
the conversion of decimal literals. It is defined here, not taken from a library: a search
of Lean core, Batteries and mathlib found no binary32 model with round-to-nearest-even
that can be reasoned about in a package that depends on Lean core only:

* Lean core (v4.19.0) has `Float32` (`Init/Data/Float32.lean`), whose operations are opaque
  `@[extern]` functions: no proof can rest on their behaviour. Its `Float32.ofBits` and
  `Float32.toBits` are used below, in tests only, to compare this model with the build
  machine's floating point unit;
* Batteries (`Batteries/Lean/Float.lean`) has helpers for the 64-bit `Float`
  (`Float.toRatParts`), not a model of rounding;
* mathlib (`Mathlib/Data/FP/Basic.lean`, at the version pinned by the experiments) has an
  experimental `FP.Float` over a `FloatCfg`, with the rounding mode `FP.RMode.NE`, but its
  operations (`FP.add`, `FP.mul`, `FP.div`, `FP.ofRat`) are `unsafe` definitions, so
  nothing can be proven about them, it has no bit-level encoding, and it needs mathlib,
  which this library does not depend on.

The definitions follow the encoding of IEEE 754 § 3.4 (sign, 8-bit biased exponent, 23-bit
trailing significand). Every finite value is an integer multiple of `2^-149`, the smallest
subnormal; `Binary32.units` is that integer. An exact result is a nonnegative rational
`p / q` in these units with a sign, and `Binary32.roundMag` rounds it. NaN results are the
single quiet NaN `0x7FC00000`: IEEE 754 does not fix the sign or payload of a NaN result,
and targets differ, so a statement about a NaN result says only that it is a NaN.

## Exactness

An operation is exact when its real result is a finite binary32 value, so nothing is
rounded (`Binary32.exactRat`; per operation `Binary32.addExact`, `Binary32.mulExact`,
`Binary32.divExact`, `Binary32.ofU32Exact`, `Binary32.ofDecimalExact`). Each operation is
also defined for an arbitrary rounding function (`Binary32.Rounding`; for example
`Binary32.mulWith`), and the round-to-nearest-even operation is the instance with
`Binary32.ofRat`. A rounding function is `Binary32.Faithful` when it maps every
representable value to itself, as every IEEE 754 rounding direction and WGSL's "rounded up
or down" (WGSL § 15.7.4) do. `Binary32.mulWith_eq_of_exact` and its siblings prove that an
exact operation gives the same bits under every faithful rounding function. What that
covers is limited: it does not cover flushing subnormals to zero, a zero whose sign is
ignored, or an operation whose accuracy is looser than correct rounding (WGSL's `x / y`
is 2.5 ULP).

## Decimal literal text

`decimalParts` gives the text of a decimal literal.

This module depends on Lean core only.
-/

namespace Evidentc

/-- The binary32 operations used by the `f32` parts of the IR and of the target ASTs, on a
carrier `F` of `f32` values. -/
structure Binary32Ops (F : Type) where
  /-- The decimal literal with digits `m` and `e` digits after the decimal point, which
  denotes the rational number `m / 10 ^ e`, converted to `f32`. -/
  ofDecimal : Nat → Nat → F
  /-- `f32` multiplication. -/
  mul : F → F → F
  /-- `f32` division. -/
  div : F → F → F
  /-- `f32` addition. -/
  add : F → F → F
  /-- `f32` subtraction. -/
  sub : F → F → F
  /-- The conversion of a `u32` value to `f32`. -/
  ofU32 : BitVec 32 → F

/-- The text of the decimal `m / 10 ^ e` with exactly `e` digits after the decimal point
and at least one digit before it, as (digits before the point, digits after it). -/
def decimalParts (m e : Nat) : String × String :=
  let ds := toString m
  let ds := "".pushn '0' (e + 1 - ds.length) ++ ds
  (ds.take (ds.length - e), ds.drop (ds.length - e))

#guard decimalParts 10000 1 = ("1000", "0")
#guard decimalParts 124062 8 = ("0", "00124062")
#guard decimalParts 5 0 = ("5", "")

namespace Binary32

/-! ## Encoding (IEEE 754 § 3.4) -/

/-- The biased exponent field, bits 30 to 23. -/
def expField (x : BitVec 32) : Nat := x.toNat / 2 ^ 23 % 2 ^ 8

/-- The trailing significand field, bits 22 to 0. -/
def fracField (x : BitVec 32) : Nat := x.toNat % 2 ^ 23

/-- The sign bit. -/
def signBit (x : BitVec 32) : Bool := decide (2 ^ 31 ≤ x.toNat)

def isNaN (x : BitVec 32) : Bool := expField x == 255 && fracField x != 0

def isInf (x : BitVec 32) : Bool := expField x == 255 && fracField x == 0

def isFinite (x : BitVec 32) : Bool := expField x != 255

/-- `+0` or `-0`. -/
def isZero (x : BitVec 32) : Bool := x.toNat % 2 ^ 31 == 0

/-- The magnitude of a finite value in units of `2^-149`: `T` for a subnormal or zero
(biased exponent `0`), `(2^23 + T) * 2^(E - 1)` for a normal value with biased exponent
`E`, whose value is `(1 + T / 2^23) * 2^(E - 127)`. -/
def units (x : BitVec 32) : Nat :=
  if expField x = 0 then fracField x else (2 ^ 23 + fracField x) * 2 ^ (expField x - 1)

/-- The bits of `+∞` without the sign; every larger magnitude is a NaN. -/
def infMag : Nat := 0x7F800000

/-- The value with this sign and these magnitude bits (below `2^31`). -/
def signed (neg : Bool) (mag : Nat) : BitVec 32 :=
  BitVec.ofNat 32 (if neg then 2 ^ 31 + mag else mag)

/-- The quiet NaN that the model returns for every NaN result. -/
def nan : BitVec 32 := 0x7FC00000

def inf (neg : Bool) : BitVec 32 := signed neg infMag

def zero (neg : Bool) : BitVec 32 := signed neg 0

/-- `-x`: the sign bit flipped (IEEE 754 § 5.5.1 negate). -/
def neg (x : BitVec 32) : BitVec 32 := x ^^^ 0x80000000

/-! ## Rounding -/

/-- The magnitude bits of the nonnegative rational `p / q` (in units of `2^-149`, `q > 0`)
rounded to nearest, ties to even, or `infMag` on overflow.

With `t = p / q`, the spacing of binary32 values near `t` is `2^s` units, where `s = 0`
for `t < 2^24` (the subnormals and the smallest binade share the spacing `1`) and
`2^(23 + s) ≤ t < 2^(24 + s)` otherwise; `s = log2 ⌊t⌋ - 23`, truncated at `0`. Then `m`
is `t / 2^s` rounded to an integer, ties to even, so `m ≤ 2^24`, and the value `m * 2^s`
has the magnitude bits `s * 2^23 + m` (for `2^23 ≤ m ≤ 2^24` the biased exponent is
`s + 1`, or `s + 2` when `m = 2^24`; for `m < 2^23` and `s = 0` it is a subnormal). The
exponent is unbounded until the end, so the result overflows exactly when the value
rounded with an unbounded exponent is at least `2^128` (IEEE 754 § 7.4), and is then `+∞`,
as roundTiesToEven requires. -/
def roundMag (p q : Nat) : Nat :=
  let s := (p / q).log2 - 23
  let d := q * 2 ^ s
  let m₀ := p / d
  let r := p % d
  let m := if d < 2 * r ∨ (2 * r = d ∧ m₀ % 2 = 1) then m₀ + 1 else m₀
  min (s * 2 ^ 23 + m) infMag

/-- The binary32 value nearest to `±p / q` units of `2^-149` (ties to even), `q > 0`. -/
def ofRat (neg : Bool) (p q : Nat) : BitVec 32 := signed neg (roundMag p q)

/-- A rounding function: the bits of a binary32 value for the real number `±p / q` units of
`2^-149` (`q > 0`; the first argument is the sign). -/
abbrev Rounding := Bool → Nat → Nat → BitVec 32

/-- The rational `p / q` units is a finite binary32 value: rounding it to nearest gives a
finite value equal to it. -/
def exactRat (p q : Nat) : Bool :=
  let b := roundMag p q
  b < infMag && units (BitVec.ofNat 32 b) * q == p

/-- A rounding function that maps every representable value to itself, with the given sign. -/
def Faithful (rnd : Rounding) : Prop :=
  ∀ neg p q, exactRat p q = true → rnd neg p q = ofRat neg p q

theorem ofRat_faithful : Faithful ofRat := fun _ _ _ _ => rfl

/-! ## Operations, for every rounding function -/

/-- The signed magnitude of a finite value, in units of `2^-149`. -/
def signedUnits (x : BitVec 32) : Int := if signBit x then -(units x : Int) else units x

/-- The sum `s` (in units) of two finite values rounded by `rnd`; an exact zero sum is `-0`
is `-0` when `negZero` (both addends are negative), else `+0` (IEEE 754 § 6.3). -/
def roundSum (rnd : Rounding) (s : Int) (negZero : Bool) : BitVec 32 :=
  if s = 0 then zero negZero else rnd (decide (s < 0)) s.natAbs 1

/-- `x + y` (IEEE 754 § 5.4.1 addition, with the zero signs of § 6.3). -/
def addWith (rnd : Rounding) (x y : BitVec 32) : BitVec 32 :=
  if isNaN x || isNaN y then nan
  else if isInf x then (if isInf y && signBit x != signBit y then nan else x)
  else if isInf y then y
  else roundSum rnd (signedUnits x + signedUnits y) (signBit x && signBit y)

/-- `x - y`, which is `x + (-y)` (IEEE 754 § 5.4.1 subtraction). -/
def subWith (rnd : Rounding) (x y : BitVec 32) : BitVec 32 := addWith rnd x (neg y)

/-- `x * y` (IEEE 754 § 5.4.1 multiplication). -/
def mulWith (rnd : Rounding) (x y : BitVec 32) : BitVec 32 :=
  if isNaN x || isNaN y then nan
  else if isInf x || isInf y then
    (if isZero x || isZero y then nan else inf (signBit x != signBit y))
  else rnd (signBit x != signBit y) (units x * units y) (2 ^ 149)

/-- `x / y` (IEEE 754 § 5.4.1 division, § 7.3 division by zero). -/
def divWith (rnd : Rounding) (x y : BitVec 32) : BitVec 32 :=
  if isNaN x || isNaN y then nan
  else if isInf x then (if isInf y then nan else inf (signBit x != signBit y))
  else if isInf y then zero (signBit x != signBit y)
  else if isZero y then (if isZero x then nan else inf (signBit x != signBit y))
  else rnd (signBit x != signBit y) (units x * 2 ^ 149) (units y)

/-- The `u32` value `n` converted to binary32 (IEEE 754 § 5.4.1 convertFromInt). -/
def ofU32With (rnd : Rounding) (n : BitVec 32) : BitVec 32 := rnd false (n.toNat * 2 ^ 149) 1

/-- The decimal `m / 10 ^ e` converted to binary32 (IEEE 754 § 5.12.2). -/
def ofDecimalWith (rnd : Rounding) (m e : Nat) : BitVec 32 := rnd false (m * 2 ^ 149) (10 ^ e)

/-! ## Round to nearest, ties to even -/

def add : BitVec 32 → BitVec 32 → BitVec 32 := addWith ofRat
def sub : BitVec 32 → BitVec 32 → BitVec 32 := subWith ofRat
def mul : BitVec 32 → BitVec 32 → BitVec 32 := mulWith ofRat
def div : BitVec 32 → BitVec 32 → BitVec 32 := divWith ofRat
def ofU32 : BitVec 32 → BitVec 32 := ofU32With ofRat
def ofDecimal : Nat → Nat → BitVec 32 := ofDecimalWith ofRat

/-- IEEE 754 binary32 with round-to-nearest-even, on bit patterns. -/
def rne : Binary32Ops (BitVec 32) where
  ofDecimal := ofDecimal
  mul := mul
  div := div
  add := add
  sub := sub
  ofU32 := ofU32

/-! ## Exact operations -/

/-- `x + y` is exact: both are finite and their sum is zero or a finite binary32 value. -/
def addExact (x y : BitVec 32) : Bool :=
  isFinite x && isFinite y &&
    (signedUnits x + signedUnits y == 0 || exactRat (signedUnits x + signedUnits y).natAbs 1)

/-- `x - y` is exact. -/
def subExact (x y : BitVec 32) : Bool := addExact x (neg y)

/-- `x * y` is exact: both are finite and their product is a finite binary32 value. -/
def mulExact (x y : BitVec 32) : Bool :=
  isFinite x && isFinite y && exactRat (units x * units y) (2 ^ 149)

/-- `x / y` is exact: both are finite, `y` is not zero, and the quotient is a finite
binary32 value. -/
def divExact (x y : BitVec 32) : Bool :=
  isFinite x && isFinite y && !isZero y && exactRat (units x * 2 ^ 149) (units y)

/-- The conversion of the `u32` value `n` is exact. -/
def ofU32Exact (n : BitVec 32) : Bool := exactRat (n.toNat * 2 ^ 149) 1

/-- The decimal `m / 10 ^ e` is a finite binary32 value. -/
def ofDecimalExact (m e : Nat) : Bool := exactRat (m * 2 ^ 149) (10 ^ e)

theorem not_isNaN_of_isFinite {x : BitVec 32} (h : isFinite x = true) : isNaN x = false := by
  simp only [isFinite, bne_iff_ne, ne_eq] at h
  simp [isNaN, h]

theorem not_isInf_of_isFinite {x : BitVec 32} (h : isFinite x = true) : isInf x = false := by
  simp only [isFinite, bne_iff_ne, ne_eq] at h
  simp [isInf, h]

/-- An exact `x + y` gives the same bits under every faithful rounding function. -/
theorem addWith_eq_of_exact (rnd : Rounding) (hr : Faithful rnd) (x y : BitVec 32)
    (h : addExact x y = true) : addWith rnd x y = add x y := by
  simp only [addExact, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hx, hy⟩, hs⟩ := h
  simp only [add, addWith, not_isNaN_of_isFinite hx, not_isNaN_of_isFinite hy,
    not_isInf_of_isFinite hx, not_isInf_of_isFinite hy, Bool.false_or, Bool.false_eq_true,
    if_false]
  generalize signedUnits x + signedUnits y = t at hs ⊢
  unfold roundSum
  split
  · rfl
  · next hz =>
    rcases hs with hs | hs
    · exact absurd hs hz
    · exact hr _ _ _ hs

/-- An exact `x - y` gives the same bits under every faithful rounding function. -/
theorem subWith_eq_of_exact (rnd : Rounding) (hr : Faithful rnd) (x y : BitVec 32)
    (h : subExact x y = true) : subWith rnd x y = sub x y :=
  addWith_eq_of_exact rnd hr x (neg y) h

/-- An exact `x * y` gives the same bits under every faithful rounding function. -/
theorem mulWith_eq_of_exact (rnd : Rounding) (hr : Faithful rnd) (x y : BitVec 32)
    (h : mulExact x y = true) : mulWith rnd x y = mul x y := by
  simp only [mulExact, Bool.and_eq_true] at h
  obtain ⟨⟨hx, hy⟩, hs⟩ := h
  simp only [mul, mulWith, not_isNaN_of_isFinite hx, not_isNaN_of_isFinite hy,
    not_isInf_of_isFinite hx, not_isInf_of_isFinite hy, Bool.false_or, Bool.false_eq_true,
    if_false]
  exact hr _ _ _ hs

/-- An exact `x / y` gives the same bits under every faithful rounding function. -/
theorem divWith_eq_of_exact (rnd : Rounding) (hr : Faithful rnd) (x y : BitVec 32)
    (h : divExact x y = true) : divWith rnd x y = div x y := by
  simp only [divExact, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hx, hy⟩, hz⟩, hs⟩ := h
  simp only [div, divWith, not_isNaN_of_isFinite hx, not_isNaN_of_isFinite hy,
    not_isInf_of_isFinite hx, not_isInf_of_isFinite hy, hz, Bool.false_or, Bool.false_eq_true,
    if_false]
  exact hr _ _ _ hs

/-- An exact conversion from `u32` gives the same bits under every faithful rounding
function. -/
theorem ofU32With_eq_of_exact (rnd : Rounding) (hr : Faithful rnd) (n : BitVec 32)
    (h : ofU32Exact n = true) : ofU32With rnd n = ofU32 n :=
  hr _ _ _ h

/-- An exact decimal literal gives the same bits under every faithful rounding function. -/
theorem ofDecimalWith_eq_of_exact (rnd : Rounding) (hr : Faithful rnd) (m e : Nat)
    (h : ofDecimalExact m e = true) : ofDecimalWith rnd m e = ofDecimal m e :=
  hr _ _ _ h

/-! ## Literals that every target accepts -/

/-- The magnitude of the largest finite binary32 value, `(2 - 2^-23) * 2^127`, in units. -/
def maxUnits : Nat := (2 ^ 24 - 1) * 2 ^ 253

/-- The decimal literal `m / 10 ^ e` has at most 20 digits in `m` (WGSL § 3.5.2 keeps 20
significant digits) and is at most the largest finite binary32 value, so it neither
overflows nor rounds to infinity in any rounding direction. -/
def literalOk (m e : Nat) : Bool := m < 10 ^ 20 && m * 2 ^ 149 ≤ maxUnits * 10 ^ e

/-! ## Tests -/

-- Encodings: 1.0, the smallest subnormal, the largest finite value, +∞.
#guard units 0x3F800000 = 2 ^ 149
#guard units 0x00000001 = 1
#guard units 0x7F7FFFFF = maxUnits
#guard ofU32 1 = 0x3F800000
#guard ofU32 0 = 0x00000000
-- 2^24 + 1 is a tie between 2^24 and 2^24 + 2; ties to even gives 2^24.
#guard ofU32 0x1000001 = 0x4B800000
#guard ofU32 0x1000003 = 0x4B800002
#guard ofU32 0xFFFFFFFF = 0x4F800000
#guard ofDecimal 10000 1 = 0x447A0000
#guard ofDecimal 1 1 = 0x3DCCCCCD
#guard ofDecimal 124062 8 = 0x3AA29C4D
-- 2^-24 written as a decimal, and 2^24 - 1 times it: exact.
#guard ofDecimal 59604644775390625 24 = 0x33800000
#guard ofDecimalExact 59604644775390625 24 = true
#guard mulExact (ofU32 0xFFFFFF) 0x33800000 = true
#guard mul (ofU32 0xFFFFFF) 0x33800000 = 0x3F7FFFFF
#guard ofDecimalExact 1 1 = false
#guard ofU32Exact 0x1000001 = false
#guard ofU32Exact 0xFFFFFF = true
-- Overflow, division by zero, invalid operations, signed zeros, underflow.
#guard mul 0x7F7FFFFF 0x40000000 = 0x7F800000
#guard div 0x3F800000 0x00000000 = 0x7F800000
#guard div 0x3F800000 0x80000000 = 0xFF800000
#guard div 0x00000000 0x00000000 = nan
#guard add 0x7F800000 0xFF800000 = nan
#guard mul 0x7F800000 0x00000000 = nan
#guard add 0x80000000 0x80000000 = 0x80000000
#guard add 0x3F800000 0xBF800000 = 0x00000000
#guard sub 0x3F800000 0x3F800000 = 0x00000000
#guard mul 0x00000001 0x3F000000 = 0x00000000
#guard mul 0x00000003 0x3F000000 = 0x00000002
#guard mul 0x80000001 0x3F000000 = 0x80000000
#guard div 0x3F800000 0x40400000 = 0x3EAAAAAB
#guard add 0x3F800000 0x33800000 = 0x3F800000
#guard add 0x3F800000 0x34000000 = 0x3F800001
#guard literalOk 124062 8 && literalOk 10000 1
#guard literalOk 1 0
#guard literalOk (10 ^ 20) 0 = false
#guard literalOk (2 ^ 128) 0 = false

/-- The build machine's binary32 operation on bit patterns (Lean's `Float32`, an opaque
`@[extern]` C operation), for tests only. -/
private def hw (f : Float32 → Float32 → Float32) (x y : BitVec 32) : BitVec 32 :=
  BitVec.ofNat 32 (f (Float32.ofBits (UInt32.ofNat x.toNat)) (Float32.ofBits (UInt32.ofNat y.toNat))).toBits.toNat

/-- The model and the machine agree on `x` and `y`: the same bits, or both NaN. -/
private def agrees (model : BitVec 32 → BitVec 32 → BitVec 32) (f : Float32 → Float32 → Float32)
    (x y : BitVec 32) : Bool :=
  let a := model x y
  let b := hw f x y
  a == b || (isNaN a && isNaN b)

/-- Test inputs: special values and edge cases, and a deterministic pseudo-random sequence
(xorshift32) of bit patterns, half of them with the exponent field near the middle. -/
private def testInputs : List (BitVec 32) :=
  let special : List (BitVec 32) := [0x00000000, 0x80000000, 0x00000001, 0x80000001, 0x007FFFFF,
    0x00800000, 0x3F800000, 0xBF800000, 0x3F800001, 0x40400000, 0x7F7FFFFF, 0xFF7FFFFF,
    0x7F800000, 0xFF800000, 0x7FC00000, 0x33800000, 0x4B800000, 0x4B7FFFFF, 0x3EAAAAAB]
  let step (s : BitVec 32) : BitVec 32 :=
    let s := s ^^^ (s <<< 13)
    let s := s ^^^ (s >>> 17)
    s ^^^ (s <<< 5)
  let rec go : Nat → BitVec 32 → List (BitVec 32)
    | 0, _ => []
    | n + 1, s =>
      let t := step s
      let v := if n % 2 = 0 then t else (t &&& 0x80FFFFFF) ||| 0x3C000000
      v :: go n t
  special ++ go 400 0x9E3779B9

-- The model agrees with the build machine's binary32 `+`, `-`, `*`, `/` on every pair of the
-- test inputs, and with its conversion from `u32` on each input. This is a test on finitely
-- many inputs, run where the library is built; it is not a proof.
#guard testInputs.all fun x => testInputs.all fun y =>
  agrees add Float32.add x y && agrees sub Float32.sub x y &&
    agrees mul Float32.mul x y && agrees div Float32.div x y
#guard testInputs.all fun x =>
  ofU32 x == BitVec.ofNat 32 (UInt32.ofNat x.toNat).toFloat32.toBits.toNat

-- The map of a random word to [0, 1), `(x >> 8) as f32 * 2^-24`: on the test inputs both
-- operations are exact, so every faithful rounding gives the same bits
-- (`ofU32With_eq_of_exact`, `mulWith_eq_of_exact`). A test, not a proof for every `x`.
#guard testInputs.all fun x =>
  ofU32Exact (x >>> 8) && mulExact (ofU32 (x >>> 8)) (ofDecimal 59604644775390625 24)

end Binary32

end Evidentc
