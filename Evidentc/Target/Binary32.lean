import Evidentc.StringEq

/-!
# Binary32 arithmetic: an interface, a finite model with round-to-nearest-even, and decimal literal text

`Binary32Ops F` is an interface to the `f32` operations that the IR and the target ASTs
use: a carrier type `F` and one function per operation. The `f32` parts of the IR
(`Evidentc.Ir`) and of the Rust and WGSL ASTs (`Evidentc.Target.Rust`,
`Evidentc.Target.Wgsl`) are given a semantics over every `Binary32Ops`, so a lowering
theorem stated for every instance holds for whichever one a target implements, provided
its operations are functions of their operands. On NaN results no target is such an instance
(see NaN results below), so the theorems carry over to a target only up to the bits of NaN
results.

`Binary32.rne` is the instance the IR's semantics is stated against: a finite model of
IEEE 754-2019 binary32 on bit patterns (`BitVec 32`), with round-to-nearest-even
(roundTiesToEven, IEEE 754 § 4.3.1) for `+`, `-`, `*`, `/`, square root, the conversion from
`u32`, and the conversion of decimal literals, together with operations that round
nothing: the negation of a value (`neg`, the sign bit flipped, also on a NaN), the truncation of
a value to an integer (`trunc`) and its rounding toward negative
infinity (`floor`), its conversion to `u32` (`toU32`), the reading of a `u32` bit pattern as a value (`ofBits`) and the
reading of the biased exponent field of a value as a `u32` value (`exponentField`), the last three defined only where
Rust and WGSL agree. It is defined here, not taken from a library: a search
of Lean core, Batteries and mathlib found no binary32 model with round-to-nearest-even
that can be reasoned about in a package that depends on Lean core only:

* Lean core (v4.19.0) has `Float32` (`Init/Data/Float32.lean`), whose operations are opaque
  `@[extern]` functions: no proof can rest on their behaviour. Its `Float32.ofBits` and
  `Float32.toBits` are used below, in tests only, to compare this model with the build
  machine's floating point arithmetic on a fixed list of 419 inputs (every ordered pair of
  them for `+`, `-`, `*`, `/`, and each of them for square root; see the tests at the end);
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

## NaN results

The semantic assumption about each target treats a NaN result as a set of values: any NaN, with
its sign and payload unspecified. For rustc, the Rust reference and the standard library leave
the bits of a NaN that an `f32` operation produces non-deterministic, and they can depend on code
generation, not only on the operands: LLVM may exchange the operands of a commutative operation,
and on x86_64 the hardware returns the payload of the first NaN operand, so the same source
expression compiled in two contexts, or in the release and the debug profiles, can give NaNs of
different bits. For WGSL, the specification fixes no bit pattern of a NaN, and under its Finite
Math Assumption (§ 15.7.2) a NaN result may be an indeterminate value (see `Evidentc.Target.Wgsl`
for what that excludes). So the assumption that a target computes `Binary32.rne` reads: on every
input where the model's result is not a NaN, the target's result has the model's bits; where the
model's result is a NaN, the target's result is a NaN of any bits.

A test that compares a target's results with the model, a reference or another function compares
them with bit equality up to NaN: the same bits on results that are not NaN, the sign of zero
included, and two NaNs equal whatever their bits; a NaN and a value that is not a NaN differ, in
either order. Its claim says which equality it used, and how many results were NaN and how many
of those differed in bits; where none did, it may say that plain bit equality held on its inputs.
For the Rust programs of the tests, the equality is defined in `scripts/f32_results.rs`. The
comparisons of the CPU programs (`vectors_cpu.rs`) of posterize-f32, two-sum, vector-length,
exp-f32, float-float, forward-dual, complex-pairs, exact-sum, binary-format, scalar-params (and its
`gather_cpu.rs`), wave-grid, fixed-point and dimensioned-quantities use it (binary-format at
binary32, and the same rule at binary16 and binary64). So do the comparison of `powi` with its
reference in derive-rayleigh (`reference_cpu.rs`), the contract `nan-equal` of the runner of
conformance-harness (`runner/harness.rs`), and the programs of `experiments/gpu-conformance` that
compare `f32` results of a WGSL function on the GPU with the Rust function (posterize, exp, length,
rayleigh, two_sum, float_float, scalar_params, wave and storage). Where WGSL leaves more open than
a NaN's bits (the sign of a zero, values outside the domain, the accuracy of a built-in), those GPU
programs accept that on top of this equality and count it apart. Two comparisons do not use it: the
GPU programs exact_sum and conversions, whose `f32` words are assembled from integer operations or
are conversions whose open cases they classify themselves.
The GPU program fixed_point compares `u32` words only and has no `f32` result to compare.
`Binary32.rne` keeps returning the one NaN `0x7FC00000`; the model does not change.

## Exactness

An operation is exact when its real result is a finite binary32 value, so nothing is
rounded (`Binary32.exactRat`; per operation `Binary32.addExact`, `Binary32.mulExact`,
`Binary32.divExact`, `Binary32.ofU32Exact`, `Binary32.ofDecimalExact`). `Binary32.addExact`
also leaves out a zero sum of operands with different signs, such as `x + (-x)`, whose sign
depends on the rounding direction (IEEE 754 § 6.3: `-0` under roundTowardNegative, `+0`
under the others). Each operation is also defined for an arbitrary rounding function
(`Binary32.Rounding`; for example `Binary32.mulWith`), and the round-to-nearest-even
operation is the instance with `Binary32.ofRat`. A rounding function
`Binary32.KeepsRepresentable` maps every representable value to itself; it constrains
nothing else (see its documentation; it is weaker than faithful rounding). Every IEEE 754
rounding direction and WGSL's "rounded up or down" (WGSL § 15.7.4) satisfy it.
`Binary32.mulWith_eq_of_exact` and its siblings prove that an exact operation gives the
same bits under every rounding function that keeps representable values; since every IEEE
754 rounding direction gives an exact operation its exact result (with the zero signs of
§ 6.3 for the zero sums that `Binary32.addExact` admits, which are the same in every
direction), each of them gives these bits. The rounding function decides only the
rounding of an inexact result: the zero sign of `Binary32.addWith` is fixed, and is the one
of roundTiesToEven, so `addWith rnd` is not IEEE 754 addition under roundTowardNegative on
the zero sums that `Binary32.addExact` leaves out. What the theorems cover is limited: they
do not cover flushing subnormals to zero, a zero whose sign is ignored, or an operation
whose accuracy is looser than correct rounding (WGSL's `x / y` is 2.5 ULP).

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
  /-- `f32` negation, `-x` (in `Binary32.rne`: `Binary32.neg`, the sign bit flipped, which rounds
  nothing). -/
  neg : F → F
  /-- The conversion of a `u32` value to `f32`. -/
  ofU32 : BitVec 32 → F
  /-- `f32` square root. -/
  sqrt : F → F
  /-- The integer part, truncated toward zero, as an `f32` value. -/
  trunc : F → F
  /-- The largest integer not above the value (rounded toward negative infinity), as an `f32`
  value. -/
  floor : F → F
  /-- The conversion to `u32`, truncated toward zero; `none` where the semantics gives the
  conversion no value (in `Binary32.rne`: NaN, infinities and values from `2^32` up, where Rust
  and WGSL give different results). -/
  toU32 : F → Option (BitVec 32)
  /-- The `f32` value whose bit pattern is the `u32` value; `none` where the semantics gives it
  no value (in `Binary32.rne`: every pattern that is not a normal number). -/
  ofBits : BitVec 32 → Option F
  /-- The biased exponent field of the value (bits 23 to 30 of its pattern, `0` to `255`), as a
  `u32` value; `none` where the semantics gives it no value (in `Binary32.rne`: infinities and
  NaNs, where WGSL's value is indeterminate; `Binary32.exponentField`). -/
  exponentField : F → Option (BitVec 32)
  /-- The comparison `x < y` (in `Binary32.rne`: IEEE 754 compareQuietLess, `Binary32.lt`, false
  when either operand is a NaN, and false on two zeros of either sign). -/
  lt : F → F → Bool

/-- The text of the decimal `m / 10 ^ e` with exactly `e` digits after the decimal point
and at least one digit before it, as (digits before the point, digits after it). -/
def decimalParts (m e : Nat) : String × String :=
  let ds := toString m
  let ds := "".pushn '0' (e + 1 - ds.length) ++ ds
  ((ds.take (ds.length - e)).toString, (ds.drop (ds.length - e)).toString)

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

/-- Flipping the sign bit adds `2^31` modulo `2^32`. -/
theorem neg_toNat_add (x : BitVec 32) : (neg x).toNat = (x.toNat + 2 ^ 31) % 2 ^ 32 := by
  unfold neg
  rw [BitVec.toNat_xor]
  have hx := x.isLt
  obtain ⟨b, a, ha, hb, hxe⟩ : ∃ b a, a < 2 ^ 31 ∧ b < 2 ∧ x.toNat = 2 ^ 31 * b + a :=
    ⟨x.toNat / 2 ^ 31, x.toNat % 2 ^ 31, Nat.mod_lt _ (by decide), by omega, by omega⟩
  have hr : (x.toNat + 2 ^ 31) % 2 ^ 32 = 2 ^ 31 * (1 - b) + a := by omega
  rw [hr, hxe]
  apply Nat.eq_of_testBit_eq
  intro i
  have hc : BitVec.toNat (2147483648 : BitVec 32) = 2 ^ 31 := by decide
  rw [hc, Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ ha,
    Nat.testBit_two_pow]
  split
  · have : ¬ 31 = i := by omega
    simp [this]
  · rcases Nat.lt_or_ge 31 i with h | h
    · have : i - 31 ≠ 0 := by omega
      have h31 : ¬ 31 = i := by omega
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
        simp [Nat.testBit, this, h31, Nat.shiftRight_eq_div_pow] <;>
        rw [Nat.div_eq_of_lt (Nat.one_lt_two_pow this)] <;> decide
    · have : i = 31 := by omega
      subst this
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> simp

/-- Negation keeps the biased exponent. -/
theorem neg_expField (x : BitVec 32) : expField (neg x) = expField x := by
  have := x.isLt; unfold expField; rw [neg_toNat_add]; omega

/-- Negation keeps the trailing significand, so the magnitude of a finite value and the payload
of a NaN. -/
theorem neg_fracField (x : BitVec 32) : fracField (neg x) = fracField x := by
  have := x.isLt; unfold fracField; rw [neg_toNat_add]; omega

/-- Negation flips the sign bit, also of a zero, an infinity and a NaN. -/
theorem neg_signBit (x : BitVec 32) : signBit (neg x) = !signBit x := by
  have := x.isLt; unfold signBit; rw [neg_toNat_add]
  by_cases h : 2 ^ 31 ≤ x.toNat
  · have : ¬ 2 ^ 31 ≤ (x.toNat + 2 ^ 31) % 2 ^ 32 := by omega
    rw [decide_eq_true h, decide_eq_false this]; rfl
  · have : 2 ^ 31 ≤ (x.toNat + 2 ^ 31) % 2 ^ 32 := by omega
    rw [decide_eq_false h, decide_eq_true this]; rfl

/-- The negation of a NaN is a NaN (with the sign bit flipped), and of anything else is not. -/
theorem neg_isNaN (x : BitVec 32) : isNaN (neg x) = isNaN x := by
  simp only [isNaN, neg_expField, neg_fracField]

/-- Negation rounds nothing: the magnitude of a finite value is kept. -/
theorem neg_units (x : BitVec 32) : units (neg x) = units x := by
  simp only [units, neg_expField, neg_fracField]

/-- Negating twice gives the same bits. -/
theorem neg_neg_self (x : BitVec 32) : neg (neg x) = x := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  rw [neg_toNat_add, neg_toNat_add]
  omega

-- `-(+0)` is `-0`, which `0 - (+0)` is not.
#guard neg (zero false) = zero true
#guard neg nan = 0xFFC00000

/-! ## Rounding -/

/-- `Nat.log2 n` for `n ≤ fuel`, by structural recursion on `fuel` (see `log2`). -/
def log2Aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n ≥ 2 then log2Aux fuel (n / 2) + 1 else 0

theorem log2Aux_eq : ∀ fuel n, n ≤ fuel → log2Aux fuel n = n.log2
  | 0, n, h => by rw [Nat.le_zero.1 h, Nat.log2_zero]; rfl
  | fuel + 1, n, h => by
    rw [log2Aux, Nat.log2_def]
    split
    · rw [log2Aux_eq fuel (n / 2) (by omega)]
    · rfl

/-- `Nat.log2`, defined so that the kernel can evaluate it (`log2_eq`): a statement about
finitely many results of the operations below can then be proven by `decide +kernel`, without
`native_decide` and its axiom `Lean.ofReduceBool`.

`Nat.log2` (Lean core v4.19.0, `Init/Data/Nat/Log2.lean`) is defined by well-founded
recursion and is not among the `Nat` operations the kernel evaluates on literals, so the
kernel does not reduce it: in v4.19.0, `decide +kernel` fails on `Nat.log2 1000000 = 19`.
A search of Lean core and Std (v4.19.0) for a bit length or base-2 logarithm by structural
recursion found none: the `Nat.log2` lemmas (`Nat.le_log2`, `Nat.log2_lt`, ...) are about the
same definition, and there is no `Nat.size`, `Nat.bits` or `BitVec` leading-zero count
(mathlib's `Nat.size` and `Nat.log` are not available here). The recursion on the fuel `n`
takes `log2 n + 1` steps, each a kernel division of a literal by 2. Compiled code calls
`Nat.log2` instead (`log2_eq_nat_log2`, `@[csimp]`). -/
def log2 (n : Nat) : Nat := log2Aux n n

@[csimp] theorem log2_eq_nat_log2 : @log2 = @Nat.log2 :=
  funext fun n => log2Aux_eq n n (Nat.le_refl n)

theorem log2_eq (n : Nat) : log2 n = n.log2 := log2Aux_eq n n (Nat.le_refl n)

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
  let s := log2 (p / q) - 23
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

/-- The rounding function maps every representable value to itself, with the given sign.

This is all it requires: it says nothing about a value that is not representable, so a
function that returns a NaN, or any other bits, for every inexact value satisfies it. It is
weaker than faithful rounding in the usual sense (the result is one of the two binary32
values next to the exact one); every faithful rounding, and so every IEEE 754 rounding
direction, satisfies it. Only the theorems about exact operations use it, and they need no
more. -/
def KeepsRepresentable (rnd : Rounding) : Prop :=
  ∀ neg p q, exactRat p q = true → rnd neg p q = ofRat neg p q

theorem ofRat_keepsRepresentable : KeepsRepresentable ofRat := fun _ _ _ _ => rfl

/-! ## Operations, for every rounding function -/

/-- The signed magnitude of a finite value, in units of `2^-149`. -/
def signedUnits (x : BitVec 32) : Int := if signBit x then -(units x : Int) else units x

/-- The sum `s` (in units) of two finite values rounded by `rnd`; an exact zero sum is `-0`
when `negZero` (both addends are negative), else `+0`, whatever `rnd` is. These are the zero
signs of IEEE 754 § 6.3 under every rounding direction except roundTowardNegative, which
gives `-0` for an exact zero sum of addends with different signs; `rnd` is not consulted for
a zero sum, so this function does not model that case. -/
def roundSum (rnd : Rounding) (s : Int) (negZero : Bool) : BitVec 32 :=
  if s = 0 then zero negZero else rnd (decide (s < 0)) s.natAbs 1

/-- `x + y` (IEEE 754 § 5.4.1 addition, with the zero signs of § 6.3 for every rounding
direction except roundTowardNegative; see `roundSum`). -/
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

/-! ## Integer square root -/

/-- `⌊√n⌋` for `n ≤ fuel`, digit by digit in base 4, by structural recursion on `fuel` (see
`natSqrt`). -/
def sqrtAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n =>
    if n < 2 then n
    else
      let r := 2 * sqrtAux fuel (n / 4)
      if (r + 1) * (r + 1) ≤ n then r + 1 else r

theorem sqrtAux_spec : ∀ fuel n, n ≤ fuel →
    sqrtAux fuel n * sqrtAux fuel n ≤ n ∧ n < (sqrtAux fuel n + 1) * (sqrtAux fuel n + 1)
  | 0, n, h => by
    have : n = 0 := by omega
    subst this; simp [sqrtAux]
  | fuel + 1, n, h => by
    rw [sqrtAux]
    split
    · rename_i hn
      have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;> decide
    · obtain ⟨ih1, ih2⟩ := sqrtAux_spec fuel (n / 4) (by omega)
      generalize sqrtAux fuel (n / 4) = r at ih1 ih2
      have e1 : (2 * r) * (2 * r) = 4 * (r * r) := by
        rw [Nat.mul_mul_mul_comm, Nat.mul_comm 2 2]
      have e2 : (r + 1) * (r + 1) = r * r + 2 * r + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
      have e3 : (2 * r + 1) * (2 * r + 1) = 4 * (r * r) + 4 * r + 1 := by
        rw [Nat.add_mul, Nat.mul_add, e1]; omega
      have e4 : (2 * r + 1 + 1) * (2 * r + 1 + 1) = 4 * (r * r) + 8 * r + 4 := by
        rw [show 2 * r + 1 + 1 = 2 * (r + 1) by omega, Nat.mul_mul_mul_comm, e2]; omega
      simp only []
      split <;> rename_i hc <;> simp only [e1, e3, e4] at hc ⊢ <;> omega

/-- The integer square root `⌊√n⌋` (`natSqrt_spec`), defined so that the kernel can evaluate
it, as `log2` is.

Lean core (v4.19.0) has no integer square root: a search of `Init` and `Std` for `sqrt` finds
only the opaque `Float.sqrt` and `Float32.sqrt`. Batteries has `Nat.sqrt` (Newton's method by
well-founded recursion, `Batteries/Data/Nat/Basic.lean`), and mathlib proves its lemmas, but
this library depends on Lean core only. The recursion takes about `log4 n` steps, each a
kernel division of a literal by 4 and a product. -/
def natSqrt (n : Nat) : Nat := sqrtAux n n

/-- `natSqrt n` is `⌊√n⌋`: its square is at most `n`, and the square of its successor is more. -/
theorem natSqrt_spec (n : Nat) :
    natSqrt n * natSqrt n ≤ n ∧ n < (natSqrt n + 1) * (natSqrt n + 1) :=
  sqrtAux_spec n n (Nat.le_refl n)

/-- The `u32` value `n` converted to binary32 (IEEE 754 § 5.4.1 convertFromInt). -/
def ofU32With (rnd : Rounding) (n : BitVec 32) : BitVec 32 := rnd false (n.toNat * 2 ^ 149) 1

/-- The decimal `m / 10 ^ e` converted to binary32 (IEEE 754 § 5.12.2). -/
def ofDecimalWith (rnd : Rounding) (m e : Nat) : BitVec 32 := rnd false (m * 2 ^ 149) (10 ^ e)

/-- `√x` (IEEE 754 § 5.4.1 squareRoot, § 6.3 and § 7.2): a NaN for a NaN or for `x < 0`, `x`
itself for `±0` and `+∞`, and otherwise `√x` rounded by `rnd`.

For a positive finite `x` of `k` units, `√x` is `√n` units with `n = k · 2^149` (since
`√(k · 2^-149) = √(k · 2^149) · 2^-149`), which is at least `2^74.5` (`k ≥ 1`) and below `2^214`
(`k < 2^277`): the result is always normal and never overflows. `√n` is irrational unless `n`
is a square, so it is passed to `rnd` as the rational `t + 1/2` with `t = ⌊√n⌋` when `n` is
not a square (`(2t + 1) / 2`), and as `t` when it is (`2t / 2`). Both lie strictly inside, or
at, the same unit interval `[t, t + 1)` as `√n`, and at this magnitude the spacing of binary32
values is `2^51` units or more, so every binary32 value and every midpoint between two
neighbours is an integer number of units: no rounding boundary lies strictly between `√n`
and the rational, so round-to-nearest-even (`ofRat`) gives the binary32 value nearest to `√n`
(and there are no ties: `t + 1/2` is not one). That argument is not a Lean theorem here. What
is proven is the error bound: `Binary32Real.sqrt_rel` (in `experiments/binary32-real`, with
mathlib) proves that the result is within half a spacing of `√x`, so `√x · (1 + δ)` with
`|δ| ≤ 2^-24`. That the bits are those of IEEE 754 squareRoot with roundTiesToEven is tested
against the build machine on finitely many inputs (the tests at the end). -/
def sqrtWith (rnd : Rounding) (x : BitVec 32) : BitVec 32 :=
  if isNaN x then nan
  else if isZero x then x
  else if signBit x then nan
  else if isInf x then x
  else
    let n := units x * 2 ^ 149
    let t := natSqrt n
    rnd false (2 * t + (if t * t = n then 0 else 1)) 2

/-! ## Truncation, conversion to `u32` and bit cast

These three operations round nothing, so they are defined once, not for every rounding
function. -/

/-- The integer part of `x`, truncated toward zero (IEEE 754 § 5.9
roundToIntegralTowardZero): a NaN for a NaN, `x` itself for `±∞`, and for a finite `x` the
integer `⌊|x|⌋` with the sign of `x`, so `-0.5` gives `-0`. The integer part of a finite
binary32 value is a binary32 value (every integer below `2^24` is one, and every value from
`2^23` up is an integer), so `ofRat` is given a representable value and rounds nothing.
Rust's `f32::trunc` and WGSL's `trunc` (§ 17.5.63, correctly rounded by § 15.7.4.1, so exact)
compute it on finite normal inputs; on WGSL an infinity or a NaN may give an indeterminate
value, the sign of a zero may be ignored and a subnormal flushed to zero, as for every
operation (see the semantics scope in `Evidentc/Target/Wgsl.lean`). -/
def trunc (x : BitVec 32) : BitVec 32 :=
  if isNaN x then nan
  else if isInf x then x
  else ofRat (signBit x) (units x / 2 ^ 149 * 2 ^ 149) 1

/-- The largest integer not above `x` (IEEE 754 § 5.9 roundToIntegralTowardNegative): a NaN for a
NaN, `x` itself for `±∞`, `trunc x` for a finite `x` that is `+0`, `-0`, positive or an integer,
and `-(⌊|x|⌋ + 1)` for a finite negative `x` that is not an integer, so `-0.5` gives `-1` and `-0`
gives `-0`. A negative value that is not an integer has `|x| < 2^23` (every value from `2^23` up
is an integer), so `⌊|x|⌋ + 1 ≤ 2^23` is a binary32 value and `ofRat` rounds nothing.
Rust's `f32::floor` and WGSL's `floor` compute it on finite normal inputs, as for `trunc`
(see `Evidentc/Target/Rust.lean` and `Evidentc/Target/Wgsl.lean`); the tests at the end compare it
with the build machine's `floorf` on finitely many inputs. -/
def floor (x : BitVec 32) : BitVec 32 :=
  if isNaN x then nan
  else if isInf x then x
  else if signBit x && units x % 2 ^ 149 != 0 then
    ofRat true ((units x / 2 ^ 149 + 1) * 2 ^ 149) 1
  else trunc x

/-- `x` converted to `u32`, truncated toward zero, on the values where Rust's `x as u32` and
WGSL's `u32(x)` give the same result: `⌊x⌋` for a finite `0 ≤ x < 2^32` (`-0` included),
`0` for a finite `x < 0`, and no value (`none`) for a NaN, an infinity or a finite
`x ≥ 2^32`.

Rust (the reference of Rust 1.97.1, Numeric cast, `expr.as.numeric.float-as-int`) rounds
toward zero, gives `0` for a NaN and saturates: `x ≥ 2^32` gives `4294967295`, and every
`x < 0`, `-∞` included, gives `0`. WGSL (§ 17.1.2.16 and § 15.7.6) rounds toward zero and
clamps to the `u32` values that are also `f32` values, so `x ≥ 2^32` gives `4294967040`;
a NaN gives an indeterminate value, and under the Finite Math Assumption (§ 15.7.2) an
infinity may too. The two agree exactly on the finite values below `2^32`, which is the
domain here. -/
def toU32 (x : BitVec 32) : Option (BitVec 32) :=
  if !isFinite x then none
  else if signBit x then some 0
  else if units x < 2 ^ 181 then some (BitVec.ofNat 32 (units x / 2 ^ 149))
  else none

/-- The bit pattern is a normal number: its biased exponent is neither `0` (zero or a
subnormal) nor `255` (an infinity or a NaN). -/
def isNormal (x : BitVec 32) : Bool := expField x != 0 && expField x != 255

/-- The `u32` bit pattern `w` read as an `f32` value, where it is a normal number; no value
(`none`) for a pattern of a zero, a subnormal, an infinity or a NaN.

Rust's `f32::from_bits` is a transmutation (the standard library of Rust 1.97.1: identical to
`transmute::<u32, f32>`, with a caveat on the signalling bit of a NaN only). WGSL's
`bitcast<f32>` (§ 17.2.1) reinterprets the bits (an `f32` is IEEE 754 binary32, § 14.4.4),
but its result may be flushed to zero when it is subnormal (§ 15.7.2), an infinity or a NaN
may give an indeterminate value under the Finite Math Assumption (§ 15.7.2), and the sign of
a zero may be ignored. On normal patterns both give the value of the bits. -/
def ofBits (w : BitVec 32) : Option (BitVec 32) := if isNormal w then some w else none

/-- The biased exponent field of `x` (bits 23 to 30, `expField`) as a `u32` value, where `x` is
finite: `0` for a zero of either sign and every subnormal, `1` to `254` for a normal number; no
value (`none`) for an infinity or a NaN. It rounds nothing.

In Rust it is `(x.to_bits() >> 23u32) & 255u32`: `f32::to_bits` is a transmutation (the standard library
of Rust 1.97.1: identical to `transmute::<f32, u32>`), and `>>` of a `u32` is the logical shift.
In WGSL it is `(bitcast<u32>(x) >> 23u) & 255u`: `bitcast<u32>` (§ 17.2.1) reinterprets the bits
(§ 14.4.4). Rust gives `255` for an infinity or a NaN, whose bits WGSL does not fix under the
Finite Math Assumption (§ 15.7.2); hence no value there. On a finite value the field does not
depend on what § 15.7.2 permits: a subnormal flushed to zero and a zero whose sign is ignored
both have the field `0`. The field also does not depend on the payload or sign of a NaN, which
is excluded anyway. That the target's variable holds the model's value (or, on WGSL, its flush to
zero) is assumed, as for every operation. -/
def exponentField (x : BitVec 32) : Option (BitVec 32) :=
  if isFinite x then some (BitVec.ofNat 32 (expField x)) else none

/-! ## Comparison

`x < y` rounds nothing, so it is defined once, like the operations above.

### Prior work

Searched before defining `lt`, by the names `IEEE 754`, `compareQuiet`, `binary32`, `Float32`,
`floating point` and `Flocq`, in the Lean sources of the toolchain (v4.19.0, `Init` and `Std`),
in Batteries (revision `f5d04a9`) and in mathlib (revision `c44e0c8`, the one the experiments
pin). Neither gives a comparison on binary32 bit patterns that a proof can use:

* Lean core: `Float32.lt` (`Init/Data/Float32.lean`) is `float32Spec.lt` of the `opaque`
  specification `float32Spec`, and `Float32.decLt`, `Float32.ofBits` and `Float32.toBits` are
  `@[extern]` `opaque` definitions, so the kernel can neither evaluate nor reason about them.
  Not reused; it is the oracle of the `#guard` tests of this module only. `Std` has no file
  on floating point.
* Batteries: `Batteries/Lean/Float.lean` has helpers for the 64-bit `Float` (`Float.toRatParts`,
  `Float.toStringFull`), no comparison and no binary32. Not reused.
* mathlib: `Mathlib/Data/FP/Basic.lean` has an experimental `FP.Float` (`inf`, `nan`, `finite`)
  with `unsafe` operations, no order, no comparison and no bit encoding; no other file matches.
  Not reused (and this library does not depend on mathlib).

Upstream equivalents, from their documentation only (no code was downloaded or run, and the
names below were not checked against the sources):

* IEEE 754-2019 § 5.11 (compareQuietLess, and the four relations less, equal, greater and
  unordered): the specification that `lt` follows; `lt` adopts it as stated.
* SMT-LIB theory `FloatingPoint`, `fp.lt` on `(_ FloatingPoint 8 24)` (`Float32`): false when
  an operand is a NaN, and `-0` and `+0` equal. Its meaning is the one `lt` adopts; not reused
  as such, since it is a logic for solvers, not a Lean definition.
* Flocq (Coq), module `Binary`: a comparison `Bcompare` on `binary_float` that returns no
  ordering when an operand is a NaN, and module `Bits` with the binary32 bit encoding
  (unverified names). The same split of an encoding and a partial order; not reusable from
  Lean.
* CompCert, `lib/Floats.v`: `Float32.cmp` on single-precision floats, built on Flocq
  (unverified). Not reusable from Lean.
* Isabelle AFP entry `IEEE_Floating_Point`: an IEEE 754 model in Isabelle/HOL with its own
  comparison predicates (names unverified). Not reusable from Lean.
* Rust, `impl PartialOrd for f32` (`partial_cmp` returns `None` when an operand is a NaN; `<`
  is the IEEE 754 partial order): the target whose `<` is assumed to compute `lt` (below).
  `f32::total_cmp` (IEEE 754 totalOrder, with `-0 < +0`) is a different order and is not used.
* WGSL § 8.9 Comparison Expressions (`<` on `f32`), with § 15.7.2 Floating Point Accuracy: the
  other target, with the differences stated below. -/

/-- `x < y` (IEEE 754 § 5.11 compareQuietLess): false when either operand is a NaN (the two are
unordered), and otherwise the order of the values, in which `-0` and `+0` are equal, so
`lt (zero a) (zero b)` is false for both signs (`Binary32.lt_zero_zero`), and `-∞` is below and
`+∞` above every finite value (`Binary32.lt_inf_of_isFinite`, `Binary32.neg_inf_lt_of_isFinite`).
The order is that of `signedUnits`, which extends to the infinities: the units of `±∞` by the
formula for normal values, `2^23 * 2^254`, exceed those of every finite value
(`Binary32.units_lt_units_inf`).

Assumed, not proven: Rust's `<` on `f32` computes it on every pair of bit patterns (the standard
library of Rust 1.97.1 documents `PartialOrd for f32` as the IEEE 754 partial order, under which
a NaN is unordered and the two zeros are equal); the #guard tests of this module compare it with
the build machine's `<` on `Float32` only. WGSL's `<` on `f32` (§ 8.9 Comparison Expressions) is
the comparison of the values; under the Finite Math Assumption (§ 15.7.2) a NaN or an infinite
operand may be an indeterminate value, the sign of a zero may be ignored, which does not change
a comparison, and a subnormal operand may be flushed to zero, which can (`-1e-45 < 0` and
`0 < 1e-45` are true, and false once the subnormal is flushed). -/
def lt (x y : BitVec 32) : Bool :=
  !isNaN x && !isNaN y && decide (signedUnits x < signedUnits y)

/-- `x ≤ y` (IEEE 754 § 5.11 compareQuietLessEqual): false when either operand is a NaN
(`Binary32.le_of_isNaN_left`, `Binary32.le_of_isNaN_right`), and otherwise the order of the
values, so `le (zero a) (zero b)` is true for both signs (`Binary32.le_zero_zero`). It is not
`!lt y x`, which is true on a NaN; it is `!lt y x` for two operands that are not NaNs
(`Binary32.le_eq_not_lt`). It is not an operation of the IR: `Ir.FExpr.selectLe` computes it
with `lt` (`Ir.FExpr.selectLe_rne`). Rust's `<=` on `f32` and WGSL's `<=` on `f32` are assumed
to compute it as their `<` is assumed to compute `lt` (above); nothing here lowers to them. -/
def le (x y : BitVec 32) : Bool :=
  !isNaN x && !isNaN y && decide (signedUnits x ≤ signedUnits y)

/-! ## Round to nearest, ties to even -/

def add : BitVec 32 → BitVec 32 → BitVec 32 := addWith ofRat
def sub : BitVec 32 → BitVec 32 → BitVec 32 := subWith ofRat
def mul : BitVec 32 → BitVec 32 → BitVec 32 := mulWith ofRat
def div : BitVec 32 → BitVec 32 → BitVec 32 := divWith ofRat
def ofU32 : BitVec 32 → BitVec 32 := ofU32With ofRat

/-- The conversion of every integer `E < 256` to `f32` is exact: a finite value equal to `E`,
that is `E · 2^149` units of `2^-149`. Decided by the kernel on the 256 values; with `exponentField` (at most `254`
where it has a value) it makes `Ir.FExpr.exponentField` exact. Conversions of larger integers are
not decided here. -/
theorem ofU32_exact_of_lt : ∀ E, E < 256 →
    isFinite (ofU32 (BitVec.ofNat 32 E)) = true ∧
      signedUnits (ofU32 (BitVec.ofNat 32 E)) = (E : Int) * 2 ^ 149 := by
  decide +kernel

def ofDecimal : Nat → Nat → BitVec 32 := ofDecimalWith ofRat
def sqrt : BitVec 32 → BitVec 32 := sqrtWith ofRat

/-- IEEE 754 binary32 with round-to-nearest-even, on bit patterns. -/
def rne : Binary32Ops (BitVec 32) where
  ofDecimal := ofDecimal
  mul := mul
  div := div
  add := add
  sub := sub
  neg := neg
  ofU32 := ofU32
  sqrt := sqrt
  trunc := trunc
  floor := floor
  toU32 := toU32
  ofBits := ofBits
  exponentField := exponentField
  lt := lt

/-- **Adding a negation is subtracting**, on every pair of bit patterns, NaNs and zeros of either
sign included, for every rounding function: `x - y` is defined as `x + (-y)` (`subWith`, IEEE 754
§ 5.4.1). Only the rounding function of `addWith` is a parameter; nothing here is about
IEEE 754's directed roundings (see `addWith` for the sign of a zero sum). -/
theorem addWith_neg (rnd : Rounding) (x y : BitVec 32) : addWith rnd x (neg y) = subWith rnd x y :=
  rfl

/-- `a + (-(x * k)) = a - x * k` in `Binary32.rne`, on every bit pattern, NaNs and zeros of either
sign included. -/
theorem rne_add_neg_mul (a x k : BitVec 32) :
    rne.add a (rne.neg (rne.mul x k)) = rne.sub a (rne.mul x k) :=
  rfl

/-! ## Exact operations -/

/-- `x + y` is exact: both are finite, and their sum is either a nonzero finite binary32
value, or zero with addends of the same sign (both `+0` or both `-0`). A zero sum of addends
with different signs, such as `x + (-x)`, is left out: its sign depends on the rounding
direction (IEEE 754 § 6.3). -/
def addExact (x y : BitVec 32) : Bool :=
  isFinite x && isFinite y &&
    (if signedUnits x + signedUnits y = 0 then signBit x == signBit y
     else exactRat (signedUnits x + signedUnits y).natAbs 1)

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

/-! ## The comparison on NaN, zeros and infinities -/

theorem lt_of_isNaN_left {x : BitVec 32} (h : isNaN x = true) (y : BitVec 32) : lt x y = false := by
  simp [lt, h]

theorem lt_of_isNaN_right (x : BitVec 32) {y : BitVec 32} (h : isNaN y = true) :
    lt x y = false := by
  simp [lt, h]

/-- Two zeros are equal, whatever their signs: neither is below the other. -/
theorem lt_zero_zero (a b : Bool) : lt (zero a) (zero b) = false := by
  cases a <;> cases b <;> decide

/-- The units of `±∞`, by the formula for normal values, exceed those of every finite value. -/
theorem units_lt_units_inf {x : BitVec 32} (h : isFinite x = true) (neg : Bool) :
    units x < units (inf neg) := by
  have hinf : units (inf neg) = 2 ^ 23 * 2 ^ 254 := by cases neg <;> decide
  rw [hinf]
  have he : expField x < 256 := Nat.mod_lt _ (by decide)
  have hf : fracField x < 2 ^ 23 := Nat.mod_lt _ (by decide)
  have h255 : expField x ≠ 255 := by simpa [isFinite] using h
  unfold units
  split
  · exact Nat.lt_of_lt_of_le hf (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos 254))
  · have hp : 2 ^ (expField x - 1) ≤ 2 ^ 253 := Nat.pow_le_pow_right (by decide) (by omega)
    calc (2 ^ 23 + fracField x) * 2 ^ (expField x - 1) ≤ (2 ^ 24 - 1) * 2 ^ 253 :=
          Nat.mul_le_mul (by omega) hp
      _ < 2 ^ 23 * 2 ^ 254 := by decide

/-- `<` is transitive. -/
theorem lt_trans {x y z : BitVec 32} (h₁ : lt x y = true) (h₂ : lt y z = true) : lt x z = true := by
  simp only [lt, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h₁ h₂ ⊢
  exact ⟨⟨h₁.1.1, h₂.1.2⟩, Int.lt_trans h₁.2 h₂.2⟩

/-- Every finite value is below `+∞`. -/
theorem lt_inf_of_isFinite {x : BitVec 32} (h : isFinite x = true) : lt x (inf false) = true := by
  have hu := units_lt_units_inf h false
  have hs : signBit (inf false) = false := by decide
  have hn : isNaN (inf false) = false := by decide
  simp only [lt, signedUnits, not_isNaN_of_isFinite h, hn, hs, Bool.not_false, Bool.true_and,
    decide_eq_true_eq, Bool.false_eq_true, if_false]
  split <;> omega

/-- `-∞` is below every finite value. -/
theorem neg_inf_lt_of_isFinite {x : BitVec 32} (h : isFinite x = true) : lt (inf true) x = true := by
  have hu := units_lt_units_inf h true
  have hs : signBit (inf true) = true := by decide
  have hn : isNaN (inf true) = false := by decide
  simp only [lt, signedUnits, not_isNaN_of_isFinite h, hn, hs, Bool.not_false, Bool.true_and,
    decide_eq_true_eq, if_true]
  split <;> omega

theorem le_of_isNaN_left {x : BitVec 32} (h : isNaN x = true) (y : BitVec 32) : le x y = false := by
  simp [le, h]

theorem le_of_isNaN_right (x : BitVec 32) {y : BitVec 32} (h : isNaN y = true) :
    le x y = false := by
  simp [le, h]

/-- Two zeros are equal, whatever their signs: each is below or equal to the other. -/
theorem le_zero_zero (a b : Bool) : le (zero a) (zero b) = true := by
  cases a <;> cases b <;> decide

/-- `x ≤ y` is: neither is a NaN, and `y < x` is false. -/
theorem le_eq_not_lt (x y : BitVec 32) : le x y = (!isNaN x && !isNaN y && !lt y x) := by
  by_cases h : signedUnits x ≤ signedUnits y
  · simp [le, lt, h, Int.not_lt.mpr h]
  · simp only [le, lt, h, Int.not_le.mp h, decide_false, decide_true, Bool.and_false,
      Bool.and_true, Bool.not_true]
    cases isNaN x <;> cases isNaN y <;> rfl

/-- A decimal literal is never a NaN, for every `m` and `e` (so in particular for every `m` and
`e` with `literalOk m e`): its magnitude is rounded to at most that of `+∞` (`roundMag`). -/
theorem isNaN_ofDecimal (m e : Nat) : isNaN (ofDecimal m e) = false := by
  have h : roundMag (m * 2 ^ 149) (10 ^ e) ≤ infMag := by
    unfold roundMag
    exact Nat.min_le_right _ _
  show isNaN (signed false (roundMag (m * 2 ^ 149) (10 ^ e))) = false
  generalize roundMag (m * 2 ^ 149) (10 ^ e) = k at h
  rw [Bool.eq_false_iff]
  intro hn
  simp only [isNaN, expField, fracField, signed, infMag, Bool.false_eq_true, if_false,
    BitVec.toNat_ofNat, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Nat.reducePow] at h hn
  omega

/-- A value that is not a NaN is below `1.0` (`0x3F800000`) or above `+0`; a NaN is neither. -/
theorem lt_one_or_zero_lt (x : BitVec 32) :
    (lt x 0x3F800000 || lt 0x00000000 x) = !isNaN x := by
  have h1 : signedUnits 0x3F800000 = 2 ^ 23 * 2 ^ 126 := by decide +kernel
  have h0 : signedUnits 0x00000000 = 0 := by decide +kernel
  have n1 : isNaN 0x3F800000 = false := by decide +kernel
  have n0 : isNaN 0x00000000 = false := by decide +kernel
  cases hx : isNaN x <;> simp only [lt, hx, h1, h0, n1, n0, Bool.not_true, Bool.false_and,
    Bool.not_false, Bool.true_and, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq]
  omega

/-- An exact `x + y` gives the same bits under every rounding function that keeps
representable values. -/
theorem addWith_eq_of_exact (rnd : Rounding) (hr : KeepsRepresentable rnd) (x y : BitVec 32)
    (h : addExact x y = true) : addWith rnd x y = add x y := by
  simp only [addExact, Bool.and_eq_true] at h
  obtain ⟨⟨hx, hy⟩, hs⟩ := h
  simp only [add, addWith, not_isNaN_of_isFinite hx, not_isNaN_of_isFinite hy,
    not_isInf_of_isFinite hx, not_isInf_of_isFinite hy, Bool.false_or, Bool.false_eq_true,
    if_false]
  generalize signedUnits x + signedUnits y = t at hs ⊢
  unfold roundSum
  split
  · rfl
  · next hz =>
    rw [if_neg hz] at hs
    exact hr _ _ _ hs

/-- An exact `x - y` gives the same bits under every rounding function that keeps
representable values. -/
theorem subWith_eq_of_exact (rnd : Rounding) (hr : KeepsRepresentable rnd) (x y : BitVec 32)
    (h : subExact x y = true) : subWith rnd x y = sub x y :=
  addWith_eq_of_exact rnd hr x (neg y) h

/-- An exact `x * y` gives the same bits under every rounding function that keeps
representable values. -/
theorem mulWith_eq_of_exact (rnd : Rounding) (hr : KeepsRepresentable rnd) (x y : BitVec 32)
    (h : mulExact x y = true) : mulWith rnd x y = mul x y := by
  simp only [mulExact, Bool.and_eq_true] at h
  obtain ⟨⟨hx, hy⟩, hs⟩ := h
  simp only [mul, mulWith, not_isNaN_of_isFinite hx, not_isNaN_of_isFinite hy,
    not_isInf_of_isFinite hx, not_isInf_of_isFinite hy, Bool.false_or, Bool.false_eq_true,
    if_false]
  exact hr _ _ _ hs

/-- An exact `x / y` gives the same bits under every rounding function that keeps
representable values. -/
theorem divWith_eq_of_exact (rnd : Rounding) (hr : KeepsRepresentable rnd) (x y : BitVec 32)
    (h : divExact x y = true) : divWith rnd x y = div x y := by
  simp only [divExact, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hx, hy⟩, hz⟩, hs⟩ := h
  simp only [div, divWith, not_isNaN_of_isFinite hx, not_isNaN_of_isFinite hy,
    not_isInf_of_isFinite hx, not_isInf_of_isFinite hy, hz, Bool.false_or, Bool.false_eq_true,
    if_false]
  exact hr _ _ _ hs

/-- An exact conversion from `u32` gives the same bits under every rounding function that
keeps representable values. -/
theorem ofU32With_eq_of_exact (rnd : Rounding) (hr : KeepsRepresentable rnd) (n : BitVec 32)
    (h : ofU32Exact n = true) : ofU32With rnd n = ofU32 n :=
  hr _ _ _ h

/-- An exact decimal literal gives the same bits under every rounding function that keeps
representable values. -/
theorem ofDecimalWith_eq_of_exact (rnd : Rounding) (hr : KeepsRepresentable rnd) (m e : Nat)
    (h : ofDecimalExact m e = true) : ofDecimalWith rnd m e = ofDecimal m e :=
  hr _ _ _ h

/-! ## Division by a power of two

Dividing by a power of two `c` is multiplying by its reciprocal `r = 1 / c` when `r` is a
binary32 value: both operations round the same real number `x / c = x * r`, once. In this model
the two are given that number as different fractions (`units x * 2^149 / units c` and
`units x * units r / 2^149`), so the proof (`div_eq_mul_of_isReciprocal`) rests on rounding
depending only on the value of the fraction (`roundMag_mul_right`). The other cases agree too: a
NaN `x` gives the model's NaN in both, an infinite `x` the infinity with the sign of
`x` times that of `c` in both (`r` is finite and not zero), and a zero, subnormal, underflowing
or overflowing quotient is the same rounding of the same number in both, its sign included.

`isReciprocal c r` asks for both to be normal, of the same sign, with `units c * units r =
2^298`, which says `c * r = 1` exactly; then both are powers of two (up to the sign), `c` from
`2^-126` to `2^126`. The same proof would cover `c = ±2^-127`, a subnormal whose reciprocal
`±2^127` is finite, and `c = ±2^127`, whose reciprocal is that subnormal; both are left out, so
that the divisor and the reciprocal are normal (WGSL gives its accuracy of `x / y` for normal
`|y|` up to `2^126` only, and may flush a subnormal to zero). -/

/-- Rounding depends only on the value of the fraction: `(p * a) / (q * a)` rounds as `p / q`. -/
theorem roundMag_mul_right (p q a : Nat) (ha : 0 < a) :
    roundMag (p * a) (q * a) = roundMag p q := by
  unfold roundMag
  rw [Nat.mul_div_mul_right p q ha]
  generalize log2 (p / q) - 23 = s
  dsimp only
  rw [Nat.mul_right_comm q a, Nat.mul_div_mul_right _ _ ha, Nat.mul_mod_mul_right]
  generalize q * 2 ^ s = d
  generalize p % d = r
  have h1 : d * a < 2 * (r * a) ↔ d < 2 * r := by
    rw [← Nat.mul_assoc]; exact Nat.mul_lt_mul_right ha
  have h2 : 2 * (r * a) = d * a ↔ 2 * r = d := by
    rw [← Nat.mul_assoc]; exact Nat.mul_right_cancel_iff ha
  simp only [h1, h2]

/-- With `uc * ur = K * K`, the quotient `u * K / uc` and the product `u * ur / K` are the same
fraction, and round alike. -/
theorem roundMag_div_eq_mul (u uc ur K : Nat) (hK : 0 < K) (hr : 0 < ur)
    (h : uc * ur = K * K) : roundMag (u * K) uc = roundMag (u * ur) K := by
  rw [← roundMag_mul_right (u * K) uc ur hr, h, Nat.mul_right_comm u K ur,
    roundMag_mul_right _ _ K hK]

/-- `r` is the reciprocal of `c`: both are normal, of the same sign, and `c * r = 1` exactly
(their magnitudes multiply to `2^298` units squared). -/
def isReciprocal (c r : BitVec 32) : Bool :=
  isNormal c && isNormal r && signBit c == signBit r && units c * units r == 2 ^ 149 * 2 ^ 149

theorem isNormal_parts {c : BitVec 32} (h : isNormal c = true) :
    isNaN c = false ∧ isInf c = false ∧ isZero c = false := by
  simp only [isNormal, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  simp only [isNaN, isInf, isZero, expField] at *
  refine ⟨by simp [h.2], by simp [h.2], ?_⟩
  simp only [beq_eq_false_iff_ne, ne_eq]
  omega

theorem not_isZero_of_isInf {x : BitVec 32} (h : isInf x = true) : isZero x = false := by
  simp only [isInf, isZero, expField, Bool.and_eq_true, beq_iff_eq] at *
  simp only [beq_eq_false_iff_ne, ne_eq]
  omega

/-- **Dividing by a power of two is multiplying by its reciprocal**, bit for bit, with
round-to-nearest-even, for every `x`: NaN, infinities, zeros of both signs, subnormals, and
quotients that underflow or overflow included. -/
theorem div_eq_mul_of_isReciprocal {c r : BitVec 32} (h : isReciprocal c r = true)
    (x : BitVec 32) : div x c = mul x r := by
  simp only [isReciprocal, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hc, hr⟩, hs⟩, hu⟩ := h
  obtain ⟨hcn, hci, hcz⟩ := isNormal_parts hc
  obtain ⟨hrn, hri, -⟩ := isNormal_parts hr
  have hpos : 0 < units r := by
    apply Nat.pos_of_ne_zero; intro h0; rw [h0, Nat.mul_zero] at hu
    exact Nat.pos_iff_ne_zero.mp (Nat.mul_pos (Nat.two_pow_pos 149) (Nat.two_pow_pos 149)) hu.symm
  simp only [div, divWith, mul, mulWith, hcn, hrn, hci, hri, hcz, Bool.or_false, hs]
  by_cases hn : isNaN x
  · simp [hn]
  · by_cases hi : isInf x
    · simp [hn, hi, not_isZero_of_isInf hi, isNormal_parts hr]
    · simp only [hn, hi, Bool.false_eq_true, if_false, ofRat,
        roundMag_div_eq_mul (units x) _ _ _ (Nat.two_pow_pos 149) hpos hu]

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
-- A zero sum of addends with different signs is not exact (its sign depends on the
-- rounding direction); one of addends with the same sign is.
#guard addExact 0x3F800000 0xBF800000 = false
#guard addExact 0x00000000 0x80000000 = false
#guard subExact 0x3F800000 0x3F800000 = false
#guard addExact 0x80000000 0x80000000 = true
#guard addExact 0x00000000 0x00000000 = true
#guard addExact 0x3F800000 0x3F800000 = true
#guard addExact 0x3F800000 0x33800000 = false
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

/-! ## A finite fact checked by the kernel -/

/-- The expression `(x * x + 0.1) / (x + 0.3) - 0.2` (five operations) in binary32 with
round-to-nearest-even, at the `u32` value `n` converted to `f32`. -/
def example5 (n : Nat) : BitVec 32 :=
  let x := rne.ofU32 (BitVec.ofNat 32 n)
  rne.sub (rne.div (rne.add (rne.mul x x) (rne.ofDecimal 1 1)) (rne.add x (rne.ofDecimal 3 1)))
    (rne.ofDecimal 2 1)

/-- The binary32 value `r`, positive and finite, is within relative error `4 * 2^-24` of the
positive rational `a / b`: `|r - a / b| < 4 * 2^-24 * (a / b)`, with `r = units r * 2^-149`. -/
def relErrBelow4u (r : BitVec 32) (a b : Nat) : Bool :=
  !signBit r && isFinite r &&
    (2 ^ 24 - 4) * a * 2 ^ 149 < units r * b * 2 ^ 24 &&
    units r * b * 2 ^ 24 < (2 ^ 24 + 4) * a * 2 ^ 149

/-- For `n = 1, ..., 10`, `example5 n` is within relative error `4 * 2^-24` of the exact value
`(n^2 + 1/10) / (n + 3/10) - 1/5 = (50 n^2 - 10 n + 2) / (50 n + 15)`. Proven by
`decide +kernel`, which has the kernel evaluate the model at the ten inputs, so the proof does
not depend on `Lean.ofReduceBool` as one by `native_decide` would. This is a statement about
these ten inputs only. -/
theorem example5_relErr :
    (List.range' 1 10).all (fun n => relErrBelow4u (example5 n) (50 * n ^ 2 - 10 * n + 2)
      (50 * n + 15)) = true := by
  decide +kernel

/-- info: 'Evidentc.Binary32.example5_relErr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms example5_relErr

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
-- test inputs, and with its conversion from `u32` on each input: 419 inputs, so 175,561
-- ordered pairs and 702,244 comparisons of the four operations, and 419 conversions. This is
-- a test on these finitely many inputs, run by `lake build` on whichever machine builds the
-- library (in CI, x86_64 Linux); it is not a proof, and nothing in this repository compares
-- the model with hardware on more inputs.
#guard testInputs.length = 419
#guard testInputs.all fun x => testInputs.all fun y =>
  agrees add Float32.add x y && agrees sub Float32.sub x y &&
    agrees mul Float32.mul x y && agrees div Float32.div x y
#guard testInputs.all fun x =>
  ofU32 x == BitVec.ofNat 32 (UInt32.ofNat x.toNat).toFloat32.toBits.toNat

-- Square root: the special values of IEEE 754 § 6.3 and § 7.2, exact squares, and agreement
-- with the build machine's `sqrtf` (`Float32.sqrt`) on each test input and on 4096 further
-- positive inputs, half of them subnormal. A test on these inputs, not a proof.
#guard sqrt 0x00000000 = 0x00000000
#guard sqrt 0x80000000 = 0x80000000
#guard sqrt 0x7F800000 = 0x7F800000
#guard sqrt 0xFF800000 = nan
#guard sqrt 0xBF800000 = nan
#guard sqrt 0x7FC00000 = nan
#guard sqrt 0x40800000 = 0x40000000
#guard sqrt 0x3F800000 = 0x3F800000
#guard sqrt 0x40000000 = 0x3FB504F3
#guard sqrt 0x00000001 = 0x1A3504F3
#guard sqrt 0x7F7FFFFF = 0x5F7FFFFF
#guard natSqrt 0 = 0 && natSqrt 1 = 1 && natSqrt 3 = 1 && natSqrt 4 = 2 && natSqrt 99 = 9
#guard (List.range 2000).all fun n =>
  natSqrt n * natSqrt n ≤ n && n < (natSqrt n + 1) * (natSqrt n + 1)
private def agrees1 (x : BitVec 32) : Bool :=
  let a := sqrt x
  let b := BitVec.ofNat 32 (Float32.sqrt (Float32.ofBits (UInt32.ofNat x.toNat))).toBits.toNat
  a == b || (isNaN a && isNaN b)
#guard testInputs.all agrees1
#guard (List.range 4096).all fun i =>
  let h := (BitVec.ofNat 32 i * 0x9E3779B9) >>> 1
  agrees1 (if i % 2 = 0 then h else h &&& 0x007FFFFF)

-- Comparison: special values (unordered NaN, equal zeros, infinities, subnormals), and
-- agreement with the build machine's `<` on binary32 (`Float32.decLt`) on every ordered pair of
-- the test inputs, 175,561 pairs. A test on these inputs, not a proof.
#guard lt 0x80000000 0x00000000 = false && lt 0x00000000 0x80000000 = false
#guard lt 0x7FC00000 0x3F800000 = false && lt 0x3F800000 0x7FC00000 = false
#guard lt 0x7FC00000 0x7FC00000 = false && lt 0xFFC00001 0x7F800000 = false
#guard lt 0xFF800000 0x7F800000 && lt 0xFF800000 0xFF7FFFFF && lt 0x7F7FFFFF 0x7F800000
#guard lt 0x7F800000 0x7F800000 = false && lt 0xFF800000 0xFF800000 = false
#guard lt 0xBF800000 0x3F800000 && lt 0x80000001 0x00000000 && lt 0x00000000 0x00000001
#guard lt 0x007FFFFF 0x00800000 && lt 0x3F800000 0x3F800001 && lt 0xBF800001 0xBF800000
#guard testInputs.all fun x => testInputs.all fun y =>
  lt x y == decide (Float32.ofBits (UInt32.ofNat x.toNat) < Float32.ofBits (UInt32.ofNat y.toNat))

-- `≤`: the same special values and agreement with the build machine's `≤` on binary32
-- (`Float32.decLe`) on every ordered pair of the test inputs, 175,561 pairs. A test on these
-- inputs, not a proof.
#guard le 0x80000000 0x00000000 && le 0x00000000 0x80000000
#guard le 0x7FC00000 0x3F800000 = false && le 0x3F800000 0x7FC00000 = false
#guard le 0x7FC00000 0x7FC00000 = false && le 0xFFC00001 0x7F800000 = false
#guard le 0xFF800000 0x7F800000 && le 0xFF800000 0xFF7FFFFF && le 0x7F7FFFFF 0x7F800000
#guard le 0x7F800000 0x7F800000 && le 0xFF800000 0xFF800000
#guard le 0x3F800000 0xBF800000 = false && le 0x00000000 0x80000001 = false
#guard le 0x00800000 0x007FFFFF = false && le 0x3F800001 0x3F800000 = false
#guard testInputs.all fun x => testInputs.all fun y =>
  le x y == decide (Float32.ofBits (UInt32.ofNat x.toNat) ≤ Float32.ofBits (UInt32.ofNat y.toNat))

-- Truncation, conversion to `u32` and bit cast: special values, and agreement with the build
-- machine's `floorf` and `ceilf` (`Float32.floor`, `Float32.ceil`; truncation is the first for
-- `x ≥ 0` and the second for `x < 0`) and its conversion to `u32` (`Float32.toUInt32`, which
-- truncates toward zero) on each test input and on 4096 further inputs. A test on these inputs,
-- not a proof.
#guard trunc 0x3FC00000 = 0x3F800000
#guard trunc 0xBFC00000 = 0xBF800000
#guard trunc 0x3F000000 = 0x00000000
#guard trunc 0xBF000000 = 0x80000000
#guard trunc 0x4B000001 = 0x4B000001
#guard trunc 0x7F800000 = 0x7F800000
#guard trunc 0x7FC00001 = nan
#guard floor 0x3FC00000 = 0x3F800000
#guard floor 0xBFC00000 = 0xC0000000
#guard floor 0xBF000000 = 0xBF800000
#guard floor 0x80000001 = 0xBF800000
#guard floor 0x80000000 = 0x80000000
#guard floor 0x00000000 = 0x00000000
#guard floor 0xCAFFFFFF = 0xCB000000
#guard floor 0xCB000001 = 0xCB000001
#guard floor 0x4B000001 = 0x4B000001
#guard floor 0xFF800000 = 0xFF800000
#guard floor 0x7FC00001 = nan
#guard toU32 0x3FC00000 = some 1
#guard toU32 0xC0000000 = some 0
#guard toU32 0x80000000 = some 0
#guard toU32 0x4F7FFFFF = some 0xFFFFFF00
#guard toU32 0x4F800000 = none
#guard toU32 0x7F800000 = none
#guard toU32 0xFF800000 = none
#guard toU32 0x7FC00000 = none
#guard ofBits 0x3F800000 = some 0x3F800000
#guard ofBits 0x00800000 = some 0x00800000
#guard ofBits 0x007FFFFF = none
#guard ofBits 0x00000000 = none
#guard ofBits 0x7F800000 = none
-- The biased exponent field: `127` for `1.0` and `-1.0`, `1` for the smallest normal, `254` for
-- the largest finite value, `0` for both zeros and for the smallest and largest subnormals of
-- either sign, no value for both infinities and for NaNs of either sign; on the test inputs, the
-- field of the build machine's bits (`Float32.toBits`) wherever the value is finite. A test, not
-- a proof.
#guard exponentField 0x3F800000 = some 127
#guard exponentField 0xBF800000 = some 127
#guard exponentField 0x00800000 = some 1
#guard exponentField 0x7F7FFFFF = some 254
#guard exponentField 0xFF7FFFFF = some 254
#guard exponentField 0x00000000 = some 0
#guard exponentField 0x80000000 = some 0
#guard exponentField 0x00000001 = some 0
#guard exponentField 0x807FFFFF = some 0
#guard exponentField 0x7F800000 = none
#guard exponentField 0xFF800000 = none
#guard exponentField 0x7FC00000 = none
#guard exponentField 0xFFC00001 = none
#guard testInputs.all fun x =>
  let e := (Float32.ofBits (UInt32.ofNat x.toNat)).toBits.toNat / 2 ^ 23 % 2 ^ 8
  exponentField x == if e = 255 then none else some (BitVec.ofNat 32 e)
private def agreesTrunc (x : BitVec 32) : Bool :=
  let f := Float32.ofBits (UInt32.ofNat x.toNat)
  let a := trunc x
  let b := BitVec.ofNat 32 (if signBit x then f.ceil else f.floor).toBits.toNat
  let c := match toU32 x with
    | some w => w.toNat == f.toUInt32.toNat
    | none => !isFinite x || (!signBit x && 2 ^ 181 ≤ units x)
  (a == b || (isNaN a && isNaN b)) && c
#guard testInputs.all agreesTrunc
#guard (List.range 4096).all fun i =>
  let h := (BitVec.ofNat 32 i * 0x9E3779B9) >>> 2
  agreesTrunc (if i % 2 = 0 then h + 0x3E000000 else h + 0xBE000000)
-- `floor` against the build machine's `floorf` (`Float32.floor`), on the same inputs. A test on
-- these inputs, not a proof.
private def agreesFloor (x : BitVec 32) : Bool :=
  let a := floor x
  let b := BitVec.ofNat 32 (Float32.ofBits (UInt32.ofNat x.toNat)).floor.toBits.toNat
  a == b || (isNaN a && isNaN b)
#guard testInputs.all agreesFloor
#guard (List.range 4096).all fun i =>
  let h := (BitVec.ofNat 32 i * 0x9E3779B9) >>> 2
  agreesFloor (if i % 2 = 0 then h + 0x3E000000 else h + 0xBE000000)

-- The map of a random word to [0, 1), `(x >> 8) as f32 * 2^-24`: on the test inputs both
-- operations are exact, so every rounding that keeps representable values gives the same bits
-- (`ofU32With_eq_of_exact`, `mulWith_eq_of_exact`). A test, not a proof for every `x`.
#guard testInputs.all fun x =>
  ofU32Exact (x >>> 8) && mulExact (ofU32 (x >>> 8)) (ofDecimal 59604644775390625 24)

-- Reciprocals: `8` and `0.125`, `2^126` and `2^-126`, `-2` and `-0.5`; not `3` and the nearest
-- value to `1/3`, not `2^127` (whose reciprocal is subnormal), not `2` and `-0.5`.
#guard isReciprocal 0x41000000 0x3E000000
#guard isReciprocal 0x7E800000 0x00800000
#guard isReciprocal 0xC0000000 0xBF000000
#guard !isReciprocal 0x40400000 0x3EAAAAAB
#guard !isReciprocal 0x7F000000 0x00400000
#guard !isReciprocal 0x40000000 0xBF000000
-- `div_eq_mul_of_isReciprocal` on the test inputs, for `c` from `2^-126` to `2^126` and its
-- negation (a test of the theorem, which is the proof for every `x`), with the quotients that
-- underflow to subnormals or zero and overflow to infinity that these divisors give.
#guard [0x00800000, 0x3F000000, 0x40000000, 0x41000000, 0x7E800000, 0xC1000000].all fun c =>
  let r := if signBit c then 0x80000000 + (254 - expField c) * 2 ^ 23
    else (254 - expField c) * 2 ^ 23
  isReciprocal c (BitVec.ofNat 32 r) &&
    testInputs.all fun x => div x c = mul x (BitVec.ofNat 32 r)

end Binary32

end Evidentc
