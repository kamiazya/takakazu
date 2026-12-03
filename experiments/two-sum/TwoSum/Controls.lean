import TwoSum.Algorithms

/-!
# Negative controls: where the hypotheses fail, the relation fails

Each hypothesis of `TwoSum.fastTwoSum_exact` and `TwoSum.twoSum_exact`, and each property of
the arithmetic that the proofs rest on, is dropped in turn on a concrete pair of operands, and
the kernel decides (`decide +kernel`, no `Lean.ofReduceBool`) that `a + b = s + e` then fails,
while the hypotheses that remain hold. `Holds ops e a b` is the relation with finite `s` and
`e`.

| Control | Dropped | Pair `(a, b)` |
|---|---|---|
| `overflow_breaks` | a finite `s` | `(MAX, MAX)`, `MAX = 0x7F7FFFFF` |
| `spurious_overflow` | TwoSum's finite `a'` (with a finite `s`) | `(MAX, −3·2^103)` |
| `fast_needs_order` | FastTwoSum's `\|b\| ≤ \|a\|` | `(2^-25, 1)` |
| `rtz_breaks` | round to nearest (round toward zero instead) | `(1, −2^-60)` |
| `ftz_breaks` | gradual underflow (subnormal results flushed to zero) | `(2^-126, −(2^-126 − 2^-149))` |
| `reassoc_fast_breaks`, `reassoc_two_breaks` | no reassociation (`(a + b) − a` rewritten to `b`, `(a + b) − b` to `a`) | `(1, 2^-25)`, `(2^-25, 1)` |

`spurious_overflow` shows that the hypothesis on `a'` of `twoSum_exact` is not implied by a
finite `s`: `s = MAX − 2^104` is finite, and `a' = s − b` is the tie `(2^24 − 1/2)·2^104`,
which rounds to the even `2^128`, an overflow; `e` is then a NaN. FastTwoSum on the same pair
(`|b| ≤ |a|`) is exact.

This module depends on Lean core and evidentc only.
-/

namespace TwoSum

open Evidentc Evidentc.Binary32

/-- `a + b = s + e` with a finite `s = ops.add a b` and a finite `e`. -/
def Holds (ops : Binary32Ops (BitVec 32)) (e a b : BitVec 32) : Bool :=
  isFinite (ops.add a b) && isFinite e &&
    (signedUnits a + signedUnits b == signedUnits (ops.add a b) + signedUnits e)

/-- The magnitude bits of `p / q` units rounded toward zero (IEEE 754 roundTowardZero): the
quotient by the spacing truncated, and the largest finite value on overflow. -/
def roundMagTZ (p q : Nat) : Nat :=
  let s := log2 (p / q) - 23
  min (s * 2 ^ 23 + p / (q * 2 ^ s)) (infMag - 1)

/-- Round toward zero, as a rounding function of the model. -/
def rtz : Rounding := fun neg p q => signed neg (roundMagTZ p q)

/-- Round to nearest, ties to even, with every subnormal result flushed to a zero of the same
sign, as some GPU and SIMD modes do. -/
def ftz : Rounding := fun neg p q =>
  let r := ofRat neg p q
  if expField r = 0 then zero neg else r

/-- The model with `+` and `-` rounded by `rnd`. -/
def opsWith (rnd : Rounding) : Binary32Ops (BitVec 32) :=
  { rne with add := addWith rnd, sub := subWith rnd }

/-- FastTwoSum after the algebraic rewrite `(a + b) − a ↦ b`, which real arithmetic allows and
IEEE 754 does not: `e = b − b`. -/
def fastTwoSumReassoc (ops : Binary32Ops (BitVec 32)) (_a b : BitVec 32) : BitVec 32 :=
  ops.sub b b

/-- TwoSum after the rewrite `(a + b) − b ↦ a` of `a'`. -/
def twoSumReassoc (ops : Binary32Ops (BitVec 32)) (a b : BitVec 32) : BitVec 32 :=
  let s := ops.add a b
  let a' := a
  let b' := ops.sub s a'
  ops.add (ops.sub a a') (ops.sub b b')

/-- The largest finite value. -/
def maxF : BitVec 32 := 0x7F7FFFFF

/-- An overflowing sum: neither `s` nor `e` is finite. -/
theorem overflow_breaks :
    isFinite (add maxF maxF) = false ∧ isFinite (twoSumErr rne maxF maxF) = false ∧
      isFinite (fastTwoSumErr rne maxF maxF) = false := by
  decide +kernel

/-- A finite `s` with an overflowing `a'`: TwoSum gives a NaN, FastTwoSum is exact. -/
theorem spurious_overflow :
    isFinite (add maxF 0xF3C00000) = true ∧ isFinite (sub (add maxF 0xF3C00000) 0xF3C00000) = false ∧
      isFinite (twoSumErr rne maxF 0xF3C00000) = false ∧
      Holds rne (fastTwoSumErr rne maxF 0xF3C00000) maxF 0xF3C00000 = true := by
  decide +kernel

/-- FastTwoSum with `|a| < |b|`: finite operands and a finite sum, but `e = 0` while the
rounding error is `2^-25`. TwoSum is exact on the same pair. -/
theorem fast_needs_order :
    isFinite (add 0x33000000 0x3F800000) = true ∧ units 0x33000000 < units 0x3F800000 ∧
      Holds rne (fastTwoSumErr rne 0x33000000 0x3F800000) 0x33000000 0x3F800000 = false ∧
      Holds rne (twoSumErr rne 0x33000000 0x3F800000) 0x33000000 0x3F800000 = true := by
  decide +kernel

/-- Round toward zero: the error of `1 − 2^-60` rounded toward zero is `2^-24 − 2^-60`, which
needs 37 bits; neither algorithm recovers it. Both are exact with round to nearest. -/
theorem rtz_breaks :
    Holds (opsWith rtz) (twoSumErr (opsWith rtz) 0x3F800000 0xA1800000) 0x3F800000 0xA1800000 = false ∧
      Holds (opsWith rtz) (fastTwoSumErr (opsWith rtz) 0x3F800000 0xA1800000) 0x3F800000 0xA1800000 = false ∧
      Holds rne (twoSumErr rne 0x3F800000 0xA1800000) 0x3F800000 0xA1800000 = true ∧
      Holds rne (fastTwoSumErr rne 0x3F800000 0xA1800000) 0x3F800000 0xA1800000 = true := by
  decide +kernel

/-- Flushing subnormal results: the exact sum `2^-149` is flushed to `0`, and neither algorithm
recovers it. With gradual underflow the sum is exact. -/
theorem ftz_breaks :
    Holds (opsWith ftz) (twoSumErr (opsWith ftz) 0x00800000 0x807FFFFF) 0x00800000 0x807FFFFF = false ∧
      Holds (opsWith ftz) (fastTwoSumErr (opsWith ftz) 0x00800000 0x807FFFFF) 0x00800000 0x807FFFFF = false ∧
      add 0x00800000 0x807FFFFF = 0x00000001 ∧
      Holds rne (twoSumErr rne 0x00800000 0x807FFFFF) 0x00800000 0x807FFFFF = true := by
  decide +kernel

/-- Reassociation of FastTwoSum: with `|b| ≤ |a|`, the rewritten program gives `e = 0` while
the rounding error of `1 + 2^-25` is `2^-25`. -/
theorem reassoc_fast_breaks :
    Holds rne (fastTwoSumReassoc rne 0x3F800000 0x33000000) 0x3F800000 0x33000000 = false ∧
      Holds rne (fastTwoSumErr rne 0x3F800000 0x33000000) 0x3F800000 0x33000000 = true := by
  decide +kernel

/-- Reassociation of TwoSum: with `a' = a`, TwoSum becomes FastTwoSum without its precondition. -/
theorem reassoc_two_breaks :
    Holds rne (twoSumReassoc rne 0x33000000 0x3F800000) 0x33000000 0x3F800000 = false ∧
      Holds rne (twoSumErr rne 0x33000000 0x3F800000) 0x33000000 0x3F800000 = true := by
  decide +kernel

end TwoSum
