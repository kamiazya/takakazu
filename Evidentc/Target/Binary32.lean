/-!
# An abstract interface to binary32 arithmetic, and decimal literal text

The `f32` parts of the Rust and WGSL ASTs (`Evidentc.Target.Rust`,
`Evidentc.Target.Wgsl`) give `f32` values a semantics over an arbitrary `Binary32Ops`:
a carrier type and one function per operation. Nothing about rounding is defined or
proven here. Lean core has a `Float32` type, but its operations are opaque `@[extern]`
functions, so no proof can rest on their behaviour; the interface is therefore kept
abstract.

The intended instance is IEEE-754 binary32 with round-to-nearest-even. That a target
compiler and machine implement `f32` like that is an assumption about the target, which a
generator records as a claim. A theorem stated for every `Binary32Ops` holds for whichever
instance the target implements, provided its operations are functions of their operands.

This module depends on Lean core only.
-/

namespace Evidentc

/-- The binary32 operations used by the `f32` subsets of the target ASTs, on a carrier `F`
of `f32` values. -/
structure Binary32Ops (F : Type) where
  /-- The decimal literal with digits `m` and `e` digits after the decimal point, which
  denotes the rational number `m / 10 ^ e`, converted to `f32`. -/
  ofDecimal : Nat → Nat → F
  /-- `f32` multiplication. -/
  mul : F → F → F
  /-- `f32` division. -/
  div : F → F → F

/-- The text of the decimal `m / 10 ^ e` with exactly `e` digits after the decimal point
and at least one digit before it, as (digits before the point, digits after it). -/
def decimalParts (m e : Nat) : String × String :=
  let ds := toString m
  let ds := "".pushn '0' (e + 1 - ds.length) ++ ds
  (ds.take (ds.length - e), ds.drop (ds.length - e))

#guard decimalParts 10000 1 = ("1000", "0")
#guard decimalParts 124062 8 = ("0", "00124062")
#guard decimalParts 5 0 = ("5", "")

end Evidentc
