import Evidentc

/-!
# `exp` as an assumed operation of the `f32` IR

`expOp` is the first assumed operation (`Evidentc.Assumed.AssumedOp`): the exponential function,
with `Real.exp` as its reference. The program family with calls of assumed operations, its
check, contracts, relational semantics, target ASTs and lowerings were incubated here and moved
to the evidentc library (`Evidentc.Assumed`, `Evidentc.Assumed.Target`, `Evidentc.Assumed.Lower`);
this module keeps the operation of this model. It imports the whole library (`Evidentc`), as
before the move, so the modules that import it see the moved ones.

This module depends on Lean core, evident-std and evidentc only.
-/

namespace AssumedOps

open Evidentc.Assumed

/-- The exponential function, the first assumed operation: `Real.exp` of mathlib is its
reference, `x.exp()` its Rust form and `exp(x)` its WGSL form. -/
def expOp : AssumedOp where
  name := "exp"
  arity := 1
  reference := "Real.exp"
  domain := "finite x with |x| ≤ 87"
  rustMethod := "exp"
  wgslFn := "exp"

/-- The power function `x^y` of two arguments, the first assumed operation of arity 2
(`AssumedOps.Binary`): the real power `Real.rpow` of mathlib is its reference, `x.powf(y)` its
Rust form and `pow(x, y)` its WGSL form. No contract of it is stated. -/
def powOp : AssumedOp where
  name := "pow"
  arity := 2
  reference := "Real.rpow"
  domain := "finite x > 0 and finite y with finite x^y"
  rustMethod := "powf"
  wgslFn := "pow"

/-- The sine function, an assumed operation of arity 1 (`AssumedOps.Calls`): `Real.sin` of
mathlib is its reference, `x.sin()` its Rust form and `sin(x)` its WGSL form. No contract of it is
stated. -/
def sinOp : AssumedOp where
  name := "sin"
  arity := 1
  reference := "Real.sin"
  domain := "finite x"
  rustMethod := "sin"
  wgslFn := "sin"

end AssumedOps
