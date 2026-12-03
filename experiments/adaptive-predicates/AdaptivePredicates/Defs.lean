import Evidentc.Target.Binary32

/-!
# Adaptive sign predicates on binary32 values: the definitions

This module depends on the shared evidentc library (Lean core only), so that the generator
of the test vectors (`Main.lean`) is compiled without mathlib. The theorems about these
definitions, which read bit patterns as real numbers, are in `AdaptivePredicates.Proof.*`.

## Orientation

`orient2d a b c` is the sign of the exact real number

  `(b.x - a.x) · (c.y - a.y) - (b.y - a.y) · (c.x - a.x)`

for three points with binary32 coordinates: positive when `a`, `b`, `c` turn
counterclockwise, negative when clockwise, zero when they are collinear.

It is evaluated in stages, each tried only when the previous one left the sign unresolved:

1. **Filter** (`filter`): the same expression in binary32 arithmetic rounded to nearest
   (`det`, with the two products `p` and `q`), and an error bound
   `e = (C ⊗ (|p| ⊕ |q|)) ⊕ A`, also rounded to nearest, with the constants
   `C = 2^-22 + 2^-40` (`coefC`) and `A = 2^-147` (`absA`). When every coordinate has
   magnitude at most `2^60` (`inRange`) and `e < |det|` (compared exactly), the sign of `det`
   is returned; otherwise the filter is `undecided`.
2. **Exact** (`exactDet`): the expression in integer arithmetic on the coordinates in units
   of `2^-149`, where every finite binary32 value is an integer (`Binary32.signedUnits`), so
   that the result is the exact value times `2^298`. Its sign is the answer, zero included.

`orient2d budget a b c` runs at most `budget` stages and returns an `Outcome` with the number
of stages run: `pos`, `neg` or `zero` (decided); `undecided` when a coordinate is not finite
(NaN or an infinity: the expression has no real value, and no stage is run); `exhausted`
when the budget ran out before a stage decided.

## Threshold

`threshold x t` is the sign of `x - t`: the sign of the binary32 difference rounded to
nearest, which has the sign of the exact difference (zero exactly when `x = t`) when both
magnitudes are at most `2^60`; otherwise the exact difference of the units.
-/

namespace AdaptivePredicates

open Evidentc Evidentc.Binary32

/-- The outcome of a predicate. -/
inductive Outcome where
  /-- The exact value is positive. -/
  | pos
  /-- The exact value is negative. -/
  | neg
  /-- The exact value is zero. -/
  | zero
  /-- No stage can decide: an input is not finite, or (for the filter alone) the error
  bound does not separate the computed value from zero. -/
  | undecided
  /-- The budget of stages ran out before a stage decided. -/
  | exhausted
  deriving DecidableEq, Repr

/-- A point with binary32 coordinates. -/
structure Point where
  x : BitVec 32
  y : BitVec 32
  deriving DecidableEq, Repr

/-- `|x|`: the sign bit cleared (for a NaN, too). -/
def absB (x : BitVec 32) : BitVec 32 := if signBit x then neg x else x

/-- `x` is finite with `|x| ≤ 2^60` (at most `2^209` units of `2^-149`). -/
def inRange (x : BitVec 32) : Bool := isFinite x && decide (units x ≤ 2 ^ 209)

/-- `2^-22 + 2^-40`, the relative coefficient of the error bound. -/
def coefC : BitVec 32 := 0x34800020

/-- `2^-147`, the absolute term of the error bound. -/
def absA : BitVec 32 := 0x00000004

/-- The filter's arithmetic: `(det, p, q)` with `p = (b.x - a.x) · (c.y - a.y)`,
`q = (b.y - a.y) · (c.x - a.x)` and `det = p - q`, every operation rounded to nearest. -/
def detFast (a b c : Point) : BitVec 32 × BitVec 32 × BitVec 32 :=
  let p := mul (sub b.x a.x) (sub c.y a.y)
  let q := mul (sub b.y a.y) (sub c.x a.x)
  (sub p q, p, q)

/-- The error bound `(C ⊗ (|p| ⊕ |q|)) ⊕ A`, rounded to nearest. -/
def errBoundWith (C A p q : BitVec 32) : BitVec 32 := add (mul C (add (absB p) (absB q))) A

/-- Every coordinate is in range for the filter. -/
def allInRange (a b c : Point) : Bool :=
  inRange a.x && inRange a.y && inRange b.x && inRange b.y && inRange c.x && inRange c.y

/-- The filter with the constants `C` and `A`: the sign of `det` when every coordinate is in
range and `e < |det|`, else `undecided`. -/
def filterWith (C A : BitVec 32) (a b c : Point) : Outcome :=
  let r := detFast a b c
  let e := errBoundWith C A r.2.1 r.2.2
  if allInRange a b c && isFinite r.1 && isFinite e && decide (signedUnits e < units r.1) then
    if signBit r.1 then .neg else .pos
  else .undecided

/-- The filter (stage 1). -/
def filter (a b c : Point) : Outcome := filterWith coefC absA a b c

/-- The exact value of the orientation expression times `2^298`, from the units of the
coordinates (stage 2). -/
def exactDet (a b c : Point) : Int :=
  (signedUnits b.x - signedUnits a.x) * (signedUnits c.y - signedUnits a.y) -
    (signedUnits b.y - signedUnits a.y) * (signedUnits c.x - signedUnits a.x)

/-- The sign of an integer. -/
def signOf (z : Int) : Outcome := if 0 < z then .pos else if z < 0 then .neg else .zero

/-- Every coordinate is finite. -/
def allFinite (a b c : Point) : Bool :=
  isFinite a.x && isFinite a.y && isFinite b.x && isFinite b.y && isFinite c.x && isFinite c.y

/-- The adaptive orientation predicate with a budget of stages: the outcome and the number
of stages run. -/
def orient2d (budget : Nat) (a b c : Point) : Outcome × Nat :=
  if !allFinite a b c then (.undecided, 0)
  else if budget = 0 then (.exhausted, 0)
  else
    match filter a b c with
    | .undecided => if budget = 1 then (.exhausted, 1) else (signOf (exactDet a b c), 2)
    | r => (r, 1)

/-- The fixed-precision baseline: the exact stage on every finite input. -/
def alwaysExact (a b c : Point) : Outcome :=
  if allFinite a b c then signOf (exactDet a b c) else .undecided

/-- The threshold predicate, the sign of `x - t`, with the number of stages run: one binary32
subtraction rounded to nearest when both magnitudes are at most `2^60`, else the exact
difference of the units. -/
def threshold (x t : BitVec 32) : Outcome × Nat :=
  if !(isFinite x && isFinite t) then (.undecided, 0)
  else if inRange x && inRange t then
    let d := sub x t
    (if isZero d then .zero else if signBit d then .neg else .pos, 1)
  else (signOf (signedUnits x - signedUnits t), 2)

end AdaptivePredicates
