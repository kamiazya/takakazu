import Evidentc.Target.Binary32

/-!
# Iterative refinement of a 2×2 linear system: the definitions

This module depends on the shared evidentc library (Lean core only), so that the generator
of the test vectors (`Main.lean`) is compiled without mathlib. The theorems about these
definitions, which read bit patterns as real numbers, are in `IterativeRefinement.Proof.*`.

## The problem

A system `A x = b` with a 2×2 matrix `A`, a right-hand side `b` and a tolerance `tol`, all
binary32 bit patterns. The answer is a binary32 vector `x` with `|x_i - x*_i| ≤ tol` for the
exact real solution `x*`, or an outcome that says why none was produced.

## The acceptance test

Every finite binary32 value is an integer number of units of `2^-149`
(`Evidentc.Binary32.signedUnits`). On those integers:

* the residual `r = b - A x` is computed exactly, times `2^298` (`residual`);
* the determinant `det A` is computed exactly, times `2^298` (`detU`);
* `M = max(|a22| + |a12|, |a21| + |a11|)`, times `2^149` (`invNormU`), is `|det A|` times the
  ∞-norm of `A⁻¹ = adj(A) / det A`.

`x` is accepted when `‖r‖∞ · M ≤ tol · |det A|` (`accepts`), compared exactly: then
`‖x - x*‖∞ ≤ ‖A⁻¹‖∞ ‖r‖∞ ≤ tol`.

## The refinement

The matrix is factored once in binary32 rounded to nearest (`factor`: Gaussian elimination
with partial pivoting, `l = q1 / p1`, `u22 = q2 - l · p2`). From `x = 0`, each step

1. computes the exact residual `r` and stops if `x` is accepted, or if `‖r‖∞` did not decrease
   since the previous step (`verdict`);
2. rounds `r` to binary32 (`roundRes`), solves `L U d = P r` in binary32 (`solveF`), and sets
   `x := x + d` in binary32.

The first step solves for `b` itself, so the first iterate is the plain binary32 solve. At
most `budget` steps (inner solves) run.

| Outcome | When |
|---|---|
| `accepted` | `x` passed the acceptance test |
| `budgetExhausted` | `budget` inner solves ran and the last `x` did not pass |
| `notConverging` | the exact residual did not decrease, or an iterate was not finite |
| `factorizationFailed` | the binary32 second pivot is zero or not finite (`A` is not singular) |
| `invalid` | an input is not finite, `tol < 0`, or `A` is exactly singular |

`solveOrExact` escalates every unmet outcome other than `invalid` to the exact rational
solution by Cramer's rule (`exactSolution`).
-/

namespace IterativeRefinement

open Evidentc Evidentc.Binary32

/-- The outcome of the refinement. -/
inductive Outcome where
  /-- The returned `x` passed the acceptance test. -/
  | accepted
  /-- `budget` inner solves ran and the last iterate did not pass. -/
  | budgetExhausted
  /-- The exact residual did not decrease from one iterate to the next, or an iterate was not
  finite. -/
  | notConverging
  /-- The binary32 factorization failed: its second pivot is zero or not finite (rounded to
  zero, or overflowed), although `A` is not singular. This is not a test of the condition
  number. -/
  | factorizationFailed
  /-- An input is not finite, the tolerance is negative, or `A` is exactly singular. -/
  | invalid
  deriving DecidableEq, Repr

/-- A 2×2 system `A x = b` with binary32 entries. -/
structure System where
  a11 : BitVec 32
  a12 : BitVec 32
  a21 : BitVec 32
  a22 : BitVec 32
  b1 : BitVec 32
  b2 : BitVec 32
  deriving DecidableEq, Repr

/-- The outcome, the last iterate (`(+0, +0)` when none was computed) and the number of inner
solves run. -/
structure Result where
  status : Outcome
  x1 : BitVec 32
  x2 : BitVec 32
  steps : Nat
  deriving DecidableEq, Repr

/-! ## The exact part -/

/-- Every entry and the tolerance are finite. -/
def allFinite (s : System) (tol : BitVec 32) : Bool :=
  isFinite s.a11 && isFinite s.a12 && isFinite s.a21 && isFinite s.a22 &&
    isFinite s.b1 && isFinite s.b2 && isFinite tol

/-- `det A` times `2^298`, exactly. -/
def detU (s : System) : Int :=
  signedUnits s.a11 * signedUnits s.a22 - signedUnits s.a12 * signedUnits s.a21

/-- `max(|a22| + |a12|, |a21| + |a11|)` times `2^149`: the largest absolute row sum of
`adj(A)`, so that `‖A⁻¹‖∞ = invNormU / (2^149 |det A|)`. -/
def invNormU (s : System) : Nat :=
  max ((signedUnits s.a22).natAbs + (signedUnits s.a12).natAbs)
    ((signedUnits s.a21).natAbs + (signedUnits s.a11).natAbs)

/-- The residual `b - A x` times `2^298`, exactly. -/
def residual (s : System) (x1 x2 : BitVec 32) : Int × Int :=
  (signedUnits s.b1 * 2 ^ 149 - (signedUnits s.a11 * signedUnits x1 + signedUnits s.a12 * signedUnits x2),
   signedUnits s.b2 * 2 ^ 149 - (signedUnits s.a21 * signedUnits x1 + signedUnits s.a22 * signedUnits x2))

/-- The ∞-norm of an integer vector. -/
def resNorm (r : Int × Int) : Nat := max r.1.natAbs r.2.natAbs

/-- The acceptance test `‖b - A x‖∞ · M ≤ tol · |det A|`, on the exact integers. -/
def accepts (s : System) (tol x1 x2 : BitVec 32) : Bool :=
  decide (resNorm (residual s x1 x2) * invNormU s ≤ (signedUnits tol).natAbs * (detU s).natAbs)

/-- The inputs are finite, the tolerance is not negative and `A` is not singular. -/
def valid (s : System) (tol : BitVec 32) : Bool :=
  allFinite s tol && decide (0 ≤ signedUnits tol) && decide (detU s ≠ 0)

/-- The exact solution by Cramer's rule: `x*_1 = n1 / d`, `x*_2 = n2 / d` with `d = det A`
(all three times `2^298`). -/
def exactSolution (s : System) : Int × Int × Int :=
  (signedUnits s.b1 * signedUnits s.a22 - signedUnits s.a12 * signedUnits s.b2,
   signedUnits s.a11 * signedUnits s.b2 - signedUnits s.a21 * signedUnits s.b1,
   detU s)

/-! ## The binary32 part -/

/-- An LU factorization of `P A` in binary32: the pivot row `(p1, p2)`, the multiplier `l` and
the second pivot `u22`; `swap` when the rows were exchanged. -/
structure Factor where
  swap : Bool
  p1 : BitVec 32
  p2 : BitVec 32
  l : BitVec 32
  u22 : BitVec 32
  deriving DecidableEq, Repr

/-- Gaussian elimination with partial pivoting, rounded to nearest: `none` when the second
pivot is zero or not finite. With pivoting, `|l| ≤ 1` whenever `p1 ≠ 0`; for a valid input
`p1 ≠ 0` (else `det A = 0`), so the multiplier is finite. -/
def factor (s : System) : Option Factor :=
  let swap := decide (units s.a11 < units s.a21)
  let p1 := if swap then s.a21 else s.a11
  let p2 := if swap then s.a22 else s.a12
  let q1 := if swap then s.a11 else s.a21
  let q2 := if swap then s.a12 else s.a22
  let l := div q1 p1
  let u22 := sub q2 (mul l p2)
  if isFinite u22 && !isZero u22 then some ⟨swap, p1, p2, l, u22⟩ else none

/-- The solution of `L U d = P c` by forward and back substitution, rounded to nearest. -/
def solveF (f : Factor) (c1 c2 : BitVec 32) : BitVec 32 × BitVec 32 :=
  let cp := if f.swap then c2 else c1
  let cq := if f.swap then c1 else c2
  let d2 := div (sub cq (mul f.l cp)) f.u22
  let d1 := div (sub cp (mul f.p2 d2)) f.p1
  (d1, d2)

/-- The exact residual component `R / 2^298` rounded to nearest binary32 (`+0` for `0`). -/
def roundRes (r : Int) : BitVec 32 :=
  if r = 0 then 0 else ofRat (decide (r < 0)) r.natAbs (2 ^ 149)

/-! ## The refinement -/

/-- The verdict on an iterate: `accepted` if it passes the test, `notConverging` if the
exact residual norm did not decrease from the previous one `prev`, else none (continue). -/
def verdict (s : System) (tol x1 x2 : BitVec 32) (prev : Option Nat) : Option Outcome :=
  if accepts s tol x1 x2 then some .accepted
  else match prev with
    | some p => if p ≤ resNorm (residual s x1 x2) then some .notConverging else none
    | none => none

/-- The refinement loop from the iterate `x` after `k` inner solves, with `fuel` inner solves
left. -/
def loop (s : System) (tol : BitVec 32) (f : Factor) :
    Nat → BitVec 32 → BitVec 32 → Option Nat → Nat → Result
  | 0, x1, x2, prev, k => ⟨(verdict s tol x1 x2 prev).getD .budgetExhausted, x1, x2, k⟩
  | fuel + 1, x1, x2, prev, k =>
    match verdict s tol x1 x2 prev with
    | some st => ⟨st, x1, x2, k⟩
    | none =>
      let r := residual s x1 x2
      let d := solveF f (roundRes r.1) (roundRes r.2)
      let y1 := add x1 d.1
      let y2 := add x2 d.2
      if isFinite y1 && isFinite y2 then loop s tol f fuel y1 y2 (some (resNorm r)) (k + 1)
      else ⟨.notConverging, x1, x2, k⟩

/-- Iterative refinement with at most `budget` inner solves. -/
def refine (budget : Nat) (s : System) (tol : BitVec 32) : Result :=
  if !valid s tol then ⟨.invalid, 0, 0, 0⟩
  else match factor s with
    | none => ⟨.factorizationFailed, 0, 0, 0⟩
    | some f => loop s tol f budget 0 0 none 0

/-- An answer with escalation: the refined binary32 vector, the exact rational solution
`(n1 / d, n2 / d)`, or invalid input. -/
inductive Answer where
  | refined (x1 x2 : BitVec 32)
  | exact (n1 n2 d : Int)
  | invalid
  deriving DecidableEq, Repr

/-- Refinement, escalating every unmet outcome other than `invalid` to `exactSolution`. -/
def solveOrExact (budget : Nat) (s : System) (tol : BitVec 32) : Answer :=
  let r := refine budget s tol
  match r.status with
  | .accepted => .refined r.x1 r.x2
  | .invalid => .invalid
  | _ => let e := exactSolution s; .exact e.1 e.2.1 e.2.2

end IterativeRefinement
