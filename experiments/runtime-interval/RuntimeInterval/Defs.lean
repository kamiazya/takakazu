import Evidentc.Target.Binary32

/-!
# Intervals of binary32 values with outward rounding: the definitions

This module depends on the shared evidentc library (Lean core only), so that the generator
of the test vectors (`Main.lean`) is compiled without mathlib. The theorems about these
definitions, which read bit patterns as real numbers, are in `RuntimeInterval.Proof.*`.

## Directed rounding

`Evidentc.Binary32` rounds to nearest, ties to even (`Binary32.ofRat`), and defines every
operation for an arbitrary rounding function (`Binary32.Rounding`, `Binary32.addWith`,
`Binary32.mulWith`, `Binary32.divWith`). It has no rounding toward `-∞` or `+∞`; `down` and
`up` below are those two rounding functions (IEEE 754-2019 § 4.3.2, roundTowardNegative and
roundTowardPositive), built from the same pieces as `Binary32.roundMag`: the spacing `2^s` of
binary32 values near `t = p / q` units, and the quotient of `t` by it, truncated (`magDown`) or
rounded up (`magUp`). On overflow, rounding toward zero gives the largest finite magnitude and
rounding away from zero gives `∞` (IEEE 754 § 7.4).

## Intervals

`Ival.range lo hi` is the set of real numbers `x` with `lo ≤ x ≤ hi`, where `lo = -∞`
(`negInf`) leaves `x` unbounded below and `hi = +∞` unbounded above; `Ival.empty` is the empty
set. A range with a NaN endpoint, with `lo = +∞` or `hi = -∞`, or with `lo > hi`, has no
members; every operation first replaces it by `Ival.empty` (`Ival.norm`). A result is
returned with its zero endpoints written as `+0` (`canon`).

The lower bound of a result is the least of the lower bounds of its corners, each computed with
rounding toward `-∞` (`minLo`); its upper bound is computed as the negation of the lower bound of
the negated operation (`-(x · y) = x · (-y)`), so that one rounding function, `down`, carries
every proof. Since `down` and `up` are symmetric (`-down(-t) = up(t)`), these are the bits of
rounding the upper corners toward `+∞` at the level of the rounding function (that the
operations commute with negation is not proven; the upper bounds are proven sound either way).
A corner with a zero and an infinity, which IEEE 754
makes a NaN, is `0` here: the members of an interval are real numbers, so a product with a
member `0` is `0`.

## Division

`Ival.div` returns a `DivResult`: `empty` when the divisor has no member other than `0` (or an
operand is empty), one interval, or two (`DivResult.two`), the half-lines that remain when the
divisor contains `0` in its interior and the dividend does not contain `0`. Its theorem
(`RuntimeInterval.div_sound`) covers every member `y ≠ 0` of the divisor; `x / 0` has no
value and is not enclosed.

## Refinement

`refine` encloses `f` on a box `[lo, hi]` with an inclusion function `F` (an interval function
with `x ∈ X → f x ∈ F X`), bisecting the box until every piece's enclosure has width at most
`w`, or until a budget of examined pieces is used up. It returns `Refined.met` with pieces
whose widths are proven to be at most `w`, or `Refined.unmet` with the pieces examined and the
ones not yet examined, all of whose enclosures are sound.
-/

namespace RuntimeInterval

open Evidentc Evidentc.Binary32

/-! ## Directed rounding -/

/-- The magnitude bits of the largest finite binary32 value, `(2^24 - 1) · 2^104`. -/
def maxMag : Nat := 0x7F7FFFFF

/-- The exponent `s` of the spacing `2^s` units of binary32 values near `p / q` units, as in
`Binary32.roundMag`: `0` below `2^24` units, else `⌊log2 ⌊p / q⌋⌋ - 23`. -/
def shift (p q : Nat) : Nat := log2 (p / q) - 23

/-- The magnitude bits of `p / q` units (`q > 0`) rounded toward zero; on overflow, the
largest finite magnitude. -/
def magDown (p q : Nat) : Nat :=
  min (shift p q * 2 ^ 23 + p / (q * 2 ^ shift p q)) maxMag

/-- The magnitude bits of `p / q` units (`q > 0`) rounded away from zero; on overflow,
`infMag` (the bits of `+∞`). -/
def magUp (p q : Nat) : Nat :=
  let d := q * 2 ^ shift p q
  min (shift p q * 2 ^ 23 + (p + d - 1) / d) infMag

/-- Rounding toward `-∞` (IEEE 754 § 4.3.2 roundTowardNegative) of `±p / q` units. -/
def down : Rounding := fun neg p q =>
  if neg then signed true (magUp p q) else signed false (magDown p q)

/-- Rounding toward `+∞` (IEEE 754 § 4.3.2 roundTowardPositive) of `±p / q` units. -/
def up : Rounding := fun neg p q =>
  if neg then signed true (magDown p q) else signed false (magUp p q)

/-! ## Endpoints -/

def negInf : BitVec 32 := inf true
def posInf : BitVec 32 := inf false

/-- A zero endpoint written as `+0`; every other value unchanged. -/
def canon (x : BitVec 32) : BitVec 32 := if isZero x then zero false else x

/-- `x ≤ y` for bit patterns that are not NaN, with `-∞` least and `+∞` greatest. -/
def leB (x y : BitVec 32) : Bool :=
  x == negInf || y == posInf || (isFinite x && isFinite y && decide (signedUnits x ≤ signedUnits y))

/-- The lesser of two lower bounds; `-∞` if either is a NaN (a NaN corner bounds nothing). -/
def minLo (x y : BitVec 32) : BitVec 32 :=
  if isNaN x || isNaN y then negInf else if leB x y then x else y

/-! ## Intervals -/

/-- The empty set, or the real numbers between two endpoints (see the module documentation). -/
inductive Ival where
  | empty
  | range (lo hi : BitVec 32)
  deriving DecidableEq, Repr

/-- A result with zero endpoints written as `+0`. -/
def mk (lo hi : BitVec 32) : Ival := .range (canon lo) (canon hi)

/-- A range without members (a NaN endpoint, `lo = +∞`, `hi = -∞` or `lo > hi`) replaced by
`empty`. -/
def Ival.norm : Ival → Ival
  | .empty => .empty
  | .range a b =>
    if isNaN a || isNaN b || a == posInf || b == negInf || !leB a b then .empty else .range a b

/-- `-X`. -/
def Ival.neg : Ival → Ival
  | .empty => .empty
  | .range a b => mk (Binary32.neg b) (Binary32.neg a)

/-- The lower bound of `X + Y` from the lower bounds `a`, `c`. -/
def loAdd (a c : BitVec 32) : BitVec 32 :=
  if isFinite a && isFinite c then addWith down a c else negInf

/-- `X + Y`. -/
def Ival.add (X Y : Ival) : Ival :=
  match X.norm, Y.norm with
  | .range a b, .range c d =>
    mk (loAdd a c) (Binary32.neg (loAdd (Binary32.neg b) (Binary32.neg d)))
  | _, _ => .empty

/-- `X - Y`, which is `X + (-Y)`. -/
def Ival.sub (X Y : Ival) : Ival := X.add Y.neg

/-- The lower bound of one corner `x · y` of a product: `0` when either is zero (a member `0`
times any real number), else the product rounded toward `-∞`, `±∞` for an infinity. -/
def cornerLo (x y : BitVec 32) : BitVec 32 :=
  if isZero x || isZero y then zero false else mulWith down x y

/-- The lower bound of `[a, b] · [c, d]`: the least corner. -/
def loMul (a b c d : BitVec 32) : BitVec 32 :=
  minLo (minLo (cornerLo a c) (cornerLo a d)) (minLo (cornerLo b c) (cornerLo b d))

/-- `X · Y`. The upper bound is `-(lower bound of X · (-Y))`. -/
def Ival.mul (X Y : Ival) : Ival :=
  match X.norm, Y.norm with
  | .range a b, .range c d =>
    mk (loMul a b c d) (Binary32.neg (loMul a b (Binary32.neg d) (Binary32.neg c)))
  | _, _ => .empty

/-- The sign class of an endpoint. -/
inductive Sign where
  | nan | neg | zero | pos
  deriving DecidableEq, Repr

def cls (x : BitVec 32) : Sign :=
  if isNaN x then .nan else if isZero x then .zero else if signBit x then .neg else .pos

/-- The lower bound of `e / y` for `y` between `c` and `d`, of one sign: the lesser corner. -/
def loDiv (e c d : BitVec 32) : BitVec 32 := minLo (divWith down e c) (divWith down e d)

/-- The result of a division: no member, one interval, or the union of two. -/
inductive DivResult where
  | empty
  | one (i : Ival)
  | two (i j : Ival)
  deriving DecidableEq, Repr

/-- The pieces that exist, as a `DivResult`. -/
def pieces : Option Ival → Option Ival → DivResult
  | some i, some j => .two i j
  | some i, none => .one i
  | none, some j => .one j
  | none, none => .empty

/-- `X / Y` for a positive divisor (`c > 0`): the corners with `a` give the lower bound, those
with `b` the upper bound. -/
def divPos (a b c d : BitVec 32) : Ival :=
  mk (loDiv a c d) (Binary32.neg (loDiv (Binary32.neg b) c d))

/-- `X / Y` for a negative divisor (`d < 0`): the corners with `b` give the lower bound, those
with `a` the upper bound. -/
def divNeg (a b c d : BitVec 32) : Ival :=
  mk (loDiv b c d) (Binary32.neg (loDiv (Binary32.neg a) c d))

/-- `X / Y` for a positive dividend (`a > 0`) and a divisor that contains `0`: the half-line
`[-∞, a / c]` if `c < 0` and `[a / d, +∞]` if `d > 0`. -/
def divAcrossPos (a c d : BitVec 32) : DivResult :=
  pieces
    (if cls c = .neg then some (mk negInf (Binary32.neg (divWith down (Binary32.neg a) c)))
      else none)
    (if cls d = .pos then some (mk (divWith down a d) posInf) else none)

/-- `X / Y` for a negative dividend (`b < 0`) and a divisor that contains `0`: the half-line
`[-∞, b / d]` if `d > 0` and `[b / c, +∞]` if `c < 0`. -/
def divAcrossNeg (b c d : BitVec 32) : DivResult :=
  pieces
    (if cls d = .pos then some (mk negInf (Binary32.neg (divWith down (Binary32.neg b) d)))
      else none)
    (if cls c = .neg then some (mk (divWith down b c) posInf) else none)

/-- `X / Y` for a divisor that contains `0`: by the sign of the dividend; the whole line when
the dividend contains `0`. -/
def divAcross (a b c d : BitVec 32) : DivResult :=
  match cls a, cls b with
  | .pos, _ => divAcrossPos a c d
  | _, .neg => divAcrossNeg b c d
  | _, _ => .one (.range negInf posInf)

/-- `X / Y` for the members `y ≠ 0` of `Y`.

* `Y` positive (`c > 0`) or negative (`d < 0`): one interval, from the corners.
* `Y` with no member other than `0` (`c = d = 0`): `empty`.
* `Y` containing `0` (`c ≤ 0 ≤ d`, not both `0`) and `X` positive (`a > 0`): the half-line
  `[-∞, a / c]` if `c < 0` and `[a / d, +∞]` if `d > 0`, two pieces if both.
* `Y` containing `0` and `X` negative (`b < 0`): `[-∞, b / d]` if `d > 0` and `[b / c, +∞]`
  if `c < 0`.
* `Y` containing `0` and `X` containing `0`: the whole line. -/
def Ival.div (X Y : Ival) : DivResult :=
  match X.norm, Y.norm with
  | .range a b, .range c d =>
    match cls c, cls d with
    | .pos, _ => .one (divPos a b c d)
    | _, .neg => .one (divNeg a b c d)
    | .zero, .zero => .empty
    | _, _ => divAcross a b c d
  | _, _ => .empty

/-- One interval that contains every piece: two pieces become the whole line. -/
def DivResult.hull : DivResult → Ival
  | .empty => .empty
  | .one i => i
  | .two _ _ => .range negInf posInf

/-! ## Refinement -/

/-- A piece of the input box, `[lo, hi]`, and an enclosure of the function on it. -/
structure Piece where
  lo : BitVec 32
  hi : BitVec 32
  enc : Ival
  deriving DecidableEq, Repr

/-- The enclosure has width at most `w`: it is empty, or its endpoints and `w` are finite and
`hi - lo ≤ w` exactly (compared in units of `2^-149`, without rounding). -/
def widthOk (w : BitVec 32) : Ival → Bool
  | .empty => true
  | .range a b =>
    isFinite a && isFinite b && isFinite w && decide (signedUnits b - signedUnits a ≤ signedUnits w)

/-- The split point of `[a, b]`: `(a + b) · 0.5` rounded to nearest, or `+0` if that is a NaN.
Any value that is not a NaN splits the box into two that cover it; this one is also the one
the Rust prototype computes with the host's `f32` arithmetic. -/
def mid (a b : BitVec 32) : BitVec 32 :=
  let m := Binary32.mul (Binary32.add a b) 0x3F000000
  if isNaN m then zero false else m

/-- The worklist: examine at most `fuel` pieces, in order; a piece whose enclosure has width at
most `w` is done, any other is split at `mid` into two pieces evaluated by `F` and appended.
Returns the done pieces, the pieces left, and the fuel left. -/
def refineLoop (F : Ival → Ival) (w : BitVec 32) :
    Nat → List Piece → List Piece → List Piece × List Piece × Nat
  | fuel, [], done => (done, [], fuel)
  | 0, q, done => (done, q, 0)
  | n + 1, p :: q, done =>
    if widthOk w p.enc then refineLoop F w n q (done ++ [p])
    else
      let m := mid p.lo p.hi
      refineLoop F w n (q ++ [⟨p.lo, m, F (.range p.lo m)⟩, ⟨m, p.hi, F (.range m p.hi)⟩]) done

/-- The outcome of a refinement: the width was met on every piece, or it was not, and the
budget is used up. -/
inductive Refined where
  | met (done : List Piece)
  | unmet (done pending : List Piece)
  deriving DecidableEq, Repr

/-- Enclose `F` on `[lo, hi]` to width `w`, examining at most `budget` pieces. -/
def refine (F : Ival → Ival) (lo hi w : BitVec 32) (budget : Nat) : Refined :=
  match refineLoop F w budget [⟨lo, hi, F (.range lo hi)⟩] [] with
  | (done, [], _) => .met done
  | (done, pending, _) => .unmet done pending

/-! ## Two inclusion functions for the refinement -/

/-- `1.0`. -/
def one : BitVec 32 := 0x3F800000

/-- `X · (1 - X)`, an inclusion function of `x · (1 - x)` that overestimates on wide boxes
(`X` occurs twice). -/
def quad (X : Ival) : Ival := X.mul ((Ival.range one one).sub X)

/-- `1 / (1 + X · X)` (the hull of the division), an inclusion function of `1 / (1 + x²)`:
on a box around `0`, `X · X` contains negative numbers, so the divisor contains `0` and the
enclosure is a half-line until the box is split. -/
def runge (X : Ival) : Ival := ((Ival.range one one).div ((Ival.range one one).add (X.mul X))).hull

end RuntimeInterval
