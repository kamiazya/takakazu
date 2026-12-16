import ReferenceRealization.Enclosure
import Evidentc.Ir.Exp

/-!
# The binary32 program against the reference enclosures

The fixed-precision realization is the binary32 program `Evidentc.Ir.Exp.program` of
`experiments/exp-f32`, through its value in the IR's semantics,
`Evidentc.Ir.Exp.value Binary32.rne` (`Evidentc.Ir.Exp.program_eval`); exp-f32 proves that its
Rust and WGSL ASTs return that value and tests the compiled Rust against it. This module is the
only place where the reference meets that program: `measureWith` reads the program's result `z`
with `decode` (the reference's own reading of bit patterns) and compares it, exactly, with the
enclosure `[lo, hi]` of `e^x` from `enclose`.

For one input, with `u = 2^-24` and `ulp(z) = 2^(E - 150)` for a normal `z` with biased
exponent `E`:

* `errUp = max(|z - lo|, |hi - z|) ≥ |z - e^x|`, and `distLo`, the distance from `z` to
  `[lo, hi]`, is `≤ |z - e^x|`;
* the relative error `|z - e^x| / e^x` lies between `distLo / hi` and `errUp / lo`;
* the error in units of `ulp(z)` lies between `distLo / ulp(z)` and `errUp / ulp(z)`, and the
  signed error `(z - e^x) / ulp(z)` between `(z - hi) / ulp(z)` and `(z - lo) / ulp(z)`;
* the proven bound of exp-f32, `|z - e^x| ≤ 6·u·e^x`, is confirmed when `errUp ≤ 6·u·lo`
  and refuted when `distLo > 6·u·hi`; otherwise the input is undecided.

Every comparison is on integers; nothing here is rounded except the decimal printing, which
rounds each bound outward. `ReferenceRealization/Proof/Compare.lean` proves these readings over
ℝ: the confirmation and the refutation (`measureWith_within_sound`, `measureWith_outside_sound`)
and every bracket (`measureWith_brackets`).

This module depends on Lean core and evidentc.
-/

namespace ReferenceRealization

open Evidentc

namespace Q

def max (a b : Q) : Q := if a.le b then b else a

/-- `a / b` for `b > 0`. -/
def div (a b : Q) : Q :=
  if b.num < 0 then ⟨-(a.num * b.den), a.den * b.num.natAbs⟩ else ⟨a.num * b.den, a.den * b.num.toNat⟩

def ofNat (n : Nat) : Q := ⟨n, 1⟩

/-- `q`, of either sign, as a decimal with `d` digits after the point, rounded up (toward
`+∞`, `up`) or down (toward `-∞`). -/
def decimal (q : Q) (d : Nat) (up : Bool) : String :=
  let s := q.num * (10 ^ d : Nat)
  let n := if up then ceilDiv s q.den else floorDiv s q.den
  let neg := n < 0
  let a := n.natAbs
  let frac := toString (a % 10 ^ d)
  let frac := String.mk (List.replicate (d - frac.length) '0') ++ frac
  (if neg then "-" else "") ++ toString (a / 10 ^ d) ++ "." ++ frac

end Q

/-- The unit of the last place of a normal binary32 value with bits `z`. -/
def ulpOf (z : BitVec 32) : Q := (D.toQ ⟨1, ((z.toNat / 2 ^ 23 % 2 ^ 8 : Nat) : Int) - 150⟩)

/-- `u = 2^-24`. -/
def uQ : Q := ⟨1, 2 ^ 24⟩

/-- The comparison of one result with the enclosure of `e^x`. -/
structure Measure where
  x : BitVec 32
  z : BitVec 32
  /-- An upper and a lower bound of `|z - e^x| / (u · e^x)`. -/
  relUp : Q
  relLow : Q
  /-- An upper and a lower bound of `|z - e^x| / ulp(z)`. -/
  ulpUp : Q
  ulpLow : Q
  /-- Bounds of the signed error `(z - e^x) / ulp(z)`. -/
  signedLow : Q
  signedUp : Q
  /-- `hi - lo` in units of `ulp(z)`. -/
  widthUlp : Q
  /-- `|z - e^x| ≤ 6·u·e^x` confirmed, refuted (neither means undecided). -/
  within : Bool
  outside : Bool

/-- The proven relative bound of exp-f32, in units of `u`. -/
def provenU : Nat := 6

/-- The comparison of the result `z` (read as `zd`) for the input `x` with the enclosure
`[lo, hi]` of `e^x`. -/
def measureOf (x z : BitVec 32) (zd lo hi : D) : Measure :=
  let lq := lo.toQ
  let hq := hi.toQ
  let zq := zd.toQ
  let below := zq.sub lq
  let above := hq.sub zq
  let errUp := Q.max below.abs above.abs
  let distLo := Q.max Q.zero (Q.max (lq.sub zq) (zq.sub hq))
  let ulp := ulpOf z
  { x, z
    relUp := errUp.div (uQ.mul lq)
    relLow := distLo.div (uQ.mul hq)
    ulpUp := errUp.div ulp
    ulpLow := distLo.div ulp
    signedLow := (zq.sub hq).div ulp
    signedUp := below.div ulp
    widthUlp := (hq.sub lq).div ulp
    within := errUp.le ((uQ.mul lq).mul (Q.ofNat provenU))
    outside := ((uQ.mul hq).mul (Q.ofNat provenU)).lt distLo }

/-- Compare the result `z` for the input `x` with the reference; none if `x` or `z` is not a
finite value, `z` is not a positive normal value, or the reference has no enclosure with
`lo > 0`. -/
def measureWith (x z : BitVec 32) : Option Measure :=
  match decode x.toNat, decode z.toNat with
  | some xd, some zd =>
    match enclose xd with
    | some (lo, hi) =>
      if (z.toNat / 2 ^ 23 % 2 ^ 8 != 0) && decide (0 < zd.man) && Q.zero.lt lo.toQ then
        some (measureOf x z zd lo hi)
      else none
    | none => none
  | _, _ => none

/-- The binary32 program's result for the input `x` (`Evidentc.Ir.Exp.program_eval`). -/
def kernel (x : BitVec 32) : Option (BitVec 32) := Ir.Exp.value Binary32.rne x

/-- The largest `k ≤ 200` with `w · 2^k ≤ 1`, for `w ≥ 0`: the enclosure is narrower than
`2^-k` units in the last place. -/
def resolutionBits (w : Q) : Nat :=
  if w.num ≤ 0 then 200
  else Nat.min 200 (bitLen (w.den / w.num.toNat) - 1)

/-! ## Inputs -/

/-- The pseudo-random sequence (xorshift32). -/
def xorshift (s : BitVec 32) : BitVec 32 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 17)
  s ^^^ (s <<< 5)

/-- The bits of `87`, the largest magnitude of the domain `|x| ≤ 87` of the proven bound. -/
def bits87 : Nat := 0x42AE0000

/-- `|x| ≤ 87` for a finite `x`. -/
def inDomain (x : BitVec 32) : Bool := x.toNat % 2 ^ 31 ≤ bits87

/-- `n` pseudo-random inputs in the domain: every other one any bit pattern of magnitude up to
that of `87`, the others a magnitude between `1` and `87` (bits `0x3F800000` to `0x42AE0000`),
with a random sign. -/
def randomInputs : Nat → BitVec 32 → List (BitVec 32)
  | 0, _ => []
  | n + 1, s =>
    let a := xorshift s
    let r := (a >>> 1).toNat
    let mag := if n % 2 = 0 then r % (bits87 + 1) else 0x3F800000 + r % (bits87 - 0x3F800000 + 1)
    BitVec.ofNat 32 ((if a.toNat % 2 = 1 then 2 ^ 31 else 0) + mag) :: randomInputs n a

/-- `ln 2` to 40 digits, used only to choose sample inputs near the points where the program's
`k` or the binade of `e^x` changes (no claim depends on its accuracy). -/
def ln2Approx : Q := ⟨6931471805599453094172321214581765680755, 10 ^ 40⟩

/-- The largest positive finite bit pattern whose value is at most `q > 0`, by bisection
(`decode` is monotone on positive bit patterns). -/
def bitsBelow (q : Q) : Nat :=
  let rec go : Nat → Nat → Nat → Nat
    | 0, lo, _ => lo
    | fuel + 1, lo, hi =>
      if hi ≤ lo + 1 then lo
      else
        let mid := (lo + hi) / 2
        match decode mid with
        | some d => if d.toQ.le q then go fuel mid hi else go fuel lo mid
        | none => go fuel lo mid
  go 40 0 0x7F800000

/-- Five inputs around `±q`: the bit pattern at or below `q` and its two neighbours on each side,
with both signs, in the domain. -/
def around (q : Q) : List (BitVec 32) :=
  let b := bitsBelow q
  let mags := [b - 2, b - 1, b, b + 1, b + 2]
  (mags.flatMap fun m => [BitVec.ofNat 32 m, BitVec.ofNat 32 (2 ^ 31 + m)]).filter inDomain

/-- The boundary inputs:
* zeros, the smallest and largest subnormals, the smallest normal, `±1/2`, `±1`, `±2`, `±87`
  and the values below `87`, `±10`, and the inputs of exp-f32's special values in the domain;
* around `(n + 1/2)·ln 2` for `n = 0, …, 125`, where `t = x·log₂e + 127.5` crosses an integer and
  the program's `k` changes (`n = 0`: the end of the reduced interval);
* around `n·ln 2` for `n = 1, …, 125`, where `e^x` crosses a power of two and `ulp(z)`
  changes. -/
def boundaryInputs : List (BitVec 32) :=
  let fixed : List (BitVec 32) :=
    [0x00000000, 0x80000000, 0x00000001, 0x80000001, 0x007FFFFF, 0x807FFFFF, 0x00800000,
     0x80800000, 0x3F000000, 0xBF000000, 0x3F800000, 0xBF800000, 0x40000000, 0xC0000000,
     0x42AE0000, 0xC2AE0000, 0x42ADFFFF, 0xC2ADFFFF, 0x41200000, 0xC1200000, 0x3EB17218,
     0xBEB17218, 0x3F317218]
  let half : Q := ⟨1, 2⟩
  let kEdges := (List.range 126).flatMap fun n => around ((Q.ofNat n).add half |>.mul ln2Approx)
  let binades := (List.range 125).flatMap fun n => around ((Q.ofNat (n + 1)).mul ln2Approx)
  fixed ++ kEdges ++ binades

/-- The seed of the pseudo-random inputs. -/
def seed : BitVec 32 := 0x2545F491

/-- The number of pseudo-random inputs. -/
def randomCount : Nat := 100000

/-- The sweep: every input of the binade `[1, 2)`, the bit patterns `binadeStart` to
`binadeStart + binadeSize - 1`. -/
def binadeStart : Nat := 0x3F800000
def binadeSize : Nat := 2 ^ 23

end ReferenceRealization
