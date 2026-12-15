import Float32ModelBridge.Fma

/-!
# Agreement on samples: what the proofs do not cover

Division of two finite nonzero values, square root of a positive finite nonzero value, fused
multiply-add, the comparisons, the conversion to `u32` and the conversion of decimal literals
are compared here on finitely many inputs. Two kinds of check are used:

* `theorem ... := by decide +kernel`: the kernel evaluates both models on every listed input, so
  the statement is proven for those inputs (and no others), without `Lean.ofReduceBool`;
* `#guard`: the compiled and interpreted evaluator of `lake build` evaluates both models. This is a
  test on those inputs, not a proof: it trusts the compiler.

The inputs are `special`, 27 patterns chosen by hand, and `randomInputs`, 300 patterns from a
xorshift32 sequence with a fixed seed (a third with any bits, a third with an exponent near the
middle, a third subnormal or zero).
-/

namespace Float32ModelBridge

open Evidentc Evidentc.Binary32

/-- Hand-picked patterns: both zeros, the smallest and largest subnormals, the smallest normal,
`±1`, the successor of `1`, `3`, the largest finite values, both infinities, NaNs of both signs
with several payloads, `2^-24`, `2^24`, `2^24 - 1`, the nearest value to `1/3`, two subnormals
with one bit, `2^127 - ...`, `2^126` and `2^-125`. -/
def special : List (BitVec 32) := [0x00000000, 0x80000000, 0x00000001, 0x80000001, 0x007FFFFF,
    0x00800000, 0x3F800000, 0xBF800000, 0x3F800001, 0x40400000, 0x7F7FFFFF, 0xFF7FFFFF,
    0x7F800000, 0xFF800000, 0x7FC00000, 0x33800000, 0x4B800000, 0x4B7FFFFF, 0x3EAAAAAB,
    0x7F800001, 0xFFFFFFFF, 0x7FBFFFFF, 0x00400000, 0x80400000, 0x00FFFFFF, 0x7F000000, 0x01000000]

/-- One step of xorshift32. -/
def xorshift (s : BitVec 32) : BitVec 32 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 17)
  s ^^^ (s <<< 5)

/-- `n` patterns from the xorshift32 sequence after `seed`: any bits, an exponent near the
middle, or a subnormal (or zero), in turn. -/
def randomFrom : Nat → BitVec 32 → List (BitVec 32)
  | 0, _ => []
  | n + 1, s =>
    let t := xorshift s
    let v := if n % 3 = 0 then t
      else if n % 3 = 1 then (t &&& 0x80FFFFFF) ||| 0x3C000000
      else t &&& 0x807FFFFF
    v :: randomFrom n t

def randomInputs : List (BitVec 32) := randomFrom 300 0x9E3779B9

def inputs : List (BitVec 32) := special ++ randomInputs

#guard special.length = 27
#guard randomInputs.length = 300
#guard inputs.length = 327

/-! ## Division and square root -/

/-- Division agrees bit for bit on every ordered pair of `special`, 729 pairs. -/
theorem div_special : special.all (fun x => special.all fun y =>
    bits (toModel x / toModel y) == Binary32.div x y) = true := by
  decide +kernel

/-- 48 patterns of `randomFrom 48 0x13579BDF`, written out, so that the kernel need not run
xorshift32 (`randomLiteral_eq`). -/
def randomLiteral : List (BitVec 32) := [0x802d72e9, 0x3cfe9531, 0x0c40153d, 0x8011fb8e, 0x3c69eafe,
  0xfaf48845, 0x007faadb, 0xbcb3f369, 0xc00f5e46, 0x0036ff05, 0x3c1534ae, 0xa095312e, 0x802ebcb6,
  0xbc379a6a, 0x7c20a937, 0x0049cb34, 0x3c411f03, 0x928ad633, 0x805690b5, 0x3cc713f5, 0xbe871209,
  0x8005912a, 0xbc3dad7a, 0xf5cf38d3, 0x007f6699, 0x3c2e8d2f, 0xf1e8b02a, 0x005df85c, 0x3c937417,
  0x4325377f, 0x001e16da, 0x3ce626f8, 0xd5149364, 0x807e2bd8, 0xbca6b61a, 0x77da8ea8, 0x807c284f,
  0x3c4adf95, 0x90b1c569, 0x800a9d87, 0xbc7a32da, 0x9d04e70a, 0x005158f8, 0xbc84283f, 0x0aff4abe,
  0x8037962a, 0xbc2e6673, 0xfae2b563]

#guard randomLiteral = randomFrom 48 0x13579BDF

/-- Division agrees bit for bit on every ordered pair of the first 24 of `randomLiteral`, 576
pairs. -/
theorem div_randomLiteral : (randomLiteral.take 24).all (fun x => (randomLiteral.take 24).all fun y =>
    bits (toModel x / toModel y) == Binary32.div x y) = true := by
  decide +kernel

/-- Square root agrees bit for bit on `special` and `randomLiteral`, and on the absolute values of
`randomLiteral`, 123 inputs. -/
theorem sqrt_samples : (special ++ randomLiteral ++ randomLiteral.map (· &&& 0x7FFFFFFF)).all
    (fun x => bits (toModel x).sqrt == Binary32.sqrt x) = true := by
  decide +kernel

-- Division on every ordered pair of the 327 inputs, 106,929 pairs (a test, not a proof).
#guard inputs.all fun x => inputs.all fun y => bits (toModel x / toModel y) == Binary32.div x y

-- Square root on 20,000 further patterns with the sign bit cleared (`randomFrom 20000 0x2545F491`:
-- a third with any exponent, a third with an exponent near the middle, a third subnormal or zero)
-- (a test, not a proof).
#guard (randomFrom 20000 0x2545F491).all fun x =>
  let p := x &&& 0x7FFFFFFF
  bits (toModel p).sqrt == Binary32.sqrt p

/-! ## Fused multiply-add, against `fmaRef` -/

-- Every triple of `special`, 19,683 triples (a test, not a proof).
#guard special.all fun x => special.all fun y => special.all fun z =>
  bits (Float32.Model.fma (toModel x) (toModel y) (toModel z)) == fmaRef x y z

-- The conversion to `u32` on the 327 inputs (a test, not a proof).
#guard inputs.all fun x => match Binary32.toU32 x with
  | some w => w.toNat == (toModel x).toUInt32.toNat
  | none => true

-- Every triple of the first 40 random inputs, 64,000 triples (a test, not a proof).
#guard (randomInputs.take 40).all fun x => (randomInputs.take 40).all fun y =>
  (randomInputs.take 40).all fun z =>
    bits (Float32.Model.fma (toModel x) (toModel y) (toModel z)) == fmaRef x y z

/-- Fused multiply-add on the triples `(x, y, z)` with `x` the successor of `1` and `y`, `z` in
`special`, 729 triples, proven by the kernel. -/
theorem fma_special_slice : special.all (fun y => special.all fun z =>
    bits (Float32.Model.fma (toModel 0x3F800001) (toModel y) (toModel z)) ==
      fmaRef 0x3F800001 y z) = true := by
  decide +kernel

/-! ## Comparisons -/

/-- `<` and `≤` agree on every ordered pair of `special`, 729 pairs. -/
theorem lt_le_special : special.all (fun x => special.all fun y =>
    (toModel x).lt (toModel y) == Binary32.lt x y &&
      (toModel x).le (toModel y) == Binary32.le x y) = true := by
  decide +kernel

-- On every ordered pair of the 327 inputs (a test, not a proof).
#guard inputs.all fun x => inputs.all fun y =>
  (toModel x).lt (toModel y) == Binary32.lt x y && (toModel x).le (toModel y) == Binary32.le x y

/-! ## Conversions -/

/-- Where the repository's conversion to `u32` has a value (a finite value below `2^32`), core's
saturating `toUInt32` has the same value, on `special` and `randomLiteral`. -/
theorem toU32_samples : (special ++ randomLiteral).all (fun x => match Binary32.toU32 x with
    | some w => w.toNat == (toModel x).toUInt32.toNat
    | none => true) = true := by
  decide +kernel

-- Decimal literals `m / 10^e` against core's `ofScientific m (-e)` at the boundaries of the
-- format: `0.1`, `0.3`, `1e-45`, `1.4e-45` and `7e-46` (around the smallest subnormal and half of
-- it), `7.01e-46`, the largest finite value, the midpoint above it (a tie, which rounds to `+∞`)
-- and the value just below that midpoint, `1`, `2^24 + 1` and `2^24 + 3` (ties to even), `1e38`
-- and `123456.789` (a test, not a proof: the kernel's evaluation of `ofScientific` went over the
-- bound of 3 GiB of memory even on one input).
#guard [(1, 1), (3, 1), (1, 45), (14, 46), (7, 46), (701, 48), (1401298464324817, 60),
    (340282346638528859811704183484516925440, 0), (340282356779733661637539395458142568448, 0),
    (340282356779733661637539395458142568447, 0), (1, 0), (16777217, 0), (16777219, 0),
    (100000000000000000000000000000000000000, 0), (123456789, 3)].all fun (m, e) =>
  bits (Float32.Model.ofScientific m (-((e : Nat) : Int))) == Binary32.ofDecimal m e

-- A grid of 3,000 mantissas and eight scales `10^-e` (a test, not a proof).
#guard (List.range 3000).all fun i => [0, 1, 5, 20, 38, 45, 46, 50].all fun (e : Nat) =>
  let m := i * 7919 + i * i * 104729
  bits (Float32.Model.ofScientific m (-(e : Int))) == Binary32.ofDecimal m e

end Float32ModelBridge
