/-!
# Certified enclosures of `e^x` with exact arithmetic

A reference realization of the exponential function, independent of any fixed-precision
lowering: for a dyadic number `x = man · 2^exp` (every finite binary32 value is one,
`decode`), `enclose x` returns two dyadic numbers `lo` and `hi` with `lo ≤ e^x ≤ hi`
(`ReferenceRealization.enclose_sound`, proven over ℝ against mathlib's `Real.exp` in
`ReferenceRealization/Proof/Enclosure.lean`).

The method uses no floating-point arithmetic, no constant such as `ln 2` and no rounding but
the directed roundings below, each toward the side that keeps the enclosure:

1. **Scaling.** `y = x / 2^m`, exactly (`scaleDown`), with `m` chosen so that `|y| ≤ 2^-8`
   (`reduceSteps`); any `m` with `|y| ≤ 1` is sound.
2. **Series.** The Taylor sum `S = Σ_{i<n} y^i / i!` in exact rational arithmetic (`Q`,
   numerator and denominator, not reduced), and the remainder bound
   `R = |y|^n · (n + 1) / (n! · n)` of `Real.exp_bound`, also exact: `S - R ≤ e^y ≤ S + R`.
3. **Rounding.** `S - R` rounded down and `S + R` rounded up to a multiple of `2^-p`
   (`Q.down`, `Q.up`), the lower end raised to `0` if it is negative (`e^y > 0`).
4. **Squaring.** `m` times: `lo := lo²` rounded down and `hi := hi²` rounded up to `p`
   significant bits (`D.down`, `D.up`). Squaring is monotone on nonnegative numbers and
   `(e^z)² = e^(2z)`, so after `m` squarings `lo ≤ e^(2^m · y) = e^x ≤ hi`.

`expEncloseWith` takes the remainder bound as a parameter, so that a negative control can
replace it (`ReferenceRealization/Proof/Controls.lean`); `expEnclose` uses `remainder`.

Every recursion is structural (on a step count or a fuel), so that the kernel can evaluate the
functions on concrete inputs (`decide +kernel`) and the compiler can run them.

This module depends on Lean core only.
-/

namespace ReferenceRealization

/-- A rational number `num / den`, not reduced. Every value computed here has a positive
denominator. -/
structure Q where
  num : Int
  den : Nat
deriving Repr, DecidableEq

namespace Q

def one : Q := ⟨1, 1⟩
def zero : Q := ⟨0, 1⟩
def add (a b : Q) : Q := ⟨a.num * b.den + b.num * a.den, a.den * b.den⟩
def neg (a : Q) : Q := ⟨-a.num, a.den⟩
def sub (a b : Q) : Q := add a (neg b)
def mul (a b : Q) : Q := ⟨a.num * b.num, a.den * b.den⟩
/-- `a / n`. -/
def divNat (a : Q) (n : Nat) : Q := ⟨a.num, a.den * n⟩
def abs (a : Q) : Q := ⟨a.num.natAbs, a.den⟩
def pow (a : Q) : Nat → Q
  | 0 => one
  | n + 1 => mul (pow a n) a
/-- `a ≤ b`, for positive denominators. -/
def le (a b : Q) : Bool := decide (a.num * b.den ≤ b.num * a.den)
/-- `a < b`, for positive denominators. -/
def lt (a b : Q) : Bool := decide (a.num * b.den < b.num * a.den)

end Q

/-- `n!`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- The partial sum `Σ_{i<n} y^i / i!` and the next term `y^n / n!`. -/
def taylorTerms (y : Q) : Nat → Q × Q
  | 0 => (Q.zero, Q.one)
  | n + 1 =>
    let st := taylorTerms y n
    (st.1.add st.2, (st.2.mul y).divNat (n + 1))

/-- The Taylor sum `Σ_{i<n} y^i / i!` of `e^y`. -/
def taylor (y : Q) (n : Nat) : Q := (taylorTerms y n).1

/-- `|y|^n · (n + 1) / (n! · n)`: the bound on `|e^y - Σ_{i<n} y^i / i!|` of mathlib's
`Real.exp_bound`, for `|y| ≤ 1` and `0 < n`. -/
def remainder (y : Q) (n : Nat) : Q :=
  ((y.abs.pow n).mul ⟨(n + 1 : Nat), 1⟩).divNat (fact n * n)

/-- A dyadic number `man · 2^exp`. -/
structure D where
  man : Int
  exp : Int
deriving Repr, DecidableEq

/-- `⌊a / d⌋` (`Int.ediv` rounds toward `-∞` for a positive divisor). -/
def floorDiv (a : Int) (d : Nat) : Int := a / (d : Int)

/-- `⌈a / d⌉`. -/
def ceilDiv (a : Int) (d : Nat) : Int := -((-a) / (d : Int))

/-- The number of bits of `n < 2^32` (`0` for `0`), by recursion on a fuel. -/
def bitLenSmall : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n = 0 then 0 else bitLenSmall fuel (n / 2) + 1

/-- The number of bits of `n`, 32 at a time while `n ≥ 2^32`, by recursion on a fuel: exact
for `n < 2^(32 · 4096)`, and smaller above (no result here depends on it being exact). -/
def bitLenAux : Nat → Nat → Nat
  | 0, n => bitLenSmall 33 n
  | fuel + 1, n => if n < 2 ^ 32 then bitLenSmall 33 n else bitLenAux fuel (n / 2 ^ 32) + 32

def bitLen (n : Nat) : Nat := bitLenAux 4096 n

namespace D

/-- The dyadic number as a rational number. -/
def toQ (d : D) : Q :=
  match d.exp with
  | .ofNat k => ⟨d.man * 2 ^ k, 1⟩
  | .negSucc k => ⟨d.man, 2 ^ (k + 1)⟩

def sq (d : D) : D := ⟨d.man * d.man, 2 * d.exp⟩

/-- How far to shift `d` right to keep `p` significant bits. -/
def shiftFor (d : D) (p : Nat) : Nat := bitLen d.man.natAbs - p

/-- `d` rounded down to `p` significant bits. -/
def down (d : D) (p : Nat) : D :=
  let s := shiftFor d p
  ⟨floorDiv d.man (2 ^ s), d.exp + s⟩

/-- `d` rounded up to `p` significant bits. -/
def up (d : D) (p : Nat) : D :=
  let s := shiftFor d p
  ⟨ceilDiv d.man (2 ^ s), d.exp + s⟩

end D

/-- `q` rounded down to a multiple of `2^-p`. -/
def Q.down (q : Q) (p : Nat) : D := ⟨floorDiv (q.num * 2 ^ p) q.den, -(p : Int)⟩

/-- `q` rounded up to a multiple of `2^-p`. -/
def Q.up (q : Q) (p : Nat) : D := ⟨ceilDiv (q.num * 2 ^ p) q.den, -(p : Int)⟩

/-- `x / 2^m`, exactly. -/
def scaleDown (x : D) (m : Nat) : D := ⟨x.man, x.exp - m⟩

/-- `k` squarings of the enclosure `[lo, hi]` of a positive number, each end rounded outward to
`p` significant bits. -/
def squares (p : Nat) : Nat → D → D → D × D
  | 0, lo, hi => (lo, hi)
  | k + 1, lo, hi => squares p k (lo.sq.down p) (hi.sq.up p)

/-- The enclosure of `e^x` with `m` squarings, `n` terms of the series, `p` bits, and the
remainder bound `rem`; none unless `|x / 2^m| ≤ 1` and `0 < n`. -/
def expEncloseWith (rem : Q → Nat → Q) (x : D) (m n p : Nat) : Option (D × D) :=
  let y := (scaleDown x m).toQ
  if y.abs.le Q.one && decide (0 < n) then
    let s := taylor y n
    let r := rem y n
    let lo := (s.sub r).down p
    let lo : D := if lo.man < 0 then ⟨0, 0⟩ else lo
    some (squares p m lo ((s.add r).up p))
  else none

/-- The enclosure of `e^x` with mathlib's remainder bound. -/
def expEnclose (x : D) (m n p : Nat) : Option (D × D) := expEncloseWith remainder x m n p

/-- The number of squarings that brings `x` below `2^-8` in magnitude: `|x| < 2^(bits + exp)`,
so `|x / 2^m| < 2^-8` for `m = bits + exp + 8` (or `0`). -/
def reduceSteps (x : D) : Nat := ((bitLen x.man.natAbs : Int) + x.exp + 8).toNat

/-- The number of terms of the series: the remainder is below `2^-125` relative for
`|y| ≤ 2^-8`. -/
def terms : Nat := 12

/-- The precision of the rounded ends, in bits. -/
def precision : Nat := 128

/-- The enclosure of `e^x` used as the reference. -/
def enclose (x : D) : Option (D × D) := expEnclose x (reduceSteps x) terms precision

/-! ## Binary32 bit patterns read as dyadic numbers (IEEE 754 § 3.4) -/

/-- The value of a binary32 bit pattern `bits < 2^32`: none for an infinity or a NaN (biased
exponent `255`), `±T · 2^-149` for a zero or subnormal (biased exponent `0`, trailing
significand `T`), `±(2^23 + T) · 2^(E - 150)` for a normal value with biased exponent `E`.
Written from the standard, without Evidentc. -/
def decode (bits : Nat) : Option D :=
  let e : Nat := bits / 2 ^ 23 % 2 ^ 8
  let t : Nat := bits % 2 ^ 23
  let mag : Nat := if e = 0 then t else 2 ^ 23 + t
  let ex : Int := if e = 0 then -149 else (e : Int) - 150
  if e = 255 then none
  else some ⟨if 2 ^ 31 ≤ bits then -(mag : Int) else mag, ex⟩

end ReferenceRealization
