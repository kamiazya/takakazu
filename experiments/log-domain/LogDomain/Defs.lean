/-!
# A logarithmic number system: the model on integers

A value is zero, or a sign and an exponent `e`, an integer that denotes `±2^(e/64)`: base 2,
the exponent a signed fixed-point number with `fracBits = 6` fractional bits (`scale = 64`
steps per octave), bounded by `|e| ≤ eMax = 32767`, so that magnitudes range over
`[2^(-32767/64), 2^(32767/64)]`. Zero has no logarithm and is a separate case; there is no
infinity and no NaN. An operation whose exact exponent leaves the range reports it (`Res`):
`overflow` above `eMax`, `underflow` below `-eMax` (a non-zero result is never replaced by
zero), and `divByZero` for a division by zero.

Multiplication and division add and subtract exponents. Addition is the larger exponent plus a
table value: for `d` the difference of the exponents (in steps),

* equal signs: `e = max + addTable[d]`, with `addTable[d]` the integer nearest to
  `64 · log2(1 + 2^(-d/64))`;
* opposite signs: zero for `d = 0`, else `e = max - subTable[d]`, with `subTable[d]` the
  integer nearest to `-64 · log2(1 - 2^(-d/64))`;

and both tables are `0` from `d = tableLen - 1 = 483` on. That the tables hold those nearest
integers is proven in `LogDomain.Table` (integer certificates) and `LogDomain.Proof.Add`
(over ℝ).

This module depends on Lean core only.
-/

namespace LogDomain

/-- The number of fractional bits of the exponent. -/
def fracBits : Nat := 6

/-- The steps per octave, `2^fracBits`: an exponent `e` denotes `2^(e/scale)`. -/
def scale : Nat := 64

/-- The largest magnitude of an exponent. -/
def eMax : Int := 32767

/-- A value: zero, or `±2^(e/64)` (`neg` for the negative sign). -/
inductive Val where
  | zero
  | nz (neg : Bool) (e : Int)
  deriving DecidableEq, Repr

/-- The exponent of a non-zero value is in the range. -/
def Val.Valid : Val → Prop
  | .zero => True
  | .nz _ e => -eMax ≤ e ∧ e ≤ eMax

instance (v : Val) : Decidable v.Valid := by
  cases v <;> unfold Val.Valid <;> infer_instance

/-- The result of an operation: a value, or the exceptional case that it reports. -/
inductive Res where
  | ok (v : Val)
  | overflow
  | underflow
  | divByZero
  deriving DecidableEq, Repr

/-- The non-zero value of sign `neg` and exponent `e`, or the report that `e` is out of range. -/
def fit (neg : Bool) (e : Int) : Res :=
  if eMax < e then .overflow else if e < -eMax then .underflow else .ok (.nz neg e)

def neg : Val → Val
  | .zero => .zero
  | .nz s e => .nz (!s) e

def abs : Val → Val
  | .zero => .zero
  | .nz _ e => .nz false e

/-- The product: zero absorbs, the signs are combined by exclusive or, the exponents added. -/
def mul : Val → Val → Res
  | .zero, _ => .ok .zero
  | _, .zero => .ok .zero
  | .nz sa ea, .nz sb eb => fit (sa != sb) (ea + eb)

/-- The quotient: a zero divisor is reported, the exponents are subtracted. -/
def div : Val → Val → Res
  | _, .zero => .divByZero
  | .zero, _ => .ok .zero
  | .nz sa ea, .nz sb eb => fit (sa != sb) (ea - eb)

/-- The `n`-th power (`n` a natural number; `0^0 = 1`): the exponent multiplied by `n`. -/
def powNat : Val → Nat → Res
  | _, 0 => .ok (.nz false 0)
  | .zero, _ + 1 => .ok .zero
  | .nz s e, n + 1 => fit (s && (n + 1) % 2 == 1) (e * (n + 1 : Nat))

/-- The square root, where it is a value of the system: of zero, and of a positive value with
an even exponent. -/
def sqrt? : Val → Option Val
  | .zero => some .zero
  | .nz false e => if e % 2 = 0 then some (.nz false (e / 2)) else none
  | .nz true _ => none

/-- The length of the tables: both are `0` at `tableLen - 1` and are read as `0` beyond. -/
def tableLen : Nat := 484

/-- `addTable[d]` is the integer nearest to `64 · log2(1 + 2^(-d/64))`. -/
def addTable : List Nat := [
  64, 64, 63, 63, 62, 62, 61, 61, 60, 60, 59, 59, 58, 58, 57, 57, 56, 56, 55, 55, 55, 54,
  54, 53, 53, 52, 52, 51, 51, 51, 50, 50, 49, 49, 49, 48, 48, 47, 47, 47, 46, 46, 45, 45,
  45, 44, 44, 43, 43, 43, 42, 42, 42, 41, 41, 41, 40, 40, 39, 39, 39, 38, 38, 38, 37, 37,
  37, 36, 36, 36, 35, 35, 35, 35, 34, 34, 34, 33, 33, 33, 32, 32, 32, 32, 31, 31, 31, 30,
  30, 30, 30, 29, 29, 29, 28, 28, 28, 28, 27, 27, 27, 27, 26, 26, 26, 26, 25, 25, 25, 25,
  24, 24, 24, 24, 24, 23, 23, 23, 23, 22, 22, 22, 22, 22, 21, 21, 21, 21, 21, 20, 20, 20,
  20, 20, 19, 19, 19, 19, 19, 19, 18, 18, 18, 18, 18, 17, 17, 17, 17, 17, 17, 16, 16, 16,
  16, 16, 16, 15, 15, 15, 15, 15, 15, 15, 14, 14, 14, 14, 14, 14, 14, 13, 13, 13, 13, 13,
  13, 13, 13, 12, 12, 12, 12, 12, 12, 12, 12, 11, 11, 11, 11, 11, 11, 11, 11, 11, 10, 10,
  10, 10, 10, 10, 10, 10, 10, 10, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 8, 8, 8, 8,
  8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7,
  6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3,
  3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
  3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0]

/-- `subTable[d]`, for `d ≥ 1`, is the integer nearest to `-64 · log2(1 - 2^(-d/64))`;
`subTable[0]` is not read (the difference of equal magnitudes is zero). -/
def subTable : List Nat := [
  0, 418, 355, 318, 292, 272, 255, 242, 230, 219, 210, 202, 194, 187, 181, 175, 170, 165, 160, 155, 151, 147,
  143, 140, 136, 133, 130, 127, 124, 121, 118, 116, 113, 111, 109, 107, 104, 102, 100, 98, 97, 95, 93, 91,
  90, 88, 86, 85, 83, 82, 81, 79, 78, 76, 75, 74, 73, 72, 70, 69, 68, 67, 66, 65, 64, 63,
  62, 61, 60, 59, 58, 57, 57, 56, 55, 54, 53, 53, 52, 51, 50, 50, 49, 48, 48, 47, 46, 46,
  45, 44, 44, 43, 43, 42, 41, 41, 40, 40, 39, 39, 38, 38, 37, 37, 36, 36, 35, 35, 34, 34,
  33, 33, 33, 32, 32, 31, 31, 31, 30, 30, 29, 29, 29, 28, 28, 28, 27, 27, 27, 26, 26, 26,
  25, 25, 25, 24, 24, 24, 23, 23, 23, 23, 22, 22, 22, 22, 21, 21, 21, 21, 20, 20, 20, 20,
  19, 19, 19, 19, 18, 18, 18, 18, 18, 17, 17, 17, 17, 17, 16, 16, 16, 16, 16, 15, 15, 15,
  15, 15, 15, 14, 14, 14, 14, 14, 14, 13, 13, 13, 13, 13, 13, 12, 12, 12, 12, 12, 12, 12,
  12, 11, 11, 11, 11, 11, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 7, 7, 7, 7, 7,
  7, 7, 7, 7, 7, 7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3,
  3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
  3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0]

/-- The sum: the larger exponent plus `addTable[d]` for equal signs, minus `subTable[d]` for
opposite signs (`d` the difference of the exponents), with the sign of the operand of larger
magnitude; the sum of opposite values is zero. -/
def add : Val → Val → Res
  | .zero, b => .ok b
  | a, .zero => .ok a
  | .nz sa ea, .nz sb eb =>
    let d := (ea - eb).natAbs
    let s := if ea < eb then sb else sa
    let e := if ea < eb then eb else ea
    if sa = sb then fit s (e + (addTable.getD d 0 : Nat))
    else if d = 0 then .ok .zero
    else fit s (e - (subTable.getD d 0 : Nat))

def sub (a b : Val) : Res := add a (neg b)

/-- An operation on results: the first exceptional case is kept. -/
def Res.bind₂ (f : Val → Val → Res) : Res → Res → Res
  | .ok a, .ok b => f a b
  | .ok _, e => e
  | e, _ => e

/-- The product of a list of values from the left, starting from `1`. -/
def prod (xs : List Val) : Res := xs.foldl (fun acc x => Res.bind₂ mul acc (.ok x)) (.ok (.nz false 0))

/-- The sum of a list of values from the left, starting from zero. -/
def sum (xs : List Val) : Res := xs.foldl (fun acc x => Res.bind₂ add acc (.ok x)) (.ok .zero)

/-- The dot product: the sum from the left of the products of the pairs. -/
def dot (xs ys : List Val) : Res :=
  (xs.zip ys).foldl (fun acc p => Res.bind₂ add acc (mul p.1 p.2)) (.ok .zero)

/-! ## Conversion from a positive rational -/

/-- `e` is a nearest exponent of the positive rational `p / q`: `2^(e - 1/2) ≤ (p/q)^64 ≤
2^(e + 1/2)`, squared and with the denominators multiplied out,
`2^(2e - 1) · q^128 ≤ p^128 ≤ 2^(2e + 1) · q^128`. -/
def nearestExp (p q : Nat) (e : Int) : Bool :=
  let a := p ^ 128
  let b := q ^ 128
  (if 0 ≤ 2 * e - 1 then decide (2 ^ (2 * e - 1).toNat * b ≤ a) else decide (b ≤ 2 ^ (1 - 2 * e).toNat * a)) &&
    (if 0 ≤ 2 * e + 1 then decide (a ≤ 2 ^ (2 * e + 1).toNat * b) else decide (2 ^ (-(2 * e + 1)).toNat * a ≤ b))

/-- The value nearest (in the exponent) to the positive rational `p / q`, with the exceptional
cases of `fit`; `none` when `p` or `q` is zero, or when the candidate exponent, computed from
the bit lengths of `p^128` and `q^128`, fails the test `nearestExp` (not shown to be
impossible; no such input is known). -/
def encode (p q : Nat) : Option Res :=
  if p = 0 ∨ q = 0 then none else
    let a := p ^ 128
    let b := q ^ 128
    -- `l` is `⌊log2 (a / b)⌋`, and the nearest exponent is `⌈l / 2⌉`.
    let l : Int := if b ≤ a then (Nat.log2 (a / b) : Int) else -((Nat.log2 ((b - 1) / a) : Int) + 1)
    let e := (l + 1) / 2
    if nearestExp p q e then some (fit false e) else none

end LogDomain
