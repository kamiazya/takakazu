/-!
# Binary floating-point formats: values, rounding and encoding for every format

A `Format` is a precision `prec`, an exponent range `emin`, `emax` and an exponent field width
`ebits`; the radix is 2. `binary16`, `binary32` and `binary64` (IEEE 754-2019 § 3.6) are three
instances, and every definition and theorem of this package is stated once, for an arbitrary
format.

A finite value is a sign, an integer significand `m` and an exponent `e`, as in IEEE 754 § 3.3
and in Flocq's `Float` record: its magnitude is `m * 2^e` units, where one unit is the smallest
positive value of the format, `2^(emin - prec + 1)` (`Format.qmin`; `2^-149` for binary32). The
exponent `e` counts from that smallest quantum, so `e = 0` for subnormals and for the smallest
binade, and magnitudes are natural numbers of units. The exponent range enters twice: the
number of binades (`Format.span = emax - emin`) bounds `e`, and `emin` fixes what a unit is
worth (`Format.unitNum`, `Format.unitDen`), which the product, the quotient and every
comparison between formats depend on.

`round` rounds a nonnegative rational `p / q` units, with a sign, in one of four rounding
directions (IEEE 754 § 4.3). `decode` and `encode` are the interchange encoding of § 3.4 on
bit patterns given as natural numbers below `2^width`.

This module depends on Lean core only. No search of Lean core, Batteries or mathlib was made
anew for it: the header of the shared library's `Evidentc/Target/Binary32.lean` records one
(Lean's `Float` and `Float32` are opaque, Batteries has no rounding model, and the operations
of mathlib's `Mathlib/Data/FP/Basic.lean` are `unsafe` and have no encoding), and this module
relies on that record. The names `prec`, `emin` and `emax` are those of IEEE 754.
-/

namespace BinaryFormat

/-- A binary interchange-style format: `prec` significand bits (the implicit leading bit
included), exponents `emin ≤ e ≤ emax` of normal values `1.f * 2^e`, and an exponent field of
`ebits` bits. -/
structure Format where
  prec : Nat
  emin : Int
  emax : Int
  ebits : Nat
  deriving DecidableEq, Repr

namespace Format

/-- The number of binades above the smallest: `emax - emin`. -/
def span (F : Format) : Nat := (F.emax - F.emin).toNat

/-- The exponent of the smallest positive value, `2^qmin`: one unit. -/
def qmin (F : Format) : Int := F.emin - F.prec + 1

/-- One unit is `unitNum / unitDen`: `2^qmin` as a fraction of natural numbers. -/
def unitNum (F : Format) : Nat := 2 ^ F.qmin.toNat

/-- See `unitNum`. -/
def unitDen (F : Format) : Nat := 2 ^ (-F.qmin).toNat

/-- The storage width: a sign bit, `ebits` exponent bits and `prec - 1` significand bits. -/
def width (F : Format) : Nat := F.ebits + F.prec

/-- The format has an encoding: at least two significand bits (one stored bit, which tells a
NaN from an infinity), and the exponent field holds every binade, `0` for subnormals and all
ones for infinities and NaNs: `emax - emin + 3 = 2^ebits`. Since `span` is `0` when
`emax ≤ emin` and `3` is not a power of two, this forces `emin < emax`, which is therefore not
a separate condition. -/
def Valid (F : Format) : Prop := 2 ≤ F.prec ∧ F.span + 3 = 2 ^ F.ebits

instance (F : Format) : Decidable F.Valid := by unfold Valid; infer_instance

end Format

/-- IEEE 754 binary16. -/
def binary16 : Format := ⟨11, -14, 15, 5⟩
/-- IEEE 754 binary32. -/
def binary32 : Format := ⟨24, -126, 127, 8⟩
/-- IEEE 754 binary64. -/
def binary64 : Format := ⟨53, -1022, 1023, 11⟩

/-! ## Values -/

/-- A value of a format: a NaN (one, without sign or payload), an infinity, or a finite value
of magnitude `m * 2^e` units with a sign (so there are two zeros). -/
inductive Val where
  | nan
  | inf (neg : Bool)
  | fin (neg : Bool) (m e : Nat)
  deriving DecidableEq, Repr

namespace Val

/-- The magnitude of a finite value in units; `0` for the others. -/
def units : Val → Nat
  | fin _ m e => m * 2 ^ e
  | _ => 0

/-- The negation: the sign flipped; a NaN stays a NaN. -/
def neg : Val → Val
  | nan => nan
  | inf s => inf !s
  | fin s m e => fin (!s) m e

def isNaN : Val → Bool
  | nan => true
  | _ => false

end Val

/-- The representation of a value in the format `F` (IEEE 754 § 3.3): the significand has at
most `prec` bits, the exponent is in range, and the significand is normalised unless the
exponent is the smallest. Every finite value of the format has exactly one such
representation. -/
def Canonical (F : Format) : Val → Prop
  | .fin _ m e => m < 2 ^ F.prec ∧ e ≤ F.span ∧ (e = 0 ∨ 2 ^ (F.prec - 1) ≤ m)
  | _ => True

/-! ## Base-2 logarithm -/

/-- `Nat.log2 n` for `n ≤ fuel`, by structural recursion on `fuel`. -/
def ilog2Aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n ≥ 2 then ilog2Aux fuel (n / 2) + 1 else 0

theorem ilog2Aux_eq : ∀ fuel n, n ≤ fuel → ilog2Aux fuel n = n.log2
  | 0, n, h => by rw [Nat.le_zero.1 h, Nat.log2_zero]; rfl
  | fuel + 1, n, h => by
    rw [ilog2Aux, Nat.log2_def]
    by_cases h2 : 2 ≤ n
    · rw [ite_eq_left (show n ≥ 2 from h2), ite_eq_left h2, ilog2Aux_eq fuel (n / 2) (by omega)]
    · rw [ite_eq_right (show ¬n ≥ 2 from h2), ite_eq_right h2]

/-- `⌊log2 n⌋` (`0` for `n = 0`), defined by structural recursion so that the kernel evaluates
it and concrete statements are decided by `decide +kernel`. It is `Nat.log2` (`ilog2_eq`); the
same construction, for the same reason, is `Evidentc.Binary32.log2` of the shared library,
which this module does not import. -/
def ilog2 (n : Nat) : Nat := ilog2Aux n n

theorem ilog2_eq (n : Nat) : ilog2 n = n.log2 := ilog2Aux_eq n n (Nat.le_refl n)

@[csimp] theorem ilog2_eq_nat_log2 : @ilog2 = @Nat.log2 := funext ilog2_eq

/-! ## Rounding -/

/-- A rounding direction (IEEE 754 § 4.3): roundTiesToEven, roundTowardZero,
roundTowardNegative, roundTowardPositive. -/
inductive Mode where
  | nearestEven
  | towardZero
  | towardNegative
  | towardPositive
  deriving DecidableEq, Repr

namespace Mode

/-- Whether a magnitude with quotient `m₀` and remainder `r` of a division by `d` rounds to
`m₀ + 1`, for a value of sign `neg`. -/
def up (mode : Mode) (neg : Bool) (m₀ r d : Nat) : Bool :=
  match mode with
  | nearestEven => decide (d < 2 * r ∨ (2 * r = d ∧ m₀ % 2 = 1))
  | towardZero => false
  | towardNegative => neg && r != 0
  | towardPositive => !neg && r != 0

/-- Whether an overflow gives an infinity (IEEE 754 § 7.4); otherwise it gives the largest
finite value. -/
def overflowInf (mode : Mode) (neg : Bool) : Bool :=
  match mode with
  | nearestEven => true
  | towardZero => false
  | towardNegative => neg
  | towardPositive => !neg

/-- The direction that rounds `-x` as this one rounds `x`. -/
def opp : Mode → Mode
  | towardNegative => towardPositive
  | towardPositive => towardNegative
  | m => m

end Mode

/-- The exponent `s` of the spacing `2^s` units of the format's values near `p / q` units, were
the exponent unbounded above: `0` below `2^prec` units (the subnormals and the smallest binade
share the spacing of one unit), else `⌊log2 ⌊p / q⌋⌋ - (prec - 1)`. -/
def ulpExp (F : Format) (p q : Nat) : Nat := ilog2 (p / q) - (F.prec - 1)

/-- The significand of `p / q` units rounded to a multiple of `2^(ulpExp F p q)` units: at most
`2^prec`. -/
def roundSig (F : Format) (mode : Mode) (neg : Bool) (p q : Nat) : Nat :=
  let d := q * 2 ^ ulpExp F p q
  if mode.up neg (p / d) (p % d) d then p / d + 1 else p / d

/-- `p / q` units rounded with an unbounded exponent, in units (IEEE 754 § 7.4 states overflow
in terms of this value). -/
def roundUnits (F : Format) (mode : Mode) (neg : Bool) (p q : Nat) : Nat :=
  roundSig F mode neg p q * 2 ^ ulpExp F p q

/-- The result of an overflow. -/
def overflow (F : Format) (mode : Mode) (neg : Bool) : Val :=
  if mode.overflowInf neg then .inf neg else .fin neg (2 ^ F.prec - 1) F.span

/-- The value of the format `F` that `±p / q` units (`q > 0`; `neg` is the sign) rounds to in
the direction `mode`: the significand is rounded at the spacing of the binade of `p / q`, a
significand of `2^prec` is renormalised into the next binade, and an exponent above the range
is an overflow. A zero result keeps the sign `neg`. -/
def round (F : Format) (mode : Mode) (neg : Bool) (p q : Nat) : Val :=
  let s := ulpExp F p q
  let m := roundSig F mode neg p q
  let e := if m = 2 ^ F.prec then s + 1 else s
  if F.span < e then overflow F mode neg
  else .fin neg (if m = 2 ^ F.prec then 2 ^ (F.prec - 1) else m) e

/-- The rational number `±P / Q` (not in units) rounded to the format. -/
def roundRat (F : Format) (mode : Mode) (neg : Bool) (P Q : Nat) : Val :=
  round F mode neg (P * F.unitDen) (Q * F.unitNum)

/-! ## Encoding (IEEE 754 § 3.4) -/

/-- The bit pattern with sign `s`, biased exponent field `E` and trailing significand field
`T`. -/
def pack (F : Format) (s : Bool) (E T : Nat) : Nat :=
  T + 2 ^ (F.prec - 1) * (E + 2 ^ F.ebits * s.toNat)

/-- The trailing significand field: the low `prec - 1` bits. -/
def fracField (F : Format) (x : Nat) : Nat := x % 2 ^ (F.prec - 1)

/-- The biased exponent field: the next `ebits` bits. -/
def expField (F : Format) (x : Nat) : Nat := x / 2 ^ (F.prec - 1) % 2 ^ F.ebits

/-- The sign bit. -/
def signField (F : Format) (x : Nat) : Bool := x / 2 ^ (F.prec - 1) / 2 ^ F.ebits % 2 == 1

/-- The value of a bit pattern: exponent field all ones is an infinity (zero significand field)
or a NaN; exponent field `0` is a zero or a subnormal, `T` units; otherwise the value is
`(2^(prec-1) + T) * 2^(E - 1)` units. Every NaN pattern decodes to the one `Val.nan`. -/
def decode (F : Format) (x : Nat) : Val :=
  let E := expField F x
  let T := fracField F x
  let s := signField F x
  if E = 2 ^ F.ebits - 1 then (if T = 0 then .inf s else .nan)
  else if E = 0 then .fin s T 0
  else .fin s (2 ^ (F.prec - 1) + T) (E - 1)

/-- The bit pattern of a value (of a canonical one, for a finite value). A NaN is the quiet NaN
with a positive sign and an otherwise zero payload. -/
def encode (F : Format) : Val → Nat
  | .nan => pack F false (2 ^ F.ebits - 1) (2 ^ (F.prec - 2))
  | .inf s => pack F s (2 ^ F.ebits - 1) 0
  | .fin s m e =>
    if m < 2 ^ (F.prec - 1) then pack F s 0 m else pack F s (e + 1) (m - 2 ^ (F.prec - 1))

end BinaryFormat
