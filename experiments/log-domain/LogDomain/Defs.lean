/-!
# A logarithmic number system: the model on integers

A value is zero, or a sign and an exponent `e`, an integer that denotes `±2^(e/64)`: base 2,
the exponent a signed fixed-point number with 6 fractional bits (64 steps per octave),
bounded by `|e| ≤ eMax = 32767`, so that magnitudes range over
`[2^(-32767/64), 2^(32767/64)]`. Zero has no logarithm and is a separate case; there is no
infinity and no NaN. An operation whose exact exponent leaves the range reports it (`Res`):
`overflow` above `eMax`, `underflow` below `-eMax` (a non-zero result is never replaced by
zero), and `divByZero` for a division by zero.

Multiplication and division add and subtract exponents. Addition is the larger exponent plus a
table value: for `d` the difference of the exponents (in steps),

* equal signs: `e = max + addTable[d]`, with `addTable[d]` meant as the integer nearest to
  `64 · log2(1 + 2^(-d/64))`;
* opposite signs: zero for `d = 0`, else `e = max - subTable[d]`, with `subTable[d]` meant as the
  integer nearest to `-64 · log2(1 - 2^(-d/64))`;

and both tables are `0` from `d = tableLen - 1 = 483` on. What is proven of the
tables is a pair of inequalities between powers of `2^(1/64)` for every entry
(`LogDomain.Table`, integer certificates, and `LogDomain.Proof`, over ℝ), which read in
logarithms say that the entries are those nearest integers; that reading is not stated in
Lean.

Searched before writing (AGENTS.md): Lean core v4.19.0 and mathlib v4.19.0 have no logarithmic
number system (searched for `LNS`, `logarithmic number`, `Gaussian logarithm`); mathlib has
`Real.rpow`, which `LogDomain.Proof` uses for what a value denotes. The other
experiments of this repository and evidentc have no log-domain representation either (searched
for `log-domain`, `logarithmic`, `LNS`, `log2`; the only matches are `Nat.log2` in the binary32
conversions). The model below is therefore written here.

This module depends on Lean core only.
-/

namespace LogDomain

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

/-- The negation: the sign flipped; exact, and never exceptional. -/
def neg : Val → Val
  | .zero => .zero
  | .nz s e => .nz (!s) e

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

/-- The length of the tables: both are `0` at `tableLen - 1` and are read as `0` beyond. -/
def tableLen : Nat := 484

/-- `addTable[d]` is meant as the integer nearest to `64 · log2(1 + 2^(-d/64))`; what is proven
of it is `LogDomain.add_cert`. -/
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

/-- `subTable[d]`, for `d ≥ 1`, is meant as the integer nearest to
`-64 · log2(1 - 2^(-d/64))` (what is proven of it is `LogDomain.sub_cert`);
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
def prod (xs : List Val) : Res :=
  xs.foldl (fun acc x => Res.bind₂ mul acc (.ok x)) (.ok (.nz false 0))

/-- The sum of a list of values from the left, starting from zero. -/
def sum (xs : List Val) : Res := xs.foldl (fun acc x => Res.bind₂ add acc (.ok x)) (.ok .zero)

/-! ## Conversion from a positive rational -/

/-- `e` is a nearest exponent of the positive rational `p / q`: `2^(e - 1/2) ≤ (p/q)^64 ≤
2^(e + 1/2)`, squared and with the denominators multiplied out,
`2^(2e - 1) · q^128 ≤ p^128 ≤ 2^(2e + 1) · q^128`. -/
def nearestExp (p q : Nat) (e : Int) : Bool :=
  let a := p ^ 128
  let b := q ^ 128
  (if 0 ≤ 2 * e - 1 then decide (2 ^ (2 * e - 1).toNat * b ≤ a)
    else decide (b ≤ 2 ^ (-(2 * e - 1)).toNat * a)) &&
  (if 0 ≤ 2 * e + 1 then decide (a ≤ 2 ^ (2 * e + 1).toNat * b)
    else decide (2 ^ (-(2 * e + 1)).toNat * a ≤ b))

/-- The candidate exponent of `p / q`, from the bit lengths: with `l = ⌊log2 ((p/q)^128)⌋`,
the nearest exponent is `⌈l / 2⌉`. -/
def encodeExp (p q : Nat) : Int :=
  let a := p ^ 128
  let b := q ^ 128
  let l : Int := if b ≤ a then (Nat.log2 (a / b) : Int) else -((Nat.log2 ((b - 1) / a) : Int) + 1)
  (l + 1) / 2

/-- The value nearest (in the exponent) to the positive rational `p / q`, with the exceptional
cases of `fit`; `none` when `p` or `q` is zero, or when the candidate exponent `encodeExp`
fails the test `nearestExp` (not shown to be impossible; no such input is known). Every result
has passed the test (`encode_spec`). -/
def encode (p q : Nat) : Option Res :=
  if p = 0 ∨ q = 0 then none
  else if nearestExp p q (encodeExp p q) then some (fit false (encodeExp p q)) else none

/-- A result of `encode` is the report of an exponent that passed the test `nearestExp`. -/
theorem encode_spec {p q : Nat} {r : Res} (h : encode p q = some r) :
    0 < p ∧ 0 < q ∧ ∃ e, nearestExp p q e = true ∧ r = fit false e := by
  unfold encode at h
  by_cases hpq : p = 0 ∨ q = 0
  · rw [if_pos hpq] at h; exact absurd h (by simp)
  · rw [if_neg hpq] at h
    by_cases hn : nearestExp p q (encodeExp p q) = true
    · rw [if_pos hn] at h
      exact ⟨by omega, by omega, _, hn, (Option.some.inj h).symm⟩
    · rw [if_neg hn] at h; exact absurd h (by simp)

/-! ## The exceptional cases -/

/-- A value that `fit` returns is the value of the exponent, which is in the range. -/
theorem fit_ok {s : Bool} {e : Int} {c : Val} (h : fit s e = .ok c) :
    c = .nz s e ∧ -eMax ≤ e ∧ e ≤ eMax := by
  unfold fit at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · exact absurd h (by simp)
    · exact ⟨(Res.ok.inj h).symm, by omega, by omega⟩

/-- `fit` returns the value `c` exactly when the exponent is in the range and `c` is the value
of that exponent. -/
theorem fit_ok_iff (s : Bool) (e : Int) (c : Val) :
    fit s e = .ok c ↔ c = .nz s e ∧ -eMax ≤ e ∧ e ≤ eMax := by
  constructor
  · exact fit_ok
  · intro h
    obtain ⟨rfl, h1, h2⟩ := h
    unfold fit
    rw [if_neg (by omega), if_neg (by omega)]

/-- `fit` reports an overflow exactly above the range. -/
theorem fit_overflow_iff (s : Bool) (e : Int) : fit s e = .overflow ↔ eMax < e := by
  unfold fit
  constructor
  · intro h
    split at h
    · assumption
    · split at h <;> exact absurd h (by simp)
  · intro h; rw [if_pos h]

/-- `fit` reports an underflow exactly below the range. -/
theorem fit_underflow_iff (s : Bool) (e : Int) : fit s e = .underflow ↔ e < -eMax := by
  unfold fit
  constructor
  · intro h
    split at h
    · exact absurd h (by simp)
    · split at h
      · assumption
      · exact absurd h (by simp)
  · intro h
    have : ¬ eMax < e := by simp only [eMax] at h ⊢; omega
    rw [if_neg this, if_pos h]

/-- A division reports a division by zero exactly when the divisor is zero. -/
theorem div_divByZero_iff (a b : Val) : div a b = .divByZero ↔ b = .zero := by
  cases a <;> cases b <;> simp [div, fit] <;> (repeat' split) <;> simp

/-- The product of two valid values, when it is a value, is valid. -/
theorem mul_valid {a b c : Val} (h : mul a b = .ok c) : c.Valid := by
  cases a <;> cases b <;> simp only [mul] at h
  · cases Res.ok.inj h; trivial
  · cases Res.ok.inj h; trivial
  · cases Res.ok.inj h; trivial
  · obtain ⟨rfl, h1, h2⟩ := fit_ok h; exact ⟨h1, h2⟩

/-- The quotient of two valid values, when it is a value, is valid. -/
theorem div_valid {a b c : Val} (h : div a b = .ok c) : c.Valid := by
  cases a <;> cases b <;> simp only [div] at h
  · exact absurd h (by simp)
  · cases Res.ok.inj h; trivial
  · exact absurd h (by simp)
  · obtain ⟨rfl, h1, h2⟩ := fit_ok h; exact ⟨h1, h2⟩

/-- The sum of two valid values, when it is a value, is valid. -/
theorem add_valid {a b c : Val} (ha : a.Valid) (hb : b.Valid) (h : add a b = .ok c) :
    c.Valid := by
  cases a with
  | zero => simp only [add] at h; cases Res.ok.inj h; exact hb
  | nz sa ea =>
    cases b with
    | zero => simp only [add] at h; cases Res.ok.inj h; exact ha
    | nz sb eb =>
      simp only [add] at h
      split at h
      · obtain ⟨rfl, h1, h2⟩ := fit_ok h; exact ⟨h1, h2⟩
      · split at h
        · cases Res.ok.inj h; trivial
        · obtain ⟨rfl, h1, h2⟩ := fit_ok h; exact ⟨h1, h2⟩

/-! ## The sum is commutative, and sums of non-negative values are non-negative -/

/-- The sum is commutative. It is not associative (`sum_order_controls`). -/
theorem add_comm (a b : Val) : add a b = add b a := by
  cases a with
  | zero => cases b <;> rfl
  | nz sa ea =>
    cases b with
    | zero => rfl
    | nz sb eb =>
      simp only [add]
      have hd : (eb - ea).natAbs = (ea - eb).natAbs := by omega
      rw [hd]
      by_cases hs : sa = sb
      · subst hs
        rw [if_pos rfl, if_pos rfl]
        by_cases h1 : ea < eb
        · rw [if_pos h1, if_pos h1, if_neg (by omega), if_neg (by omega)]
        · by_cases h2 : eb < ea
          · rw [if_neg h1, if_neg h1, if_pos h2, if_pos h2]
          · have : ea = eb := by omega
            subst this
            rfl
      · have hs' : ¬ sb = sa := fun h => hs h.symm
        simp only [if_neg hs, if_neg hs']
        by_cases h0 : (ea - eb).natAbs = 0
        · simp only [if_pos h0]
        · simp only [if_neg h0]
          by_cases h1 : ea < eb
          · have h2 : ¬ eb < ea := by omega
            simp only [if_pos h1, if_neg h2]
          · have h2 : eb < ea := by omega
            simp only [if_neg h1, if_pos h2]

/-- A value is non-negative: zero, or of positive sign. -/
def Val.NonNeg : Val → Prop
  | .zero => True
  | .nz s _ => s = false

/-- The sum of two non-negative values, when it is a value, is non-negative. -/
theorem add_nonNeg {a b c : Val} (ha : a.NonNeg) (hb : b.NonNeg) (h : add a b = .ok c) :
    c.NonNeg := by
  cases a with
  | zero => simp only [add] at h; cases Res.ok.inj h; exact hb
  | nz sa ea =>
    cases b with
    | zero => simp only [add] at h; cases Res.ok.inj h; exact ha
    | nz sb eb =>
      simp only [Val.NonNeg] at ha hb
      subst ha; subst hb
      simp only [add, if_true] at h
      obtain ⟨rfl, -, -⟩ := fit_ok h
      simp [Val.NonNeg]

/-- A fold of a lifted operation that returns a value started from a value. -/
theorem fold_ok (f : Val → Val → Res) (xs : List Val) :
    ∀ (acc : Res) (c : Val),
      xs.foldl (fun acc x => Res.bind₂ f acc (.ok x)) acc = .ok c → ∃ a, acc = .ok a := by
  induction xs with
  | nil => intro acc c h; exact ⟨c, h⟩
  | cons x xs ih =>
    intro acc c h
    obtain ⟨a', ha'⟩ := ih _ c h
    cases acc with
    | ok a => exact ⟨a, rfl⟩
    | overflow => simp [Res.bind₂] at ha'
    | underflow => simp [Res.bind₂] at ha'
    | divByZero => simp [Res.bind₂] at ha'

end LogDomain
