import Decimal.Fixed

/-!
# Finite decimal floating point: values, cohorts, exact addition and rounding

A decimal floating-point number is a pair of an integer coefficient `c` and an integer exponent
`e`, and denotes the rational `c · 10^e`. A finite format (`Ctx`) has a precision `p` (the
coefficient has at most `p` decimal digits, `|c| < 10^p`) and an exponent range `emin ≤ e ≤
emax`. There are no infinities, NaNs, signed zeros or subnormal handling here, and no encoding
in bits.

**Cohorts.** One value has several representations: `1 · 10^0 = 10 · 10^-1 = 100 · 10^-2`. The
set of representations of a value is its cohort. Equality of values is `DFloat.Equiv`, which
compares the coefficients after scaling both to a common exponent: `x.scaled e` is the value of
`x` in units of `10^e` for an `e ≤ x.exp`, an integer. `Equiv` is decidable, is an equivalence
relation (`equiv_refl`, `equiv_symm`, `equiv_trans`), does not depend on the common exponent
(`equiv_iff`), is equality of coefficients at equal exponents (`equiv_same_exp`), and relates
the members of a cohort (`equiv_cohort`). Structural equality is finer (`cohort_not_eq`).

**Exact addition.** `addExact` aligns both operands to the smaller exponent and adds the
coefficients; the result has the value of the sum, with no condition (`addExact_scaled`).
`Ctx.add` returns it when its coefficient has at most `p` digits and fails otherwise
(`Ctx.add_some`, `Ctx.add_none_iff`): exact or fail, never rounded.

**Rounding.** `roundTo p` rounds a coefficient of any length to at most `p` digits, to nearest,
ties to even, raising the exponent by the number of digits dropped. The error is at most half
a unit in the last place of the result (`roundTo_spec`). `Ctx.round` checks the exponent range
and fails exactly outside it (`Ctx.round_none_iff`; overflow and underflow are explicit), and `Ctx.mul` is the exact product
rounded (`Ctx.mul_some`).

Statements about values are written in units of `10^e` for a common exponent `e`, so they are
about integers (Lean core has no rational type with order lemmas in v4.19.0).
-/

namespace Decimal

open FixedPoint (Mode divRound)

/-- A decimal floating-point number `coeff · 10^exp`. -/
structure DFloat where
  coeff : Int
  exp : Int
  deriving Repr, DecidableEq

/-- A finite decimal floating-point format: precision in digits and exponent range. -/
structure Ctx where
  prec : Nat
  emin : Int
  emax : Int
  deriving Repr, DecidableEq

/-- `x` is a number of the format: at most `prec` digits, exponent in range. -/
def Ctx.Finite (C : Ctx) (x : DFloat) : Prop :=
  x.coeff.natAbs < pow10 C.prec ∧ C.emin ≤ x.exp ∧ x.exp ≤ C.emax

instance (C : Ctx) (x : DFloat) : Decidable (C.Finite x) := inferInstanceAs (Decidable (_ ∧ _))

namespace DFloat

/-- The value of `x` in units of `10^e`, for `e ≤ x.exp`: the integer `coeff · 10^(exp - e)`. -/
def scaled (x : DFloat) (e : Int) : Int := x.coeff * pow10 (x.exp - e).toNat

/-- Changing the unit from `10^e` to a smaller `10^e'` multiplies by `10^(e - e')`. -/
theorem scaled_scaled (x : DFloat) {e e' : Int} (h : e' ≤ e) (hx : e ≤ x.exp) :
    x.scaled e' = x.scaled e * pow10 (e - e').toNat := by
  have hk : (x.exp - e').toNat = (x.exp - e).toNat + (e - e').toNat := by omega
  simp only [scaled]
  rw [hk, pow10_add, Int.natCast_mul, Int.mul_assoc]

theorem scaled_exp (x : DFloat) : x.scaled x.exp = x.coeff := by
  simp [scaled, pow10]

/-- Equality of values: equal coefficients at the smaller of the two exponents. -/
def Equiv (x y : DFloat) : Prop :=
  x.scaled (min x.exp y.exp) = y.scaled (min x.exp y.exp)

instance (x y : DFloat) : Decidable (Equiv x y) := inferInstanceAs (Decidable (_ = _))

/-- Equality of values can be tested at any common exponent. -/
theorem equiv_iff (x y : DFloat) {e : Int} (hx : e ≤ x.exp) (hy : e ≤ y.exp) :
    Equiv x y ↔ x.scaled e = y.scaled e := by
  have hm : e ≤ min x.exp y.exp := by omega
  have hp : ((pow10 (min x.exp y.exp - e).toNat : Nat) : Int) ≠ 0 := by
    have := pow10_pos (min x.exp y.exp - e).toNat; omega
  rw [x.scaled_scaled hm (by omega), y.scaled_scaled hm (by omega), Int.mul_eq_mul_right_iff hp]
  exact Iff.rfl

theorem equiv_refl (x : DFloat) : Equiv x x := rfl

theorem equiv_symm {x y : DFloat} (h : Equiv x y) : Equiv y x := by
  have hx : min x.exp y.exp ≤ x.exp := by omega
  have hy : min x.exp y.exp ≤ y.exp := by omega
  exact ((equiv_iff y x hy hx).mpr ((equiv_iff x y hx hy).mp h).symm)

theorem equiv_trans {x y z : DFloat} (h1 : Equiv x y) (h2 : Equiv y z) : Equiv x z := by
  have hx : min x.exp (min y.exp z.exp) ≤ x.exp := by omega
  have hy : min x.exp (min y.exp z.exp) ≤ y.exp := by omega
  have hz : min x.exp (min y.exp z.exp) ≤ z.exp := by omega
  exact (equiv_iff x z hx hz).mpr
    (((equiv_iff x y hx hy).mp h1).trans ((equiv_iff y z hy hz).mp h2))

/-- At equal exponents, equality of values is equality of coefficients. -/
theorem equiv_same_exp {x y : DFloat} (h : x.exp = y.exp) : Equiv x y ↔ x.coeff = y.coeff := by
  rw [equiv_iff x y (Int.le_refl _) (by omega), scaled_exp, h, scaled_exp]

/-- The members of a cohort: `c · 10^k` with the exponent `e` and `c` with the exponent `e + k`
have the same value. -/
theorem equiv_cohort (c e : Int) (k : Nat) : Equiv ⟨c * pow10 k, e⟩ ⟨c, e + k⟩ := by
  rw [equiv_iff _ _ (e := e) (Int.le_refl _) (by simp; omega)]
  have hk : (e + (k : Int) - e).toNat = k := by omega
  simp only [scaled, Int.sub_self, Int.toNat_zero, hk]
  simp [pow10]

/-- Two members of one cohort that are not structurally equal: `10 · 10^-1` and `1 · 10^0`. -/
theorem cohort_not_eq : Equiv ⟨10, -1⟩ ⟨1, 0⟩ ∧ (⟨10, -1⟩ : DFloat) ≠ ⟨1, 0⟩ := by decide

/-! ## Exact addition -/

/-- The exact sum: both operands at the smaller exponent, coefficients added. -/
def addExact (x y : DFloat) : DFloat :=
  ⟨x.scaled (min x.exp y.exp) + y.scaled (min x.exp y.exp), min x.exp y.exp⟩

/-- The exact sum has the value of the sum, in every unit `10^e` below both exponents. -/
theorem addExact_scaled (x y : DFloat) {e : Int} (hx : e ≤ x.exp) (hy : e ≤ y.exp) :
    (addExact x y).scaled e = x.scaled e + y.scaled e := by
  have hm : e ≤ min x.exp y.exp := by omega
  rw [x.scaled_scaled hm (by omega), y.scaled_scaled hm (by omega), ← Int.add_mul]
  rfl

/-- When the exponents are equal, the exact sum adds the coefficients and keeps the exponent. -/
theorem addExact_aligned {x y : DFloat} (h : x.exp = y.exp) :
    addExact x y = ⟨x.coeff + y.coeff, x.exp⟩ := by
  have hm : min x.exp y.exp = x.exp := by omega
  simp only [addExact, hm]
  rw [scaled_exp, h, scaled_exp]

/-! ## Rounding to `p` digits -/

/-- `x` rounded to at most `p` digits, to nearest, ties to even: the `k` digits of the
coefficient beyond `p` are dropped by a rounded division by `10^k`, and the exponent grows by
`k`. If the rounded coefficient is `10^p` (a carry out of `99...9`), it is written `10^(p-1)`
with the exponent one higher. -/
def roundTo (p : Nat) (x : DFloat) : DFloat :=
  let k := (digits x.coeff.natAbs).length - p
  let q := divRound .nearestEven x.coeff (pow10 k)
  if q.natAbs = pow10 p then ⟨q / 10, x.exp + k + 1⟩ else ⟨q, x.exp + k⟩

/-- Rounding to `p ≥ 1` digits: the result has at most `p` digits, its exponent is not smaller,
and it is within half a unit in its last place of `x`: `|x - z| ≤ ½ · 10^z.exp`, written in
units of `10^x.exp` as `2 · |x.coeff - z.coeff · 10^(z.exp - x.exp)| ≤ 10^(z.exp - x.exp)`. -/
theorem roundTo_spec (p : Nat) (hp : 0 < p) (x : DFloat) :
    (roundTo p x).coeff.natAbs < pow10 p ∧ x.exp ≤ (roundTo p x).exp ∧
      2 * (x.coeff - (roundTo p x).coeff * pow10 ((roundTo p x).exp - x.exp).toNat).natAbs ≤
        pow10 ((roundTo p x).exp - x.exp).toNat := by
  have hL := lt_pow_length_digits x.coeff.natAbs
  generalize hk : (digits x.coeff.natAbs).length - p = k
  have hle : 10 ^ (digits x.coeff.natAbs).length ≤ pow10 p * pow10 k := by
    rw [← pow10_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hd := pow10_pos k
  have hpp := pow10_pos p
  have hcast : ((pow10 p * pow10 k : Nat) : Int) = (pow10 p : Int) * pow10 k := Int.natCast_mul _ _
  have hr := divRound_range .nearestEven x.coeff hd (l := -(pow10 p : Int)) (h := pow10 p)
    (by rw [Int.neg_mul]; omega) (by omega)
  have he := FixedPoint.divRound_err .nearestEven x.coeff hd
  simp only [Mode.halves, Nat.one_mul] at he
  simp only [roundTo, hk]
  generalize divRound .nearestEven x.coeff (pow10 k) = q at hr he ⊢
  split
  · rename_i hq
    have hp1 : pow10 p = 10 * pow10 (p - 1) := by
      have : p = (p - 1) + 1 := by omega
      rw [this, pow10_add, Nat.add_sub_cancel, Nat.mul_comm]; rfl
    have hT := pow10_pos (p - 1)
    have h10 : q / 10 * 10 = q := by omega
    have hx : (x.exp + (k : Int) + 1 - x.exp).toNat = k + 1 := by omega
    have hpk : pow10 (k + 1) = pow10 k * 10 := pow10_add k 1
    have hmul : q / 10 * ((pow10 k * 10 : Nat) : Int) = q * pow10 k := by
      rw [Int.natCast_mul, Int.mul_comm (pow10 k : Int), ← Int.mul_assoc]
      show q / 10 * 10 * (pow10 k : Int) = q * pow10 k
      rw [h10]
    simp only [hx, hpk, hmul]
    refine ⟨by omega, by omega, by omega⟩
  · rename_i hq
    have hx : (x.exp + (k : Int) - x.exp).toNat = k := by omega
    simp only [hx]
    refine ⟨by omega, by omega, he⟩

end DFloat

namespace Ctx

open DFloat

/-- The sum in the format: the exact sum when its coefficient has at most `prec` digits, and
`none` otherwise. Exact or fail; the coefficient is not normalized, so a sum such as
`5 + 5` at precision 1 fails although `1 · 10^1` has its value. -/
def add (C : Ctx) (x y : DFloat) : Option DFloat :=
  if (addExact x y).coeff.natAbs < pow10 C.prec then some (addExact x y) else none

/-- A sum in the format is a number of the format and has the value of the sum exactly. -/
theorem add_some (C : Ctx) {x y z : DFloat} (hx : C.Finite x) (hy : C.Finite y)
    (h : C.add x y = some z) :
    C.Finite z ∧ ∀ e, e ≤ x.exp → e ≤ y.exp → z.scaled e = x.scaled e + y.scaled e := by
  simp only [add] at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq] at h
    subst h
    refine ⟨⟨hc, ?_, ?_⟩, fun e h1 h2 => addExact_scaled x y h1 h2⟩
    · show C.emin ≤ min x.exp y.exp; have := hx.2.1; have := hy.2.1; omega
    · show min x.exp y.exp ≤ C.emax; have := hx.2.2; omega
  · contradiction

/-- The sum fails exactly when the coefficient of the exact sum, at the smaller exponent, has
more than `prec` digits. -/
theorem add_none_iff (C : Ctx) (x y : DFloat) :
    C.add x y = none ↔ pow10 C.prec ≤ (addExact x y).coeff.natAbs := by
  simp only [add]
  split <;> simp <;> omega

/-- The sum of two numbers with the same exponent whose coefficients sum to at most `prec`
digits is exact, with that exponent. -/
theorem add_aligned (C : Ctx) {x y : DFloat} (h : x.exp = y.exp)
    (hc : (x.coeff + y.coeff).natAbs < pow10 C.prec) :
    C.add x y = some ⟨x.coeff + y.coeff, x.exp⟩ := by
  simp only [add, addExact_aligned h]
  exact if_pos hc

/-- `x` rounded to the precision of the format, or `none` when the exponent of the rounded
number is outside the exponent range (overflow above, underflow below; there are no
subnormal numbers here). -/
def round (C : Ctx) (x : DFloat) : Option DFloat :=
  if C.emin ≤ (roundTo C.prec x).exp ∧ (roundTo C.prec x).exp ≤ C.emax then
    some (roundTo C.prec x)
  else none

/-- A rounded number is a number of the format within half a unit in its last place of `x`. -/
theorem round_some (C : Ctx) (hp : 0 < C.prec) {x z : DFloat} (h : C.round x = some z) :
    C.Finite z ∧ x.exp ≤ z.exp ∧
      2 * (x.coeff - z.coeff * pow10 (z.exp - x.exp).toNat).natAbs ≤
        pow10 (z.exp - x.exp).toNat := by
  simp only [round] at h
  split at h
  · rename_i he
    simp only [Option.some.injEq] at h
    subst h
    have s := roundTo_spec C.prec hp x
    exact ⟨⟨s.1, he.1, he.2⟩, s.2.1, s.2.2⟩
  · contradiction

/-- Rounding fails exactly when the exponent of the rounded number is outside the exponent
range: below `emin` or above `emax`. The exponent is that of `roundTo`, which is not
normalized, so this is a statement about that representation, not about its cohort. -/
theorem round_none_iff (C : Ctx) (x : DFloat) :
    C.round x = none ↔
      (roundTo C.prec x).exp < C.emin ∨ C.emax < (roundTo C.prec x).exp := by
  simp only [round]
  split
  · rename_i he
    constructor
    · intro h; contradiction
    · intro h; omega
  · rename_i he
    constructor
    · intro _; omega
    · intro _; rfl

/-- The product: the exact product `(c₁ · c₂) · 10^(e₁ + e₂)` rounded to the format. -/
def mul (C : Ctx) (x y : DFloat) : Option DFloat := C.round ⟨x.coeff * y.coeff, x.exp + y.exp⟩

/-- A product is a number of the format within half a unit in its last place of the exact
product, in units of `10^(e₁ + e₂)`. -/
theorem mul_some (C : Ctx) (hp : 0 < C.prec) {x y z : DFloat} (h : C.mul x y = some z) :
    C.Finite z ∧ x.exp + y.exp ≤ z.exp ∧
      2 * (x.coeff * y.coeff - z.coeff * pow10 (z.exp - (x.exp + y.exp)).toNat).natAbs ≤
        pow10 (z.exp - (x.exp + y.exp)).toNat :=
  C.round_some hp h

end Ctx

end Decimal
