/-!
# The exact scalar: rational numbers

Magnitudes and unit scales are rational numbers, so that a conversion such as µm to m
(`10^-6`) is exact. Lean core (v4.19.0) has no rational type with lemmas (a search found
`Std.Internal.Rat`, which has operations and no theorems; the rational type with lemmas is in
Batteries and mathlib), so this module defines one: `Frac` is a fraction of integers with a
non-zero denominator, not normalized, and `Q` is its quotient by cross-multiplication
(`a.num * b.den = b.num * a.den`). Statements about `Q` are equalities of rational numbers.

Only what the experiment uses is proved: the commutative ring laws that the proofs need, the
inverse (`0⁻¹ = 0`, so that division is total and `(x * y)⁻¹ = x⁻¹ * y⁻¹` holds without side
conditions), decidable equality, and integer powers of a positive natural number (`Q.zpow`).
There is no order on `Q`; error bounds are stated on integers (`Dimensioned.Round`).
The names follow mathlib's (`mul_inv_cancel`, `zpow_add`, …).
-/

namespace Dimensioned

/-- The inverse of a type with a multiplication (Lean core has no `Inv`; the class and the
notation are mathlib's). -/
class Inv (α : Type) where
  inv : α → α

@[inherit_doc Inv] postfix:max "⁻¹" => Inv.inv

/-- A fraction `num / den` of integers, `den ≠ 0`, not normalized. -/
structure Frac where
  num : Int
  den : Int
  den_ne : den ≠ 0

namespace Frac

/-- Two fractions denote the same rational number. -/
def Eqv (a b : Frac) : Prop := a.num * b.den = b.num * a.den

theorem Eqv.refl (a : Frac) : Eqv a a := rfl

theorem Eqv.symm {a b : Frac} (h : Eqv a b) : Eqv b a := Eq.symm h

theorem Eqv.trans {a b c : Frac} (h1 : Eqv a b) (h2 : Eqv b c) : Eqv a c := by
  unfold Eqv at *
  apply Int.eq_of_mul_eq_mul_right b.den_ne
  calc a.num * c.den * b.den = (a.num * b.den) * c.den := by ac_rfl
    _ = (b.num * c.den) * a.den := by rw [h1]; ac_rfl
    _ = c.num * a.den * b.den := by rw [h2]; ac_rfl

instance setoid : Setoid Frac := ⟨Eqv, Eqv.refl, Eqv.symm, Eqv.trans⟩

instance (a b : Frac) : Decidable (a ≈ b) :=
  inferInstanceAs (Decidable (a.num * b.den = b.num * a.den))

def ofInt (n : Int) : Frac := ⟨n, 1, by decide⟩

def add (a b : Frac) : Frac :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_ne_zero a.den_ne b.den_ne⟩

def neg (a : Frac) : Frac := ⟨-a.num, a.den, a.den_ne⟩

def mul (a b : Frac) : Frac := ⟨a.num * b.num, a.den * b.den, Int.mul_ne_zero a.den_ne b.den_ne⟩

/-- The inverse; the inverse of zero is zero. -/
def inv (a : Frac) : Frac := if h : a.num = 0 then ofInt 0 else ⟨a.den, a.num, h⟩

theorem add_congr {a a' b b' : Frac} (h1 : a ≈ a') (h2 : b ≈ b') : a.add b ≈ a'.add b' := by
  show (a.num * b.den + b.num * a.den) * (a'.den * b'.den) =
    (a'.num * b'.den + b'.num * a'.den) * (a.den * b.den)
  have h1 : a.num * a'.den = a'.num * a.den := h1
  have h2 : b.num * b'.den = b'.num * b.den := h2
  calc (a.num * b.den + b.num * a.den) * (a'.den * b'.den)
      = (a.num * a'.den) * (b.den * b'.den) + (b.num * b'.den) * (a.den * a'.den) := by
        rw [Int.add_mul]; congr 1 <;> ac_rfl
    _ = (a'.num * a.den) * (b.den * b'.den) + (b'.num * b.den) * (a.den * a'.den) := by
        rw [h1, h2]
    _ = (a'.num * b'.den + b'.num * a'.den) * (a.den * b.den) := by
        rw [Int.add_mul]; congr 1 <;> ac_rfl

theorem neg_congr {a a' : Frac} (h : a ≈ a') : a.neg ≈ a'.neg := by
  show -a.num * a'.den = -a'.num * a.den
  have h : a.num * a'.den = a'.num * a.den := h
  rw [Int.neg_mul, Int.neg_mul, h]

theorem mul_congr {a a' b b' : Frac} (h1 : a ≈ a') (h2 : b ≈ b') : a.mul b ≈ a'.mul b' := by
  show (a.num * b.num) * (a'.den * b'.den) = (a'.num * b'.num) * (a.den * b.den)
  have h1 : a.num * a'.den = a'.num * a.den := h1
  have h2 : b.num * b'.den = b'.num * b.den := h2
  calc (a.num * b.num) * (a'.den * b'.den) = (a.num * a'.den) * (b.num * b'.den) := by ac_rfl
    _ = (a'.num * a.den) * (b'.num * b.den) := by rw [h1, h2]
    _ = (a'.num * b'.num) * (a.den * b.den) := by ac_rfl

theorem inv_congr {a a' : Frac} (h : a ≈ a') : a.inv ≈ a'.inv := by
  have h : a.num * a'.den = a'.num * a.den := h
  by_cases ha : a.num = 0
  · have ha' : a'.num = 0 := by
      rw [ha, Int.zero_mul] at h
      rcases Int.mul_eq_zero.mp h.symm with h | h
      · exact h
      · exact absurd h a.den_ne
    simp only [inv, ha, ha', dite_true]
    exact Eqv.refl _
  · have ha' : a'.num ≠ 0 := by
      intro h0
      rw [h0, Int.zero_mul] at h
      rcases Int.mul_eq_zero.mp h with h | h
      · exact ha h
      · exact a'.den_ne h
    simp only [inv, ha, ha', dite_false]
    show a.den * a'.num = a'.den * a.num
    rw [Int.mul_comm a.den, Int.mul_comm a'.den]
    exact h.symm

end Frac

/-- The rational numbers: fractions up to cross-multiplication. -/
def Q : Type := Quotient Frac.setoid

namespace Q

def mk (a : Frac) : Q := Quotient.mk _ a

instance : DecidableEq Q := inferInstanceAs (DecidableEq (Quotient Frac.setoid))

def ofInt (n : Int) : Q := mk (Frac.ofInt n)

def ofNat (n : Nat) : Q := ofInt n

instance (n : Nat) : OfNat Q n := ⟨ofNat n⟩

def add : Q → Q → Q :=
  Quotient.lift₂ (fun a b => mk (a.add b)) fun _ _ _ _ h1 h2 => Quotient.sound (Frac.add_congr h1 h2)

def neg : Q → Q := Quotient.lift (fun a => mk a.neg) fun _ _ h => Quotient.sound (Frac.neg_congr h)

def mul : Q → Q → Q :=
  Quotient.lift₂ (fun a b => mk (a.mul b)) fun _ _ _ _ h1 h2 => Quotient.sound (Frac.mul_congr h1 h2)

def inv : Q → Q := Quotient.lift (fun a => mk a.inv) fun _ _ h => Quotient.sound (Frac.inv_congr h)

instance : Add Q := ⟨add⟩
instance : Neg Q := ⟨neg⟩
instance : Sub Q := ⟨fun x y => x + -y⟩
instance : Mul Q := ⟨mul⟩
instance : Inv Q := ⟨inv⟩
instance : Div Q := ⟨fun x y => x * y⁻¹⟩

theorem sub_eq_add_neg (x y : Q) : x - y = x + -y := rfl
theorem div_eq_mul_inv (x y : Q) : x / y = x * y⁻¹ := rfl

theorem sound {a b : Frac} (h : a.num * b.den = b.num * a.den) : mk a = mk b :=
  Quotient.sound h

theorem exact {a b : Frac} (h : mk a = mk b) : a.num * b.den = b.num * a.den :=
  Quotient.exact h

theorem mk_eq_zero {a : Frac} : mk a = 0 ↔ a.num = 0 := by
  constructor
  · intro h
    have h := exact (b := Frac.ofInt 0) h
    simpa [Frac.ofInt] using h
  · intro h
    apply sound
    simp [Frac.ofInt, h]

/-! ## Ring laws -/

theorem add_comm (x y : Q) : x + y = y + x :=
  Quotient.inductionOn₂ x y fun a b => sound (by
    show (a.num * b.den + b.num * a.den) * (b.den * a.den) =
      (b.num * a.den + a.num * b.den) * (a.den * b.den)
    rw [Int.add_comm (a.num * b.den), Int.mul_comm b.den a.den])

theorem add_assoc (x y z : Q) : x + y + z = x + (y + z) :=
  Quotient.inductionOn₃ x y z fun a b c => sound (by
    show ((a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den)) *
        (a.den * (b.den * c.den)) =
      (a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den) *
        (a.den * b.den * c.den)
    congr 1
    · simp only [Int.add_mul, Int.add_assoc]
      congr 1
      · ac_rfl
      · congr 1 <;> ac_rfl
    · ac_rfl)

theorem add_zero (x : Q) : x + 0 = x :=
  Quotient.inductionOn x fun a => sound (by
    show (a.num * 1 + 0 * a.den) * a.den = a.num * (a.den * 1)
    simp)

theorem zero_add (x : Q) : 0 + x = x := by rw [add_comm, add_zero]

theorem add_neg_cancel (x : Q) : x + -x = 0 :=
  Quotient.inductionOn x fun a => sound (by
    show (a.num * a.den + -a.num * a.den) * 1 = 0 * (a.den * a.den)
    rw [Int.neg_mul, Int.add_right_neg]
    simp)

theorem mul_comm (x y : Q) : x * y = y * x :=
  Quotient.inductionOn₂ x y fun a b => sound (by
    show (a.num * b.num) * (b.den * a.den) = (b.num * a.num) * (a.den * b.den)
    ac_rfl)

theorem mul_assoc (x y z : Q) : x * y * z = x * (y * z) :=
  Quotient.inductionOn₃ x y z fun a b c => sound (by
    show (a.num * b.num * c.num) * (a.den * (b.den * c.den)) =
      (a.num * (b.num * c.num)) * (a.den * b.den * c.den)
    ac_rfl)

instance : Std.Commutative (α := Q) (· * ·) := ⟨mul_comm⟩
instance : Std.Associative (α := Q) (· * ·) := ⟨mul_assoc⟩
instance : Std.Commutative (α := Q) (· + ·) := ⟨add_comm⟩
instance : Std.Associative (α := Q) (· + ·) := ⟨add_assoc⟩

theorem mul_one (x : Q) : x * 1 = x :=
  Quotient.inductionOn x fun a => sound (by
    show (a.num * 1) * a.den = a.num * (a.den * 1)
    simp)

theorem one_mul (x : Q) : 1 * x = x := by rw [mul_comm, mul_one]

theorem mul_zero (x : Q) : x * 0 = 0 :=
  Quotient.inductionOn x fun a => sound (by
    show (a.num * 0) * 1 = 0 * (a.den * 1)
    simp)

theorem zero_mul (x : Q) : 0 * x = 0 := by rw [mul_comm, mul_zero]

theorem add_mul (x y z : Q) : (x + y) * z = x * z + y * z :=
  Quotient.inductionOn₃ x y z fun a b c => sound (by
    show ((a.num * b.den + b.num * a.den) * c.num) * (a.den * c.den * (b.den * c.den)) =
      (a.num * c.num * (b.den * c.den) + b.num * c.num * (a.den * c.den)) *
        (a.den * b.den * c.den)
    simp only [Int.add_mul]
    congr 1 <;> ac_rfl)

theorem mul_add (x y z : Q) : x * (y + z) = x * y + x * z := by
  rw [mul_comm, add_mul, mul_comm y, mul_comm z]

theorem neg_mul (x y : Q) : -x * y = -(x * y) :=
  Quotient.inductionOn₂ x y fun a b => sound (by
    show (-a.num * b.num) * (a.den * b.den) = -(a.num * b.num) * (a.den * b.den)
    rw [Int.neg_mul])

theorem sub_mul (x y z : Q) : (x - y) * z = x * z - y * z := by
  rw [sub_eq_add_neg, sub_eq_add_neg, add_mul, neg_mul]

theorem mul_sub (x y z : Q) : x * (y - z) = x * y - x * z := by
  rw [mul_comm, sub_mul, mul_comm y, mul_comm z]

/-- `x + y - y = x`. -/
theorem add_sub_cancel_right (x y : Q) : x + y - y = x := by
  rw [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]

/-- `x - y + y = x`. -/
theorem sub_add_cancel (x y : Q) : x - y + y = x := by
  rw [sub_eq_add_neg, add_assoc, add_comm (-y), add_neg_cancel, add_zero]

/-! ## The inverse -/

theorem mul_inv_cancel {x : Q} (h : x ≠ 0) : x * x⁻¹ = 1 := by
  revert h
  refine Quotient.inductionOn x fun a h => ?_
  have ha : a.num ≠ 0 := fun h0 => h (mk_eq_zero.mpr h0)
  apply sound
  show (a.mul a.inv).num * 1 = 1 * (a.mul a.inv).den
  simp only [Frac.mul, Frac.inv, ha, dite_false, Int.mul_one, Int.one_mul]
  exact Int.mul_comm _ _

theorem inv_mul_cancel {x : Q} (h : x ≠ 0) : x⁻¹ * x = 1 := by
  rw [mul_comm, mul_inv_cancel h]

theorem mul_inv (x y : Q) : (x * y)⁻¹ = x⁻¹ * y⁻¹ :=
  Quotient.inductionOn₂ x y fun a b => sound (by
    show (a.mul b).inv.num * (a.inv.mul b.inv).den = (a.inv.mul b.inv).num * (a.mul b).inv.den
    by_cases ha : a.num = 0 <;> by_cases hb : b.num = 0 <;>
      simp [Frac.mul, Frac.inv, Frac.ofInt, ha, hb, Int.mul_eq_zero])

theorem inv_inv (x : Q) : x⁻¹⁻¹ = x :=
  Quotient.inductionOn x fun a => sound (by
    show a.inv.inv.num * a.den = a.num * a.inv.inv.den
    by_cases ha : a.num = 0
    · simp [Frac.inv, Frac.ofInt, ha]
    · have hd := a.den_ne
      simp [Frac.inv, ha, hd, Int.mul_comm])

theorem inv_one : (1 : Q)⁻¹ = 1 := by decide

theorem inv_ne_zero {x : Q} (h : x ≠ 0) : x⁻¹ ≠ 0 := by
  intro h0
  have h1 := mul_inv_cancel h
  rw [h0, mul_zero] at h1
  exact absurd h1 (by decide)

theorem mul_ne_zero {x y : Q} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  intro h0
  have h1 : x⁻¹ * (x * y) = y := by rw [← mul_assoc, inv_mul_cancel hx, one_mul]
  rw [h0, mul_zero] at h1
  exact hy h1.symm

/-- `x * y / y = x` for `y ≠ 0`. -/
theorem mul_div_cancel_right (x : Q) {y : Q} (h : y ≠ 0) : x * y / y = x := by
  rw [div_eq_mul_inv, mul_assoc, mul_inv_cancel h, mul_one]

/-- `x / y * y = x` for `y ≠ 0`. -/
theorem div_mul_cancel (x : Q) {y : Q} (h : y ≠ 0) : x / y * y = x := by
  rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel h, mul_one]

/-- From `a * q = b * p`: `b⁻¹ = a⁻¹ * p * q⁻¹`, the ratio of two scales as a quotient. -/
theorem inv_eq_of_cross {a b p q : Q} (ha : a ≠ 0) (hb : b ≠ 0) (hq : q ≠ 0)
    (h : a * q = b * p) : b⁻¹ = a⁻¹ * p * q⁻¹ := by
  calc b⁻¹ = b⁻¹ * (a * a⁻¹) * (q * q⁻¹) := by
        rw [mul_inv_cancel ha, mul_inv_cancel hq, mul_one, mul_one]
    _ = a⁻¹ * (a * q) * b⁻¹ * q⁻¹ := by ac_rfl
    _ = a⁻¹ * (b * p) * b⁻¹ * q⁻¹ := by rw [h]
    _ = a⁻¹ * p * q⁻¹ * (b * b⁻¹) := by ac_rfl
    _ = a⁻¹ * p * q⁻¹ := by rw [mul_inv_cancel hb, mul_one]

/-! ## Integers and naturals -/

theorem ofInt_ne_zero {n : Int} (h : n ≠ 0) : ofInt n ≠ 0 := fun h0 => h (mk_eq_zero.mp h0)

theorem ofNat_ne_zero {n : Nat} (h : n ≠ 0) : ofNat n ≠ 0 :=
  ofInt_ne_zero (by omega)

/-- `a + b / q = (a * q + b) / q` for integers `a`, `b` and a natural `q ≠ 0`. -/
theorem ofInt_add_div (a b : Int) {q : Nat} (hq : q ≠ 0) :
    ofInt a + ofInt b / ofNat q = ofInt (a * q + b) / ofNat q := by
  have hq' : (q : Int) ≠ 0 := by omega
  apply sound
  show ((Frac.ofInt a).add ((Frac.ofInt b).mul (Frac.ofInt q).inv)).num *
      ((Frac.ofInt (a * q + b)).mul (Frac.ofInt q).inv).den =
    ((Frac.ofInt (a * q + b)).mul (Frac.ofInt q).inv).num *
      ((Frac.ofInt a).add ((Frac.ofInt b).mul (Frac.ofInt q).inv)).den
  have e : (Frac.ofInt q).inv = ⟨1, q, hq'⟩ := dite_eq_right hq'
  rw [e]
  simp only [Frac.add, Frac.mul, Frac.ofInt, Int.mul_one, Int.one_mul]

theorem ofInt_mul (a b : Int) : ofInt (a * b) = ofInt a * ofInt b :=
  sound (by show (a * b) * (1 * 1) = (a * b) * 1; simp)

/-! ## Integer powers of a positive natural number -/

/-- `p ^ n` for a natural `p > 0` and an integer `n`: `p ^ n⁺ / p ^ n⁻`. -/
def zpow (p : Nat) (hp : 0 < p) (n : Int) : Q :=
  mk ⟨(p ^ n.toNat : Nat), (p ^ (-n).toNat : Nat), by
    have := Nat.pow_pos (n := (-n).toNat) hp
    omega⟩

theorem zpow_ne_zero (p : Nat) (hp : 0 < p) (n : Int) : zpow p hp n ≠ 0 := by
  intro h
  have h := mk_eq_zero.mp h
  have := Nat.pow_pos (n := n.toNat) hp
  simp only at h
  omega

theorem zpow_add (p : Nat) (hp : 0 < p) (a b : Int) :
    zpow p hp (a + b) = zpow p hp a * zpow p hp b := by
  apply sound
  show ((p ^ (a + b).toNat : Nat) : Int) * (((p ^ (-a).toNat : Nat) : Int) * ((p ^ (-b).toNat : Nat) : Int)) =
    (((p ^ a.toNat : Nat) : Int) * ((p ^ b.toNat : Nat) : Int)) * ((p ^ (-(a + b)).toNat : Nat) : Int)
  simp only [← Int.natCast_mul, ← Nat.pow_add]
  congr 2
  omega

theorem zpow_neg (p : Nat) (hp : 0 < p) (a : Int) : zpow p hp (-a) = (zpow p hp a)⁻¹ := by
  have h1 : zpow p hp a * zpow p hp (-a) = 1 := by
    rw [← zpow_add, Int.add_right_neg]
    exact sound (by simp [Frac.ofInt])
  calc zpow p hp (-a) = (zpow p hp a)⁻¹ * (zpow p hp a * zpow p hp (-a)) := by
        rw [← mul_assoc, inv_mul_cancel (zpow_ne_zero p hp a), one_mul]
    _ = (zpow p hp a)⁻¹ := by rw [h1, mul_one]

end Q

end Dimensioned
