import ExactRational.Limbs

/-!
# Integers and normalized rationals over lists of limbs

## The mathematical model

A fraction (`Frac`) is a numerator in `Int` and a denominator in `Nat`. Two fractions with
positive denominators denote the same rational number when they are equal with the
denominators multiplied out (`Frac.Eqv`: `p.num · q.den = q.num · p.den`). A fraction is
normal (`Frac.Normal`) when its denominator is positive and coprime to its numerator. Every
fraction with a positive denominator has exactly one normal fraction of the same rational:
`Frac.reduce` (divide both by their greatest common divisor) gives one
(`Frac.reduce_normal`, `Frac.reduce_eqv`), and two normal fractions of the same rational are
equal (`Frac.eq_of_eqv`). The rational numbers are therefore the normal fractions, and the
operations are the textbook formulas followed by `reduce`:

* `Frac.add`: `a/b + c/d = (a·d + c·b) / (b·d)`;
* `Frac.mul`: `a/b · c/d = (a·c) / (b·d)`;
* `Frac.div`: `(a/b) / (c/d) = (a·d·sign c) / (b·|c|)`, for `c ≠ 0`. The denominator of the
  quotient is positive exactly because `c ≠ 0` (`Frac.div_den_pos`), and the quotient times
  the divisor is the dividend (`Frac.div_mul_eqv`).

This is the definition of the type `Rat` of Batteries and mathlib (a structure of `num : Int`,
`den : Nat`, `den ≠ 0` and coprimality, with `Rat.add_def`, `Rat.mul_def` and `Rat.div_def`
stating the operations as `Rat.normalize` of these formulas). That type is not in Lean core
v4.19.0 and this package adds no dependency, so the identification with it is not proven here.

The model is written here, not taken from a library, so its formulas are themselves
definitions that a theorem about `Q` cannot check. What is proven about them: `Frac.Eqv` is
reflexive and symmetric, and transitive through a fraction with a positive denominator
(`Frac.Eqv.refl`, `Frac.Eqv.symm`, `Frac.Eqv.trans`); `Frac.add` and `Frac.mul` respect it
(`Frac.add_congr`, `Frac.mul_congr`); fractions with one denominator add by their numerators
(`Frac.add_same_den`), integers multiply as integers (`Frac.mul_int`), and a fraction times
its denominator is its numerator (`Frac.mul_den_eqv`); the quotient times the divisor is the
dividend (`Frac.div_mul_eqv`). The equations `(p.add q).num = p.num * q.den + q.num * p.den`
and `(p.add q).den = p.den * q.den`, and those of `Frac.mul`, hold by definition and say
nothing more than the definitions. Not proven: that `Frac.div` respects `Frac.Eqv`, the laws
of a field (associativity, distributivity, inverses), and that these properties determine
the operations. Where a denominator is `0` the model says nothing:
`Frac.Eqv` relates every fraction to `0/0`, and `Frac.div` by a numerator `0` has the
denominator `0` (`Frac.div_den_pos`).

## The executable realization

An integer (`ZInt`) is a sign and a magnitude, a list of limbs; a rational (`Q`) is an integer
numerator and a list of limbs as denominator. `Q.add`, `Q.mul` and `Q.div` are written with
the operations of `ExactRational.Limbs`, and reduce with the limb `gcd` and `div`. That they
use nothing else is read from the definitions, not a theorem, and has one exception:
`Limbs.gcd` bounds its steps by the `Nat` `toNat b + 1`, which is not a limb computation.

* `Q.toFrac_add`, `Q.toFrac_mul`: for operands with positive denominators (normal or not), the
  result denotes `Frac.reduce` of the textbook formula, as an equality of fractions (numerator
  and denominator, not only up to `Frac.Eqv`).
* `Q.div_eq_none_iff`, `Q.div_isSome`, `Q.div_spec`: `Q.div` returns `none` exactly when the
  numerator of the divisor is zero, and otherwise, for a dividend with a positive denominator,
  the reduced textbook quotient.
* `Q.add_normal`, `Q.mul_normal`, `Q.div_spec`: the results are normal, so their denominators
  are not zero, and `Q.add_canonical`, `Q.mul_canonical`, `Q.div_spec`: they are canonical
  lists (`Q.Canonical`), on which the denotation is injective (`Q.eq_of_toFrac_eq`): equal
  fractions are equal data.
* `Q.add_num_length_le`, `Q.add_den_length_le`, `Q.mul_num_length_le`, `Q.mul_den_length_le`
  and `Q.div_spec`: bounds on the limbs of the results from the limbs of the operands.

A value of `Q` carries no proof that it is normal or that its denominator is not zero, and no
operation rejects a denominator `0`: the theorems of `Q.add` and `Q.mul` assume positive
denominators, `Q.div_spec` assumes one for the dividend, and for a divisor with the
denominator `0` its quotient is that of the model, which means nothing there
(`ExactRational.Controls.zero_den_not_rejected` gives the values).
-/

namespace ExactRational

open Limbs

/-! ## Fractions: the model -/

/-- A fraction `num / den`. -/
structure Frac where
  num : Int
  den : Nat
  deriving DecidableEq, Repr

namespace Frac

/-- The same rational number, for positive denominators: equal with the denominators
multiplied out. -/
def Eqv (p q : Frac) : Prop := p.num * q.den = q.num * p.den

/-- A positive denominator, coprime to the numerator. -/
def Normal (p : Frac) : Prop := 0 < p.den ∧ Nat.gcd p.num.natAbs p.den = 1

theorem Eqv.refl (p : Frac) : p.Eqv p := rfl

theorem Eqv.symm {p q : Frac} (h : p.Eqv q) : q.Eqv p := Eq.symm h

/-- `Eqv` is transitive through a fraction with a positive denominator. (Through `0/0` it is
not: every fraction is related to `0/0`.) -/
theorem Eqv.trans {p q r : Frac} (hq : 0 < q.den) (h1 : p.Eqv q) (h2 : q.Eqv r) : p.Eqv r := by
  simp only [Eqv] at h1 h2 ⊢
  have hne : (q.den : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (by omega)
  apply Int.eq_of_mul_eq_mul_right hne
  calc p.num * (r.den : Int) * (q.den : Int)
      = p.num * (q.den : Int) * (r.den : Int) := by ac_rfl
    _ = q.num * (p.den : Int) * (r.den : Int) := by rw [h1]
    _ = q.num * (r.den : Int) * (p.den : Int) := by ac_rfl
    _ = r.num * (q.den : Int) * (p.den : Int) := by rw [h2]
    _ = r.num * (p.den : Int) * (q.den : Int) := by ac_rfl

instance (p q : Frac) : Decidable (Eqv p q) := inferInstanceAs (Decidable (_ = _))
instance (p : Frac) : Decidable (Normal p) := inferInstanceAs (Decidable (_ ∧ _))

/-- Numerator and denominator divided by their greatest common divisor. -/
def reduce (p : Frac) : Frac :=
  ⟨p.num / (Nat.gcd p.num.natAbs p.den : Nat), p.den / Nat.gcd p.num.natAbs p.den⟩

def add (p q : Frac) : Frac := ⟨p.num * q.den + q.num * p.den, p.den * q.den⟩

def mul (p q : Frac) : Frac := ⟨p.num * q.num, p.den * q.den⟩

/-- The quotient, for `q.num ≠ 0`: the sign of the divisor's numerator goes to the numerator,
so that the denominator is positive. -/
def div (p q : Frac) : Frac := ⟨p.num * (q.den * q.num.sign), p.den * q.num.natAbs⟩

/-- The product respects `Eqv`: equivalent factors give equivalent products. -/
theorem mul_congr {p p' q q' : Frac} (hp : p.Eqv p') (hq : q.Eqv q') :
    (p.mul q).Eqv (p'.mul q') := by
  simp only [Eqv] at hp hq
  show p.num * q.num * ((p'.den * q'.den : Nat) : Int) = p'.num * q'.num * ((p.den * q.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul]
  calc p.num * q.num * ((p'.den : Int) * (q'.den : Int))
      = p.num * (p'.den : Int) * (q.num * (q'.den : Int)) := by ac_rfl
    _ = p'.num * (p.den : Int) * (q'.num * (q.den : Int)) := by rw [hp, hq]
    _ = p'.num * q'.num * ((p.den : Int) * (q.den : Int)) := by ac_rfl

/-- The sum respects `Eqv`: equivalent summands give equivalent sums. -/
theorem add_congr {p p' q q' : Frac} (hp : p.Eqv p') (hq : q.Eqv q') :
    (p.add q).Eqv (p'.add q') := by
  simp only [Eqv] at hp hq
  show (p.num * (q.den : Int) + q.num * (p.den : Int)) * ((p'.den * q'.den : Nat) : Int) =
    (p'.num * (q'.den : Int) + q'.num * (p'.den : Int)) * ((p.den * q.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.add_mul]
  have e1 : p.num * (q.den : Int) * ((p'.den : Int) * (q'.den : Int)) =
      p'.num * (q'.den : Int) * ((p.den : Int) * (q.den : Int)) := by
    calc p.num * (q.den : Int) * ((p'.den : Int) * (q'.den : Int))
        = p.num * (p'.den : Int) * ((q.den : Int) * (q'.den : Int)) := by ac_rfl
      _ = p'.num * (p.den : Int) * ((q.den : Int) * (q'.den : Int)) := by rw [hp]
      _ = p'.num * (q'.den : Int) * ((p.den : Int) * (q.den : Int)) := by ac_rfl
  have e2 : q.num * (p.den : Int) * ((p'.den : Int) * (q'.den : Int)) =
      q'.num * (p'.den : Int) * ((p.den : Int) * (q.den : Int)) := by
    calc q.num * (p.den : Int) * ((p'.den : Int) * (q'.den : Int))
        = q.num * (q'.den : Int) * ((p.den : Int) * (p'.den : Int)) := by ac_rfl
      _ = q'.num * (q.den : Int) * ((p.den : Int) * (p'.den : Int)) := by rw [hq]
      _ = q'.num * (p'.den : Int) * ((p.den : Int) * (q.den : Int)) := by ac_rfl
  rw [e1, e2]

/-- Fractions with one denominator add by their numerators: `a/d + b/d` is `(a + b)/d`. -/
theorem add_same_den (a b : Int) (d : Nat) : (add ⟨a, d⟩ ⟨b, d⟩).Eqv ⟨a + b, d⟩ := by
  show (a * (d : Int) + b * (d : Int)) * (d : Int) = (a + b) * ((d * d : Nat) : Int)
  rw [Int.natCast_mul, ← Int.mul_assoc, Int.add_mul a b]

/-- Integers multiply as integers: `a/1 · b/1 = (a·b)/1`. -/
theorem mul_int (a b : Int) : mul ⟨a, 1⟩ ⟨b, 1⟩ = ⟨a * b, 1⟩ := rfl

/-- A fraction times its denominator is its numerator: `(n/d) · (d/1)` is `n/1`. -/
theorem mul_den_eqv (p : Frac) : (p.mul ⟨p.den, 1⟩).Eqv ⟨p.num, 1⟩ := by
  show p.num * (p.den : Int) * ((1 : Nat) : Int) = p.num * ((p.den * 1 : Nat) : Int)
  rw [Nat.mul_one]
  exact Int.mul_one _

/-- What `reduce` divides by, and the quotients: `num = g · k` and `den = g · d`. -/
theorem reduce_parts (p : Frac) (h : 0 < p.den) :
    ∃ g k d, 0 < g ∧ g = Nat.gcd p.num.natAbs p.den ∧ p.num = (g : Int) * k ∧ p.den = g * d ∧
      p.reduce = ⟨k, d⟩ := by
  have hg : 0 < Nat.gcd p.num.natAbs p.den := Nat.gcd_pos_of_pos_right _ h
  obtain ⟨k, hk⟩ : ((Nat.gcd p.num.natAbs p.den : Nat) : Int) ∣ p.num :=
    Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
  obtain ⟨d, hd⟩ : Nat.gcd p.num.natAbs p.den ∣ p.den := Nat.gcd_dvd_right _ _
  refine ⟨_, k, d, hg, rfl, hk, hd, ?_⟩
  have hne : ((Nat.gcd p.num.natAbs p.den : Nat) : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (by omega)
  have e1 : p.num / ((Nat.gcd p.num.natAbs p.den : Nat) : Int) = k := by
    conv => lhs; lhs; rw [hk]
    exact Int.mul_ediv_cancel_left k hne
  have e2 : p.den / Nat.gcd p.num.natAbs p.den = d := by
    conv => lhs; lhs; rw [hd]
    exact Nat.mul_div_cancel_left d hg
  rw [reduce, e1, e2]

theorem reduce_normal (p : Frac) (h : 0 < p.den) : p.reduce.Normal := by
  obtain ⟨g, k, d, hg, hgd, hk, hd, hr⟩ := reduce_parts p h
  rw [hr]
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · rw [h0, Nat.mul_zero] at hd; omega
    · exact h0
  refine ⟨hd0, ?_⟩
  show Nat.gcd k.natAbs d = 1
  have e : g = g * Nat.gcd k.natAbs d := by
    have := hgd
    rw [hk, hd, Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left] at this
    exact this
  have : g * 1 = g * Nat.gcd k.natAbs d := by rw [Nat.mul_one]; exact e
  exact (Nat.eq_of_mul_eq_mul_left hg this).symm

theorem reduce_eqv (p : Frac) (h : 0 < p.den) : p.reduce.Eqv p := by
  obtain ⟨g, k, d, hg, hgd, hk, hd, hr⟩ := reduce_parts p h
  rw [hr]
  show k * (p.den : Int) = p.num * (d : Int)
  rw [hk, hd, Int.natCast_mul]
  ac_rfl

/-- `reduce` does not increase the denominator or the magnitude of the numerator. -/
theorem reduce_le (p : Frac) (h : 0 < p.den) :
    p.reduce.den ≤ p.den ∧ p.reduce.num.natAbs ≤ p.num.natAbs := by
  obtain ⟨g, k, d, hg, hgd, hk, hd, hr⟩ := reduce_parts p h
  rw [hr, hk, hd, Int.natAbs_mul, Int.natAbs_natCast]
  exact ⟨Nat.le_mul_of_pos_left _ hg, Nat.le_mul_of_pos_left _ hg⟩

/-- `k ∣ m · n` and `gcd k n = 1` give `k ∣ m`. -/
theorem dvd_of_dvd_mul_of_gcd_eq_one {k m n : Nat} (h : k ∣ m * n) (hg : Nat.gcd n k = 1) :
    k ∣ m := by
  have : k ∣ Nat.gcd (m * n) (m * k) := Nat.dvd_gcd h (Nat.dvd_mul_left k m)
  rw [Nat.gcd_mul_left, hg, Nat.mul_one] at this
  exact this

/-- Two normal fractions of the same rational are equal. -/
theorem eq_of_eqv {p q : Frac} (hp : p.Normal) (hq : q.Normal) (h : p.Eqv q) : p = q := by
  obtain ⟨pn, pd⟩ := p
  obtain ⟨qn, qd⟩ := q
  simp only [Normal, Eqv] at hp hq h
  have hn : pn.natAbs * qd = qn.natAbs * pd := by
    have := congrArg Int.natAbs h
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at this
    exact this
  have d1 : pd ∣ qd := by
    apply dvd_of_dvd_mul_of_gcd_eq_one (m := qd) (n := pn.natAbs)
    · rw [Nat.mul_comm, hn]; exact Nat.dvd_mul_left _ _
    · exact hp.2
  have d2 : qd ∣ pd := by
    apply dvd_of_dvd_mul_of_gcd_eq_one (m := pd) (n := qn.natAbs)
    · rw [Nat.mul_comm, ← hn]; exact Nat.dvd_mul_left _ _
    · exact hq.2
  have hd : pd = qd := Nat.dvd_antisymm d1 d2
  subst hd
  have hne : (pd : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (by omega)
  rw [Int.eq_of_mul_eq_mul_right hne h]

/-- The normal fraction of a rational is unique: a normal fraction equivalent to `p` is
`p.reduce`. -/
theorem eq_reduce {p r : Frac} (h : 0 < p.den) (hr : r.Normal) (he : r.Eqv p) : r = p.reduce := by
  apply eq_of_eqv hr (reduce_normal p h)
  -- r ~ p and p.reduce ~ p, with p.den ≠ 0
  have h2 := reduce_eqv p h
  simp only [Eqv] at he h2 ⊢
  have hne : (p.den : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (by omega)
  apply Int.eq_of_mul_eq_mul_right hne
  calc r.num * (p.reduce.den : Int) * (p.den : Int)
      = r.num * (p.den : Int) * (p.reduce.den : Int) := by ac_rfl
    _ = p.num * (r.den : Int) * (p.reduce.den : Int) := by rw [he]
    _ = p.num * (p.reduce.den : Int) * (r.den : Int) := by ac_rfl
    _ = p.reduce.num * (p.den : Int) * (r.den : Int) := by rw [h2]
    _ = p.reduce.num * (r.den : Int) * (p.den : Int) := by ac_rfl

/-- The quotient has a positive denominator exactly when the divisor's numerator is not zero
(for a dividend with a positive denominator). -/
theorem div_den_pos (p q : Frac) (hp : 0 < p.den) : 0 < (p.div q).den ↔ q.num ≠ 0 := by
  show 0 < p.den * q.num.natAbs ↔ _
  constructor
  · intro h h0
    rw [h0] at h
    simp at h
  · intro h
    exact Nat.mul_pos hp (Nat.pos_of_ne_zero (fun h0 => h (Int.natAbs_eq_zero.mp h0)))

/-- Division undoes multiplication: for `q.num ≠ 0`, the quotient times the divisor is the
dividend, as rationals. -/
theorem div_mul_eqv (p q : Frac) (hq : q.num ≠ 0) : ((p.div q).mul q).Eqv p := by
  show p.num * ((q.den : Int) * q.num.sign) * q.num * (p.den : Int) =
    p.num * ((p.den * q.num.natAbs * q.den : Nat) : Int)
  have hs : q.num.sign * q.num = (q.num.natAbs : Int) := by
    rcases Int.lt_or_gt_of_ne hq with h | h
    · rw [Int.sign_eq_neg_one_of_neg h]; omega
    · rw [Int.sign_eq_one_of_pos h]; omega
  rw [Int.natCast_mul, Int.natCast_mul, ← hs]
  ac_rfl

end Frac

/-! ## Integers: sign and magnitude -/

/-- An integer: `neg` and a magnitude. -/
structure ZInt where
  neg : Bool
  mag : List Limb
  deriving DecidableEq, Repr

namespace ZInt

def toInt (z : ZInt) : Int := if z.neg then -(toNat z.mag : Int) else (toNat z.mag : Int)

/-- The canonical integer of a sign and a magnitude: the magnitude normalized, and zero not
negative. -/
def mk' (neg : Bool) (mag : List Limb) : ZInt := ⟨neg && !isZero mag, norm mag⟩

theorem toInt_mk' (neg : Bool) (mag : List Limb) :
    (mk' neg mag).toInt = if neg then -(toNat mag : Int) else (toNat mag : Int) := by
  cases neg
  · simp [mk', toInt]
  · by_cases hz : isZero mag = true
    · have := (isZero_iff mag).mp hz
      simp [mk', toInt, hz, this]
    · simp [mk', toInt, hz]

theorem natAbs_toInt (z : ZInt) : z.toInt.natAbs = toNat z.mag := by
  rw [toInt]; split <;> simp

theorem mk'_mag_length_le (neg : Bool) (mag : List Limb) :
    (mk' neg mag).mag.length ≤ mag.length := norm_length_le mag

/-- The sum: magnitudes added for equal signs, the smaller subtracted from the larger
otherwise. -/
def add (a b : ZInt) : ZInt :=
  if a.neg == b.neg then mk' a.neg (Limbs.add a.mag b.mag)
  else if lt a.mag b.mag then mk' b.neg (sub b.mag a.mag)
  else mk' a.neg (sub a.mag b.mag)

theorem toInt_add (a b : ZInt) : (add a b).toInt = a.toInt + b.toInt := by
  obtain ⟨an, am⟩ := a
  obtain ⟨bn, bm⟩ := b
  by_cases hlt : lt am bm = true
  · have h := (lt_iff am bm).mp hlt
    have hs := toNat_sub bm am (by omega)
    cases an <;> cases bn <;> simp [add, toInt_mk', hlt, hs] <;> simp [toInt] <;> omega
  · have h := mt (lt_iff am bm).mpr hlt
    have hs := toNat_sub am bm (by omega)
    cases an <;> cases bn <;> simp [add, toInt_mk', hlt, hs] <;> simp [toInt] <;> omega

theorem add_mag_length_le (a b : ZInt) :
    (add a b).mag.length ≤ max a.mag.length b.mag.length + 1 := by
  have h1 := add_length_le a.mag b.mag
  have h2 := sub_length_le b.mag a.mag
  have h3 := sub_length_le a.mag b.mag
  unfold add
  split
  · exact Nat.le_trans (mk'_mag_length_le _ _) h1
  · split
    · have := mk'_mag_length_le b.neg (sub b.mag a.mag); omega
    · have := mk'_mag_length_le a.neg (sub a.mag b.mag); omega

def mul (a b : ZInt) : ZInt := mk' (a.neg != b.neg) (Limbs.mul a.mag b.mag)

theorem toInt_mul (a b : ZInt) : (mul a b).toInt = a.toInt * b.toInt := by
  obtain ⟨an, am⟩ := a
  obtain ⟨bn, bm⟩ := b
  cases an <;> cases bn <;> simp [mul, toInt_mk'] <;>
    simp [toInt, Int.natCast_mul, Int.neg_mul, Int.mul_neg]

theorem mul_mag_length_le (a b : ZInt) :
    (mul a b).mag.length ≤ a.mag.length + b.mag.length :=
  Nat.le_trans (mk'_mag_length_le _ _) (mul_length_le a.mag b.mag)

/-- Canonical: a normalized magnitude, and zero not negative. -/
def Canonical (z : ZInt) : Prop := norm z.mag = z.mag ∧ (z.neg = true → isZero z.mag = false)

theorem mk'_canonical (neg : Bool) (mag : List Limb) : (mk' neg mag).Canonical := by
  refine ⟨norm_norm mag, ?_⟩
  intro h
  simp only [mk', Bool.and_eq_true, Bool.not_eq_true'] at h
  have h2 := h.2
  show isZero (norm mag) = false
  cases hz : isZero (norm mag) with
  | false => rfl
  | true =>
    have := (isZero_iff _).mp hz
    rw [toNat_norm] at this
    rw [(isZero_iff mag).mpr this] at h2
    exact absurd h2 (by decide)

theorem add_canonical (a b : ZInt) : (add a b).Canonical := by
  unfold add
  split
  · exact mk'_canonical _ _
  · split <;> exact mk'_canonical _ _

theorem mul_canonical (a b : ZInt) : (mul a b).Canonical := mk'_canonical _ _

/-- On canonical integers the denotation is injective. -/
theorem eq_of_toInt_eq {a b : ZInt} (ha : a.Canonical) (hb : b.Canonical)
    (h : a.toInt = b.toInt) : a = b := by
  obtain ⟨an, am⟩ := a
  obtain ⟨bn, bm⟩ := b
  simp only [Canonical] at ha hb
  have hm : am = bm := by
    have := congrArg Int.natAbs h
    rw [natAbs_toInt, natAbs_toInt] at this
    have := norm_eq_of_toNat_eq this
    rw [ha.1, hb.1] at this
    exact this
  subst hm
  have hn : an = bn := by
    cases an <;> cases bn
    · rfl
    · have hz := hb.2 rfl
      have : toNat am ≠ 0 := fun h0 => by rw [(isZero_iff am).mpr h0] at hz; exact absurd hz (by decide)
      simp [toInt] at h; omega
    · have hz := ha.2 rfl
      have : toNat am ≠ 0 := fun h0 => by rw [(isZero_iff am).mpr h0] at hz; exact absurd hz (by decide)
      simp [toInt] at h; omega
    · rfl
  rw [hn]

end ZInt

/-! ## Rationals -/

/-- A rational: an integer numerator and a denominator. The operations below return normal
rationals; they accept every rational with a non-zero denominator. -/
structure Q where
  num : ZInt
  den : List Limb
  deriving DecidableEq, Repr

/-- The fraction of `n / d`, reduced: numerator and denominator divided by the `gcd` of their
magnitudes. For `d ≠ 0`. -/
def reduce (n : ZInt) (d : List Limb) : Q :=
  let g := gcd n.mag d
  ⟨ZInt.mk' n.neg (Limbs.div n.mag g), Limbs.div d g⟩

namespace Q

/-- The fraction that a rational denotes. -/
def toFrac (a : Q) : Frac := ⟨a.num.toInt, toNat a.den⟩

/-- Canonical data: a canonical numerator and a normalized denominator. -/
def Canonical (a : Q) : Prop := a.num.Canonical ∧ norm a.den = a.den

/-- On canonical rationals the denotation is injective: equal fractions are equal data. -/
theorem eq_of_toFrac_eq {a b : Q} (ha : a.Canonical) (hb : b.Canonical)
    (h : a.toFrac = b.toFrac) : a = b := by
  obtain ⟨an, ad⟩ := a
  obtain ⟨bn, bd⟩ := b
  simp only [toFrac, Frac.mk.injEq] at h
  have h1 := ZInt.eq_of_toInt_eq ha.1 hb.1 h.1
  have h2 := norm_eq_of_toNat_eq h.2
  simp only [Canonical] at ha hb
  rw [ha.2, hb.2] at h2
  simp only at h1
  rw [h1, h2]

end Q

theorem toFrac_reduce (n : ZInt) (d : List Limb) (hd : 0 < toNat d) :
    (reduce n d).toFrac = (Frac.mk n.toInt (toNat d)).reduce := by
  have hg : toNat (gcd n.mag d) = Nat.gcd (toNat n.mag) (toNat d) := toNat_gcd _ _
  have hg0 : 0 < toNat (gcd n.mag d) := by rw [hg]; exact Nat.gcd_pos_of_pos_right _ hd
  have hdvd : (toNat (gcd n.mag d) : Int) ∣ (toNat n.mag : Int) := by
    rw [hg]; exact Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)
  simp only [reduce, Q.toFrac, Frac.reduce, ZInt.toInt_mk', toNat_div _ _ hg0,
    ZInt.natAbs_toInt, ← hg, Frac.mk.injEq, and_true]
  rw [ZInt.toInt]
  cases n.neg
  · simp only [Bool.false_eq_true, if_false]; rfl
  · simp only [if_true]
    rw [Int.neg_ediv_of_dvd hdvd]; rfl

theorem reduce_canonical (n : ZInt) (d : List Limb) : (reduce n d).Canonical :=
  ⟨ZInt.mk'_canonical _ _, norm_norm _⟩

theorem reduce_num_length_le (n : ZInt) (d : List Limb) (hd : 0 < toNat d) :
    (reduce n d).num.mag.length ≤ n.mag.length := by
  have hg0 : 0 < toNat (gcd n.mag d) := by
    rw [toNat_gcd]; exact Nat.gcd_pos_of_pos_right _ hd
  exact Nat.le_trans (ZInt.mk'_mag_length_le _ _) (div_length_le _ _ hg0)

theorem reduce_den_length_le (n : ZInt) (d : List Limb) (hd : 0 < toNat d) :
    (reduce n d).den.length ≤ d.length := by
  have hg0 : 0 < toNat (gcd n.mag d) := by
    rw [toNat_gcd]; exact Nat.gcd_pos_of_pos_right _ hd
  exact div_length_le _ _ hg0

namespace Q

/-- A denominator as a non-negative integer. -/
def denInt (d : List Limb) : ZInt := ⟨false, d⟩

theorem toInt_denInt (d : List Limb) : (denInt d).toInt = (toNat d : Int) := rfl

/-! ### Addition -/

/-- The numerator of the sum before reduction: `a.num · b.den + b.num · a.den`. -/
def addNum (a b : Q) : ZInt :=
  ZInt.add (ZInt.mul a.num (denInt b.den)) (ZInt.mul b.num (denInt a.den))

def add (a b : Q) : Q := reduce (addNum a b) (Limbs.mul a.den b.den)

theorem toFrac_add (a b : Q) (ha : 0 < toNat a.den) (hb : 0 < toNat b.den) :
    (add a b).toFrac = (a.toFrac.add b.toFrac).reduce := by
  rw [add, toFrac_reduce _ _ (by rw [toNat_mul]; exact Nat.mul_pos ha hb)]
  simp only [addNum, ZInt.toInt_add, ZInt.toInt_mul, toInt_denInt, toNat_mul, toFrac, Frac.add]

theorem add_normal (a b : Q) (ha : 0 < toNat a.den) (hb : 0 < toNat b.den) :
    (add a b).toFrac.Normal := by
  rw [toFrac_add a b ha hb]; exact Frac.reduce_normal _ (Nat.mul_pos ha hb)

theorem add_canonical (a b : Q) : (add a b).Canonical := reduce_canonical _ _

theorem add_num_length_le (a b : Q) (ha : 0 < toNat a.den) (hb : 0 < toNat b.den) :
    (add a b).num.mag.length ≤
      max (a.num.mag.length + b.den.length) (b.num.mag.length + a.den.length) + 1 := by
  have h := reduce_num_length_le (addNum a b) (Limbs.mul a.den b.den)
    (by rw [toNat_mul]; exact Nat.mul_pos ha hb)
  have h1 : (addNum a b).mag.length ≤ max (ZInt.mul a.num (denInt b.den)).mag.length
      (ZInt.mul b.num (denInt a.den)).mag.length + 1 := ZInt.add_mag_length_le _ _
  have h2 : (ZInt.mul a.num (denInt b.den)).mag.length ≤ a.num.mag.length + b.den.length :=
    ZInt.mul_mag_length_le _ _
  have h3 : (ZInt.mul b.num (denInt a.den)).mag.length ≤ b.num.mag.length + a.den.length :=
    ZInt.mul_mag_length_le _ _
  show (reduce (addNum a b) (Limbs.mul a.den b.den)).num.mag.length ≤ _
  omega

theorem add_den_length_le (a b : Q) (ha : 0 < toNat a.den) (hb : 0 < toNat b.den) :
    (add a b).den.length ≤ a.den.length + b.den.length :=
  Nat.le_trans
    (reduce_den_length_le _ _ (by rw [toNat_mul]; exact Nat.mul_pos ha hb))
    (mul_length_le _ _)

/-! ### Multiplication -/

def mul (a b : Q) : Q := reduce (ZInt.mul a.num b.num) (Limbs.mul a.den b.den)

theorem toFrac_mul (a b : Q) (ha : 0 < toNat a.den) (hb : 0 < toNat b.den) :
    (mul a b).toFrac = (a.toFrac.mul b.toFrac).reduce := by
  rw [mul, toFrac_reduce _ _ (by rw [toNat_mul]; exact Nat.mul_pos ha hb)]
  simp only [ZInt.toInt_mul, toNat_mul, toFrac, Frac.mul]

theorem mul_normal (a b : Q) (ha : 0 < toNat a.den) (hb : 0 < toNat b.den) :
    (mul a b).toFrac.Normal := by
  rw [toFrac_mul a b ha hb]; exact Frac.reduce_normal _ (Nat.mul_pos ha hb)

theorem mul_canonical (a b : Q) : (mul a b).Canonical := reduce_canonical _ _

theorem mul_num_length_le (a b : Q) (ha : 0 < toNat a.den) (hb : 0 < toNat b.den) :
    (mul a b).num.mag.length ≤ a.num.mag.length + b.num.mag.length :=
  Nat.le_trans
    (reduce_num_length_le _ _ (by rw [toNat_mul]; exact Nat.mul_pos ha hb))
    (ZInt.mul_mag_length_le _ _)

theorem mul_den_length_le (a b : Q) (ha : 0 < toNat a.den) (hb : 0 < toNat b.den) :
    (mul a b).den.length ≤ a.den.length + b.den.length :=
  Nat.le_trans
    (reduce_den_length_le _ _ (by rw [toNat_mul]; exact Nat.mul_pos ha hb))
    (mul_length_le _ _)

/-! ### Division -/

/-- The quotient, or `none` when the numerator of the divisor is zero. The sign of the
divisor's numerator goes to the numerator of the quotient. -/
def div (a b : Q) : Option Q :=
  if isZero b.num.mag then none
  else some (reduce (ZInt.mul a.num ⟨b.num.neg, b.den⟩) (Limbs.mul a.den b.num.mag))

/-- Division fails exactly when the numerator of the divisor is zero. -/
theorem div_eq_none_iff (a b : Q) : div a b = none ↔ b.toFrac.num = 0 := by
  have hz := isZero_iff b.num.mag
  have hn := ZInt.natAbs_toInt b.num
  have h0 : b.num.toInt = 0 ↔ toNat b.num.mag = 0 := by
    rw [← hn]; exact Int.natAbs_eq_zero.symm
  show div a b = none ↔ b.num.toInt = 0
  rw [h0, ← hz, div]
  cases isZero b.num.mag <;> simp

theorem div_spec (a b : Q) (ha : 0 < toNat a.den) {r : Q}
    (h : div a b = some r) :
    b.toFrac.num ≠ 0 ∧ r.toFrac = (a.toFrac.div b.toFrac).reduce ∧ r.toFrac.Normal ∧
      r.Canonical ∧ r.num.mag.length ≤ a.num.mag.length + b.den.length ∧
      r.den.length ≤ a.den.length + b.num.mag.length := by
  have hne : b.toFrac.num ≠ 0 := by
    intro h0
    rw [(div_eq_none_iff a b).mpr h0] at h
    exact absurd h (by simp)
  have hm : toNat b.num.mag ≠ 0 := by
    intro h0
    apply hne
    show b.num.toInt = 0
    rw [← Int.natAbs_eq_zero, ZInt.natAbs_toInt]; exact h0
  have hz : isZero b.num.mag = false := by
    cases hz : isZero b.num.mag with
    | false => rfl
    | true => exact absurd ((isZero_iff _).mp hz) hm
  rw [div, hz] at h
  simp only [Bool.false_eq_true, if_false, Option.some.injEq] at h
  subst h
  have hpos : 0 < toNat (Limbs.mul a.den b.num.mag) := by
    rw [toNat_mul]; exact Nat.mul_pos ha (by omega)
  have hsign : (ZInt.mk b.num.neg b.den).toInt = (toNat b.den : Int) * b.num.toInt.sign := by
    simp only [ZInt.toInt]
    cases b.num.neg
    · simp only [Bool.false_eq_true, if_false]
      rw [Int.sign_eq_one_of_pos (by omega), Int.mul_one]
    · simp only [if_true]
      rw [Int.sign_eq_neg_one_of_neg (by omega), Int.mul_neg, Int.mul_one]
  have hfrac : (reduce (ZInt.mul a.num ⟨b.num.neg, b.den⟩) (Limbs.mul a.den b.num.mag)).toFrac =
      (a.toFrac.div b.toFrac).reduce := by
    rw [toFrac_reduce _ _ hpos]
    simp only [ZInt.toInt_mul, hsign, toNat_mul, toFrac, Frac.div, ZInt.natAbs_toInt]
  refine ⟨hne, hfrac, ?_, reduce_canonical _ _, ?_, ?_⟩
  · rw [hfrac]
    exact Frac.reduce_normal _ ((Frac.div_den_pos _ _ ha).mpr hne)
  · exact Nat.le_trans (reduce_num_length_le _ _ hpos) (ZInt.mul_mag_length_le _ _)
  · exact Nat.le_trans (reduce_den_length_le _ _ hpos) (mul_length_le _ _)

/-- For a divisor with a non-zero numerator, division succeeds. -/
theorem div_isSome (a b : Q) (h : b.toFrac.num ≠ 0) : (div a b).isSome = true := by
  cases hd : div a b with
  | none => exact absurd ((div_eq_none_iff a b).mp hd) h
  | some r => rfl

end Q

end ExactRational
