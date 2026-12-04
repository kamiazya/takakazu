import AffineForms.Form

/-!
# Exact integer intervals, and the interval of an affine form

`IntIval` is the baseline that affine forms are compared with: an interval `[lo, hi]` with
integer endpoints and the usual operations (the product from the four corners). The scalars
are exact, so there is no rounding. A member is a rational `p / d` (`IntIval.Mem I p d`, with
the denominator multiplied out).

`experiments/runtime-interval` defines intervals of binary32 values with outward rounding;
its endpoints are bit patterns and its package requires mathlib, so it is not used here.

`Form.toInterval x = [c0 - rad, c0 + rad]` contains every value of the form
(`toInterval_sound`) and both endpoints are values of the form (`toInterval_attained`): it is
the exact range of the form over all valuations. `mul_enclosure` is the consequence of
`mul_sound` that needs no valuation in its statement: the interval of `mul n x y` contains
the product of every pair of values that `x` and `y` take under one valuation.
-/

namespace AffineForms

/-- The interval `[lo, hi]` with integer endpoints. -/
structure IntIval where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

/-- The rational `p / d` (`d > 0`) is in the interval. -/
def IntIval.Mem (I : IntIval) (p d : Int) : Prop := I.lo * d ≤ p ∧ p ≤ I.hi * d

instance (I : IntIval) (p d : Int) : Decidable (I.Mem p d) :=
  inferInstanceAs (Decidable (_ ∧ _))

def IntIval.width (I : IntIval) : Int := I.hi - I.lo

def IntIval.add (I J : IntIval) : IntIval := ⟨I.lo + J.lo, I.hi + J.hi⟩

def IntIval.neg (I : IntIval) : IntIval := ⟨-I.hi, -I.lo⟩

def IntIval.sub (I J : IntIval) : IntIval := ⟨I.lo - J.hi, I.hi - J.lo⟩

/-- The product: the least and the greatest of the four corners. -/
def IntIval.mul (I J : IntIval) : IntIval :=
  ⟨min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)),
   max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi))⟩

theorem IntIval.add_sound {I J : IntIval} {p q d : Int} (hp : I.Mem p d) (hq : J.Mem q d) :
    (I.add J).Mem (p + q) d := by
  simp only [IntIval.Mem, IntIval.add, Int.add_mul] at *; omega

theorem IntIval.neg_sound {I : IntIval} {p d : Int} (hp : I.Mem p d) : I.neg.Mem (-p) d := by
  simp only [IntIval.Mem, IntIval.neg, Int.neg_mul] at *; omega

theorem IntIval.sub_sound {I J : IntIval} {p q d : Int} (hp : I.Mem p d) (hq : J.Mem q d) :
    (I.sub J).Mem (p - q) d := by
  simp only [IntIval.Mem, IntIval.sub, Int.sub_mul] at *; omega

/-- `x · k` lies between `l · k` and `u · k` for `l ≤ x ≤ u`, whatever the sign of `k`. -/
theorem mul_between {l x u : Int} (h1 : l ≤ x) (h2 : x ≤ u) (k : Int) :
    min (l * k) (u * k) ≤ x * k ∧ x * k ≤ max (l * k) (u * k) := by
  rcases Int.le_total 0 k with hk | hk
  · have a := Int.mul_le_mul_of_nonneg_right h1 hk
    have b := Int.mul_le_mul_of_nonneg_right h2 hk
    omega
  · have a := Int.mul_le_mul_of_nonpos_right h1 hk
    have b := Int.mul_le_mul_of_nonpos_right h2 hk
    omega

/-- The product of a member `p / d` of `I` and a member `q / d` of `J` is a member of
`I.mul J`. -/
theorem IntIval.mul_sound {I J : IntIval} {p q d : Int} (hd : 0 < d) (hp : I.Mem p d)
    (hq : J.Mem q d) : (I.mul J).Mem (p * q) (d * d) := by
  have h1 := mul_between hp.1 hp.2 q
  have h2 := mul_between hq.1 hq.2 (I.lo * d)
  have h3 := mul_between hq.1 hq.2 (I.hi * d)
  have e1 : q * (I.lo * d) = I.lo * d * q := Int.mul_comm _ _
  have e2 : q * (I.hi * d) = I.hi * d * q := Int.mul_comm _ _
  have e3 : J.lo * d * (I.lo * d) = I.lo * J.lo * (d * d) := by ac_rfl
  have e4 : J.hi * d * (I.lo * d) = I.lo * J.hi * (d * d) := by ac_rfl
  have e5 : J.lo * d * (I.hi * d) = I.hi * J.lo * (d * d) := by ac_rfl
  have e6 : J.hi * d * (I.hi * d) = I.hi * J.hi * (d * d) := by ac_rfl
  rw [e1, e3, e4] at h2
  rw [e2, e5, e6] at h3
  have hD : 0 ≤ d * d := Int.le_of_lt (Int.mul_pos hd hd)
  have lo1 := Int.mul_le_mul_of_nonneg_right (a := (I.mul J).lo) (b := I.lo * J.lo) (by simp only [IntIval.mul]; omega) hD
  have lo2 := Int.mul_le_mul_of_nonneg_right (a := (I.mul J).lo) (b := I.lo * J.hi) (by simp only [IntIval.mul]; omega) hD
  have lo3 := Int.mul_le_mul_of_nonneg_right (a := (I.mul J).lo) (b := I.hi * J.lo) (by simp only [IntIval.mul]; omega) hD
  have lo4 := Int.mul_le_mul_of_nonneg_right (a := (I.mul J).lo) (b := I.hi * J.hi) (by simp only [IntIval.mul]; omega) hD
  have hi1 := Int.mul_le_mul_of_nonneg_right (a := I.lo * J.lo) (b := (I.mul J).hi) (by simp only [IntIval.mul]; omega) hD
  have hi2 := Int.mul_le_mul_of_nonneg_right (a := I.lo * J.hi) (b := (I.mul J).hi) (by simp only [IntIval.mul]; omega) hD
  have hi3 := Int.mul_le_mul_of_nonneg_right (a := I.hi * J.lo) (b := (I.mul J).hi) (by simp only [IntIval.mul]; omega) hD
  have hi4 := Int.mul_le_mul_of_nonneg_right (a := I.hi * J.hi) (b := (I.mul J).hi) (by simp only [IntIval.mul]; omega) hD
  simp only [IntIval.Mem]
  omega

/-! ## The interval of an affine form -/

/-- `[c0 - rad, c0 + rad]`. -/
def Form.toInterval (x : Form) : IntIval := ⟨x.c0 - rad x.cs, x.c0 + rad x.cs⟩

/-- Every value of the form is in its interval. -/
theorem toInterval_sound (x : Form) {e : Nat → Int} {d : Int} (hb : Bounded e d) :
    x.toInterval.Mem (x.num e d) d := by
  have h := lin_abs hb x.cs
  simp only [IntIval.Mem, Form.toInterval, Form.num, Int.sub_mul, Int.add_mul]
  omega

/-- The linear part reaches the radius when every symbol is the sign of its coefficient. -/
theorem lin_sign (cs : List Int) : lin cs (fun i => Int.sign (cs.getD i 0)) = rad cs := by
  induction cs with
  | nil => simp [lin, rad]
  | cons c cs ih =>
    have hc : c * Int.sign c = (c.natAbs : Int) := by
      rcases Int.lt_trichotomy c 0 with h | h | h
      · rw [Int.sign_eq_neg_one_of_neg h]; omega
      · simp [h]
      · rw [Int.sign_eq_one_of_pos h]; omega
    simp only [lin, rad, List.getD_cons_zero, List.getD_cons_succ, ih, hc]

/-- The upper endpoint of the interval is a value of the form, and so is the lower one: the
interval is the exact range of the form. -/
theorem toInterval_attained (x : Form) :
    (∃ e, Bounded e 1 ∧ x.num e 1 = x.toInterval.hi) ∧
    (∃ e, Bounded e 1 ∧ x.num e 1 = x.toInterval.lo) := by
  have hs : ∀ c : Int, -1 ≤ Int.sign c ∧ Int.sign c ≤ 1 := by
    intro c
    rcases Int.lt_trichotomy c 0 with h | h | h
    · simp [Int.sign_eq_neg_one_of_neg h]
    · simp [h]
    · simp [Int.sign_eq_one_of_pos h]
  refine ⟨⟨fun i => Int.sign (x.cs.getD i 0), fun i => hs _, ?_⟩,
    ⟨fun i => Int.sign (x.cs.getD i 0) * -1, fun i => ?_, ?_⟩⟩
  · simp only [Form.num, Form.toInterval, lin_sign, Int.mul_one]
  · have := hs (x.cs.getD i 0); dsimp only; omega
  · rw [Form.num, lin_scale, lin_sign]; simp only [Form.toInterval]; omega

/-- The interval of a product at a fresh symbol contains the product of the values: for every
bounded valuation, `(num x e d / d) · (num y e d / d) ∈ toInterval (mul n x y)`. -/
theorem mul_enclosure {n : Nat} {x y : Form} (hx : x.cs.length ≤ n) (hy : y.cs.length ≤ n)
    {e : Nat → Int} {d : Int} (hd : 0 < d) (hb : Bounded e d) :
    (x.mul n y).toInterval.Mem (x.num e d * y.num e d) (d * d) := by
  obtain ⟨e', d', hd', hb', _, hv⟩ := mul_sound hx hy hd hb
  have h := toInterval_sound (x.mul n y) hb'
  have hD : 0 ≤ d * d := Int.le_of_lt (Int.mul_pos hd hd)
  have a := Int.mul_le_mul_of_nonneg_right h.1 hD
  have b := Int.mul_le_mul_of_nonneg_right h.2 hD
  rw [hv] at a b
  have e1 : ∀ k : Int, k * d' * (d * d) = k * (d * d) * d' := fun k => by ac_rfl
  rw [e1] at a b
  exact ⟨Int.le_of_mul_le_mul_right a hd', Int.le_of_mul_le_mul_right b hd'⟩

end AffineForms
