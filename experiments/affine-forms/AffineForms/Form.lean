/-!
# Affine forms with shared noise symbols

An affine form is `x̂ = c0 + Σ c_i · ε_i`: a centre `c0` and one coefficient for each noise
symbol `ε_i`, an unknown of `[-1, 1]`. Two forms that mention the same symbol depend on the
same unknown, so `x̂ - x̂` is the zero form, which an interval cannot express.

`Form` holds the centre and the list of coefficients, indexed by the number of the symbol
(a missing entry is `0`). The coefficients are integers. A common scale (`2^f`, as in a
fixed-point format) is an interpretation that the linear operations do not see; the product
of two forms of scale `s` has scale `s²`.

## Valuations

A noise symbol takes rational values. Lean core (v4.19.0) has no rational type with order
lemmas, so a valuation is a function `e : Nat → Int` with a common denominator `d > 0`:
symbol `i` has the value `e i / d`, and `Bounded e d` says that every one is in `[-1, 1]`.
`Form.num x e d` is the numerator of the value of `x` over `d`: the value is `num x e d / d`.

## Sound operations

* `add`, `sub`, `neg`, `smul` (a scalar multiple) are exact and create no symbol: the value
  of the result is the sum, difference, negation or multiple of the values under every
  valuation (`add_sound`, `sub_sound`, `neg_sound`, `smul_sound`).
* `mul n x y` is the product with the standard remainder: the linear part
  `x0·y0 + Σ (x0·y_i + y0·x_i) ε_i`, and the product of the two noise parts, of magnitude at
  most `rad x · rad y`, as a new symbol `n` with that coefficient. `mul_sound`: when `n` is
  fresh (no coefficient of `x` or `y` at an index `≥ n`), for every bounded valuation there is
  a bounded valuation that agrees with it on the symbols below `n` and under which the value
  of the result is the product of the values. `num_agree`: under a valuation that agrees
  below `n`, every form whose symbols are below `n` keeps its value, so the forms computed
  earlier stay related to the result.
-/

namespace AffineForms

/-- An affine form `c0 + Σ cs[i] · ε_i`. -/
structure Form where
  /-- The centre. -/
  c0 : Int
  /-- The coefficient of each noise symbol, by its number; missing entries are `0`. -/
  cs : List Int
  deriving DecidableEq, Repr

/-- `Σ cs[i] · e i`. -/
def lin : List Int → (Nat → Int) → Int
  | [], _ => 0
  | c :: cs, e => c * e 0 + lin cs (fun i => e (i + 1))

/-- The numerator over `d` of the value of `x` when symbol `i` is `e i / d`. -/
def Form.num (x : Form) (e : Nat → Int) (d : Int) : Int := x.c0 * d + lin x.cs e

/-- Every symbol is in `[-1, 1]`: `|e i| ≤ d`. -/
def Bounded (e : Nat → Int) (d : Int) : Prop := ∀ i, -d ≤ e i ∧ e i ≤ d

/-- The valuation `(e', d')` gives every symbol below `n` the value that `(e, d)` gives it:
`e' i / d' = e i / d`. -/
def Agree (n : Nat) (e' : Nat → Int) (d' : Int) (e : Nat → Int) (d : Int) : Prop :=
  ∀ i, i < n → e' i * d = e i * d'

/-- The radius `Σ |cs[i]|`. -/
def rad : List Int → Int
  | [] => 0
  | c :: cs => (c.natAbs : Int) + rad cs

/-- The sum of two coefficient lists, the shorter one continued with zeros. -/
def addL : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addL xs ys

/-- The coefficient list of `r · ε_n`. -/
def unit (n : Nat) (r : Int) : List Int := List.replicate n 0 ++ [r]

/-- The constant `k`. -/
def Form.const (k : Int) : Form := ⟨k, []⟩

/-- `m + r · ε_n`: for `r ≥ 0`, the interval `[m - r, m + r]` as symbol `n`. -/
def Form.sym (n : Nat) (m r : Int) : Form := ⟨m, unit n r⟩

def Form.add (x y : Form) : Form := ⟨x.c0 + y.c0, addL x.cs y.cs⟩

def Form.neg (x : Form) : Form := ⟨-x.c0, x.cs.map (- ·)⟩

def Form.sub (x y : Form) : Form := x.add y.neg

/-- The scalar multiple `k · x`. -/
def Form.smul (k : Int) (x : Form) : Form := ⟨k * x.c0, x.cs.map (k * ·)⟩

/-- The product, with the remainder `rad x · rad y` as the new symbol `n`. Sound when `n` is
fresh: `x.cs.length ≤ n` and `y.cs.length ≤ n` (`mul_sound`). -/
def Form.mul (n : Nat) (x y : Form) : Form :=
  ⟨x.c0 * y.c0,
    addL (addL (x.cs.map (y.c0 * ·)) (y.cs.map (x.c0 * ·))) (unit n (rad x.cs * rad y.cs))⟩

/-! ## The linear part -/

theorem lin_addL (xs ys : List Int) (e : Nat → Int) :
    lin (addL xs ys) e = lin xs e + lin ys e := by
  induction xs generalizing ys e with
  | nil => simp [addL, lin]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addL, lin]
    | cons y ys => simp only [addL, lin, ih, Int.add_mul]; omega

theorem lin_map_mul (k : Int) (xs : List Int) (e : Nat → Int) :
    lin (xs.map (k * ·)) e = k * lin xs e := by
  induction xs generalizing e with
  | nil => simp [lin]
  | cons x xs ih => simp only [List.map, lin, ih, Int.mul_add, Int.mul_assoc]

theorem lin_map_neg (xs : List Int) (e : Nat → Int) :
    lin (xs.map (- ·)) e = -lin xs e := by
  induction xs generalizing e with
  | nil => simp [lin]
  | cons x xs ih => simp only [List.map, lin, ih, Int.neg_mul]; omega

theorem lin_unit (n : Nat) (r : Int) (e : Nat → Int) : lin (unit n r) e = r * e n := by
  induction n generalizing e with
  | zero => simp [unit, lin]
  | succ n ih =>
    have h := ih (fun i => e (i + 1))
    simp only [unit] at h
    simp [unit, List.replicate_succ, lin, h]

/-- Scaling every symbol's numerator scales the linear part. -/
theorem lin_scale (xs : List Int) (e : Nat → Int) (k : Int) :
    lin xs (fun i => e i * k) = lin xs e * k := by
  induction xs generalizing e with
  | nil => simp [lin]
  | cons x xs ih =>
    have h := ih (fun i => e (i + 1))
    simp only [lin, h, Int.add_mul, Int.mul_assoc]

/-- The linear part of a form whose symbols are below `n` is the same rational under two
valuations that agree below `n`. -/
theorem lin_agree {n : Nat} {xs : List Int} {e' e : Nat → Int} {d' d : Int}
    (hx : xs.length ≤ n) (h : Agree n e' d' e d) : lin xs e' * d = lin xs e * d' := by
  induction xs generalizing n e' e with
  | nil => simp [lin]
  | cons x xs ih =>
    cases n with
    | zero => simp at hx
    | succ n =>
      have h0 := h 0 (by omega)
      have ht := ih (n := n) (e' := fun i => e' (i + 1)) (e := fun i => e (i + 1))
        (by simpa using hx) (fun i hi => h (i + 1) (by omega))
      simp only [lin, Int.add_mul, Int.mul_assoc, h0, ht]

theorem abs_mul_le {c t d : Int} (h1 : -d ≤ t) (h2 : t ≤ d) :
    -((c.natAbs : Int) * d) ≤ c * t ∧ c * t ≤ (c.natAbs : Int) * d := by
  rcases Int.le_total 0 c with hc | hc
  · have e : (c.natAbs : Int) = c := by omega
    have a := Int.mul_le_mul_of_nonneg_left h1 hc
    have b := Int.mul_le_mul_of_nonneg_left h2 hc
    rw [e, ← Int.mul_neg]; exact ⟨a, b⟩
  · have e : (c.natAbs : Int) = -c := by omega
    have a := Int.mul_le_mul_of_nonpos_left hc h2
    have b := Int.mul_le_mul_of_nonpos_left hc h1
    rw [e, Int.neg_mul, Int.neg_neg]
    rw [Int.mul_neg] at b
    exact ⟨a, b⟩

theorem rad_nonneg (cs : List Int) : 0 ≤ rad cs := by
  induction cs with
  | nil => simp [rad]
  | cons c cs ih => simp only [rad]; omega

/-- The linear part is at most the radius in magnitude: `|Σ c_i ε_i| ≤ Σ |c_i|`. -/
theorem lin_abs {e : Nat → Int} {d : Int} (h : Bounded e d) (cs : List Int) :
    -(rad cs * d) ≤ lin cs e ∧ lin cs e ≤ rad cs * d := by
  induction cs generalizing e with
  | nil => simp [rad, lin]
  | cons c cs ih =>
    have a := abs_mul_le (c := c) (h 0).1 (h 0).2
    have b := ih (e := fun i => e (i + 1)) (fun i => h (i + 1))
    simp only [rad, lin, Int.add_mul]
    omega

/-! ## Soundness of the exact operations -/

theorem add_sound (x y : Form) (e : Nat → Int) (d : Int) :
    (x.add y).num e d = x.num e d + y.num e d := by
  simp only [Form.num, Form.add, lin_addL, Int.add_mul]; omega

theorem neg_sound (x : Form) (e : Nat → Int) (d : Int) : x.neg.num e d = -x.num e d := by
  simp only [Form.num, Form.neg, lin_map_neg, Int.neg_mul]; omega

theorem sub_sound (x y : Form) (e : Nat → Int) (d : Int) :
    (x.sub y).num e d = x.num e d - y.num e d := by
  simp only [Form.sub, add_sound, neg_sound]; omega

theorem smul_sound (k : Int) (x : Form) (e : Nat → Int) (d : Int) :
    (x.smul k).num e d = k * x.num e d := by
  simp only [Form.num, Form.smul, lin_map_mul, Int.mul_add, Int.mul_assoc]

theorem const_sound (k : Int) (e : Nat → Int) (d : Int) : (Form.const k).num e d = k * d := by
  simp [Form.num, Form.const, lin]

/-- `sym n m r` is `m + r · ε_n`. -/
theorem sym_sound (n : Nat) (m r : Int) (e : Nat → Int) (d : Int) :
    (Form.sym n m r).num e d = m * d + r * e n := by
  simp [Form.num, Form.sym, lin_unit]

/-- A form whose symbols are below `n` has the same rational value under two valuations that
agree below `n`. -/
theorem num_agree {n : Nat} {x : Form} {e' e : Nat → Int} {d' d : Int}
    (hx : x.cs.length ≤ n) (h : Agree n e' d' e d) : x.num e' d' * d = x.num e d * d' := by
  have := lin_agree hx h
  simp only [Form.num, Int.add_mul, this, Int.mul_assoc, Int.mul_comm d' d]

/-! ## The symbols of the results -/

theorem addL_length (xs ys : List Int) : (addL xs ys).length = max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [addL]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addL]
    | cons y ys => simp only [addL, List.length_cons, ih]; omega

/-- A product at a fresh symbol `n` has the symbols `0, …, n`: one more than `n`. -/
theorem mul_length {n : Nat} {x y : Form} (hx : x.cs.length ≤ n) (hy : y.cs.length ≤ n) :
    (x.mul n y).cs.length = n + 1 := by
  simp only [Form.mul, addL_length, List.length_map, unit, List.length_append,
    List.length_replicate, List.length_singleton]
  omega

theorem add_length (x y : Form) : (x.add y).cs.length = max x.cs.length y.cs.length :=
  addL_length _ _

theorem sub_length (x y : Form) : (x.sub y).cs.length = max x.cs.length y.cs.length := by
  simp [Form.sub, Form.add, Form.neg, addL_length]

/-! ## Multiplication -/

theorem abs_mul_abs {a b A B : Int} (ha : -A ≤ a ∧ a ≤ A) (hb : -B ≤ b ∧ b ≤ B) :
    -(A * B) ≤ a * b ∧ a * b ≤ A * B := by
  have h1 : a.natAbs ≤ A.toNat := by omega
  have h2 : b.natAbs ≤ B.toNat := by omega
  have h := Nat.mul_le_mul h1 h2
  rw [← Int.natAbs_mul] at h
  have hA : (A.toNat : Int) = A := by omega
  have hB : (B.toNat : Int) = B := by omega
  have h' : ((a * b).natAbs : Int) ≤ A * B := by
    rw [← hA, ← hB, ← Int.natCast_mul]; exact Int.ofNat_le.2 h
  omega

/-- Soundness of the product. For a fresh symbol `n` and a bounded valuation `(e, d)` there
is a bounded valuation `(e', d')` that agrees with it below `n` and under which the value of
`mul n x y` is the product of the values of `x` and `y`:
`num (mul n x y) e' d' / d' = (num x e d / d) · (num y e d / d)`. -/
theorem mul_sound {n : Nat} {x y : Form} (hx : x.cs.length ≤ n) (hy : y.cs.length ≤ n)
    {e : Nat → Int} {d : Int} (hd : 0 < d) (hb : Bounded e d) :
    ∃ e' d', 0 < d' ∧ Bounded e' d' ∧ Agree n e' d' e d ∧
      (x.mul n y).num e' d' * (d * d) = x.num e d * y.num e d * d' := by
  have bx := lin_abs hb x.cs
  have byy := lin_abs hb y.cs
  have rx := rad_nonneg x.cs
  have ry := rad_nonneg y.cs
  have hprod := abs_mul_abs bx byy
  by_cases hR : 0 < rad x.cs * rad y.cs
  · -- the remainder symbol takes the value Lx · Ly / (d² · R)
    refine ⟨fun i => if i = n then lin x.cs e * lin y.cs e else e i * (d * (rad x.cs * rad y.cs)),
      d * d * (rad x.cs * rad y.cs), Int.mul_pos (Int.mul_pos hd hd) hR, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i = n
      · simp only [hi, if_true]
        have e1 : rad x.cs * d * (rad y.cs * d) = d * d * (rad x.cs * rad y.cs) := by ac_rfl
        rw [e1] at hprod; exact hprod
      · simp only [hi, if_false]
        have hk : 0 ≤ d * (rad x.cs * rad y.cs) := Int.le_of_lt (Int.mul_pos hd hR)
        have a := Int.mul_le_mul_of_nonneg_right (hb i).1 hk
        have b := Int.mul_le_mul_of_nonneg_right (hb i).2 hk
        rw [Int.neg_mul] at a
        rw [Int.mul_assoc]; exact ⟨a, b⟩
    · intro i hi
      have : i ≠ n := by omega
      simp only [this, if_false]; ac_rfl
    · have ext : ∀ {zs : List Int}, zs.length ≤ n →
          lin zs (fun i => if i = n then lin x.cs e * lin y.cs e
            else e i * (d * (rad x.cs * rad y.cs))) = lin zs e * (d * (rad x.cs * rad y.cs)) := by
        intro zs hz
        have := lin_agree (n := n) (xs := zs) (d' := 1) (d := 1)
          (e' := fun i => if i = n then lin x.cs e * lin y.cs e
            else e i * (d * (rad x.cs * rad y.cs)))
          (e := fun i => e i * (d * (rad x.cs * rad y.cs))) hz
          (fun i hi => by have : i ≠ n := by omega
                          simp [this])
        exact (by simpa using this : _ = _).trans (lin_scale zs e _)
      simp only [Form.num, Form.mul, lin_addL, lin_map_mul, lin_unit, ext hx, ext hy, if_true]
      simp only [Int.mul_add, Int.add_mul]
      ac_rfl
  · -- the radii multiply to zero, so one noise part is zero and the linear part is exact
    have hR0 : rad x.cs * rad y.cs = 0 :=
      Int.le_antisymm (Int.not_lt.1 hR) (Int.mul_nonneg rx ry)
    have hz : lin x.cs e * lin y.cs e = 0 := by
      rcases Int.mul_eq_zero.1 hR0 with h | h
      · rw [h] at bx; simp at bx
        have : lin x.cs e = 0 := by omega
        simp [this]
      · rw [h] at byy; simp at byy
        have : lin y.cs e = 0 := by omega
        simp [this]
    refine ⟨e, d, hd, hb, fun i _ => rfl, ?_⟩
    simp only [Form.num, Form.mul, lin_addL, lin_map_mul, lin_unit, hR0]
    have key : (x.c0 * d + lin x.cs e) * (y.c0 * d + lin y.cs e) =
        x.c0 * y.c0 * d * d + (y.c0 * lin x.cs e + x.c0 * lin y.cs e) * d := by
      simp only [Int.mul_add, Int.add_mul, hz]
      simp only [Int.add_zero]
      ac_rfl
    rw [key]
    simp only [Int.mul_add, Int.add_mul, Int.zero_mul, Int.add_zero]
    ac_rfl

end AffineForms
