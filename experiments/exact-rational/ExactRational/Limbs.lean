import Evidentc.Ir.U64

/-!
# Natural numbers of any size as lists of `u32` limbs

A natural number is a list of 32-bit limbs, least significant first (`Limbs.toNat`). The
operations are the schoolbook ones, limb by limb, and every limb operation is one that a `u32`
target has: wrapping `+`, `-` and `*`, the comparisons `<` and `==`, a shift and a mask. The
two operations that need more than 32 bits are taken from the shared evidentc library, where
they are proven:

* the carry of a sum of two limbs, `Evidentc.Ir.U64.carry x y` (`1` if `x + y` wraps, read off
  as `x + y < x`);
* the upper word of the product of two limbs, `Evidentc.Ir.U64.mulHi x y`, built from the four
  products of their 16-bit halves (`Evidentc.Ir.U64.toNat_mulHi`: it is `⌊x · y / 2^32⌋`).

The theorems say that each operation computes the operation of `Nat` on the numbers that the
lists denote, for all lists (no bound on their length):

* `toNat_addC`, `toNat_add`: addition, with a carry limb;
* `toNat_subB`, `toNat_sub`: subtraction, where the subtrahend is not larger;
* `lt_iff`: comparison;
* `toNat_mulLimb`, `toNat_mul`: multiplication;
* `toNat_divMod`: quotient and remainder by a non-zero divisor, one bit at a time;
* `toNat_gcd`: the greatest common divisor, by Euclid's algorithm.

A list is normalized by `norm`, which drops the zero limbs at the upper end. Normalized lists
are canonical (`norm_eq_of_toNat_eq`: lists of the same number have the same `norm`), so
equality of numbers is equality of normalized lists. The length of a normalized list is the
number of base-`2^32` digits (`norm_length_le_of_lt`, `toNat_lt`), which gives the bounds on
the limbs of results: `add_length_le`, `mul_length_le`, `sub_length_le`, `div_length_le`.

What the definitions do outside the hypotheses of the theorems: `sub a b` wraps where `b` is
the larger number, and `divMod a d` for a divisor `0` returns a quotient of all ones and the
dividend as remainder, where `Nat` has `a / 0 = 0` (`ExactRational.Controls.sub_wraps`,
`ExactRational.Controls.limb_div_by_zero`). Neither is rejected.

Searched before defining: the shared evidentc library has the carry and the upper word of a
product over `BitVec 32` (`Evidentc.Ir.U64`, reused here) and 64-bit values as pairs of words,
but no value of more than 64 bits; the other experiments have fixed-width words only
(`fixed-point`, `overflow-policy`, `conversions`). Lean core v4.19.0 has `Nat` and `Int` of
any size, implemented by the runtime (GMP), which is what the lists of limbs are compared
with, not a list-of-limbs model; it has no rational number type outside `Std.Internal`.

This module depends on Lean core and `Evidentc.Ir.U64` only.
-/

namespace ExactRational

open Evidentc.Ir.U64 (carry mulHi toNat_mulHi)

/-- A limb: one `u32` word. -/
abbrev Limb := BitVec 32

namespace Limbs

/-- The number that a list of limbs denotes, least significant limb first. -/
def toNat : List Limb → Nat
  | [] => 0
  | x :: xs => x.toNat + 2 ^ 32 * toNat xs

@[simp] theorem toNat_nil : toNat [] = 0 := rfl
@[simp] theorem toNat_cons (x : Limb) (xs : List Limb) :
    toNat (x :: xs) = x.toNat + 2 ^ 32 * toNat xs := rfl

theorem toNat_one : (1 : Limb).toNat = 1 := rfl
theorem toNat_zero : (0 : Limb).toNat = 0 := rfl

/-! ## Limb steps -/

/-- A sum of two limbs and its carry are the sum of the numbers. -/
theorem add_carry (x y : Limb) :
    (x + y).toNat + 2 ^ 32 * (carry x y).toNat = x.toNat + y.toNat := by
  have := x.isLt; have := y.isLt
  have := toNat_one; have := toNat_zero
  rw [carry]
  by_cases hc : (x + y).ult x
  · rw [if_pos hc]
    rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_add] at hc
    rw [BitVec.toNat_add]; omega
  · rw [if_neg hc]
    rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_add] at hc
    rw [BitVec.toNat_add]; omega

theorem carry_le (x y : Limb) : (carry x y).toNat ≤ 1 := by
  rw [carry]; split <;> decide

/-- A sum of two limbs and a carry of at most `1`: the two carries are not both `1`. -/
theorem add_carry3 (x y c : Limb) (hc : c.toNat ≤ 1) :
    (x + y + c).toNat + 2 ^ 32 * (carry x y + carry (x + y) c).toNat =
        x.toNat + y.toNat + c.toNat ∧
      (carry x y + carry (x + y) c).toNat ≤ 1 := by
  have h1 := add_carry x y
  have h2 := add_carry (x + y) c
  have := carry_le x y; have := carry_le (x + y) c
  have := x.isLt; have := y.isLt; have := (x + y).isLt; have := (x + y + c).isLt
  rw [BitVec.toNat_add (carry x y)]
  omega

/-- `1` if `x - y` wraps, that is, `x < y`; else `0`. -/
def borrow (x y : Limb) : Limb := if x.ult y then 1 else 0

theorem sub_borrow (x y : Limb) :
    (x - y).toNat + y.toNat = x.toNat + 2 ^ 32 * (borrow x y).toNat := by
  have := x.isLt; have := y.isLt
  have := toNat_one; have := toNat_zero
  rw [borrow]
  by_cases hc : x.ult y
  · rw [if_pos hc]
    rw [BitVec.ult_iff_toNat_lt] at hc
    rw [BitVec.toNat_sub]; omega
  · rw [if_neg hc]
    rw [BitVec.ult_iff_toNat_lt] at hc
    rw [BitVec.toNat_sub]; omega

theorem borrow_le (x y : Limb) : (borrow x y).toNat ≤ 1 := by
  rw [borrow]; split <;> decide

theorem sub_borrow3 (x y c : Limb) (hc : c.toNat ≤ 1) :
    (x - y - c).toNat + y.toNat + c.toNat =
        x.toNat + 2 ^ 32 * (borrow x y + borrow (x - y) c).toNat ∧
      (borrow x y + borrow (x - y) c).toNat ≤ 1 := by
  have h1 := sub_borrow x y
  have h2 := sub_borrow (x - y) c
  have := borrow_le x y; have := borrow_le (x - y) c
  have := x.isLt; have := y.isLt; have := (x - y).isLt; have := (x - y - c).isLt
  rw [BitVec.toNat_add (borrow x y)]
  omega

/-- A product of two limbs plus a limb: the lower word, and the upper word with the carry of
the addition, which does not wrap. -/
theorem mul_step (x m c : Limb) :
    (x * m + c).toNat + 2 ^ 32 * (mulHi x m + carry (x * m) c).toNat =
      x.toNat * m.toNat + c.toNat := by
  have h := add_carry (x * m) c
  have hc := carry_le (x * m) c
  have hx := x.isLt; have hm := m.isLt; have := c.isLt
  have hp : x.toNat * m.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [BitVec.toNat_add (mulHi x m), toNat_mulHi]
  rw [BitVec.toNat_mul] at h
  generalize x.toNat * m.toNat = p at *
  simp only [Nat.reducePow, Nat.reduceSub, Nat.reduceMul] at *
  omega

/-! ## Addition -/

/-- Whether every limb is zero, that is, whether the number is `0`. -/
def isZero (l : List Limb) : Bool := l.all (· == 0)

theorem isZero_iff (l : List Limb) : isZero l = true ↔ toNat l = 0 := by
  induction l with
  | nil => simp [isZero]
  | cons x xs ih =>
    have := x.isLt
    simp only [isZero, List.all_cons, Bool.and_eq_true, beq_iff_eq] at *
    rw [ih, toNat_cons, BitVec.toNat_eq, toNat_zero]
    omega

/-- `a + c` for a limb `c`: the carry through one list; the last limb is the final carry. -/
def addCarry : List Limb → Limb → List Limb
  | [], c => [c]
  | x :: xs, c => (x + c) :: addCarry xs (carry x c)

theorem toNat_addCarry (a : List Limb) (c : Limb) :
    toNat (addCarry a c) = toNat a + c.toNat := by
  induction a generalizing c with
  | nil => simp [addCarry]
  | cons x xs ih =>
    have h := add_carry x c
    simp only [addCarry, toNat_cons, ih]
    omega

theorem addCarry_length (a : List Limb) (c : Limb) : (addCarry a c).length = a.length + 1 := by
  induction a generalizing c with
  | nil => rfl
  | cons x xs ih => simp [addCarry, ih]

/-- `a + b + c` for a carry limb `c`, limb by limb; the last limb is the final carry. Where one
list has ended, the carry goes through the rest of the other (`addCarry`). -/
def addC : List Limb → List Limb → Limb → List Limb
  | [], b, c => addCarry b c
  | x :: xs, [], c => addCarry (x :: xs) c
  | x :: xs, y :: ys, c => (x + y + c) :: addC xs ys (carry x y + carry (x + y) c)

theorem toNat_addC (a b : List Limb) (c : Limb) (hc : c.toNat ≤ 1) :
    toNat (addC a b c) = toNat a + toNat b + c.toNat := by
  induction a generalizing b c with
  | nil => rw [addC, toNat_addCarry, toNat_nil, Nat.zero_add]
  | cons x xs ih =>
    cases b with
    | nil => rw [addC, toNat_addCarry, toNat_nil, Nat.add_zero]
    | cons y ys =>
      have h := add_carry3 x y c hc
      simp only [addC, toNat_cons, ih _ _ h.2]
      omega

theorem addC_length (a b : List Limb) (c : Limb) :
    (addC a b c).length = max a.length b.length + 1 := by
  induction a generalizing b c with
  | nil => rw [addC, addCarry_length]; simp
  | cons x xs ih =>
    cases b with
    | nil => rw [addC, addCarry_length]; simp
    | cons y ys => simp only [addC, List.length_cons, ih]; omega

/-! ## Normal form -/

/-- Drop the zero limbs at the upper end. -/
def norm : List Limb → List Limb
  | [] => []
  | x :: xs => if (norm xs).isEmpty && x == 0 then [] else x :: norm xs

@[simp] theorem toNat_norm (l : List Limb) : toNat (norm l) = toNat l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [norm]
    split
    · rename_i h
      simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
      rw [toNat_cons, ← ih, h.1, h.2]; rfl
    · rw [toNat_cons, toNat_cons, ih]

theorem norm_eq_nil_of_toNat_eq_zero {l : List Limb} (h : toNat l = 0) : norm l = [] := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have := x.isLt
    rw [toNat_cons] at h
    have hx : x = 0 := by rw [BitVec.toNat_eq, toNat_zero]; omega
    rw [norm, ih (by omega), hx]; rfl

theorem norm_length_le (l : List Limb) : (norm l).length ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [norm]
    split
    · simp
    · simp only [List.length_cons]; omega

/-- Normalized lists are canonical: two lists of the same number have the same normal form. -/
theorem norm_eq_of_toNat_eq {a b : List Limb} (h : toNat a = toNat b) : norm a = norm b := by
  induction a generalizing b with
  | nil => rw [norm_eq_nil_of_toNat_eq_zero h.symm]; rfl
  | cons x xs ih =>
    cases b with
    | nil => rw [norm_eq_nil_of_toNat_eq_zero h]; rfl
    | cons y ys =>
      have := x.isLt; have := y.isLt
      rw [toNat_cons, toNat_cons] at h
      have hxy : x = y := by rw [BitVec.toNat_eq]; omega
      have ht : toNat xs = toNat ys := by omega
      rw [norm, norm, ih ht, hxy]

theorem norm_norm (l : List Limb) : norm (norm l) = norm l :=
  norm_eq_of_toNat_eq (toNat_norm l)

/-- A number is below `2^(32 · length)`. -/
theorem toNat_lt (l : List Limb) : toNat l < 2 ^ (32 * l.length) := by
  induction l with
  | nil => decide
  | cons x xs ih =>
    have := x.isLt
    rw [toNat_cons, List.length_cons, Nat.mul_succ, Nat.pow_add]
    generalize 2 ^ (32 * xs.length) = p at *
    simp only [Nat.reducePow] at *
    omega

/-- The normal form of a number below `2^(32 · k)` has at most `k` limbs. -/
theorem norm_length_le_of_lt {l : List Limb} {k : Nat} (h : toNat l < 2 ^ (32 * k)) :
    (norm l).length ≤ k := by
  induction l generalizing k with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    cases k with
    | zero =>
      rw [norm_eq_nil_of_toNat_eq_zero (by simpa using h)]; exact Nat.le_refl _
    | succ k =>
      have := x.isLt
      rw [toNat_cons, Nat.mul_succ, Nat.pow_add] at h
      have hk : toNat xs < 2 ^ (32 * k) := by
        generalize 2 ^ (32 * k) = p at *
        simp only [Nat.reducePow] at *
        omega
      have := ih hk
      have := norm_length_le (x :: xs)
      rw [norm]
      split
      · simp
      · simp only [List.length_cons]; omega

/-- A non-empty normal form has `2^(32 · (length - 1)) ≤` its number: the bound of
`norm_length_le_of_lt` is the least. -/
theorem le_toNat_norm (l : List Limb) (h : norm l ≠ []) :
    2 ^ (32 * ((norm l).length - 1)) ≤ toNat l := by
  induction l with
  | nil => exact absurd rfl h
  | cons x xs ih =>
    have := x.isLt
    rw [norm] at h ⊢
    split
    · rename_i hz; rw [if_pos hz] at h; exact absurd rfl h
    · rename_i hz
      simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq, not_and] at hz
      rw [toNat_cons, List.length_cons, Nat.add_sub_cancel]
      by_cases hn : norm xs = []
      · have hx : x ≠ 0 := hz hn
        rw [BitVec.toNat_ne, toNat_zero] at hx
        rw [hn]; simp only [List.length_nil, Nat.mul_zero, Nat.pow_zero]; omega
      · have := ih hn
        have hl : (norm xs).length = ((norm xs).length - 1) + 1 := by
          have : (norm xs).length ≠ 0 := by
            intro h0; exact hn (List.length_eq_zero_iff.mp h0)
          omega
        rw [hl, Nat.mul_succ, Nat.pow_add]
        generalize 2 ^ (32 * ((norm xs).length - 1)) = p at *
        simp only [Nat.reducePow] at *
        omega

/-- The sum, normalized. -/
def add (a b : List Limb) : List Limb := norm (addC a b 0)

@[simp] theorem toNat_add (a b : List Limb) : toNat (add a b) = toNat a + toNat b := by
  rw [add, toNat_norm, toNat_addC _ _ _ (by decide)]; rfl

/-- A sum has at most one limb more than the longer operand. -/
theorem add_length_le (a b : List Limb) : (add a b).length ≤ max a.length b.length + 1 := by
  have := norm_length_le (addC a b 0)
  rw [addC_length] at this
  exact this

/-! ## Comparison and subtraction -/

/-- `a < b` as numbers, from the least significant limb: `acc` is the answer for the limbs
already read, replaced wherever two limbs differ. Where one list has ended, the rest of the
other decides unless it is zero. -/
def ltAcc : List Limb → List Limb → Bool → Bool
  | [], b, acc => if isZero b then acc else true
  | x :: xs, [], acc => if isZero (x :: xs) then acc else false
  | x :: xs, y :: ys, acc => ltAcc xs ys (if x == y then acc else x.ult y)

theorem ltAcc_iff (a b : List Limb) (acc : Bool) :
    ltAcc a b acc = true ↔ toNat a < toNat b ∨ (toNat a = toNat b ∧ acc = true) := by
  induction a generalizing b acc with
  | nil =>
    rw [ltAcc, toNat_nil]
    by_cases hz : isZero b = true
    · rw [if_pos hz, (isZero_iff b).mp hz]
      constructor
      · intro h; exact Or.inr ⟨rfl, h⟩
      · intro h
        rcases h with h | ⟨_, h⟩
        · exact absurd h (Nat.lt_irrefl 0)
        · exact h
    · rw [if_neg hz]
      have : toNat b ≠ 0 := mt (isZero_iff b).mpr hz
      constructor
      · intro _; exact Or.inl (by omega)
      · intro _; rfl
  | cons x xs ih =>
    have := x.isLt
    cases b with
    | nil =>
      rw [ltAcc, toNat_nil]
      by_cases hz : isZero (x :: xs) = true
      · rw [if_pos hz, (isZero_iff _).mp hz]
        constructor
        · intro h; exact Or.inr ⟨rfl, h⟩
        · intro h
          rcases h with h | ⟨_, h⟩
          · exact absurd h (Nat.lt_irrefl 0)
          · exact h
      · rw [if_neg hz]
        have hne : toNat (x :: xs) ≠ 0 := mt (isZero_iff _).mpr hz
        constructor
        · intro h; exact absurd h (by decide)
        · intro h
          rcases h with h | ⟨h, _⟩
          · exact absurd h (Nat.not_lt_zero _)
          · exact absurd h hne
    | cons y ys =>
      have := y.isLt
      rw [ltAcc, ih, toNat_cons, toNat_cons]
      by_cases hxy : x = y
      · subst hxy
        simp only [beq_self_eq_true, if_true]
        have e1 : x.toNat + 2 ^ 32 * toNat xs < x.toNat + 2 ^ 32 * toNat ys ↔
            toNat xs < toNat ys := by omega
        have e2 : x.toNat + 2 ^ 32 * toNat xs = x.toNat + 2 ^ 32 * toNat ys ↔
            toNat xs = toNat ys := by omega
        rw [e1, e2]
      · have hxy' : x.toNat ≠ y.toNat := fun h => hxy (BitVec.eq_of_toNat_eq h)
        have h1 : (x == y) = false := by simpa using hxy
        rw [h1]
        simp only [Bool.false_eq_true, if_false, BitVec.ult_iff_toNat_lt]
        have e2 : ¬ (x.toNat + 2 ^ 32 * toNat xs = y.toNat + 2 ^ 32 * toNat ys) := by omega
        have e1 : x.toNat + 2 ^ 32 * toNat xs < y.toNat + 2 ^ 32 * toNat ys ↔
            (toNat xs < toNat ys ∨ (toNat xs = toNat ys ∧ x.toNat < y.toNat)) := by omega
        rw [e1]
        constructor
        · intro h; exact Or.inl h
        · intro h
          rcases h with h | ⟨h, _⟩
          · exact h
          · exact absurd h e2

/-- `a < b` as numbers. -/
def lt (a b : List Limb) : Bool := ltAcc a b false

theorem lt_iff (a b : List Limb) : lt a b = true ↔ toNat a < toNat b := by
  rw [lt, ltAcc_iff]
  constructor
  · intro h
    rcases h with h | ⟨_, h⟩
    · exact h
    · exact absurd h (by decide)
  · intro h; exact Or.inl h

/-- `a - b - c` for a borrow limb `c`, limb by limb, with the length of `a`. It is the
difference where `b + c ≤ a` (`toNat_subB`); elsewhere it wraps. -/
def subB : List Limb → List Limb → Limb → List Limb
  | [], _, _ => []
  | x :: xs, [], c => (x - c) :: subB xs [] (borrow x c)
  | x :: xs, y :: ys, c => (x - y - c) :: subB xs ys (borrow x y + borrow (x - y) c)

theorem toNat_subB (a b : List Limb) (c : Limb) (hc : c.toNat ≤ 1)
    (h : toNat b + c.toNat ≤ toNat a) : toNat (subB a b c) = toNat a - toNat b - c.toNat := by
  induction a generalizing b c with
  | nil => simp only [toNat_nil] at h; simp only [subB, toNat_nil]; omega
  | cons x xs ih =>
    have := x.isLt; have := c.isLt
    cases b with
    | nil =>
      have h1 := sub_borrow x c
      have h2 := borrow_le x c
      have := (x - c).isLt
      simp only [toNat_cons, toNat_nil] at h
      have ih' := ih [] (borrow x c) h2 (by simp only [toNat_nil]; omega)
      simp only [subB, toNat_cons, toNat_nil, ih'] at *
      omega
    | cons y ys =>
      have := y.isLt
      have h1 := sub_borrow3 x y c hc
      have := (x - y - c).isLt
      simp only [toNat_cons] at h
      have ih' := ih ys _ h1.2 (by omega)
      simp only [subB, toNat_cons, ih']
      omega

theorem subB_length (a b : List Limb) (c : Limb) : (subB a b c).length = a.length := by
  induction a generalizing b c with
  | nil => rfl
  | cons x xs ih => cases b <;> simp [subB, ih]

/-- The difference `a - b`, normalized; for `b ≤ a` (`toNat_sub`). -/
def sub (a b : List Limb) : List Limb := norm (subB a b 0)

theorem toNat_sub (a b : List Limb) (h : toNat b ≤ toNat a) :
    toNat (sub a b) = toNat a - toNat b := by
  rw [sub, toNat_norm, toNat_subB _ _ _ (by decide) (by simpa [toNat_zero] using h)]; rfl

theorem sub_length_le (a b : List Limb) : (sub a b).length ≤ a.length := by
  have := norm_length_le (subB a b 0)
  rw [subB_length] at this
  exact this

/-! ## Multiplication -/

/-- `a · m + c` for limbs `m` and `c`; the last limb is the final carry. -/
def mulLimb : List Limb → Limb → Limb → List Limb
  | [], _, c => [c]
  | x :: xs, m, c => (x * m + c) :: mulLimb xs m (mulHi x m + carry (x * m) c)

theorem toNat_mulLimb (a : List Limb) (m c : Limb) :
    toNat (mulLimb a m c) = toNat a * m.toNat + c.toNat := by
  induction a generalizing c with
  | nil => simp [mulLimb]
  | cons x xs ih =>
    have h := mul_step x m c
    rw [mulLimb, toNat_cons, ih, toNat_cons, Nat.add_mul, Nat.mul_assoc]
    rw [Nat.mul_add]
    omega

theorem mulLimb_length (a : List Limb) (m c : Limb) : (mulLimb a m c).length = a.length + 1 := by
  induction a generalizing c with
  | nil => rfl
  | cons x xs ih => simp [mulLimb, ih]

/-- The product, row by row: `a · (y + 2^32 · ys) = a · y + 2^32 · (a · ys)`. Not normalized. -/
def mulRows (a : List Limb) : List Limb → List Limb
  | [] => []
  | y :: ys => addC (mulLimb a y 0) (0 :: mulRows a ys) 0

theorem toNat_mulRows (a b : List Limb) : toNat (mulRows a b) = toNat a * toNat b := by
  induction b with
  | nil => rfl
  | cons y ys ih =>
    rw [mulRows, toNat_addC _ _ _ (by decide), toNat_mulLimb, toNat_cons, ih, toNat_cons,
      Nat.mul_add, Nat.mul_left_comm]
    simp only [toNat_zero]
    omega

/-- The product, normalized. -/
def mul (a b : List Limb) : List Limb := norm (mulRows a b)

@[simp] theorem toNat_mul (a b : List Limb) : toNat (mul a b) = toNat a * toNat b := by
  rw [mul, toNat_norm, toNat_mulRows]

/-- A product has at most as many limbs as its operands together. -/
theorem mul_length_le (a b : List Limb) : (mul a b).length ≤ a.length + b.length := by
  apply norm_length_le_of_lt
  rw [toNat_mulRows, Nat.mul_add, Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (toNat_lt a) (toNat_lt b)

/-! ## Division with remainder

One bit of the dividend at a time, from the most significant: the remainder is doubled, the
bit is added, and the divisor is subtracted where it fits. This is the slowest correct
division (one comparison and at most one subtraction of full length per bit); it is chosen
because every step is an addition, a comparison or a subtraction already proven above. -/

/-- Bit `i` of a limb, as a limb: `(x >> i) & 1`. -/
def bit (x : Limb) (i : Nat) : Limb := (x >>> i) &&& 1

theorem toNat_bit (x : Limb) (i : Nat) : (bit x i).toNat = x.toNat / 2 ^ i % 2 := by
  rw [bit, BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.and_one_is_mod _

/-- The bits `n - 1, ..., 0` of a limb, most significant first. -/
def bitsFrom (x : Limb) : Nat → List Limb
  | 0 => []
  | n + 1 => bit x n :: bitsFrom x n

/-- `2 · r + b` for a bit `b`, normalized. -/
def double (r : List Limb) (b : Limb) : List Limb := norm (addC r r b)

theorem toNat_double (r : List Limb) (b : Limb) (hb : b.toNat ≤ 1) :
    toNat (double r b) = 2 * toNat r + b.toNat := by
  rw [double, toNat_norm, toNat_addC _ _ _ hb]; omega

/-- One step of the division by `d`: `(q, r)` becomes the quotient and remainder of
`2 · (q · d + r) + b`. -/
def divStep (d : List Limb) (qr : List Limb × List Limb) (b : Limb) : List Limb × List Limb :=
  let r := double qr.2 b
  if lt r d then (double qr.1 0, r) else (double qr.1 1, sub r d)

/-- `(q, r)` is the quotient and the remainder of `p` by the number of `d`. -/
def IsDivMod (d : List Limb) (p : Nat) (qr : List Limb × List Limb) : Prop :=
  p = toNat qr.1 * toNat d + toNat qr.2 ∧ toNat qr.2 < toNat d

theorem divStep_spec {d : List Limb} {p : Nat} {qr : List Limb × List Limb} {b : Limb}
    (hb : b.toNat ≤ 1) (h : IsDivMod d p qr) : IsDivMod d (2 * p + b.toNat) (divStep d qr b) := by
  obtain ⟨h1, h2⟩ := h
  have hr := toNat_double qr.2 b hb
  unfold divStep
  simp only []
  by_cases hlt : lt (double qr.2 b) d = true
  · rw [if_pos hlt]
    rw [lt_iff] at hlt
    refine ⟨?_, hlt⟩
    simp only [toNat_double qr.1 0 (by decide), toNat_zero, Nat.add_zero, hr, Nat.mul_assoc]
    omega
  · rw [if_neg hlt]
    rw [lt_iff] at hlt
    have hs := toNat_sub (double qr.2 b) d (by omega)
    refine ⟨?_, by simp only [hs]; omega⟩
    simp only [toNat_double qr.1 1 (by decide), toNat_one, hs, hr, Nat.add_mul, Nat.mul_assoc,
      Nat.one_mul]
    omega

theorem bitsFrom_spec {d : List Limb} (x : Limb) (n : Nat) {p : Nat}
    {qr : List Limb × List Limb} (h : IsDivMod d p qr) :
    IsDivMod d (p * 2 ^ n + x.toNat % 2 ^ n) ((bitsFrom x n).foldl (divStep d) qr) := by
  induction n generalizing p qr with
  | zero => simpa [bitsFrom, Nat.mod_one] using h
  | succ n ih =>
    have hb : (bit x n).toNat ≤ 1 := by rw [toNat_bit]; omega
    have := ih (divStep_spec hb h)
    rw [bitsFrom, List.foldl_cons]
    have e : p * 2 ^ (n + 1) + x.toNat % 2 ^ (n + 1) =
        (2 * p + (bit x n).toNat) * 2 ^ n + x.toNat % 2 ^ n := by
      rw [Nat.mod_pow_succ, toNat_bit, Nat.pow_succ, Nat.add_mul, Nat.mul_assoc,
        Nat.mul_comm (2 ^ n) (x.toNat / 2 ^ n % 2)]
      generalize 2 ^ n = t
      generalize x.toNat / t % 2 * t = u
      generalize x.toNat % t = v
      have h : p * (t * 2) = 2 * (p * t) := by rw [Nat.mul_comm t 2, Nat.mul_left_comm]
      rw [h]
      omega
    rw [e]; exact this

/-- The quotient and the remainder of `a` by `d` (not normalized as a pair; each is). For a
divisor `0` the result is not specified (`toNat_divMod` assumes a non-zero divisor). -/
def divMod (a d : List Limb) : List Limb × List Limb :=
  a.foldr (fun x qr => (bitsFrom x 32).foldl (divStep d) qr) ([], [])

theorem divMod_cons (x : Limb) (xs d : List Limb) :
    divMod (x :: xs) d = (bitsFrom x 32).foldl (divStep d) (divMod xs d) := by
  simp only [divMod, List.foldr_cons]

theorem divMod_spec (a d : List Limb) (hd : 0 < toNat d) : IsDivMod d (toNat a) (divMod a d) := by
  induction a with
  | nil => exact ⟨by simp [divMod], by simpa [divMod] using hd⟩
  | cons x xs ih =>
    have := bitsFrom_spec x 32 ih
    have hx : x.toNat % 2 ^ 32 = x.toNat := Nat.mod_eq_of_lt x.isLt
    rw [hx, Nat.mul_comm, Nat.add_comm] at this
    rw [divMod_cons, toNat_cons]
    exact this

theorem toNat_divMod (a d : List Limb) (hd : 0 < toNat d) :
    toNat (divMod a d).1 = toNat a / toNat d ∧ toNat (divMod a d).2 = toNat a % toNat d := by
  obtain ⟨h1, h2⟩ := divMod_spec a d hd
  have hq : toNat a / toNat d = toNat (divMod a d).1 := by
    rw [h1, Nat.mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt h2, Nat.add_zero]
  have hm : toNat a % toNat d = toNat (divMod a d).2 := by
    rw [h1, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
  exact ⟨hq.symm, hm.symm⟩

/-- The quotient, normalized. -/
def div (a d : List Limb) : List Limb := norm (divMod a d).1

theorem toNat_div (a d : List Limb) (hd : 0 < toNat d) : toNat (div a d) = toNat a / toNat d := by
  rw [div, toNat_norm, (toNat_divMod a d hd).1]

/-- A quotient by a non-zero divisor has at most as many limbs as the dividend. -/
theorem div_length_le (a d : List Limb) (hd : 0 < toNat d) : (div a d).length ≤ a.length := by
  apply norm_length_le_of_lt
  rw [(toNat_divMod a d hd).1]
  exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (toNat_lt a)

/-! ## Greatest common divisor -/

/-- Euclid's algorithm with a bound on the number of steps. -/
def gcdFuel : Nat → List Limb → List Limb → List Limb
  | 0, a, _ => norm a
  | fuel + 1, a, b => if isZero b then norm a else gcdFuel fuel b (divMod a b).2

theorem toNat_gcdFuel (fuel : Nat) (a b : List Limb) (h : toNat b < fuel) :
    toNat (gcdFuel fuel a b) = Nat.gcd (toNat a) (toNat b) := by
  induction fuel generalizing a b with
  | zero => omega
  | succ fuel ih =>
    rw [gcdFuel]
    by_cases hz : isZero b = true
    · rw [if_pos hz]
      rw [isZero_iff] at hz
      rw [toNat_norm, hz, Nat.gcd_zero_right]
    · rw [if_neg hz]
      rw [isZero_iff] at hz
      have hd : 0 < toNat b := by omega
      have hm := (toNat_divMod a b hd).2
      have := Nat.mod_lt (toNat a) hd
      rw [ih _ _ (by omega), hm, Nat.gcd_comm (toNat a), Nat.gcd_rec (toNat b) (toNat a),
        Nat.gcd_comm]

/-- The greatest common divisor, normalized: Euclid's algorithm, `gcd a b = gcd b (a mod b)`
until `b = 0`, with a bound on the steps, the number of `b` plus one, which makes the
definition a structural recursion that the kernel evaluates. The bound is enough for the
result to be the greatest common divisor (`toNat_gcd`: each remainder is smaller than its
divisor). The bound is a `Nat`, not a list of limbs: a target would run the loop
`while b ≠ 0` instead, and that this loop returns the same list is not proven here. -/
def gcd (a b : List Limb) : List Limb := gcdFuel (toNat b + 1) a b

theorem toNat_gcd (a b : List Limb) : toNat (gcd a b) = Nat.gcd (toNat a) (toNat b) :=
  toNat_gcdFuel _ a b (Nat.lt_succ_self _)

end Limbs

end ExactRational
