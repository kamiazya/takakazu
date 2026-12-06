import SemiringGraph.Semiring

/-!
# Dense matrices and vectors over a semiring

A matrix is a function `Nat → Nat → α` and a vector a function `Nat → α`; the dimension `n` is an
explicit argument, and the sums run over the indices below `n`. `sumR S n f` adds `f 0`, …,
`f (n - 1)` from `S.zero`, from left to right.

* `mmul_assoc`, `mpow_add`: the product is associative, and the powers add up;
* `viter_unit`: `k` vector-matrix products from the unit vector of `s` give the row `s` of the
  `k`-th power;
* `atMost_eq_sum`: for an idempotent addition, the `k`-th power of `ident ⊕ A` is the sum of the
  powers `A^d` for `d ≤ k` (the walks of at most `k` edges);
* `hom_mpow`, `hom_atMost`: a homomorphism commutes with the powers.
-/

namespace SemiringGraph

variable {α : Type}

abbrev Mat (α : Type) := Nat → Nat → α
abbrev Vec (α : Type) := Nat → α

/-- `f 0 ⊕ … ⊕ f (n - 1)`, from `S.zero`, left to right. -/
def sumR (S : SR α) : Nat → (Nat → α) → α
  | 0, _ => S.zero
  | n + 1, f => S.add (sumR S n f) (f n)

def ident (S : SR α) : Mat α := fun i j => if i = j then S.one else S.zero

def unit (S : SR α) (s : Nat) : Vec α := ident S s

def madd (S : SR α) (A B : Mat α) : Mat α := fun i j => S.add (A i j) (B i j)

def mmul (S : SR α) (n : Nat) (A B : Mat α) : Mat α :=
  fun i j => sumR S n fun l => S.mul (A i l) (B l j)

def vmul (S : SR α) (n : Nat) (x : Vec α) (A : Mat α) : Vec α :=
  fun j => sumR S n fun l => S.mul (x l) (A l j)

/-- `A^k`: `k` products from `ident`. -/
def mpow (S : SR α) (n : Nat) (A : Mat α) : Nat → Mat α
  | 0 => ident S
  | k + 1 => mmul S n (mpow S n A k) A

/-- `k` vector-matrix products from `x`. -/
def viter (S : SR α) (n : Nat) (A : Mat α) (x : Vec α) : Nat → Vec α
  | 0 => x
  | k + 1 => vmul S n (viter S n A x k) A

/-- `(ident ⊕ A)^k`: walks of at most `k` edges. -/
def atMost (S : SR α) (n : Nat) (A : Mat α) (k : Nat) : Mat α := mpow S n (madd S (ident S) A) k

section Lawful

variable {S : SR α} (h : S.Lawful)
include h

omit h in
theorem sumR_congr {n : Nat} {f g : Nat → α} (hfg : ∀ l, l < n → f l = g l) :
    sumR S n f = sumR S n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumR]
    rw [ih (fun l hl => hfg l (by omega)), hfg n (by omega)]

theorem sumR_zero (n : Nat) : sumR S n (fun _ => S.zero) = S.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumR, ih, h.zero_add]

theorem sumR_add (n : Nat) (f g : Nat → α) :
    sumR S n (fun l => S.add (f l) (g l)) = S.add (sumR S n f) (sumR S n g) := by
  haveI : Std.Associative S.add := ⟨h.add_assoc⟩
  haveI : Std.Commutative S.add := ⟨h.add_comm⟩
  induction n with
  | zero => simp only [sumR, h.zero_add]
  | succ n ih => simp only [sumR, ih]; ac_rfl

theorem mul_sumR (a : α) (n : Nat) (f : Nat → α) :
    S.mul a (sumR S n f) = sumR S n (fun l => S.mul a (f l)) := by
  induction n with
  | zero => exact h.mul_zero a
  | succ n ih => simp only [sumR, h.left_distrib, ih]

theorem sumR_mul (a : α) (n : Nat) (f : Nat → α) :
    S.mul (sumR S n f) a = sumR S n (fun l => S.mul (f l) a) := by
  induction n with
  | zero => exact h.zero_mul a
  | succ n ih => simp only [sumR, h.right_distrib, ih]

theorem sumR_swap (n m : Nat) (f : Nat → Nat → α) :
    sumR S n (fun i => sumR S m (fun j => f i j)) = sumR S m (fun j => sumR S n (fun i => f i j)) := by
  induction n with
  | zero => simp only [sumR]; exact (sumR_zero h m).symm
  | succ n ih => simp only [sumR, ih]; exact (sumR_add h m _ _).symm

/-- Only the term at `i < n` is not zero. -/
theorem sumR_single {n i : Nat} (hi : i < n) (f : Nat → α) :
    sumR S n (fun l => if l = i then f l else S.zero) = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumR]
    by_cases hin : i = n
    · subst hin
      rw [sumR_congr (g := fun _ => S.zero) (fun l hl => by simp only [show l ≠ i by omega,
        if_false]), sumR_zero h, h.zero_add]; simp
    · rw [ih (by omega)]; simp only [show n ≠ i from fun e => hin e.symm, if_false]
      rw [h.add_comm, h.zero_add]

theorem ident_mul {n i : Nat} (hi : i < n) (B : Nat → α) :
    sumR S n (fun l => S.mul (ident S i l) (B l)) = B i := by
  rw [← sumR_single h hi B]
  apply sumR_congr; intro l _
  simp only [ident]
  by_cases e : l = i
  · subst e; simp [h.one_mul]
  · simp only [show ¬ i = l from fun e' => e e'.symm, e, if_false, h.zero_mul]

theorem mul_ident {n j : Nat} (hj : j < n) (A : Nat → α) :
    sumR S n (fun l => S.mul (A l) (ident S l j)) = A j := by
  rw [← sumR_single h hj A]
  apply sumR_congr; intro l _
  simp only [ident]
  by_cases e : l = j
  · subst e; simp [h.mul_one]
  · simp only [e, if_false, h.mul_zero]

theorem mmul_assoc (n : Nat) (A B C : Mat α) (i j : Nat) :
    mmul S n (mmul S n A B) C i j = mmul S n A (mmul S n B C) i j := by
  simp only [mmul, sumR_mul h, mul_sumR h, h.mul_assoc]
  exact sumR_swap h n n _

omit h in
theorem mmul_congr_left {n : Nat} {A A' : Mat α} (i j : Nat) (hA : ∀ l, l < n → A i l = A' i l)
    (B : Mat α) : mmul S n A B i j = mmul S n A' B i j := by
  unfold mmul; exact sumR_congr fun l hl => by rw [hA l hl]

/-- The powers add up, on indices below `n`. -/
theorem mpow_add (n : Nat) (A : Mat α) (a b : Nat) {r c : Nat} (hc : c < n) :
    mpow S n A (a + b) r c = mmul S n (mpow S n A a) (mpow S n A b) r c := by
  induction b generalizing c with
  | zero => exact (mul_ident h hc _).symm
  | succ b ih =>
    show mmul S n (mpow S n A (a + b)) A r c = _
    rw [mmul_congr_left r c (fun l hl => ih hl), mmul_assoc h]; rfl

omit h in
/-- `k` products from the unit vector of `s` give the row `s` of the `k`-th power. -/
theorem viter_unit (n : Nat) (A : Mat α) (s k : Nat) :
    viter S n A (unit S s) k = mpow S n A k s := by
  induction k with
  | zero => rfl
  | succ k ih => funext j; simp only [viter, vmul, ih]; rfl

/-- With an idempotent addition, a sum and its shift by one overlap in all but the ends. -/
theorem sumR_shift (hi : S.Idem) (f : Nat → α) (k : Nat) :
    S.add (sumR S (k + 1) f) (sumR S (k + 1) (fun d => f (d + 1))) = sumR S (k + 2) f := by
  haveI : Std.Associative S.add := ⟨h.add_assoc⟩
  haveI : Std.Commutative S.add := ⟨h.add_comm⟩
  induction k with
  | zero => simp only [sumR, h.zero_add]
  | succ k ih =>
    have e : S.add (sumR S (k + 2) f) (sumR S (k + 2) (fun d => f (d + 1))) =
        S.add (S.add (S.add (sumR S (k + 1) f) (sumR S (k + 1) (fun d => f (d + 1))))
          (f (k + 1))) (f (k + 2)) := by
      simp only [sumR]; ac_rfl
    rw [e, ih]
    show S.add (S.add (S.add (sumR S (k + 1) f) (f (k + 1))) (f (k + 1))) (f (k + 2)) =
      S.add (S.add (sumR S (k + 1) f) (f (k + 1))) (f (k + 2))
    rw [h.add_assoc (sumR S (k + 1) f) (f (k + 1)) (f (k + 1)), hi]

/-- For an idempotent addition, `(ident ⊕ A)^k` is the sum of `A^d` for `d ≤ k`. -/
theorem atMost_eq_sum (hi : S.Idem) (n : Nat) (A : Mat α) (k : Nat) {r c : Nat}
    (hc : c < n) :
    atMost S n A k r c = sumR S (k + 1) (fun d => mpow S n A d r c) := by
  induction k generalizing c with
  | zero => simp only [atMost, mpow, sumR, h.zero_add]
  | succ k ih =>
    show mmul S n (atMost S n A k) (madd S (ident S) A) r c = _
    rw [mmul_congr_left r c (A' := fun r' l => sumR S (k + 1) (fun d => mpow S n A d r' l))
      (fun l hl => ih hl)]
    simp only [mmul, madd, h.left_distrib, sumR_add h, sumR_mul h]
    rw [sumR_swap h n (k + 1), sumR_swap h n (k + 1)]
    rw [sumR_congr (fun d _ => mul_ident h hc (fun l => mpow S n A d r l))]
    exact sumR_shift h hi _ k

end Lawful

/-! ## Homomorphisms -/

section Hom

variable {β : Type} {S : SR α} {T : SR β} {f : α → β} (hf : SR.Hom S T f)
include hf

theorem hom_sumR (n : Nat) (g : Nat → α) : f (sumR S n g) = sumR T n (fun l => f (g l)) := by
  induction n with
  | zero => exact hf.map_zero
  | succ n ih => simp only [sumR, hf.map_add, ih]

theorem hom_ident (i j : Nat) : f (ident S i j) = ident T i j := by
  unfold ident; split
  · exact hf.map_one
  · exact hf.map_zero

theorem hom_mpow (n : Nat) (A : Mat α) (k i j : Nat) :
    f (mpow S n A k i j) = mpow T n (fun u v => f (A u v)) k i j := by
  induction k generalizing j with
  | zero => exact hom_ident hf i j
  | succ k ih => simp only [mpow, mmul, hom_sumR hf, hf.map_mul, ih]

theorem hom_atMost (n : Nat) (A : Mat α) (k i j : Nat) :
    f (atMost S n A k i j) = atMost T n (fun u v => f (A u v)) k i j := by
  unfold atMost
  rw [hom_mpow hf]
  congr 1; funext u v; simp only [madd, hf.map_add, hom_ident hf]

end Hom

end SemiringGraph
