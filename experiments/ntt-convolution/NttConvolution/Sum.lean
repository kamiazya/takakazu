/-!
# Finite sums of natural numbers

`sum n f` is `f 0 + f 1 + ... + f (n - 1)`, with the lemmas the transform needs: the sum of
equal or congruent terms, sums and products, the exchange of two sums, and the sum of terms of
which one only is non-zero.

Searched before defining: Lean core v4.19.0 has `List.sum` and `Fin.foldl`, with no lemma that
exchanges two sums or reduces a sum modulo a number; mathlib has `Finset.sum` with
`Finset.sum_comm`, `Finset.sum_ite_eq` and `Finset.mul_sum`, whose names the lemmas here
follow (`sum_comm`, `sum_ite_eq`, `mul_sum`, `sum_mul`). This package does not depend on
mathlib.

This module depends on Lean core only.
-/

namespace NttConvolution

/-- `f 0 + f 1 + ... + f (n - 1)`. -/
def sum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sum n f + f n

theorem sum_congr {n : Nat} {f g : Nat → Nat} (h : ∀ j, j < n → f j = g j) :
    sum n f = sum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sum]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n)]

/-- Sums of terms congruent modulo `m` are congruent modulo `m`. -/
theorem sum_mod_congr {m n : Nat} {f g : Nat → Nat} (h : ∀ j, j < n → f j % m = g j % m) :
    sum n f % m = sum n g % m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sum]
    rw [Nat.add_mod, ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n),
      ← Nat.add_mod]

theorem sum_add (n : Nat) (f g : Nat → Nat) : sum n (fun j => f j + g j) = sum n f + sum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum, ih]; omega

theorem mul_sum (c n : Nat) (f : Nat → Nat) : c * sum n f = sum n (fun j => c * f j) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum, Nat.mul_add, ih]

theorem sum_mul (n : Nat) (f : Nat → Nat) (c : Nat) : sum n f * c = sum n (fun j => f j * c) := by
  induction n with
  | zero => simp [sum]
  | succ n ih => simp only [sum, Nat.add_mul, ih]

theorem sum_const (n c : Nat) : sum n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sum]
  | succ n ih => simp only [sum, ih, Nat.succ_mul]

/-- Two sums can be exchanged. -/
theorem sum_comm (n k : Nat) (f : Nat → Nat → Nat) :
    sum n (fun i => sum k (fun j => f i j)) = sum k (fun j => sum n (fun i => f i j)) := by
  induction n with
  | zero => simp [sum, sum_const]
  | succ n ih =>
    simp only [sum]
    rw [ih]
    exact (sum_add k (fun j => sum n (fun i => f i j)) (fun j => f n j)).symm

/-- A sum whose terms are zero except the one of index `k` is that term. -/
theorem sum_ite_eq {n k : Nat} (hk : k < n) (f : Nat → Nat) :
    sum n (fun j => if j = k then f j else 0) = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sum]
    by_cases h : n = k
    · subst h
      rw [if_pos rfl, sum_congr (g := fun _ => 0) (fun j hj => if_neg (by omega)), sum_const]
      omega
    · rw [if_neg h, ih (by omega)]
      rfl

/-- A sum of `n` terms, each at most `c`, is at most `n * c`. -/
theorem sum_le {n c : Nat} {f : Nat → Nat} (h : ∀ j, j < n → f j ≤ c) : sum n f ≤ n * c := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    have h1 := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have h2 := h n (Nat.lt_succ_self n)
    simp only [sum, Nat.succ_mul]
    omega

end NttConvolution
