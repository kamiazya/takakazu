import NttConvolution.Transform

/-!
# Associativity of the cyclic convolution

`NttConvolution.cconv` is the cyclic convolution over the natural numbers. Its associativity
is proven here exactly, for every length, with no modulus: both groupings are the triple sum
of `a p * b q * c j` over `(p + q + j) % n = k` (`cconv_assoc_left`, `cconv_assoc_right`).

Searched before proving: `experiments/ntt-convolution` proves no associativity and no
commutativity of `cconv`, and no other experiment defines a convolution. The proof uses the
sum lemmas of `NttConvolution.Sum` (`sum_congr`, `sum_comm`, `sum_ite_eq`, `sum_mul`,
`mul_sum`, `sum_const`); none is reproven.

This module depends on Lean core and `NttConvolution` only.
-/

namespace ConvFusion

open NttConvolution

/-- A sum whose terms below `n` are zero is zero. -/
theorem sum_eq_zero {n : Nat} {f : Nat → Nat} (h : ∀ j, j < n → f j = 0) : sum n f = 0 := by
  rw [sum_congr (g := fun _ => 0) h, sum_const, Nat.mul_zero]

/-- The triple sum of `a p * b q * c j` over `p, q, j < n` with `(p + q + j) % n = k`. -/
def triple (n : Nat) (a b c : Nat → Nat) (k : Nat) : Nat :=
  sum n (fun p => sum n (fun q => sum n (fun j =>
    if (p + q + j) % n = k then a p * b q * c j else 0)))

/-- The left grouping is the triple sum. -/
theorem cconv_assoc_left (n : Nat) (a b c : Nat → Nat) (k : Nat) :
    cconv n (cconv n a b) c k = triple n a b c k := by
  -- Each term of the outer convolution, as a double sum selecting `l = (p + q) % n`.
  have e1 : ∀ l j, (if (l + j) % n = k then cconv n a b l * c j else 0) =
      sum n (fun p => sum n (fun q => if l = (p + q) % n then
        (if (l + j) % n = k then a p * b q * c j else 0) else 0)) := by
    intro l j
    by_cases h : (l + j) % n = k
    · rw [if_pos h, cconv, sum_mul]
      apply sum_congr
      intro p _
      rw [sum_mul]
      apply sum_congr
      intro q _
      by_cases h2 : (p + q) % n = l
      · rw [if_pos h2, if_pos h2.symm, if_pos h]
      · rw [if_neg h2, if_neg (fun e => h2 e.symm), Nat.zero_mul]
    · rw [if_neg h]
      exact (sum_eq_zero fun p _ => sum_eq_zero fun q _ => by simp [h]).symm
  have h1 : cconv n (cconv n a b) c k =
      sum n (fun j => sum n (fun p => sum n (fun q =>
        if ((p + q) % n + j) % n = k then a p * b q * c j else 0))) := by
    rw [cconv, sum_congr (fun l _ => sum_congr (fun j _ => e1 l j)), sum_comm]
    apply sum_congr
    intro j _
    rw [sum_comm]
    apply sum_congr
    intro p hp
    rw [sum_comm]
    apply sum_congr
    intro q _
    exact sum_ite_eq (Nat.mod_lt _ (by omega))
      (fun l => if (l + j) % n = k then a p * b q * c j else 0)
  rw [h1, sum_comm, triple]
  apply sum_congr
  intro p _
  rw [sum_comm]
  apply sum_congr
  intro q _
  apply sum_congr
  intro j _
  rw [Nat.mod_add_mod]

/-- The right grouping is the triple sum. -/
theorem cconv_assoc_right (n : Nat) (a b c : Nat → Nat) (k : Nat) :
    cconv n a (cconv n b c) k = triple n a b c k := by
  have e1 : ∀ p l, (if (p + l) % n = k then a p * cconv n b c l else 0) =
      sum n (fun q => sum n (fun j => if l = (q + j) % n then
        (if (p + l) % n = k then a p * b q * c j else 0) else 0)) := by
    intro p l
    by_cases h : (p + l) % n = k
    · rw [if_pos h, cconv, mul_sum]
      apply sum_congr
      intro q _
      rw [mul_sum]
      apply sum_congr
      intro j _
      by_cases h2 : (q + j) % n = l
      · rw [if_pos h2, if_pos h2.symm, if_pos h, Nat.mul_assoc]
      · rw [if_neg h2, if_neg (fun e => h2 e.symm), Nat.mul_zero]
    · rw [if_neg h]
      exact (sum_eq_zero fun q _ => sum_eq_zero fun j _ => by simp [h]).symm
  rw [cconv, triple]
  apply sum_congr
  intro p _
  rw [sum_congr (fun l _ => e1 p l), sum_comm]
  apply sum_congr
  intro q _
  rw [sum_comm]
  apply sum_congr
  intro j hj
  rw [sum_ite_eq (Nat.mod_lt _ (by omega))
    (fun l => if (p + l) % n = k then a p * b q * c j else 0)]
  simp only [Nat.add_mod_mod, Nat.add_assoc]

/-- Associativity of the cyclic convolution over the natural numbers, for every length `n`
and every index `k` (no modulus, no bound). -/
theorem cconv_assoc (n : Nat) (a b c : Nat → Nat) (k : Nat) :
    cconv n (cconv n a b) c k = cconv n a (cconv n b c) k := by
  rw [cconv_assoc_left, cconv_assoc_right]

end ConvFusion
