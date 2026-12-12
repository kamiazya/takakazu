/-!
# The certificate of a separable kernel and its checker (H1)

A kernel `K : Nat → Nat → Int` of `k1 × k2` is read on the indices `p < k1`, `q < k2`. A
certificate is a pair `(u, v)` of a column and a row; it is correct when `K p q = u p * v q` on
every index of the kernel, that is, when `K` is the outer product `u ⊗ v` there.

* `check k1 k2 K u v`: the trusted checker, every entry compared (`List.range`, `List.all`);
* `check_iff`: it accepts exactly the correct certificates (soundness and the converse);
* `Rank1 k1 k2 K`: every `2 × 2` minor is zero; `rank1` is the same as a `Bool` (`rank1_iff`);
* `outer_rank1`, `rank1_of_check`, `check_false_of_not_rank1`: an outer product has rank at most
  one, so a kernel without `Rank1` is rejected with every certificate.

The two kernels of the generated programs, A `= (1, 2, 1) ⊗ (1, 2, 1)` and
B `= (3, 1, 4) ⊗ (1, 5, 9)`, are defined here, where they are first used (control C2).

This module depends on Lean core only.
-/

namespace SeparableConv

/-- A kernel written as a list of rows, zero outside. -/
def ofRows (rows : List (List Int)) (p q : Nat) : Int := (rows.getD p []).getD q 0

/-- A sequence written as a list, zero outside. -/
def ofList (xs : List Int) (p : Nat) : Int := xs.getD p 0

/-- The outer product `u ⊗ v`. -/
def outer (u v : Nat → Int) (p q : Nat) : Int := u p * v q

/-- The checker: every entry of the kernel equals the product of the certificate. -/
def check (k1 k2 : Nat) (K : Nat → Nat → Int) (u v : Nat → Int) : Bool :=
  (List.range k1).all fun p => (List.range k2).all fun q => K p q == u p * v q

/-- The checker accepts exactly the certificates that are correct on the kernel's indices. -/
theorem check_iff (k1 k2 : Nat) (K : Nat → Nat → Int) (u v : Nat → Int) :
    check k1 k2 K u v = true ↔ ∀ p, p < k1 → ∀ q, q < k2 → K p q = u p * v q := by
  simp [check, List.all_eq_true, List.mem_range]

/-- Every `2 × 2` minor of the kernel is zero. -/
def Rank1 (k1 k2 : Nat) (K : Nat → Nat → Int) : Prop :=
  ∀ p, p < k1 → ∀ p', p' < k1 → ∀ q, q < k2 → ∀ q', q' < k2 →
    K p q * K p' q' = K p q' * K p' q

/-- `Rank1` as a `Bool` of the same form. -/
def rank1 (k1 k2 : Nat) (K : Nat → Nat → Int) : Bool :=
  (List.range k1).all fun p => (List.range k1).all fun p' =>
    (List.range k2).all fun q => (List.range k2).all fun q' =>
      K p q * K p' q' == K p q' * K p' q

theorem rank1_iff (k1 k2 : Nat) (K : Nat → Nat → Int) : rank1 k1 k2 K = true ↔ Rank1 k1 k2 K := by
  simp [rank1, Rank1, List.all_eq_true, List.mem_range]

instance (k1 k2 : Nat) (K : Nat → Nat → Int) : Decidable (Rank1 k1 k2 K) :=
  decidable_of_iff _ (rank1_iff k1 k2 K)

/-- An outer product has every `2 × 2` minor zero. -/
theorem outer_rank1 (k1 k2 : Nat) (u v : Nat → Int) : Rank1 k1 k2 (outer u v) := by
  intro p _ p' _ q _ q' _
  simp only [outer]; ac_rfl

/-- A kernel with an accepted certificate has `Rank1`. -/
theorem rank1_of_check {k1 k2 : Nat} {K : Nat → Nat → Int} {u v : Nat → Int}
    (h : check k1 k2 K u v = true) : Rank1 k1 k2 K := by
  have e := (check_iff k1 k2 K u v).1 h
  intro p hp p' hp' q hq q' hq'
  rw [e p hp q hq, e p' hp' q' hq', e p hp q' hq', e p' hp' q hq]
  exact outer_rank1 k1 k2 u v p hp p' hp' q hq q' hq'

/-- A kernel without `Rank1` is rejected with every certificate. -/
theorem check_false_of_not_rank1 {k1 k2 : Nat} {K : Nat → Nat → Int} (h : ¬ Rank1 k1 k2 K)
    (u v : Nat → Int) : check k1 k2 K u v = false := by
  cases hc : check k1 k2 K u v
  · rfl
  · exact absurd (rank1_of_check hc) h

/-! ## The kernels of the generated programs -/

def uA : List Int := [1, 2, 1]
def vA : List Int := [1, 2, 1]
/-- Kernel A, the `3 × 3` binomial kernel. -/
def kA : Nat → Nat → Int := ofRows [[1, 2, 1], [2, 4, 2], [1, 2, 1]]

def uB : List Int := [3, 1, 4]
def vB : List Int := [1, 5, 9]
/-- Kernel B, not symmetric, so that a transposed pass is caught. -/
def kB : Nat → Nat → Int := ofRows [[3, 15, 27], [1, 5, 9], [4, 20, 36]]

end SeparableConv
