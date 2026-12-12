/-!
# Definitions

The definitions of PREREGISTRATION.md section 3: a finite universe `Fin n`, a membership
predicate `P`, a conflict relation `R` given as a function (never as a list of pairs), feasible
selections, the two checkers, the member count and the Hamming distance. Lean core only.
-/

namespace CardinalityBounds

/-- Every element of `Fin n`, in increasing order. Defined here, with its two facts below, so
that the bounds do not depend on lemmas about `List.finRange`. -/
def allFin : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => 0 :: (allFin n).map Fin.succ

theorem mem_allFin : ∀ {n : Nat} (x : Fin n), x ∈ allFin n
  | 0, x => x.elim0
  | n + 1, x => by
    cases x using Fin.cases with
    | zero => exact List.mem_cons_self
    | succ i => exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨i, mem_allFin i, rfl⟩)

theorem length_allFin : ∀ (n : Nat), (allFin n).length = n
  | 0 => rfl
  | n + 1 => by simp only [allFin, List.length_cons, List.length_map, length_allFin n]

variable {n k : Nat}

/-- A selection is feasible when it has no repeated element, every element is a member, and no
two of its elements conflict. Only pairs are constrained. -/
def Feasible (P : Fin n → Bool) (R : Fin n → Fin n → Bool) (S : List (Fin n)) : Prop :=
  S.Nodup ∧ (∀ x ∈ S, P x = true) ∧ S.Pairwise (fun a b => R a b = false)

instance (P : Fin n → Bool) (R : Fin n → Fin n → Bool) (S : List (Fin n)) :
    Decidable (Feasible P R S) :=
  inferInstanceAs
    (Decidable (S.Nodup ∧ (∀ x ∈ S, P x = true) ∧ S.Pairwise (fun a b => R a b = false)))

/-- The checker of a witness: feasibility, decided with the instances of Lean core. -/
def checkWitness (P : Fin n → Bool) (R : Fin n → Fin n → Bool) (S : List (Fin n)) : Bool :=
  decide (Feasible P R S)

/-- A block cover is valid when any two distinct members in the same block conflict. -/
def CoverValid (P : Fin n → Bool) (R : Fin n → Fin n → Bool) (block : Fin n → Fin k) : Prop :=
  ∀ x ∈ allFin n, ∀ y ∈ allFin n,
    P x = true → P y = true → x ≠ y → block x = block y → R x y = true

instance (P : Fin n → Bool) (R : Fin n → Fin n → Bool) (block : Fin n → Fin k) :
    Decidable (CoverValid P R block) :=
  inferInstanceAs (Decidable (∀ x ∈ allFin n, ∀ y ∈ allFin n,
    P x = true → P y = true → x ≠ y → block x = block y → R x y = true))

/-- The checker of a block cover. -/
def checkCover (P : Fin n → Bool) (R : Fin n → Fin n → Bool) (block : Fin n → Fin k) : Bool :=
  decide (CoverValid P R block)

/-- The number of members of the universe. -/
def memberCount (P : Fin n → Bool) : Nat :=
  ((allFin n).filter P).length

/-- The number of one bits among the lowest `b` bits of `v`. -/
def popcount : Nat → Nat → Nat
  | 0, _ => 0
  | b + 1, v => v % 2 + popcount b (v / 2)

/-- The number of differing bits of two values of `Fin n` (each below `n`, so `n` bits are
enough). -/
def hamming (x y : Fin n) : Nat :=
  popcount n (x.val ^^^ y.val)

end CardinalityBounds
