import CardinalityBounds.Defs

/-!
# H1: a lower bound by a checked witness

A witness that passes `checkWitness` is a feasible selection, so a feasible selection of its
size exists. For every `n`, `P`, `R` and `S`.
-/

namespace CardinalityBounds

variable {n : Nat}

/-- Claim `witness_sound`: the checker of a witness is sound. -/
theorem witness_sound {P : Fin n → Bool} {R : Fin n → Fin n → Bool} {S : List (Fin n)}
    (h : checkWitness P R S = true) : Feasible P R S :=
  of_decide_eq_true h

/-- The lower bound: a checked witness of size `S.length` gives a feasible selection of that
size. -/
theorem lower_bound {P : Fin n → Bool} {R : Fin n → Fin n → Bool} {S : List (Fin n)}
    (h : checkWitness P R S = true) : ∃ T, Feasible P R T ∧ T.length = S.length :=
  ⟨S, witness_sound h, rfl⟩

end CardinalityBounds
