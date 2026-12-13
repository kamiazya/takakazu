import CardinalityBounds.Universes

/-!
# Controls C1–C5

Bad certificates that the checkers must reject, and an incorrect bound that must be refuted,
in universe A (PREREGISTRATION.md section 6). Kernel-decided.
-/

namespace CardinalityBounds

/-- C1: a witness with a repeated value. -/
theorem c1_repeated : checkWitness memberA conflictA [1, 1] = false := by decide +kernel

/-- C2: a witness with a reserved value. -/
theorem c2_reserved : checkWitness memberA conflictA [0, 7] = false := by decide +kernel

/-- C3: a witness with a conflicting pair (1 and 3 differ in one bit). -/
theorem c3_conflict : checkWitness memberA conflictA [1, 3] = false := by decide +kernel

/-- Blocks of four: the block `{0, 1, 2, 3}` holds the members 1 and 2, at distance 2. -/
def coverBadA (x : Fin 16) : Fin 4 := ⟨x.val / 4, by have := x.isLt; omega⟩

/-- C4: an invalid cover. -/
theorem c4_cover : checkCover memberA conflictA coverBadA = false := by decide +kernel

/-- C5: "every feasible selection in A has at most 7 elements" is false. -/
theorem c5_bound : ¬ ∀ S, Feasible memberA conflictA S → S.length ≤ 7 := by
  intro h
  have := h witnessA (witness_sound witnessA_ok)
  exact absurd this (by decide)

end CardinalityBounds
