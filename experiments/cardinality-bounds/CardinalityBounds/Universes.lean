import CardinalityBounds.Witness
import CardinalityBounds.Upper

/-!
# H3: two small universes

Universe A: 4-bit identifiers (`Fin 16`), the values 0 and 15 reserved, two identifiers in
conflict at Hamming distance 1. Universe B: 5-bit identifiers (`Fin 32`), all members, two
identifiers in conflict at Hamming distance at most 2. The witnesses and covers are those
written by hand in PREREGISTRATION.md section 5; the checks are kernel-decided, and H1 and H2
turn them into bounds.
-/

namespace CardinalityBounds

/-- Universe A: every 4-bit value but the reserved 0 and 15 is a member. -/
def memberA (x : Fin 16) : Bool := decide (x.val ≠ 0) && decide (x.val ≠ 15)

/-- Universe A: distinct values at Hamming distance 1 conflict. -/
def conflictA (x y : Fin 16) : Bool := decide (x ≠ y) && decide (hamming x y ≤ 1)

/-- The eight odd-weight 4-bit values. -/
def witnessA : List (Fin 16) := [1, 2, 4, 8, 7, 11, 13, 14]

/-- Blocks of two values that differ in the lowest bit only. -/
def coverA (x : Fin 16) : Fin 8 := ⟨x.val / 2, by have := x.isLt; omega⟩

theorem symmA : ∀ x ∈ allFin 16, ∀ y ∈ allFin 16, conflictA x y = conflictA y x := by
  decide +kernel

theorem witnessA_ok : checkWitness memberA conflictA witnessA = true := by decide +kernel

theorem coverA_ok : checkCover memberA conflictA coverA = true := by decide +kernel

theorem memberCountA : memberCount memberA = 14 := by decide +kernel

/-- Universe A: the largest feasible selection has exactly 8 elements. -/
theorem boundsA :
    (∃ S, Feasible memberA conflictA S ∧ S.length = 8) ∧
    (∀ S, Feasible memberA conflictA S → S.length ≤ 8) := by
  refine ⟨?_, fun _ h => upper_by_cover coverA_ok h⟩
  obtain ⟨T, hT, hl⟩ := lower_bound witnessA_ok
  exact ⟨T, hT, by rw [hl]; rfl⟩

/-- Universe B: every 5-bit value is a member. -/
def memberB (_ : Fin 32) : Bool := true

/-- Universe B: distinct values at Hamming distance at most 2 conflict. -/
def conflictB (x y : Fin 32) : Bool := decide (x ≠ y) && decide (hamming x y ≤ 2)

/-- `00000`, `00111`, `11001`, `11110`: pairwise at distance at least 3. -/
def witnessB : List (Fin 32) := [0, 7, 25, 30]

/-- Blocks of four values that differ in the two lowest bits only. -/
def coverB (x : Fin 32) : Fin 8 := ⟨x.val / 4, by have := x.isLt; omega⟩

theorem symmB : ∀ x ∈ allFin 32, ∀ y ∈ allFin 32, conflictB x y = conflictB y x := by
  decide +kernel

theorem witnessB_ok : checkWitness memberB conflictB witnessB = true := by decide +kernel

theorem coverB_ok : checkCover memberB conflictB coverB = true := by decide +kernel

theorem memberCountB : memberCount memberB = 32 := by decide +kernel

/-- Universe B: the largest feasible selection has between 4 and 8 elements. -/
theorem boundsB :
    (∃ S, Feasible memberB conflictB S ∧ S.length = 4) ∧
    (∀ S, Feasible memberB conflictB S → S.length ≤ 8) := by
  refine ⟨?_, fun _ h => upper_by_cover coverB_ok h⟩
  obtain ⟨T, hT, hl⟩ := lower_bound witnessB_ok
  exact ⟨T, hT, by rw [hl]; rfl⟩

end CardinalityBounds
