import CardinalityBounds.Defs

/-!
# H2: upper bounds by counting

Every feasible selection has (a) at most as many elements as the universe has members, and
(b) at most as many elements as a valid block cover has blocks. For every `n`, `P`, `R`, feasible
`S` and cover; neither statement assumes that `R` is symmetric.

Lean core has no lemma that a duplicate-free list contained in another list is no longer, so
`length_le_of_nodup_subset` proves it here.
-/

namespace CardinalityBounds

/-- A duplicate-free list whose elements all occur in `l₂` is no longer than `l₂`. -/
theorem length_le_of_nodup_subset {α : Type} [BEq α] [LawfulBEq α] {l₁ : List α} :
    ∀ {l₂ : List α}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length := by
  induction l₁ with
  | nil => intro l₂ _ _; exact Nat.zero_le _
  | cons a l₁ ih =>
    intro l₂ hn hs
    have ha : a ∈ l₂ := hs a List.mem_cons_self
    rw [List.nodup_cons] at hn
    have hsub : ∀ x ∈ l₁, x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hn.1 (by rw [← h]; exact hx)
      exact (List.mem_erase_of_ne hne).2 (hs x (List.mem_cons_of_mem _ hx))
    have h1 := ih hn.2 hsub
    rw [List.length_erase_of_mem ha] at h1
    have h2 : 0 < l₂.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

variable {n k : Nat}

/-- Claim `upper_by_count`: a feasible selection has at most as many elements as there are
members. -/
theorem upper_by_count {P : Fin n → Bool} {R : Fin n → Fin n → Bool} {S : List (Fin n)}
    (h : Feasible P R S) : S.length ≤ memberCount P := by
  unfold memberCount
  exact length_le_of_nodup_subset h.1 (fun x hx => List.mem_filter.2 ⟨mem_allFin x, h.2.1 x hx⟩)

/-- Claim `upper_by_cover`: a feasible selection has at most as many elements as a valid block
cover has blocks. Two of its elements in one block would be distinct members of that block, which
conflict, so the blocks of its elements are distinct. -/
theorem upper_by_cover {P : Fin n → Bool} {R : Fin n → Fin n → Bool} {block : Fin n → Fin k}
    (hc : checkCover P R block = true) {S : List (Fin n)} (h : Feasible P R S) :
    S.length ≤ k := by
  have hv : CoverValid P R block := of_decide_eq_true hc
  have hp : S.Pairwise (fun a b => a ≠ b ∧ R a b = false) := List.Pairwise.and h.1 h.2.2
  have hmap : (S.map block).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ hp
    intro a b ha hb hab heq
    have hr := hv a (mem_allFin a) b (mem_allFin b) (h.2.1 a ha) (h.2.1 b hb) hab.1 heq
    rw [hr] at hab
    exact absurd hab.2 (by decide)
  have hle := length_le_of_nodup_subset hmap (fun x _ => mem_allFin x)
  rw [List.length_map, length_allFin] at hle
  exact hle

end CardinalityBounds
