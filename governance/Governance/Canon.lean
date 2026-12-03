/-!
# Canonical lists of identifiers

An assessment lists, for every gap, the evidence that bears on it. So that two runs over the
same evidence give the same report whatever order the collector supplied it in, the list is
canonical: strictly increasing, hence without duplicates. `canon` computes it, and
`canon_eq_of_mem_iff` shows that it depends on the members of its input only.
-/

namespace Governance.Canon

/-- Insert `x` into a strictly increasing list, keeping it strictly increasing. -/
def insert (x : String) : List String → List String
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x = y then y :: ys else y :: insert x ys

/-- The members of a list, strictly increasing. -/
def canon (xs : List String) : List String := xs.foldr insert []

/-- A list is strictly increasing. -/
abbrev Sorted (l : List String) : Prop := l.Pairwise (· < ·)

theorem lt_trichotomy (a b : String) : a < b ∨ a = b ∨ b < a := by
  by_cases h₁ : a < b
  · exact .inl h₁
  · by_cases h₂ : b < a
    · exact .inr (.inr h₂)
    · exact .inr (.inl (String.le_antisymm h₂ h₁))

theorem mem_insert {x a : String} : ∀ {ys : List String}, a ∈ insert x ys ↔ a = x ∨ a ∈ ys
  | [] => by simp [insert]
  | y :: ys => by
    unfold insert
    split
    · simp
    · split
      · rename_i h; subst h; simp
      · simp only [List.mem_cons, mem_insert]
        constructor
        · rintro (h | h | h)
          · exact .inr (.inl h)
          · exact .inl h
          · exact .inr (.inr h)
        · rintro (h | h | h)
          · exact .inr (.inl h)
          · exact .inl h
          · exact .inr (.inr h)

theorem insert_sorted {x : String} : ∀ {ys : List String}, Sorted ys → Sorted (insert x ys)
  | [], _ => by simp [insert, Sorted]
  | y :: ys, h => by
    unfold insert
    have h := List.pairwise_cons.mp h
    split
    · rename_i hxy
      refine List.Pairwise.cons ?_ (List.Pairwise.cons h.1 h.2)
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hxy
      · exact String.lt_trans hxy (h.1 z hz)
    · split
      · exact List.Pairwise.cons h.1 h.2
      · rename_i hxy hne
        have hyx : y < x := by
          rcases lt_trichotomy x y with h' | h' | h'
          · exact absurd h' hxy
          · exact absurd h' hne
          · exact h'
        refine List.Pairwise.cons ?_ (insert_sorted h.2)
        intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact hyx
        · exact h.1 z hz

theorem mem_canon {a : String} : ∀ {xs : List String}, a ∈ canon xs ↔ a ∈ xs
  | [] => by simp [canon]
  | x :: xs => by
    show a ∈ insert x (canon xs) ↔ _
    rw [mem_insert, mem_canon, List.mem_cons]

theorem canon_sorted : ∀ (xs : List String), Sorted (canon xs)
  | [] => List.Pairwise.nil
  | x :: xs => insert_sorted (x := x) (canon_sorted xs)

/-- Two strictly increasing lists with the same members are equal. -/
theorem eq_of_sorted_of_mem_iff :
    ∀ {l₁ l₂ : List String}, Sorted l₁ → Sorted l₂ → (∀ a, a ∈ l₁ ↔ a ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => absurd ((h y).mpr (List.mem_cons_self ..)) (by simp)
  | x :: _, [], _, _, h => absurd ((h x).mp (List.mem_cons_self ..)) (by simp)
  | x :: xs, y :: ys, h₁, h₂, h => by
    have h₁ := List.pairwise_cons.mp h₁
    have h₂ := List.pairwise_cons.mp h₂
    have hxy : x = y := by
      rcases List.mem_cons.mp ((h x).mp (List.mem_cons_self ..)) with e | hx
      · exact e
      · rcases List.mem_cons.mp ((h y).mpr (List.mem_cons_self ..)) with e | hy
        · exact e.symm
        · exact absurd (h₁.1 y hy) (String.lt_asymm (h₂.1 x hx))
    subst hxy
    have tail : ∀ a, a ∈ xs ↔ a ∈ ys := by
      intro a
      constructor
      · intro ha
        rcases List.mem_cons.mp ((h a).mp (List.mem_cons_of_mem _ ha)) with e | hb
        · subst e; exact absurd (h₁.1 _ ha) (String.lt_irrefl _)
        · exact hb
      · intro ha
        rcases List.mem_cons.mp ((h a).mpr (List.mem_cons_of_mem _ ha)) with e | hb
        · subst e; exact absurd (h₂.1 _ ha) (String.lt_irrefl _)
        · exact hb
    rw [eq_of_sorted_of_mem_iff h₁.2 h₂.2 tail]

/-- `canon` depends on the members of its input only: not on their order, nor on how often
each occurs. -/
theorem canon_eq_of_mem_iff {xs ys : List String} (h : ∀ a, a ∈ xs ↔ a ∈ ys) :
    canon xs = canon ys :=
  eq_of_sorted_of_mem_iff (canon_sorted xs) (canon_sorted ys) fun a => by
    rw [mem_canon, mem_canon]; exact h a

end Governance.Canon
