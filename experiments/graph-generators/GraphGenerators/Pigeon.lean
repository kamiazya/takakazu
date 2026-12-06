import GraphGenerators.Graph

/-!
# The pigeonhole argument for walks

A walk with at least `n` edges over vertices below `n` visits some vertex twice. It then
contains a closed walk of at least one edge, and cutting that closed walk out leaves a shorter
walk with the same ends. Lean core has no such lemma for lists (`List.Nodup.length_le_card` is
mathlib's, over `Fintype`); it is proven here from `List.Nodup.erase`.
-/

namespace GraphGenerators

/-- A list without duplicates whose elements are below `n` has at most `n` elements. -/
theorem nodup_length_le : ∀ (n : Nat) (l : List Nat), l.Nodup → (∀ y ∈ l, y < n) →
    l.length ≤ n
  | 0, [], _, _ => Nat.le_refl 0
  | 0, y :: _, _, h => absurd (h y (List.mem_cons_self ..)) (Nat.not_lt_zero y)
  | n + 1, l, hd, h => by
    by_cases hn : n ∈ l
    · have hlen := List.length_erase_of_mem hn
      have hle := nodup_length_le n (l.erase n) (hd.erase n) (by
        intro y hy
        have ⟨hne, hy⟩ := (hd.mem_erase_iff).mp hy
        have := h y hy
        omega)
      have : 0 < l.length := List.length_pos_of_mem hn
      omega
    · have := nodup_length_le n l hd (by
        intro y hy
        have := h y hy
        have : y ≠ n := fun e => hn (e ▸ hy)
        omega)
      omega

/-- A list with a duplicate splits around two occurrences of one element. -/
theorem exists_dup : ∀ (l : List Nat), ¬ l.Nodup →
    ∃ p x q r, l = p ++ x :: (q ++ x :: r)
  | [], h => absurd List.nodup_nil h
  | y :: t, h => by
    rw [List.nodup_cons] at h
    by_cases hy : y ∈ t
    · obtain ⟨q, r, rfl⟩ := List.append_of_mem hy
      exact ⟨[], y, q, r, rfl⟩
    · have ht : ¬ t.Nodup := fun ht => h ⟨hy, ht⟩
      obtain ⟨p, x, q, r, rfl⟩ := exists_dup t ht
      exact ⟨y :: p, x, q, r, rfl⟩

/-- A walk with at least `n` edges over vertices below `n` splits as `a ++ b ++ c`, where `b`
is a nonempty closed walk from the vertex reached after `a`. -/
theorem walk_split_dup {n : Nat} (u : Nat) (vs : List Nat) (hlt : ∀ y ∈ u :: vs, y < n)
    (hlen : n ≤ vs.length) :
    ∃ a b c, vs = a ++ (b ++ c) ∧ b ≠ [] ∧ last (last u a) b = last u a := by
  have hnd : ¬ (u :: vs).Nodup := by
    intro hd
    have := nodup_length_le n (u :: vs) hd hlt
    simp at this
    omega
  obtain ⟨p, x, q, r, hp⟩ := exists_dup (u :: vs) hnd
  cases p with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    refine ⟨[], q ++ [u], r, by simp, by simp, ?_⟩
    simp [last, last_append_singleton]
  | cons y p =>
    simp only [List.cons_append, List.cons.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    refine ⟨p ++ [x], q ++ [x], r, by simp, by simp, ?_⟩
    rw [last_append_singleton, last_append_singleton]

/-- From a walk with at least `n` edges over vertices below `n`, a strictly shorter walk with
the same ends. -/
theorem walk_shorten {R : Nat → Nat → Prop} {n : Nat} (u : Nat) (vs : List Nat)
    (hw : Walk R u vs) (hlt : ∀ y ∈ u :: vs, y < n) (hlen : n ≤ vs.length) :
    ∃ ws, Walk R u ws ∧ last u ws = last u vs ∧ ws.length < vs.length := by
  obtain ⟨a, b, c, rfl, hb, hloop⟩ := walk_split_dup u vs hlt hlen
  rw [walk_append, walk_append, hloop] at hw
  refine ⟨a ++ c, (walk_append u a c).mpr ⟨hw.1, hw.2.2⟩, ?_, ?_⟩
  · rw [last_append, last_append, last_append, hloop]
  · have : 0 < b.length := List.length_pos_iff.mpr hb
    simp only [List.length_append]
    omega

/-- A walk with at least `n` edges over vertices below `n` contains a closed walk of at least
one edge. -/
theorem walk_cycle {R : Nat → Nat → Prop} {n : Nat} (u : Nat) (vs : List Nat)
    (hw : Walk R u vs) (hlt : ∀ y ∈ u :: vs, y < n) (hlen : n ≤ vs.length) :
    ∃ x b, Walk R x b ∧ b ≠ [] ∧ last x b = x := by
  obtain ⟨a, b, c, rfl, hb, hloop⟩ := walk_split_dup u vs hlt hlen
  rw [walk_append, walk_append] at hw
  exact ⟨last u a, b, hw.2.1, hb, hloop⟩

/-- Every walk whose start is below `n`, in a relation whose steps end below `n`, can be
replaced by one with fewer than `n` edges and the same ends. -/
theorem walk_short {R : Nat → Nat → Prop} {n : Nat} (hR : ∀ a b, R a b → b < n) :
    ∀ (k : Nat) (u : Nat) (vs : List Nat), vs.length ≤ k → u < n → Walk R u vs →
    ∃ ws, Walk R u ws ∧ last u ws = last u vs ∧ ws.length < n
  | k, u, vs, hk, hu, hw => by
    by_cases h : vs.length < n
    · exact ⟨vs, hw, rfl, h⟩
    · have hlt := walk_lt hR u vs hu hw
      obtain ⟨ws, hw', hl, hs⟩ := walk_shorten u vs hw hlt (by omega)
      match k with
      | 0 => omega
      | k + 1 =>
        obtain ⟨xs, h1, h2, h3⟩ := walk_short hR k u ws (by omega) hu hw'
        exact ⟨xs, h1, h2.trans hl, h3⟩

end GraphGenerators
