import GraphGenerators.Decide

/-!
# Shrinking inside the family

The candidates of a graph remove one edge, or one vertex with the vertices above it relabelled
down by one (and its edges dropped). The shrinker moves to the first candidate that still
satisfies the specification and still fails the property under test, and stops when no
candidate does or the fuel is used up. Its result satisfies both (`shrink_sound`), is no larger
(`shrink_size`), and with a fuel of at least the size of the input it is a local minimum
(`shrink_localMinimum`).

Which steps keep a property without the filter: removing an edge keeps acyclicity, the absence
of self-loops and of repeated edges and an isolated source (`removeEdge_*`); removing a vertex
keeps acyclicity (`removeVertex_acyclic`). Removing an edge can disconnect a graph, which the
filter catches; how often it does on the vectors is measured, not proven.
-/

namespace GraphGenerators

open Graph

def removeEdge (g : Graph) (i : Nat) : Graph := ⟨g.n, g.edges.eraseIdx i⟩

/-- `x` relabelled after the removal of vertex `v` (for `x ≠ v`). -/
def down (v x : Nat) : Nat := if v < x then x - 1 else x

/-- The inverse of `down v` on every label but `v`. -/
def up (v x : Nat) : Nat := if v ≤ x then x + 1 else x

def removeVertex (g : Graph) (v : Nat) : Graph :=
  ⟨g.n - 1, (g.edges.filter fun e => e.1 != v && e.2 != v).map fun e => (down v e.1, down v e.2)⟩

def candidates (g : Graph) : List Graph :=
  (List.range g.edges.length).map (removeEdge g) ++ (List.range g.n).map (removeVertex g)

def size (g : Graph) : Nat := g.n + g.edges.length

theorem size_candidate (g c : Graph) (h : c ∈ candidates g) : size c < size g := by
  simp only [candidates, List.mem_append, List.mem_map, List.mem_range] at h
  rcases h with ⟨i, hi, rfl⟩ | ⟨v, hv, rfl⟩
  · simp only [size, removeEdge, List.length_eraseIdx_of_lt hi]
    omega
  · have := List.length_filter_le (fun e : Nat × Nat => e.1 != v && e.2 != v) g.edges
    simp only [size, removeVertex, List.length_map]
    omega

/-- The first candidate that satisfies `s` and fails. -/
def shrinkStep (s : Spec) (fails : Graph → Bool) (g : Graph) : Option Graph :=
  (candidates g).find? fun c => satisfiesB s c && fails c

/-- The shrunk graph and the number of steps. -/
def shrink (s : Spec) (fails : Graph → Bool) : Nat → Graph → Graph × Nat
  | 0, g => (g, 0)
  | k + 1, g =>
    match shrinkStep s fails g with
    | some c => let r := shrink s fails k c; (r.1, r.2 + 1)
    | none => (g, 0)

theorem shrinkStep_spec {s : Spec} {fails : Graph → Bool} {g c : Graph}
    (h : shrinkStep s fails g = some c) :
    Satisfies s c ∧ fails c = true ∧ size c < size g := by
  have hp := List.find?_some h
  have hm := List.mem_of_find?_eq_some h
  simp only [Bool.and_eq_true] at hp
  exact ⟨(satisfiesB_iff s c).mp hp.1, hp.2, size_candidate g c hm⟩

theorem shrink_sound (s : Spec) (fails : Graph → Bool) :
    ∀ k g, Satisfies s g → fails g = true →
      Satisfies s (shrink s fails k g).1 ∧ fails (shrink s fails k g).1 = true
  | 0, _, hs, hf => ⟨hs, hf⟩
  | k + 1, g, hs, hf => by
    unfold shrink
    cases h : shrinkStep s fails g with
    | none => exact ⟨hs, hf⟩
    | some c =>
      have := shrinkStep_spec h
      exact shrink_sound s fails k c this.1 this.2.1

theorem shrink_size (s : Spec) (fails : Graph → Bool) :
    ∀ k g, size (shrink s fails k g).1 + (shrink s fails k g).2 ≤ size g
  | 0, _ => by simp [shrink]
  | k + 1, g => by
    unfold shrink
    cases h : shrinkStep s fails g with
    | none => simp
    | some c =>
      have := (shrinkStep_spec h).2.2
      have := shrink_size s fails k c
      simp only
      omega

/-- With a fuel of at least the size of the input, no candidate of the result satisfies the
specification and fails. -/
theorem shrink_localMinimum (s : Spec) (fails : Graph → Bool) :
    ∀ k g, size g ≤ k → shrinkStep s fails (shrink s fails k g).1 = none
  | 0, g, hk => by
    simp only [shrink]
    cases h : shrinkStep s fails g with
    | none => rfl
    | some c => have := (shrinkStep_spec h).2.2; omega
  | k + 1, g, hk => by
    unfold shrink
    cases h : shrinkStep s fails g with
    | none => exact h
    | some c =>
      have := (shrinkStep_spec h).2.2
      exact shrink_localMinimum s fails k c (by omega)

/-! ## Properties that a step keeps without the filter -/

theorem mem_removeEdge {g : Graph} {i : Nat} {e : Nat × Nat} (h : e ∈ (removeEdge g i).edges) :
    e ∈ g.edges :=
  (List.eraseIdx_sublist g.edges i).subset h

theorem removeEdge_acyclic (g : Graph) (i : Nat) (h : g.Acyclic) : (removeEdge g i).Acyclic :=
  fun x vs hw hne hl => h x vs (walk_mono (fun _ _ he => mem_removeEdge he) x vs hw) hne hl

theorem removeEdge_no_selfLoop (g : Graph) (i : Nat) (h : ¬ g.HasSelfLoop) :
    ¬ (removeEdge g i).HasSelfLoop :=
  fun ⟨v, hv⟩ => h ⟨v, mem_removeEdge hv⟩

theorem removeEdge_no_repeated (g : Graph) (i : Nat) (h : ¬ g.HasRepeated) :
    ¬ (removeEdge g i).HasRepeated := by
  simp only [HasRepeated, Classical.not_not] at h ⊢
  exact h.sublist (List.eraseIdx_sublist g.edges i)

theorem removeEdge_isolated (g : Graph) (i : Nat) (h : g.SourceIsolated) :
    (removeEdge g i).SourceIsolated :=
  fun e he => h e (mem_removeEdge he)

theorem up_down {v x : Nat} (h : x ≠ v) : up v (down v x) = x := by
  unfold up down
  split <;> split <;> omega

theorem removeVertex_edge {g : Graph} {v a b : Nat} (h : (a, b) ∈ (removeVertex g v).edges) :
    (up v a, up v b) ∈ g.edges := by
  simp only [removeVertex, List.mem_map, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at h
  obtain ⟨e, ⟨he, h1, h2⟩, hab⟩ := h
  simp only [Prod.mk.injEq] at hab
  obtain ⟨rfl, rfl⟩ := hab
  rw [up_down h1, up_down h2]
  exact he

theorem walk_up {g : Graph} {v : Nat} :
    ∀ x vs, Walk (removeVertex g v).Adj x vs →
      Walk g.Adj (up v x) (vs.map (up v)) ∧ last (up v x) (vs.map (up v)) = up v (last x vs)
  | _, [], _ => ⟨trivial, rfl⟩
  | x, w :: ws, ⟨he, hw⟩ => by
    have := walk_up w ws hw
    exact ⟨⟨removeVertex_edge he, this.1⟩, this.2⟩

theorem removeVertex_acyclic (g : Graph) (v : Nat) (h : g.Acyclic) :
    (removeVertex g v).Acyclic := by
  intro x vs hw hne hl
  have ⟨hw', hl'⟩ := walk_up x vs hw
  exact h (up v x) (vs.map (up v)) hw' (by simpa using hne) (by rw [hl', hl])

end GraphGenerators
