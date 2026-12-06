/-!
# Weighted edge lists, rows, blocks and the duplicate policies

A weighted directed edge is `(u, v, w)`: source `u`, target `v`, weight `w`, all `Nat`. An edge
list has `n` vertices `0, …, n - 1` and a list of edges, in any order; self-loops and repeated
edges (the same `(u, v)`, with equal or different weights) are allowed. Valid: every endpoint is
below `n` (`n = 0` with no edge is valid).

The multigraph abstraction (policy keep-all) is the edge list up to `List.Perm`. `rowOf es u`
is the edges of source `u`, in order; `blocks n B` concatenates `B 0, …, B (n - 1)`;
`grouped n es` is `blocks n (rowOf es)`, the edges of the rows below `n`, stable inside a row.
`filter_blocks` and `grouped_blocks` say that a list made of blocks whose edges start at the
block's index is already grouped, which every round trip of the other modules uses.

`NoDupPairs es` (policy reject): no two edges have the same `(u, v)`.

Searched before defining: Lean core 4.19 has `List.Perm`, `List.filter`, `List.flatMap` and
their lemmas, which are used; it has no graph or sorting-by-key notion used here. These are
defined independently of `experiments/semiring-graph` (rule B of PREREGISTRATION.md, section 3).
This module depends on Lean core only.
-/

namespace GraphRepresentations

/-- A weighted directed edge `(u, v, w)`. -/
abbrev Edge := Nat × Nat × Nat

/-- A graph as an edge list. -/
structure EdgeList where
  n : Nat
  edges : List Edge
  deriving Repr, DecidableEq, Inhabited

namespace EdgeList

/-- Every endpoint is a vertex. -/
def Valid (g : EdgeList) : Prop := ∀ e ∈ g.edges, e.1 < g.n ∧ e.2.1 < g.n

def validB (g : EdgeList) : Bool := g.edges.all fun e => decide (e.1 < g.n) && decide (e.2.1 < g.n)

theorem validB_iff (g : EdgeList) : g.validB = true ↔ g.Valid := by
  simp [validB, Valid]

end EdgeList

/-- The pairs `(u, v)` of the edges. -/
def pairs (es : List Edge) : List (Nat × Nat) := es.map fun e => (e.1, e.2.1)

/-- Policy reject: no two edges have the same `(u, v)`, whatever their weights. -/
def NoDupPairs (es : List Edge) : Prop := (pairs es).Nodup

def noDupPairsB (es : List Edge) : Bool := decide (pairs es).Nodup

theorem noDupPairsB_iff (es : List Edge) : noDupPairsB es = true ↔ NoDupPairs es := by
  simp [noDupPairsB, NoDupPairs]

/-- Two edges of a list without repeated pairs that have the same pair are equal. -/
theorem NoDupPairs.eq : ∀ {es : List Edge}, NoDupPairs es → ∀ {a b : Edge}, a ∈ es → b ∈ es →
    a.1 = b.1 → a.2.1 = b.2.1 → a = b
  | [], _, _, _, ha, _, _, _ => by simp at ha
  | x :: t, h, a, b, ha, hb, h1, h2 => by
    simp only [NoDupPairs, pairs, List.map_cons, List.nodup_cons, List.mem_map] at h
    have ht : NoDupPairs t := h.2
    rcases List.mem_cons.mp ha with ha' | ha' <;> rcases List.mem_cons.mp hb with hb' | hb'
    · rw [ha', hb']
    · subst ha'; exact absurd ⟨b, hb', by rw [h1, h2]⟩ h.1
    · subst hb'; exact absurd ⟨a, ha', by rw [h1, h2]⟩ h.1
    · exact NoDupPairs.eq ht ha' hb' h1 h2

theorem NoDupPairs.nodup {es : List Edge} (h : NoDupPairs es) : es.Nodup :=
  List.Pairwise.of_map _ (fun a b hab e => hab (by rw [e])) h

/-- The edges of source `u`, in their order. -/
def rowOf (es : List Edge) (u : Nat) : List Edge := es.filter fun e => e.1 == u

/-- The blocks `B 0, …, B (n - 1)`, concatenated. -/
def blocks (n : Nat) (B : Nat → List Edge) : List Edge := (List.range n).flatMap B

/-- The edges of the rows `0, …, n - 1`, row after row, stable inside a row. -/
def grouped (n : Nat) (es : List Edge) : List Edge := blocks n (rowOf es)

/-- `(v, w)` of an edge. -/
def strip (e : Edge) : Nat × Nat := (e.2.1, e.2.2)

/-- The edge `(u, v, w)` of `(v, w)`. -/
def attach (u : Nat) (p : Nat × Nat) : Edge := (u, p.1, p.2)

/-- The neighbours of `u` in an edge list: `(v, w)` in the order of the list. -/
def nbrs (es : List Edge) (u : Nat) : List (Nat × Nat) := (rowOf es u).map strip

/-- Sorted by source (stable order is not required). -/
def RowSorted (es : List Edge) : Prop := es.Pairwise fun a b => a.1 ≤ b.1

theorem mem_rowOf {es : List Edge} {u : Nat} {e : Edge} : e ∈ rowOf es u ↔ e ∈ es ∧ e.1 = u := by
  simp [rowOf]

theorem rowOf_src {es : List Edge} {u : Nat} : ∀ e ∈ rowOf es u, e.1 = u :=
  fun _ h => (mem_rowOf.mp h).2

theorem attach_strip {u : Nat} {e : Edge} (h : e.1 = u) : attach u (strip e) = e := by
  obtain ⟨a, b, c⟩ := e; simp only [attach, strip] at *; rw [h]

theorem map_attach_nbrs (es : List Edge) (u : Nat) : (nbrs es u).map (attach u) = rowOf es u := by
  rw [nbrs, List.map_map]
  conv => rhs; rw [← List.map_id (rowOf es u)]
  exact List.map_congr_left fun e he => attach_strip (rowOf_src e he)

theorem blocks_zero (B : Nat → List Edge) : blocks 0 B = [] := rfl

theorem blocks_succ (n : Nat) (B : Nat → List Edge) : blocks (n + 1) B = blocks n B ++ B n := by
  simp [blocks, List.range_succ, List.flatMap_append]

theorem mem_blocks {n : Nat} {B : Nat → List Edge} {e : Edge} :
    e ∈ blocks n B ↔ ∃ u, u < n ∧ e ∈ B u := by
  simp [blocks]

theorem length_blocks_succ (n : Nat) (B : Nat → List Edge) :
    (blocks (n + 1) B).length = (blocks n B).length + (B n).length := by
  rw [blocks_succ, List.length_append]

theorem blocks_congr {n : Nat} {B C : Nat → List Edge} (h : ∀ u, u < n → B u = C u) :
    blocks n B = blocks n C := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [blocks_succ, blocks_succ, ih fun u hu => h u (by omega), h n (by omega)]

/-- The rows of a list of blocks are its blocks, when block `u` holds edges of source `u`. -/
theorem filter_blocks {B : Nat → List Edge} (hB : ∀ u, ∀ e ∈ B u, e.1 = u) :
    ∀ n u, rowOf (blocks n B) u = if u < n then B u else []
  | 0, u => by simp [blocks_zero, rowOf]
  | n + 1, u => by
    rw [blocks_succ, rowOf, List.filter_append, ← rowOf, filter_blocks hB n u]
    have hn : rowOf (B n) u = if u = n then B n else [] := by
      split
      · next h => subst h; exact List.filter_eq_self.mpr fun e he => by simp [hB _ e he]
      · next h => exact List.filter_eq_nil_iff.mpr fun e he => by simp [hB _ e he]; omega
    rw [← rowOf, hn]
    by_cases h1 : u < n
    · rw [if_pos h1, if_neg (by omega), if_pos (by omega), List.append_nil]
    · by_cases h2 : u = n
      · subst h2; simp
      · rw [if_neg h1, if_neg h2, if_neg (by omega)]; rfl

theorem rowOf_blocks {B : Nat → List Edge} (hB : ∀ u, ∀ e ∈ B u, e.1 = u) {n u : Nat} (hu : u < n) :
    rowOf (blocks n B) u = B u := by
  rw [filter_blocks hB, if_pos hu]

theorem grouped_blocks {B : Nat → List Edge} (hB : ∀ u, ∀ e ∈ B u, e.1 = u) {n k : Nat} (hk : k ≤ n) :
    grouped k (blocks n B) = blocks k B :=
  blocks_congr fun u hu => rowOf_blocks hB (by omega)

theorem rowOf_grouped {n u : Nat} (es : List Edge) (hu : u < n) : rowOf (grouped n es) u = rowOf es u :=
  rowOf_blocks (fun _ => rowOf_src) hu

theorem grouped_grouped (n : Nat) (es : List Edge) : grouped n (grouped n es) = grouped n es :=
  grouped_blocks (fun _ => rowOf_src) (Nat.le_refl n)

theorem mem_grouped {n : Nat} {es : List Edge} {e : Edge} : e ∈ grouped n es ↔ e ∈ es ∧ e.1 < n := by
  simp only [grouped, mem_blocks, mem_rowOf]
  constructor
  · rintro ⟨u, hu, he, rfl⟩; exact ⟨he, hu⟩
  · rintro ⟨he, hu⟩; exact ⟨e.1, hu, he, rfl⟩

theorem length_grouped_succ (n : Nat) (es : List Edge) :
    (grouped (n + 1) es).length = (grouped n es).length + (rowOf es n).length :=
  length_blocks_succ n _

/-- `grouped k es` is a prefix of `grouped n es` for `k ≤ n`. -/
theorem grouped_prefix (es : List Edge) {k : Nat} :
    ∀ n, k ≤ n → ∃ R, grouped n es = grouped k es ++ R
  | n, h => by
    induction n with
    | zero => exact ⟨[], by rw [show k = 0 by omega]; rfl⟩
    | succ n ih =>
      by_cases hk : k = n + 1
      · exact ⟨[], by rw [hk, List.append_nil]⟩
      · obtain ⟨R, hR⟩ := ih (by omega)
        exact ⟨R ++ rowOf es n, by rw [grouped, blocks_succ, ← grouped, hR, List.append_assoc]⟩

/-- The grouped rows are a permutation of the edges whose source is below `n`. -/
theorem grouped_perm_filter (es : List Edge) :
    ∀ n, (grouped n es).Perm (es.filter fun e => decide (e.1 < n))
  | 0 => by simp [grouped, blocks_zero]
  | n + 1 => by
    rw [grouped, blocks_succ, ← grouped]
    refine ((grouped_perm_filter es n).append_right _).trans ?_
    have h := List.filter_append_perm (fun e : Edge => decide (e.1 < n))
      (es.filter fun e => decide (e.1 < n + 1))
    rw [List.filter_filter, List.filter_filter] at h
    refine List.Perm.trans ?_ h
    have e1 : (es.filter fun e => decide (e.1 < n)) =
        es.filter fun e => decide (e.1 < n) && decide (e.1 < n + 1) :=
      List.filter_congr fun e _ => by rw [Bool.eq_iff_iff]; simp <;> omega
    have e2 : rowOf es n = es.filter fun e => !decide (e.1 < n) && decide (e.1 < n + 1) :=
      List.filter_congr fun e _ => by rw [Bool.eq_iff_iff]; simp <;> omega
    rw [← e1, ← e2]

/-- On a valid edge list, the grouped rows are a permutation of the edges. -/
theorem grouped_perm {g : EdgeList} (hg : g.Valid) : (grouped g.n g.edges).Perm g.edges := by
  have h := grouped_perm_filter g.edges g.n
  rwa [List.filter_eq_self.mpr fun e he => by simp [(hg e he).1]] at h

theorem pairwise_of_src {n : Nat} : ∀ l : List Edge, (∀ e ∈ l, e.1 = n) → RowSorted l
  | [], _ => List.Pairwise.nil
  | a :: t, h => List.Pairwise.cons
      (fun b hb => by rw [h a (List.mem_cons_self ..), h b (List.mem_cons_of_mem _ hb)]; exact Nat.le_refl _)
      (pairwise_of_src t fun e he => h e (List.mem_cons_of_mem _ he))

theorem grouped_sorted (es : List Edge) : ∀ n, RowSorted (grouped n es)
  | 0 => List.Pairwise.nil
  | n + 1 => by
    rw [RowSorted, grouped, blocks_succ, List.pairwise_append]
    refine ⟨grouped_sorted es n, ?_, ?_⟩
    · exact pairwise_of_src (rowOf es n) fun e he => rowOf_src e he
    · intro a ha b hb
      have := (mem_grouped.mp ha).2; have := rowOf_src b hb; omega

/-- A list sorted by source is its edges below `n` followed by the others. -/
theorem split_sorted (n : Nat) : ∀ l : List Edge, RowSorted l →
    l = l.filter (fun e => decide (e.1 < n)) ++ l.filter (fun e => !decide (e.1 < n))
  | [], _ => rfl
  | a :: t, h => by
    rw [RowSorted, List.pairwise_cons] at h
    by_cases ha : a.1 < n
    · simp only [List.filter_cons, ha, decide_true, if_true, Bool.not_true, Bool.false_eq_true,
        if_false, List.cons_append]
      exact congrArg _ (split_sorted n t h.2)
    · have hnil : t.filter (fun e => decide (e.1 < n)) = [] :=
        List.filter_eq_nil_iff.mpr fun b hb => by have := h.1 b hb; simp; omega
      have hall : t.filter (fun e => !decide (e.1 < n)) = t :=
        List.filter_eq_self.mpr fun b hb => by have := h.1 b hb; simp; omega
      simp [List.filter_cons, ha, hnil, hall]

theorem grouped_eq_of_sorted : ∀ (n : Nat) (es : List Edge), RowSorted es → (∀ e ∈ es, e.1 < n) →
    grouped n es = es
  | 0, es, _, hb => by
    cases es with
    | nil => rfl
    | cons a t => exact absurd (hb a (List.mem_cons_self ..)) (Nat.not_lt_zero _)
  | n + 1, es, hs, hb => by
    let A := es.filter fun e => decide (e.1 < n)
    have hA : grouped n es = grouped n A := blocks_congr fun u hu => by
      simp only [rowOf, A, List.filter_filter]
      exact List.filter_congr fun e _ => by rw [Bool.eq_iff_iff]; simp <;> omega
    have ih := grouped_eq_of_sorted n A (List.Pairwise.sublist List.filter_sublist hs)
      fun e he => by simpa using (List.mem_filter.mp he).2
    have hr : rowOf es n = es.filter fun e => !decide (e.1 < n) :=
      List.filter_congr fun e he => by have := hb e he; rw [Bool.eq_iff_iff]; simp <;> omega
    rw [grouped, blocks_succ, ← grouped, hA, ih, hr]
    exact (split_sorted n es hs).symm

/-- H6.2 (order): on a valid edge list, grouping by row gives back the list exactly when it is
sorted by source. -/
theorem grouped_eq_iff {g : EdgeList} (hg : g.Valid) : grouped g.n g.edges = g.edges ↔ RowSorted g.edges := by
  constructor
  · intro h; rw [← h]; exact grouped_sorted _ _
  · intro h; exact grouped_eq_of_sorted g.n g.edges h fun e he => (hg e he).1

/-- A list of `n` elements is its own elements read by index. -/
theorem map_range_getD {α : Type} (l : List α) (d : α) {n : Nat} (h : l.length = n) :
    (List.range n).map (fun i => l.getD i d) = l := by
  apply List.ext_getElem (by simp [h])
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- Two lists of edges are permutations of each other when both have no duplicate and they have
the same members. -/
theorem perm_of_nodup {α : Type} [DecidableEq α] : ∀ {l₁ l₂ : List α}, l₁.Nodup → l₂.Nodup →
    (∀ e, e ∈ l₁ ↔ e ∈ l₂) → l₁.Perm l₂
  | [], [], _, _, _ => List.Perm.nil
  | [], b :: _, _, _, h => by simpa using (h b).mpr (List.mem_cons_self ..)
  | a :: t, l₂, h₁, h₂, h => by
    rw [List.nodup_cons] at h₁
    have ha : a ∈ l₂ := (h a).mp (List.mem_cons_self ..)
    refine List.Perm.trans ?_ (List.perm_cons_erase ha).symm
    refine List.Perm.cons a (perm_of_nodup h₁.2 (h₂.erase a) fun e => ?_)
    rw [h₂.mem_erase_iff]
    constructor
    · intro he; exact ⟨fun hea => h₁.1 (hea ▸ he), (h e).mp (List.mem_cons_of_mem _ he)⟩
    · rintro ⟨hne, he⟩
      rcases List.mem_cons.mp ((h e).mpr he) with rfl | h'
      · exact absurd rfl hne
      · exact h'

/-- Two lists strictly increasing in the target, with the same members, are equal. -/
theorem eq_of_sorted_mem : ∀ {l₁ l₂ : List Edge}, l₁.Pairwise (fun a b => a.2.1 < b.2.1) →
    l₂.Pairwise (fun a b => a.2.1 < b.2.1) → (∀ e, e ∈ l₁ ↔ e ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => by simpa using (h b).mpr (List.mem_cons_self ..)
  | a :: _, [], _, _, h => by simpa using (h a).mp (List.mem_cons_self ..)
  | a :: t₁, b :: t₂, h₁, h₂, h => by
    rw [List.pairwise_cons] at h₁ h₂
    have hab : a = b := by
      rcases List.mem_cons.mp ((h a).mp (List.mem_cons_self ..)) with e | ha
      · exact e
      · rcases List.mem_cons.mp ((h b).mpr (List.mem_cons_self ..)) with e | hb
        · exact e.symm
        · have := h₁.1 b hb; have := h₂.1 a ha; omega
    subst hab
    refine congrArg _ (eq_of_sorted_mem h₁.2 h₂.2 fun e => ?_)
    constructor
    · intro he
      rcases List.mem_cons.mp ((h e).mp (List.mem_cons_of_mem _ he)) with rfl | h'
      · exact absurd (h₁.1 _ he) (Nat.lt_irrefl _)
      · exact h'
    · intro he
      rcases List.mem_cons.mp ((h e).mpr (List.mem_cons_of_mem _ he)) with rfl | h'
      · exact absurd (h₂.1 _ he) (Nat.lt_irrefl _)
      · exact h'

end GraphRepresentations
