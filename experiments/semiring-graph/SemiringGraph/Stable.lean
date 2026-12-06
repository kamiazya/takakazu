import SemiringGraph.Graph

/-!
# Stabilization: walks of more than `n - 1` edges change nothing

With natural weights, a walk that repeats a vertex contains a cycle of non-negative weight that can
be cut. So every walk from `s < n` can be replaced by a walk of at most `n - 1` edges that weighs no
more (`short_walk`), and

* `minPlus_stable`: for `k ≥ n - 1` the at-most-`k` min-plus row equals the at-most-`(n - 1)` row;
* `bool_stable`: the same for the Boolean row, obtained from the min-plus one through the support
  homomorphism `supp` (the graph with weight 0 on every edge).

`LWalk` is a walk with the list of its vertices, used for the proof only; `pigeon` is the
pigeonhole bound on a list without repetitions of vertices below `n`.
-/

namespace SemiringGraph

open CertifyingBfs (Graph Path)

/-- A walk with the list of the vertices it visits, `s` first. -/
inductive LWalk (g : WGraph) (s : Nat) : Nat → Nat → Nat → List Nat → Prop
  | nil : LWalk g s s 0 0 [s]
  | step {u v k w c : Nat} {L : List Nat} : LWalk g s u k w L → (u, v, c) ∈ g.edges →
      LWalk g s v (k + 1) (w + c) (L ++ [v])

theorem LWalk.toWWalk {g : WGraph} {s v k w : Nat} {L : List Nat} (h : LWalk g s v k w L) :
    WWalk g s v k w := by
  induction h with
  | nil => exact .nil
  | step _ he ih => exact .step ih he

theorem WWalk.toLWalk {g : WGraph} {s v k w : Nat} (h : WWalk g s v k w) :
    ∃ L, LWalk g s v k w L := by
  induction h with
  | nil => exact ⟨_, .nil⟩
  | step _ he ih => obtain ⟨L, hL⟩ := ih; exact ⟨_, .step hL he⟩

theorem LWalk.length {g : WGraph} {s v k w : Nat} {L : List Nat} (h : LWalk g s v k w L) :
    L.length = k + 1 := by
  induction h with
  | nil => rfl
  | step _ _ ih => simp [ih]

theorem LWalk.mem_lt {g : WGraph} (hE : g.EdgesIn) {s v k w : Nat} {L : List Nat} (hs : s < g.n)
    (h : LWalk g s v k w L) : ∀ x ∈ L, x < g.n := by
  induction h with
  | nil => intro x hx; simp at hx; omega
  | step _ he ih =>
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact ih x hx
    · exact (hE _ he).2

/-- The walk up to any vertex it visits: a prefix of its list, of no more weight. -/
theorem LWalk.prefix {g : WGraph} {s v k w : Nat} {L : List Nat} (h : LWalk g s v k w L)
    {x : Nat} (hx : x ∈ L) : ∃ k' w' L', LWalk g s x k' w' L' ∧ w' ≤ w ∧ L' <+: L := by
  induction h with
  | nil => simp at hx; subst hx; exact ⟨_, _, _, .nil, Nat.le_refl _, List.prefix_refl _⟩
  | @step u v k w c L hL he ih =>
    simp only [List.mem_append, List.mem_singleton] at hx
    by_cases hxL : x ∈ L
    · obtain ⟨k', w', L', h', hw, hp⟩ := ih hxL
      exact ⟨k', w', L', h', by omega, hp.trans (List.prefix_append _ _)⟩
    · have : x = v := hx.resolve_left hxL
      subst this
      exact ⟨_, _, _, .step hL he, Nat.le_refl _, List.prefix_refl _⟩

/-- Every walk can be replaced by one without a repeated vertex, of no more weight. -/
theorem LWalk.shorten {g : WGraph} {s v k w : Nat} {L : List Nat} (h : LWalk g s v k w L) :
    ∃ k' w' L', LWalk g s v k' w' L' ∧ w' ≤ w ∧ L'.Nodup := by
  induction h with
  | nil => exact ⟨_, _, _, .nil, Nat.le_refl _, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
  | @step u v k w c L _ he ih =>
    obtain ⟨k1, w1, L1, h1, hw1, hn1⟩ := ih
    by_cases hv : v ∈ L1
    · obtain ⟨k2, w2, L2, h2, hw2, hp⟩ := h1.prefix hv
      exact ⟨k2, w2, L2, h2, by omega, hn1.sublist hp.sublist⟩
    · refine ⟨_, _, _, .step h1 he, by omega, ?_⟩
      rw [List.Nodup, List.pairwise_append]
      exact ⟨hn1, List.pairwise_singleton _ _, fun a ha b hb => by
        simp at hb; subst hb; exact fun e => hv (e ▸ ha)⟩

theorem length_filter_ne {L : List Nat} (hL : L.Nodup) (a : Nat) :
    L.length ≤ (L.filter (· != a)).length + 1 := by
  induction L with
  | nil => simp
  | cons x t ih =>
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp hL
    by_cases e : x = a
    · subst e
      have : t.filter (· != x) = t :=
        List.filter_eq_self.mpr fun y hy => by simp; exact fun e => hx (e ▸ hy)
      simp [this]
    · have := ih ht
      simp [List.filter_cons, e]; omega

/-- Pigeonhole: a list without repetitions of numbers below `n` has at most `n` elements. -/
theorem pigeon : ∀ (n : Nat) (L : List Nat), L.Nodup → (∀ x ∈ L, x < n) → L.length ≤ n
  | 0, L, _, h => by
    cases L with
    | nil => simp
    | cons x _ => exact absurd (h x (by simp)) (by omega)
  | n + 1, L, hn, h => by
    have := length_filter_ne hn n
    have := pigeon n (L.filter (· != n)) (hn.sublist List.filter_sublist) fun x hx => by
      simp only [List.mem_filter, bne_iff_ne, ne_eq] at hx
      have := h x hx.1; omega
    omega

/-- Every walk from `s < n` can be replaced by one of at most `n - 1` edges of no more weight. -/
theorem short_walk {g : WGraph} (hE : g.EdgesIn) {s v k w : Nat} (hs : s < g.n)
    (h : WWalk g s v k w) : ∃ k' w', k' ≤ g.n - 1 ∧ w' ≤ w ∧ WWalk g s v k' w' := by
  obtain ⟨L, hL⟩ := h.toLWalk
  obtain ⟨k', w', L', h', hw, hn⟩ := hL.shorten
  have := pigeon g.n L' hn (h'.mem_lt hE hs)
  rw [h'.length] at this
  exact ⟨k', w', by omega, hw, h'.toWWalk⟩

/-- H8: for `k ≥ n - 1`, the at-most-`k` min-plus row equals the at-most-`(n - 1)` row. -/
theorem minPlus_stable {g : WGraph} (hE : g.EdgesIn) {s v k : Nat} (hs : s < g.n) (hv : v < g.n)
    (hk : g.n - 1 ≤ k) :
    atMost minPlus g.n (wAdj g) k s v = atMost minPlus g.n (wAdj g) (g.n - 1) s v := by
  apply Least.eq_of_dominated (minPlus_atMost hE k hv) (minPlus_atMost hE (g.n - 1) hv)
  · rintro w ⟨d, hd, h⟩; exact ⟨d, by omega, h⟩
  · rintro w ⟨d, _, h⟩
    obtain ⟨k', w', hk', hw', h'⟩ := short_walk hE hs h
    exact ⟨w', hw', k', hk', h'⟩

/-- The graph with weight 0 on every edge. -/
def weighted0 (g : Graph) : WGraph := ⟨g.n, g.edges.map fun e => (e.1, e.2, 0)⟩

theorem boolAdj_eq_supp (g : Graph) (u v : Nat) :
    boolAdj g u v = supp (wAdj (weighted0 g) u v) := by
  rw [supp_wAdj]
  simp [WGraph.unweighted, weighted0, List.map_map, Function.comp_def]

/-- H8, Boolean, from the min-plus one through `supp`: for `k ≥ n - 1`, the at-most-`k` Boolean
row equals the at-most-`(n - 1)` row. -/
theorem bool_stable {g : Graph} (hE : EdgesIn g) {s v k : Nat} (hs : s < g.n) (hv : v < g.n)
    (hk : g.n - 1 ≤ k) :
    atMost boolSR g.n (boolAdj g) k s v = atMost boolSR g.n (boolAdj g) (g.n - 1) s v := by
  have hE0 : (weighted0 g).EdgesIn := by
    intro e he
    simp only [weighted0, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    exact hE e' he'
  have hA : boolAdj g = fun u v => supp (wAdj (weighted0 g) u v) := by
    funext u v; exact boolAdj_eq_supp g u v
  have hn : (weighted0 g).n = g.n := rfl
  rw [hA, ← hom_atMost supp_hom, ← hom_atMost supp_hom, ← hn,
    minPlus_stable hE0 (by rw [hn]; exact hs) (by rw [hn]; exact hv) (by rw [hn]; exact hk)]

end SemiringGraph
