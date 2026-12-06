import SemiringGraph.Matrix
import CertifyingBfs.Graph

/-!
# Adjacency matrices, walks and the matrix-power identities

The unweighted graphs, walks and reachability are those of certifying-bfs (`CertifyingBfs.Graph`,
`CertifyingBfs.Path`), reused, not redefined. A weighted graph (`WGraph`) has a list of edges
`(u, v, w)` with a natural weight `w`; repeated edges and self-loops are allowed. `WWalk g s v k w`
(a walk of `k` edges from `s` to `v` of total weight `w`) is defined like `CertifyingBfs.Path` and
mentions no matrix.

`toDense S es` is the dense matrix of a list of entries `(u, v, a)`: the entry `(u, v)` is the sum
of the values of the entries at `(u, v)`. `wAdj g` is that of the weighted edges in `minPlus`.

`Least P x` says that `x` is the least `w` with `P w` (`inf` when there is none).

* `bool_exact`: the `k`-th Boolean power of the adjacency has `true` at `(s, v)` exactly when
  there is a walk of `k` edges from `s` to `v`; `bool_atMost`: the same for at most `k` edges;
* `minPlus_exact`, `minPlus_atMost`: the min-plus entries are the least weights of the walks of
  exactly and of at most `k` edges, `inf` when there is none (`Least.eq_inf_iff`,
  `Least.eq_fin_iff`);
* `supp_wAdj`: the support of the min-plus adjacency is the Boolean adjacency of the graph
  without its weights.

Every identity needs the edges to have their ends below `n` (`EdgesIn`); the control
`out_of_range_edge` shows why.
-/

namespace SemiringGraph

open CertifyingBfs (Graph Path)

variable {α : Type}

/-! ## Entries, dense adjacency -/

/-- The dense matrix of a list of entries: the sum of the values of the entries at `(u, v)`. -/
def toDense (S : SR α) (es : List (Nat × Nat × α)) : Mat α := fun u v =>
  es.foldr (fun e acc => if e.1 = u ∧ e.2.1 = v then S.add e.2.2 acc else acc) S.zero

/-- The Boolean adjacency of a graph. -/
def boolAdj (g : Graph) : Mat Bool := fun u v => decide ((u, v) ∈ g.edges)

/-- Every edge has its ends below `n`. -/
def EdgesIn (g : Graph) : Prop := ∀ e ∈ g.edges, e.1 < g.n ∧ e.2 < g.n

/-- The Boolean adjacency is `toDense` of the edges with the value `true`. -/
theorem boolAdj_eq_toDense (g : Graph) (u v : Nat) :
    boolAdj g u v = toDense boolSR (g.edges.map fun e => (e.1, e.2, true)) u v := by
  unfold boolAdj toDense
  induction g.edges with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, List.foldr_cons, List.mem_cons, ← ih]
    obtain ⟨a, b⟩ := e
    by_cases hab : a = u ∧ b = v
    · obtain ⟨rfl, rfl⟩ := hab; simp [boolSR]
    · simp only [hab, if_false]
      have : (u, v) ≠ (a, b) := fun e => hab ⟨(Prod.mk.inj e).1.symm, (Prod.mk.inj e).2.symm⟩
      simp [this]

/-- A weighted directed graph: `n` vertices and edges `(u, v, w)`. -/
structure WGraph where
  n : Nat
  edges : List (Nat × Nat × Nat)
  deriving Repr, DecidableEq, Inhabited

def WGraph.EdgesIn (g : WGraph) : Prop := ∀ e ∈ g.edges, e.1 < g.n ∧ e.2.1 < g.n

/-- The min-plus entries of the edges. -/
def WGraph.entries (g : WGraph) : List (Nat × Nat × MinPlus) :=
  g.edges.map fun e => (e.1, e.2.1, .fin e.2.2)

/-- The min-plus adjacency: the least weight of the edges `(u, v, ·)`, `inf` if there is none. -/
def wAdj (g : WGraph) : Mat MinPlus := toDense minPlus g.entries

/-- The graph without its weights. -/
def WGraph.unweighted (g : WGraph) : Graph := ⟨g.n, g.edges.map fun e => (e.1, e.2.1)⟩

/-- `WWalk g s v k w`: a walk of `k` edges of `g` from `s` to `v`, of total weight `w`. -/
inductive WWalk (g : WGraph) (s : Nat) : Nat → Nat → Nat → Prop
  | nil : WWalk g s s 0 0
  | step {u v k w c : Nat} : WWalk g s u k w → (u, v, c) ∈ g.edges → WWalk g s v (k + 1) (w + c)

/-! ## Least values -/

/-- `x` is the least `w` with `P w`, and `inf` when there is none. -/
def Least (P : Nat → Prop) : MinPlus → Prop
  | .inf => ∀ w, ¬ P w
  | .fin w => P w ∧ ∀ w', P w' → w ≤ w'

theorem Least.congr {P Q : Nat → Prop} (hPQ : ∀ w, P w ↔ Q w) {x : MinPlus} (h : Least P x) :
    Least Q x := by
  cases x with
  | inf => exact fun w hq => h w ((hPQ w).mpr hq)
  | fin w => exact ⟨(hPQ w).mp h.1, fun w' hq => h.2 w' ((hPQ w').mpr hq)⟩

theorem Least.add {P Q : Nat → Prop} {a b : MinPlus} (ha : Least P a) (hb : Least Q b) :
    Least (fun w => P w ∨ Q w) (minPlus.add a b) := by
  cases a <;> cases b <;> simp only [minPlus, MinPlus.min, Least] at ha hb ⊢
  · rename_i x y
    by_cases hxy : x ≤ y
    · rw [Nat.min_eq_left hxy]
      exact ⟨.inl ha.1, fun w' h => h.elim (ha.2 w') (fun q => Nat.le_trans hxy (hb.2 w' q))⟩
    · rw [Nat.min_eq_right (by omega)]
      exact ⟨.inr hb.1, fun w' h => h.elim (fun p => by have := ha.2 w' p; omega) (hb.2 w')⟩
  · exact ⟨.inl ha.1, fun w' h => h.elim (ha.2 w') (fun q => absurd q (hb w'))⟩
  · exact ⟨.inr hb.1, fun w' h => h.elim (fun p => absurd p (ha w')) (hb.2 w')⟩
  · exact fun w h => h.elim (ha w) (hb w)

theorem Least.mul {P Q : Nat → Prop} {a b : MinPlus} (ha : Least P a) (hb : Least Q b) :
    Least (fun w => ∃ x y, P x ∧ Q y ∧ w = x + y) (minPlus.mul a b) := by
  cases a <;> cases b <;> simp only [minPlus, MinPlus.plus, Least] at ha hb ⊢
  · exact ⟨⟨_, _, ha.1, hb.1, rfl⟩, fun w' ⟨x, y, px, qy, e⟩ => by
      have := ha.2 x px; have := hb.2 y qy; omega⟩
  all_goals first
    | exact fun w ⟨x, y, px, _, _⟩ => ha x px
    | exact fun w ⟨x, y, _, qy, _⟩ => hb y qy

theorem Least.sum {n : Nat} {P : Nat → Nat → Prop} {f : Nat → MinPlus}
    (hf : ∀ l, l < n → Least (P l) (f l)) :
    Least (fun w => ∃ l, l < n ∧ P l w) (sumR minPlus n f) := by
  induction n with
  | zero => exact fun w ⟨l, hl, _⟩ => by omega
  | succ n ih =>
    apply Least.congr _ (Least.add (ih fun l hl => hf l (by omega)) (hf n (by omega)))
    intro w; constructor
    · rintro (⟨l, hl, p⟩ | p)
      · exact ⟨l, by omega, p⟩
      · exact ⟨n, by omega, p⟩
    · rintro ⟨l, hl, p⟩
      by_cases e : l = n
      · subst e; exact .inr p
      · exact .inl ⟨l, by omega, p⟩

theorem Least.unique {P : Nat → Prop} {a b : MinPlus} (ha : Least P a) (hb : Least P b) :
    a = b := by
  cases a <;> cases b <;> simp only [Least] at ha hb
  · rename_i x y; have := ha.2 y hb.1; have := hb.2 x ha.1; congr 1; omega
  · exact absurd ha.1 (hb _)
  · exact absurd hb.1 (ha _)
  · rfl

theorem Least.eq_inf_iff {P : Nat → Prop} {x : MinPlus} (h : Least P x) :
    x = .inf ↔ ∀ w, ¬ P w := by
  cases x with
  | inf => exact ⟨fun _ => h, fun _ => rfl⟩
  | fin w => exact ⟨fun e => (by cases e), fun hn => absurd h.1 (hn w)⟩

theorem Least.eq_fin_iff {P : Nat → Prop} {x : MinPlus} (h : Least P x) (w : Nat) :
    x = .fin w ↔ P w ∧ ∀ w', P w' → w ≤ w' := by
  constructor
  · rintro rfl; exact h
  · intro hw; exact h.unique hw

/-- Two least values agree when every value of one side is bounded by a value of the other. -/
theorem Least.eq_of_dominated {P Q : Nat → Prop} {a b : MinPlus} (ha : Least P a)
    (hb : Least Q b) (hQP : ∀ w, Q w → P w) (hPQ : ∀ w, P w → ∃ w', w' ≤ w ∧ Q w') : a = b := by
  cases a <;> cases b <;> simp only [Least] at ha hb
  · rename_i x y
    have := ha.2 y (hQP y hb.1)
    obtain ⟨w', hw', q⟩ := hPQ x ha.1
    have := hb.2 w' q; congr 1; omega
  · obtain ⟨w', _, q⟩ := hPQ _ ha.1; exact absurd q (hb w')
  · exact absurd (hQP _ hb.1) (ha _)
  · rfl

/-- The min-plus adjacency is the least weight of the edges `(u, v, ·)`. -/
theorem wAdj_least (g : WGraph) (u v : Nat) : Least (fun w => (u, v, w) ∈ g.edges) (wAdj g u v) := by
  unfold wAdj toDense WGraph.entries
  induction g.edges with
  | nil => exact fun w h => by cases h
  | cons e es ih =>
    obtain ⟨a, b, c⟩ := e
    simp only [List.map_cons, List.foldr_cons]
    by_cases hab : a = u ∧ b = v
    · obtain ⟨rfl, rfl⟩ := hab
      simp only [and_self, if_true]
      apply Least.congr _ (Least.add (P := fun w => w = c) (by exact ⟨rfl, fun _ h => by omega⟩) ih)
      intro w; simp only [List.mem_cons, Prod.mk.injEq, true_and]
    · simp only [hab, if_false]
      apply Least.congr _ ih
      intro w; simp only [List.mem_cons, Prod.mk.injEq]
      constructor
      · exact .inr
      · rintro (⟨rfl, rfl, rfl⟩ | h)
        · exact absurd ⟨rfl, rfl⟩ hab
        · exact h

/-! ## Walks -/

theorem path_zero {g : Graph} {s v : Nat} : Path g s v 0 ↔ v = s := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .nil

theorem path_succ {g : Graph} {s v k : Nat} :
    Path g s v (k + 1) ↔ ∃ u, Path g s u k ∧ (u, v) ∈ g.edges := by
  constructor
  · intro h; cases h with
    | step hp he => exact ⟨_, hp, he⟩
  · rintro ⟨u, hp, he⟩; exact .step hp he

theorem wwalk_zero {g : WGraph} {s v w : Nat} : WWalk g s v 0 w ↔ v = s ∧ w = 0 := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact .nil

theorem wwalk_succ {g : WGraph} {s v k w : Nat} :
    WWalk g s v (k + 1) w ↔ ∃ u x c, WWalk g s u k x ∧ (u, v, c) ∈ g.edges ∧ w = x + c := by
  constructor
  · intro h; cases h with
    | step hp he => exact ⟨_, _, _, hp, he, rfl⟩
  · rintro ⟨u, x, c, hp, he, rfl⟩; exact .step hp he

/-- A sum of Booleans is `true` exactly when one of its terms is. -/
theorem bool_sumR {n : Nat} {f : Nat → Bool} : sumR boolSR n f = true ↔ ∃ l, l < n ∧ f l = true := by
  induction n with
  | zero => simp [sumR, boolSR]
  | succ n ih =>
    simp only [sumR, boolSR, Bool.or_eq_true] at ih ⊢
    rw [ih]; constructor
    · rintro (⟨l, hl, h⟩ | h)
      · exact ⟨l, by omega, h⟩
      · exact ⟨n, by omega, h⟩
    · rintro ⟨l, hl, h⟩
      by_cases e : l = n
      · subst e; exact .inr h
      · exact .inl ⟨l, by omega, h⟩

/-! ## H3: Boolean reachability -/

/-- H3: the `k`-th Boolean power of the adjacency is `true` at `(s, v)` exactly when there is a walk
of `k` edges from `s` to `v`. -/
theorem bool_exact {g : Graph} (hE : EdgesIn g) (k s v : Nat) :
    mpow boolSR g.n (boolAdj g) k s v = true ↔ Path g s v k := by
  induction k generalizing v with
  | zero =>
    rw [path_zero]; simp only [mpow, ident, boolSR]
    by_cases e : s = v <;> simp [e]; omega
  | succ k ih =>
    rw [path_succ]; simp only [mpow, mmul]
    rw [bool_sumR]
    constructor
    · rintro ⟨l, _, hl⟩
      simp only [boolSR, Bool.and_eq_true, boolAdj, decide_eq_true_eq] at hl
      exact ⟨l, (ih l).mp hl.1, hl.2⟩
    · rintro ⟨u, hp, he⟩
      refine ⟨u, (hE _ he).1, ?_⟩
      simp only [boolSR, Bool.and_eq_true, boolAdj, decide_eq_true_eq]
      exact ⟨(ih u).mpr hp, he⟩

/-- H3: the at-most-`k` Boolean entry is `true` exactly when there is a walk of at most `k`
edges. -/
theorem bool_atMost {g : Graph} (hE : EdgesIn g) (k : Nat) {s v : Nat} (hv : v < g.n) :
    atMost boolSR g.n (boolAdj g) k s v = true ↔ ∃ d, d ≤ k ∧ Path g s v d := by
  rw [atMost_eq_sum boolSR_lawful boolSR_idem _ _ _ hv, bool_sumR]
  constructor
  · rintro ⟨d, hd, h⟩; exact ⟨d, by omega, (bool_exact hE d s v).mp h⟩
  · rintro ⟨d, hd, h⟩; exact ⟨d, by omega, (bool_exact hE d s v).mpr h⟩

/-! ## H4: min-plus walks -/

/-- H4: the entry `(s, v)` of the `k`-th min-plus power is the least weight of the walks of
exactly `k` edges from `s` to `v`, `inf` when there is none. -/
theorem minPlus_exact {g : WGraph} (hE : g.EdgesIn) (k s v : Nat) :
    Least (WWalk g s v k) (mpow minPlus g.n (wAdj g) k s v) := by
  induction k generalizing v with
  | zero =>
    simp only [mpow, ident, minPlus]
    split
    · rename_i e; subst e
      exact ⟨wwalk_zero.mpr ⟨rfl, rfl⟩, fun w' h => by have := (wwalk_zero.mp h).2; omega⟩
    · rename_i e; exact fun w h => e (wwalk_zero.mp h).1.symm
  | succ k ih =>
    simp only [mpow, mmul]
    apply Least.congr _ (Least.sum fun l _ => Least.mul (ih l) (wAdj_least g l v))
    intro w; rw [wwalk_succ]; constructor
    · rintro ⟨l, _, x, c, hx, hc, rfl⟩; exact ⟨l, x, c, hx, hc, rfl⟩
    · rintro ⟨u, x, c, hx, hc, rfl⟩; exact ⟨u, (hE _ hc).1, x, c, hx, hc, rfl⟩

/-- H4: the at-most-`k` min-plus entry is the least weight of the walks of at most `k` edges. -/
theorem minPlus_atMost {g : WGraph} (hE : g.EdgesIn) (k : Nat) {s v : Nat} (hv : v < g.n) :
    Least (fun w => ∃ d, d ≤ k ∧ WWalk g s v d w) (atMost minPlus g.n (wAdj g) k s v) := by
  rw [atMost_eq_sum minPlus_lawful minPlus_idem _ _ _ hv]
  apply Least.congr _ (Least.sum fun d _ => minPlus_exact hE d s v)
  intro w; constructor
  · rintro ⟨d, hd, h⟩; exact ⟨d, by omega, h⟩
  · rintro ⟨d, hd, h⟩; exact ⟨d, by omega, h⟩

/-- H4: the support of the min-plus adjacency is the Boolean adjacency of the graph without its
weights. -/
theorem supp_wAdj (g : WGraph) (u v : Nat) : supp (wAdj g u v) = boolAdj g.unweighted u v := by
  have hl := wAdj_least g u v
  simp only [boolAdj, WGraph.unweighted, List.mem_map, Prod.mk.injEq]
  cases h : wAdj g u v with
  | inf =>
    rw [h] at hl
    simp only [supp, false_eq_decide_iff, not_exists, not_and]
    intro e he hu hv
    exact hl e.2.2 (by show (u, v, e.2.2) ∈ g.edges; rw [← hu, ← hv]; exact he)
  | fin w =>
    rw [h] at hl
    simp only [supp, true_eq_decide_iff]
    exact ⟨(u, v, w), hl.1, rfl, rfl⟩

end SemiringGraph
