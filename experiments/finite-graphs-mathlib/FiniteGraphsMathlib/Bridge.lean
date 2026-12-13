import FiniteGraphs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.Digraph.Orientation
import Mathlib.Data.Sym.Sym2

/-!
# The bridge from the executable model to mathlib (B1 to B5)

Maps from the model of `experiments/finite-graphs` to mathlib's `SimpleGraph (Fin n)`, `Sym2` and
`Digraph (Fin n)`, and back from `SimpleGraph`, with the theorems that say what carries over. No
graph, walk, validity or relabelling notion is defined here; the laws of the model are imported.

* B1: `toSimpleGraph_adj`, `toSimpleGraph_adj_simple`, `toSym2_injective`, `isLoop_iff_isDiag`,
  `edgeSet_toSimpleGraph`;
* B2: `walk_iff_simple` (simple graphs: walks of `d` edges correspond), `reach_iff` (every
  undirected multigraph: reachability corresponds);
* B3: `toSimpleGraph_ofSimpleGraph`, `ofSimpleGraph_toSimpleGraph`;
* B4: `relabelIso` (a relabelling is a graph isomorphism), `relabelIso_apply`;
* B5: `toDigraph_adj`, `toDigraph_loop`, `toSimpleGraphInclusive_orient`. No walk correspondence
  for `Digraph`: no walk notion for it was found at this mathlib revision.

What the maps lose (loops, repeated edges, weights, direction) is in `Controls`.
-/

namespace FiniteGraphs.Bridge

open FiniteGraphs

variable {n : Nat}

/-! ## B1: adjacency and edges -/

/-- The simple graph of an undirected multigraph: loops, repeated edges and weights dropped. -/
def toSimpleGraph (g : UGraph n) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ uadj g a b = true
  -- mathlib's `SimpleGraph` takes the classes `Std.Symm` and `Std.Irrefl` here.
  symm := ⟨fun a b h => ⟨h.1.symm, by rw [uadj_comm]; exact h.2⟩⟩
  loopless := ⟨fun a h => h.1 rfl⟩

instance (g : UGraph n) : DecidableRel (toSimpleGraph g).Adj :=
  fun a b => inferInstanceAs (Decidable (a ≠ b ∧ uadj g a b = true))

theorem toSimpleGraph_adj (g : UGraph n) (a b : Fin n) :
    (toSimpleGraph g).Adj a b ↔ a ≠ b ∧ uadj g a b = true := Iff.rfl

theorem toSimpleGraph_adj_simple (s : SGraph n) (a b : Fin n) :
    (toSimpleGraph s.1).Adj a b ↔ uadj s.1 a b = true := by
  rw [toSimpleGraph_adj]
  refine ⟨And.right, fun h => ⟨fun hab => ?_, h⟩⟩
  subst hab; rw [s.uadj_irrefl] at h; exact absurd h (by simp)

/-- An unordered pair as an element of `Sym2`. -/
def toSym2 (p : UPair n) : Sym2 (Fin n) := s(p.val.1, p.val.2)

theorem toSym2_injective : Function.Injective (toSym2 (n := n)) := by
  intro p q h
  simp only [toSym2, Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Subtype.ext (Prod.ext h1 h2)
  · have hp := p.2; have hq := q.2
    have e1 := congrArg Fin.val h1; have e2 := congrArg Fin.val h2
    rw [Fin.le_def] at hp hq
    apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> omega

theorem isLoop_iff_isDiag (p : UPair n) : p.IsLoop ↔ (toSym2 p).IsDiag := by
  simp [UPair.IsLoop, toSym2, Sym2.mk_isDiag_iff]

theorem toSym2_mk (a b : Fin n) : toSym2 (UPair.mk a b) = s(a, b) := by
  unfold UPair.mk toSym2
  split
  · rfl
  · exact Sym2.eq_swap

theorem isLoop_mk_iff (a b : Fin n) : (UPair.mk a b).IsLoop ↔ a = b := by
  rw [isLoop_iff_isDiag, toSym2_mk, Sym2.mk_isDiag_iff]

theorem edgeSet_toSimpleGraph (g : UGraph n) :
    (toSimpleGraph g).edgeSet = {e | ∃ p w, (p, w) ∈ g.edges ∧ ¬ p.IsLoop ∧ toSym2 p = e} := by
  ext e
  induction e using Sym2.ind with
  | h a b =>
    rw [SimpleGraph.mem_edgeSet, toSimpleGraph_adj, uadj_iff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hne, w, hw⟩
      exact ⟨_, w, hw, by rw [isLoop_mk_iff]; exact hne, toSym2_mk a b⟩
    · rintro ⟨p, w, hp, hl, he⟩
      have : p = UPair.mk a b := toSym2_injective (he.trans (toSym2_mk a b).symm)
      subst this
      exact ⟨fun h => hl ((isLoop_mk_iff a b).mpr h), w, hp⟩

/-! ## B2: walks and reachability -/

theorem uadj_of_mem {g : UGraph n} {a b : Fin n} {w : Option Nat} (h : (a, b, w) ∈ g.orient.edges) :
    uadj g a b = true := (adj_iff _ a b).mpr ⟨w, h⟩

/-- For a simple graph, the walks of `d` edges are those of mathlib. -/
theorem walk_iff_simple (s : SGraph n) (a b : Fin n) (d : Nat) :
    UReach s.1 a b d ↔ ∃ p : (toSimpleGraph s.1).Walk a b, p.length = d := by
  constructor
  · intro h
    unfold UReach at h
    induction h with
    | nil => exact ⟨.nil, rfl⟩
    | @step u v d w _ he ih =>
      obtain ⟨p, hp⟩ := ih
      have hadj : (toSimpleGraph s.1).Adj u v := (toSimpleGraph_adj_simple s u v).mpr (uadj_of_mem he)
      exact ⟨p.concat hadj, by rw [SimpleGraph.Walk.length_concat, hp]⟩
  · rintro ⟨p, rfl⟩
    induction p with
    | nil => exact .nil
    | cons h p ih =>
      obtain ⟨w, hw⟩ := (adj_iff _ _ _).mp ((toSimpleGraph_adj_simple s _ _).mp h)
      rw [SimpleGraph.Walk.length_cons]
      exact DReach.cons hw ih

/-- For every undirected multigraph (loops and repeated edges allowed), reachability is that of
mathlib. -/
theorem reach_iff (g : UGraph n) (a b : Fin n) :
    (∃ d, UReach g a b d) ↔ (toSimpleGraph g).Reachable a b := by
  constructor
  · rintro ⟨d, h⟩
    unfold UReach at h
    induction h with
    | nil => exact SimpleGraph.Reachable.refl _
    | @step u v d w _ he ih =>
      by_cases huv : u = v
      · subst huv; exact ih
      · exact ih.trans (SimpleGraph.Adj.reachable ⟨huv, uadj_of_mem he⟩)
  · rintro ⟨p⟩
    induction p with
    | nil => exact ⟨0, .nil⟩
    | cons h p ih =>
      obtain ⟨d, hd⟩ := ih
      obtain ⟨w, hw⟩ := (adj_iff _ _ _).mp h.2
      exact ⟨d + 1, DReach.cons hw hd⟩

/-! ## B3: back from mathlib -/

theorem tableOk_of_simpleGraph (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    tableOkB (fun a b => decide (G.Adj a b)) = true :=
  (tableOkB_iff _).mpr ⟨fun a b => by simp [G.adj_comm], fun a => by simp⟩

/-- The simple graph of the model with the adjacency of `G`. -/
def ofSimpleGraph (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : SGraph n :=
  ofTable (fun a b => decide (G.Adj a b)) (tableOk_of_simpleGraph G)

theorem toSimpleGraph_ofSimpleGraph (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    toSimpleGraph (ofSimpleGraph G).1 = G := by
  ext a b
  rw [toSimpleGraph_adj, ofSimpleGraph, uadj_ofTable, decide_eq_true_iff]
  exact ⟨And.right, fun h => ⟨G.ne_of_adj h, h⟩⟩

theorem ofSimpleGraph_toSimpleGraph (s : SGraph n) :
    (ofSimpleGraph (toSimpleGraph s.1)).1.Equiv s.1 := by
  have ht : (fun a b => decide ((toSimpleGraph s.1).Adj a b)) = uadj s.1 := by
    funext a b
    rw [Bool.eq_iff_iff, decide_eq_true_iff, toSimpleGraph_adj_simple]
  have : (ofSimpleGraph (toSimpleGraph s.1)).1 = (ofTable (uadj s.1) s.tableOk).1 := by
    simp only [ofSimpleGraph, ofTable, ht]
  rw [this]
  exact ofTable_uadj s

/-! ## B4: relabelling is isomorphism -/

/-- The isomorphism of mathlib given by a relabelling. -/
def relabelIso (σ : Relabel n) (g : UGraph n) : toSimpleGraph g ≃g toSimpleGraph (relabelU σ g) where
  toFun := σ.f
  invFun := σ.g
  left_inv := σ.gf
  right_inv := σ.fg
  map_rel_iff' := by
    intro a b
    simp only [Equiv.coe_fn_mk, toSimpleGraph_adj, uadj_relabel]
    exact and_congr_left' ⟨fun h e => h (by rw [e]), fun h e => h (by rw [← σ.gf a, e, σ.gf])⟩

theorem relabelIso_apply (σ : Relabel n) (g : UGraph n) (a : Fin n) : relabelIso σ g a = σ.f a := rfl

/-! ## B5: Digraph -/

/-- The digraph of a directed multigraph: loops kept, repeated edges and weights dropped. -/
def toDigraph (G : DGraph n) : Digraph (Fin n) := ⟨fun a b => adj G a b = true⟩

theorem toDigraph_adj (G : DGraph n) (a b : Fin n) : (toDigraph G).Adj a b ↔ adj G a b = true :=
  Iff.rfl

theorem toDigraph_loop {G : DGraph n} {a : Fin n} {w : Option Nat} (h : (a, a, w) ∈ G.edges) :
    (toDigraph G).Adj a a := (adj_iff G a a).mpr ⟨w, h⟩

theorem toSimpleGraphInclusive_orient (u : UGraph n) :
    (toDigraph u.orient).toSimpleGraphInclusive = toSimpleGraph u := by
  ext a b
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, toDigraph_adj,
    toSimpleGraph_adj]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, h⟩
    · exact ⟨hne, by rw [uadj_comm]; exact h⟩
  · rintro ⟨hne, h⟩
    exact ⟨hne, Or.inl h⟩

end FiniteGraphs.Bridge
