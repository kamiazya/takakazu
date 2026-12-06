/-!
# Raw input, validated directed multigraphs and validity (H1)

A raw input (`Raw`) has `n` and a list of edges `(u, v, w)` of natural numbers with an optional
weight. It is valid when every endpoint is below `n` (`Raw.Valid`, decided by `Raw.validB`). A
validated directed multigraph (`DGraph n`) has its endpoints in `Fin n`; self-loops and repeated
edges (equal or different weights) are allowed, and the position of an edge in the list is its
identifier. `Raw.toD?` turns a valid raw input into a `DGraph`, and refuses an invalid one;
`DGraph.toRaw` is its inverse.

The meaning of a graph is its edge list up to order (`DGraph.Equiv`, `List.Perm`).
`DGraph.Symmetric` (decided by `symmetricB`) says that the edge list is symmetric as a multiset:
every edge `(a, b, w)` occurs as often as `(b, a, w)`.

This module also defines the notions that the later modules prove laws of: adjacency `adj`, the
walks `DReach` (a walk of `d` edges, as an inductive predicate), walks as lists of edge positions
(`walkEnd`, `walkWeight`), the number of walks `walkCount`, the number of edges between two
vertices `edgeCount`, the least weight `minAdj`, and the bounded exploration `reachB`.

* H1: `Raw.validB_iff`, `Raw.toD?_isSome_iff`, `Raw.toRaw_toD?`, `DGraph.toRaw_valid`,
  `DGraph.toD?_toRaw`, `DGraph.symmetricB_iff` (and `isSimpleB_iff`, `tableOkB_iff` in `Simple`).

Searched before defining: Lean core 4.19 has `List.Perm`, `List.count`, `List.countP`, `Fin` and
`List.finRange` with their lemmas, which are used; it has no graph notion. Depends on Lean core
only. No definition here is noncomputable.
-/

namespace FiniteGraphs

theorem mem_finRange {n : Nat} (x : Fin n) : x ∈ List.finRange n := by
  simp [List.finRange, List.mem_ofFn]

/-! ## Raw input -/

/-- A raw input: `n` and a list of edges `(source, target, optional weight)`. -/
structure Raw where
  n : Nat
  edges : List (Nat × Nat × Option Nat)
  deriving Repr, DecidableEq, Inhabited

/-- Every endpoint is a vertex. -/
def Raw.Valid (r : Raw) : Prop := ∀ e ∈ r.edges, e.1 < r.n ∧ e.2.1 < r.n

def Raw.validB (r : Raw) : Bool :=
  r.edges.all fun e => decide (e.1 < r.n) && decide (e.2.1 < r.n)

theorem Raw.validB_iff (r : Raw) : r.validB = true ↔ r.Valid := by
  simp [validB, Valid]

instance (r : Raw) : Decidable r.Valid := decidable_of_iff _ r.validB_iff

/-! ## Validated directed multigraphs -/

/-- An edge of a graph on `n` vertices. -/
abbrev Edge (n : Nat) := Fin n × Fin n × Option Nat

/-- A directed multigraph on the vertices `Fin n`. -/
structure DGraph (n : Nat) where
  edges : List (Edge n)
  deriving Repr, DecidableEq

/-- An edge with its endpoints as natural numbers. -/
def Edge.toNat {n : Nat} (e : Edge n) : Nat × Nat × Option Nat := (e.1.val, e.2.1.val, e.2.2)

def DGraph.toRaw {n : Nat} (g : DGraph n) : Raw := ⟨n, g.edges.map Edge.toNat⟩

/-- The edges of a raw list as edges on `n` vertices, `none` if an endpoint is not below `n`. -/
def toEdges? (n : Nat) : List (Nat × Nat × Option Nat) → Option (List (Edge n))
  | [] => some []
  | (a, b, w) :: es =>
    if ha : a < n then
      if hb : b < n then (toEdges? n es).map fun l => (⟨a, ha⟩, ⟨b, hb⟩, w) :: l else none
    else none

def Raw.toD? (r : Raw) : Option (DGraph r.n) := (toEdges? r.n r.edges).map DGraph.mk

theorem toEdges?_isSome_iff (n : Nat) (es : List (Nat × Nat × Option Nat)) :
    (toEdges? n es).isSome = true ↔ ∀ e ∈ es, e.1 < n ∧ e.2.1 < n := by
  induction es with
  | nil => simp [toEdges?]
  | cons e es ih =>
    obtain ⟨a, b, w⟩ := e
    by_cases ha : a < n <;> by_cases hb : b < n <;> simp [toEdges?, ha, hb, ih]

theorem toEdges?_map {n : Nat} {es : List (Nat × Nat × Option Nat)} {l : List (Edge n)}
    (h : toEdges? n es = some l) : l.map Edge.toNat = es := by
  induction es generalizing l with
  | nil => simp [toEdges?] at h; subst h; rfl
  | cons e es ih =>
    obtain ⟨a, b, w⟩ := e
    by_cases ha : a < n <;> by_cases hb : b < n <;> simp [toEdges?, ha, hb] at h
    obtain ⟨l', h', rfl⟩ := h
    simp [ih h', Edge.toNat]

theorem toEdges?_toNat {n : Nat} (l : List (Edge n)) : toEdges? n (l.map Edge.toNat) = some l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨a, b, w⟩ := e
    simp [toEdges?, Edge.toNat, a.isLt, b.isLt] at ih ⊢
    exact ih

/-- A raw input is accepted exactly when it is valid. -/
theorem Raw.toD?_isSome_iff (r : Raw) : r.toD?.isSome = true ↔ r.Valid := by
  have hv := toEdges?_isSome_iff r.n r.edges
  unfold toD?
  cases hl : toEdges? r.n r.edges <;> simp only [hl, Option.map] at hv ⊢ <;> exact hv

/-- The graph of an accepted raw input gives that input back. -/
theorem Raw.toRaw_toD? {r : Raw} {g : DGraph r.n} (h : r.toD? = some g) : g.toRaw = r := by
  unfold toD? at h
  cases hl : toEdges? r.n r.edges with
  | none => simp [hl] at h
  | some l =>
    simp only [hl, Option.map, Option.some.injEq] at h
    subst h
    obtain ⟨n, es⟩ := r
    simp [DGraph.toRaw, toEdges?_map hl]

theorem DGraph.toRaw_valid {n : Nat} (g : DGraph n) : g.toRaw.Valid := by
  intro e he
  simp only [toRaw, List.mem_map] at he
  obtain ⟨e', _, rfl⟩ := he
  exact ⟨e'.1.isLt, e'.2.1.isLt⟩

/-- A graph gives itself back through its raw form. -/
theorem DGraph.toD?_toRaw {n : Nat} (g : DGraph n) : g.toRaw.toD? = some g := by
  simp [toRaw, Raw.toD?, toEdges?_toNat]

/-! ## Edge order, symmetry -/

/-- Two graphs are equivalent when their edge lists are permutations of each other. -/
def DGraph.Equiv {n : Nat} (g h : DGraph n) : Prop := g.edges.Perm h.edges

/-- The reversed edge. -/
def Edge.rev {n : Nat} (e : Edge n) : Edge n := (e.2.1, e.1, e.2.2)

@[simp] theorem Edge.rev_rev {n : Nat} (e : Edge n) : e.rev.rev = e := rfl

/-- Symmetric as a multiset: each edge occurs as often as its reverse. -/
def DGraph.Symmetric {n : Nat} (g : DGraph n) : Prop := ∀ e, g.edges.count e = g.edges.count e.rev

def DGraph.symmetricB {n : Nat} (g : DGraph n) : Bool :=
  g.edges.all fun e => g.edges.count e == g.edges.count e.rev

theorem DGraph.symmetricB_iff {n : Nat} (g : DGraph n) : g.symmetricB = true ↔ g.Symmetric := by
  simp only [symmetricB, List.all_eq_true, beq_iff_eq]
  constructor
  · intro h e
    by_cases he : e ∈ g.edges
    · exact h e he
    · by_cases hr : e.rev ∈ g.edges
      · have := h e.rev hr
        simp only [Edge.rev_rev] at this
        exact this.symm
      · rw [List.count_eq_zero.mpr he, List.count_eq_zero.mpr hr]
  · intro h e _
    exact h e

instance {n : Nat} (g : DGraph n) : Decidable g.Symmetric := decidable_of_iff _ g.symmetricB_iff

/-! ## Adjacency, walks, counts (laws in the later modules) -/

/-- Some edge goes from `a` to `b`. -/
def adj {n : Nat} (g : DGraph n) (a b : Fin n) : Bool := g.edges.any fun e => e.1 == a && e.2.1 == b

/-- The number of edges from `a` to `b` (repeated edges counted separately). -/
def edgeCount {n : Nat} (g : DGraph n) (a b : Fin n) : Nat :=
  g.edges.countP fun e => e.1 == a && e.2.1 == b

/-- `DReach g a b d`: a walk of `d` edges of `g` from `a` to `b`. -/
inductive DReach {n : Nat} (g : DGraph n) (a : Fin n) : Fin n → Nat → Prop
  /-- The empty walk. -/
  | nil : DReach g a a 0
  /-- A walk to `u` followed by an edge from `u` to `v`. -/
  | step {u v : Fin n} {d : Nat} {w : Option Nat} :
      DReach g a u d → (u, v, w) ∈ g.edges → DReach g a v (d + 1)

/-- The end of the walk that starts at `a` and follows the edges at the positions `is`, in
order; `none` if a position is not an edge or an edge does not start where the walk is. -/
def walkEnd {n : Nat} (g : DGraph n) : Fin n → List Nat → Option (Fin n)
  | a, [] => some a
  | a, i :: is =>
    match g.edges[i]? with
    | some e => if e.1 = a then walkEnd g e.2.1 is else none
    | none => none

/-- The sum of the weights of the edges at the positions `is`; `none` if one has no weight (or a
position is not an edge). -/
def walkWeight {n : Nat} (g : DGraph n) : List Nat → Option Nat
  | [] => some 0
  | i :: is =>
    match g.edges[i]? with
    | some (_, _, some w) => (walkWeight g is).map (w + ·)
    | _ => none

/-- Every list of `d` positions below `m`. -/
def allIdx (m : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | d + 1 => (allIdx m d).flatMap fun is => (List.range m).map fun i => is ++ [i]

/-- The number of walks of `d` edges from `a` to `b`, as lists of edge positions. -/
def walkCount {n : Nat} (g : DGraph n) (a b : Fin n) (d : Nat) : Nat :=
  (allIdx g.edges.length d).countP fun is => walkEnd g a is == some b

/-- The least of two optional weights, `none` being absent. -/
def omin : Option Nat → Option Nat → Option Nat
  | none, y => y
  | some x, none => some x
  | some x, some y => some (min x y)

/-- The least weight of the weighted edges from `a` to `b`, `none` if there is none
(combine-with-min). -/
def minAdj {n : Nat} (g : DGraph n) (a b : Fin n) : Option Nat :=
  g.edges.foldr (fun e acc => if e.1 = a ∧ e.2.1 = b then omin e.2.2 acc else acc) none

/-- One round of exploration from the set `R`. -/
def stepR {n : Nat} (g : DGraph n) (R : Fin n → Bool) (v : Fin n) : Bool :=
  R v || g.edges.any fun e => R e.1 && e.2.1 == v

/-- The vertices reached from `a` in at most `k` rounds. -/
def reachWithin {n : Nat} (g : DGraph n) (a : Fin n) : Nat → Fin n → Bool
  | 0 => fun v => v == a
  | k + 1 => stepR g (reachWithin g a k)

/-- The decision of reachability: `n` rounds of exploration. -/
def reachB {n : Nat} (g : DGraph n) (a b : Fin n) : Bool := reachWithin g a n b

end FiniteGraphs
