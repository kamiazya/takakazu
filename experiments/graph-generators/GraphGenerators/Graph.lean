/-!
# Finite directed graphs, walks and the properties of a family

A graph has `n` vertices `0, …, n - 1` and a list of directed edges. Self-loops and repeated
edges are representable; whether a family allows them is part of its specification. A graph is
the labelled edge list: the same edges in another order, or an isomorphic graph, is another
value. Nothing here is quotiented by edge order or by isomorphism.

The properties are stated about walks, not by an algorithm, and mention no generator. Their
decision procedures are in `GraphGenerators.Decide`, with proven equivalences.
-/

namespace GraphGenerators

/-- A directed graph: `n` vertices and a list of edges `(tail, head)`. -/
structure Graph where
  n : Nat
  edges : List (Nat × Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The last vertex of the walk that starts at `u` and visits `vs` in order. -/
def last : Nat → List Nat → Nat
  | u, [] => u
  | _, v :: vs => last v vs

/-- `Walk R u vs`: the walk that starts at `u` and then visits `vs` in order follows `R` at
every step. It has `vs.length` edges. -/
def Walk (R : Nat → Nat → Prop) : Nat → List Nat → Prop
  | _, [] => True
  | u, v :: vs => R u v ∧ Walk R v vs

theorem last_append (u : Nat) (a b : List Nat) : last u (a ++ b) = last (last u a) b := by
  induction a generalizing u with
  | nil => rfl
  | cons v a ih => exact ih v

theorem last_append_singleton (u x : Nat) (a : List Nat) : last u (a ++ [x]) = x := by
  rw [last_append]; rfl

theorem walk_append {R : Nat → Nat → Prop} (u : Nat) (a b : List Nat) :
    Walk R u (a ++ b) ↔ Walk R u a ∧ Walk R (last u a) b := by
  induction a generalizing u with
  | nil => simp [Walk, last]
  | cons v a ih =>
    simp only [List.cons_append, Walk, last, ih]
    exact and_assoc.symm

theorem walk_mono {R S : Nat → Nat → Prop} (h : ∀ a b, R a b → S a b) :
    ∀ (u : Nat) (vs : List Nat), Walk R u vs → Walk S u vs
  | _, [], _ => trivial
  | u, v :: vs, ⟨hr, hw⟩ => ⟨h u v hr, walk_mono h v vs hw⟩

/-- Every vertex of a walk is below `n` when its start is and every step ends below `n`. -/
theorem walk_lt {R : Nat → Nat → Prop} {n : Nat} (h : ∀ a b, R a b → b < n) :
    ∀ (u : Nat) (vs : List Nat), u < n → Walk R u vs → ∀ y ∈ u :: vs, y < n
  | u, [], hu, _, y, hy => by simp at hy; omega
  | u, v :: vs, hu, ⟨hr, hw⟩, y, hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hu
    · exact walk_lt h v vs (h u v hr) hw y hy

namespace Graph

/-- Well-formed: at least one vertex, and every endpoint is a vertex. -/
def WellFormed (g : Graph) : Prop :=
  0 < g.n ∧ ∀ e ∈ g.edges, e.1 < g.n ∧ e.2 < g.n

/-- A directed edge from `u` to `v`. -/
def Adj (g : Graph) (u v : Nat) : Prop := (u, v) ∈ g.edges

/-- An edge between `u` and `v`, in either direction. -/
def UAdj (g : Graph) (u v : Nat) : Prop := (u, v) ∈ g.edges ∨ (v, u) ∈ g.edges

/-- Weakly connected: every vertex is joined to vertex `0` by an undirected walk. -/
def Connected (g : Graph) : Prop :=
  ∀ v, v < g.n → ∃ vs, Walk g.UAdj v vs ∧ last v vs = 0

/-- Acyclic: no directed walk of at least one edge starts and ends at the same vertex. -/
def Acyclic (g : Graph) : Prop :=
  ∀ x vs, Walk g.Adj x vs → vs ≠ [] → last x vs ≠ x

/-- Some edge `(v, v)`. -/
def HasSelfLoop (g : Graph) : Prop := ∃ v, (v, v) ∈ g.edges

/-- The edge list has a duplicate (the same ordered pair twice). -/
def HasRepeated (g : Graph) : Prop := ¬ g.edges.Nodup

/-- No edge has the endpoint `0` (vertex `0` is the designated source). -/
def SourceIsolated (g : Graph) : Prop := ∀ e ∈ g.edges, e.1 ≠ 0 ∧ e.2 ≠ 0

end Graph

/-- A constraint on a property: unconstrained (`none`), required (`some true`) or forbidden
(`some false`). -/
def Constraint (c : Option Bool) (P : Prop) : Prop :=
  match c with
  | none => True
  | some true => P
  | some false => ¬ P

/-- A family specification: bounds on the number of vertices and of edges, and a constraint on
each of the five properties. -/
structure Spec where
  minN : Nat
  maxN : Nat
  maxM : Nat
  connected : Option Bool := none
  acyclic : Option Bool := none
  selfLoop : Option Bool := none
  repeated : Option Bool := none
  isolated : Option Bool := none
  deriving DecidableEq, Repr

/-- `g` belongs to the family `s`. -/
def Satisfies (s : Spec) (g : Graph) : Prop :=
  g.WellFormed ∧ s.minN ≤ g.n ∧ g.n ≤ s.maxN ∧ g.edges.length ≤ s.maxM ∧
  Constraint s.selfLoop g.HasSelfLoop ∧ Constraint s.repeated g.HasRepeated ∧
  Constraint s.isolated g.SourceIsolated ∧ Constraint s.connected g.Connected ∧
  Constraint s.acyclic g.Acyclic

/-- Only the bounds: the specification is unconstrained in every property. -/
def Spec.boundsOnly (s : Spec) : Bool :=
  s.connected.isNone && s.acyclic.isNone && s.selfLoop.isNone && s.repeated.isNone &&
    s.isolated.isNone

end GraphGenerators
