/-!
# Finite directed graphs, walks and reachability

A graph has `n` vertices, `0, 1, …, n - 1`, and a list of directed edges `(u, v)`, in any order;
self-loops and repeated edges are allowed. Every edge has length 1, so every cycle has positive
length: there are no negative cycles, and shortest paths are well defined.

The notions of walk and reachability below do not mention any certificate or checker: they are
the specification that the soundness theorems (`CertifyingBfs.Soundness`) are stated against.

Searched before defining: Lean core 4.19 has no graph, walk or reachability notion (mathlib has
`SimpleGraph.Walk` and `Digraph`, for graphs given by a relation; this package does not use
mathlib, and its graphs are edge lists with repeated edges). `Relation.ReflTransGen` of core
would give reachability without lengths; lengths are needed here.
-/

namespace CertifyingBfs

/-- A finite directed graph: `n` vertices and a list of edges. -/
structure Graph where
  n : Nat
  edges : List (Nat × Nat)
  deriving Repr, DecidableEq, Inhabited

/-- `Path g s v d`: there is a walk of `d` edges of `g` from `s` to `v`. -/
inductive Path (g : Graph) (s : Nat) : Nat → Nat → Prop
  /-- The empty walk from `s` to `s`. -/
  | nil : Path g s s 0
  /-- A walk to `u` followed by the edge `(u, v)`. -/
  | step {u v d : Nat} : Path g s u d → (u, v) ∈ g.edges → Path g s v (d + 1)

/-- `v` is reachable from `s`: some walk of `g` leads from `s` to `v`. -/
def Reachable (g : Graph) (s v : Nat) : Prop := ∃ d, Path g s v d

/-- A list of vertices in which every two consecutive vertices `a, b` form an edge `(a, b)` of
`g`: a walk given as data. -/
def IsWalk (g : Graph) : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => (a, b) ∈ g.edges ∧ IsWalk g (b :: rest)

theorem IsWalk.append_edge (g : Graph) :
    ∀ (p : List Nat) (u v : Nat), IsWalk g p → p.getLast? = some u → (u, v) ∈ g.edges →
      IsWalk g (p ++ [v])
  | [], _, _, _, h, _ => by simp at h
  | [a], u, v, _, h, he => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    subst h
    exact ⟨he, trivial⟩
  | a :: b :: rest, u, v, hw, h, he => by
    obtain ⟨hab, hw⟩ := hw
    refine ⟨hab, ?_⟩
    have h' : (b :: rest).getLast? = some u := by
      rw [List.getLast?_cons_cons] at h; exact h
    exact IsWalk.append_edge g (b :: rest) u v hw h' he

end CertifyingBfs
