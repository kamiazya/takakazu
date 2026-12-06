import SemiringGraph.Graph
import ReachabilityLfp.Model

/-!
# H1: the walks of certifying-bfs and of reachability-lfp

`lfpGraph g` is the graph of reachability-lfp with the vertices of `g` and the Boolean relation
`boolAdj g` of semiring-graph (`decide ((u, v) ∈ g.edges)`). Nothing of either package is
restated: `CertifyingBfs.Path` has no bound on its vertices, `ReachabilityLfp.Path` keeps every
vertex below `n`; with `EdgesIn g` and `s < g.n` they agree (`path_iff`).
-/

namespace SemiringLfp

open CertifyingBfs (Graph)
open SemiringGraph (boolAdj EdgesIn)
open ReachabilityLfp (single)

/-- The graph of reachability-lfp with the vertices and the Boolean adjacency of `g`. -/
def lfpGraph (g : Graph) : ReachabilityLfp.Graph := ⟨g.n, boolAdj g⟩

theorem lfpGraph_E (g : Graph) (u v : Nat) :
    (lfpGraph g).E u v = decide ((u, v) ∈ g.edges) := rfl

/-- H1: with `EdgesIn g` and `s < g.n`, the two walk predicates agree. -/
theorem path_iff {g : Graph} (hE : EdgesIn g) {s : Nat} (hs : s < g.n) (v d : Nat) :
    CertifyingBfs.Path g s v d ↔ ReachabilityLfp.Path (lfpGraph g) (single s) v d := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil hs (by simp [single])
    | step _ he ih => exact .step ih (by simp [lfpGraph_E, he]) (hE _ he).2
  · intro h
    induction h with
    | nil _ hS =>
      have : _ = s := beq_iff_eq.mp hS
      subst this; exact .nil
    | step _ he _ ih => exact .step ih (by simpa [lfpGraph_E] using he)

end SemiringLfp
