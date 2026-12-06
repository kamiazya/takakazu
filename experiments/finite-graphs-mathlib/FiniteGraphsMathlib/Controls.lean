import FiniteGraphsMathlib.Bridge

/-!
# What the maps to mathlib lose (B6; controls 1, 2, 6 and 7 of PREREGISTRATION.md)

Each statement is about the graphs of `FiniteGraphs.Controls` (whose executable halves the kernel
decides there), proven here by rewriting to the executable side.

1. `loop_lost`: the loop at `0` is an edge and a walk of one edge in the model
   (`FiniteGraphs.loop_walk`), but not an edge of `toSimpleGraph`, and mathlib has no walk of one
   edge from `0` to `0`: `walk_iff_simple` needs a simple graph.
2. `multi_lost`: one edge `{0, 1}` and two copies of it are different in the model
   (`FiniteGraphs.multi_not_equiv`, `FiniteGraphs.multi_counts`) and give the same simple graph.
6. `weight_lost`: weights `1` and `2` on `{0, 1}` give the same simple graph.
7. `direction_lost`: the directed edge `(0, 1)` has no walk back in the model
   (`FiniteGraphs.asym_no_reach`), while the simple graph of its digraph reaches `0` from `1`.
-/

namespace FiniteGraphs.Bridge

open FiniteGraphs

theorem loop_lost : ¬ (toSimpleGraph loopG).Adj 0 0 ∧
    ¬ ∃ p : (toSimpleGraph loopG).Walk 0 0, p.length = 1 := by
  refine ⟨(toSimpleGraph loopG).loopless 0, ?_⟩
  rintro ⟨p, hp⟩
  cases p with
  | nil => simp at hp
  | cons h _ => exact h.ne (Subsingleton.elim _ _)

theorem multi_lost : toSimpleGraph multi1 = toSimpleGraph multi2 := by
  ext a b
  rw [toSimpleGraph_adj, toSimpleGraph_adj, multi_same_uadj a b]

theorem weight_lost : toSimpleGraph weightU1 = toSimpleGraph weightU2 := by
  ext a b
  rw [toSimpleGraph_adj, toSimpleGraph_adj, weight_same_uadj a b]

theorem direction_lost : (toDigraph asymG).toSimpleGraphInclusive.Reachable 1 0 := by
  apply SimpleGraph.Adj.reachable
  rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, toDigraph_adj, toDigraph_adj]
  exact ⟨by decide, Or.inr (by decide +kernel)⟩

end FiniteGraphs.Bridge
