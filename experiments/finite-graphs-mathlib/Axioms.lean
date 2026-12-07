import FiniteGraphsMathlib
-- B1: adjacency and edges
#print axioms FiniteGraphs.Bridge.toSimpleGraph_adj
#print axioms FiniteGraphs.Bridge.toSimpleGraph_adj_simple
#print axioms FiniteGraphs.Bridge.toSym2_injective
#print axioms FiniteGraphs.Bridge.isLoop_iff_isDiag
#print axioms FiniteGraphs.Bridge.edgeSet_toSimpleGraph
-- B2: walks and reachability
#print axioms FiniteGraphs.Bridge.walk_iff_simple
#print axioms FiniteGraphs.Bridge.reach_iff
-- B3: back from mathlib
#print axioms FiniteGraphs.Bridge.toSimpleGraph_ofSimpleGraph
#print axioms FiniteGraphs.Bridge.ofSimpleGraph_toSimpleGraph
-- B4: relabelling is isomorphism
#print axioms FiniteGraphs.Bridge.relabelIso
#print axioms FiniteGraphs.Bridge.relabelIso_apply
-- B5: Digraph
#print axioms FiniteGraphs.Bridge.toDigraph_adj
#print axioms FiniteGraphs.Bridge.toDigraph_loop
#print axioms FiniteGraphs.Bridge.toSimpleGraphInclusive_orient
-- B6: what the maps lose (controls)
#print axioms FiniteGraphs.Bridge.loop_lost
#print axioms FiniteGraphs.Bridge.multi_lost
#print axioms FiniteGraphs.Bridge.weight_lost
#print axioms FiniteGraphs.Bridge.direction_lost
