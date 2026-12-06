import FiniteGraphs.Vectors
import Evidentc

/-!
Generator of the vectors and the manifest.

- `vectors` prints every vector line (format in `FiniteGraphs/Vectors.lean`) and, last, the
  summary lines that `check.sh` records.
- `manifest` prints the claims.
-/

open FiniteGraphs FiniteGraphs.Vectors Evidentc

def vectorsMain : IO UInt32 := do
  let raw := rawCases.map (rawLine "raw")
  let fam := familyCases.map fun (f, r) => rawLine f r
  let simple := (List.range 5).flatMap simpleLines
  let um := umultiLines
  let rel := relabelLines
  for l in raw ++ fam ++ simple ++ um ++ rel do IO.println l
  IO.println s!"summary raw {raw.length}"
  IO.println s!"summary raw-valid {(rawCases.filter (·.validB)).length}"
  IO.println s!"summary families {fam.length}"
  IO.println s!"summary simple {simple.length}"
  IO.println s!"summary umulti {um.length}"
  IO.println s!"summary relabel {rel.length}"
  IO.println s!"summary lines {raw.length + fam.length + simple.length + um.length + rel.length}"
  pure 0

/-! ## Claims -/

-- Every theorem a claim names exists.
example := @Raw.toD?_isSome_iff
example := @reachB_iff
example := @Vectors.wcRow_eq

def claims : List Claim := [
  ⟨"validity", .proven, "FiniteGraphs.Raw.validB_iff, FiniteGraphs.Raw.toD?_isSome_iff, FiniteGraphs.Raw.toRaw_toD?, FiniteGraphs.DGraph.toRaw_valid, FiniteGraphs.DGraph.toD?_toRaw, FiniteGraphs.DGraph.symmetricB_iff, FiniteGraphs.UGraph.isSimpleB_iff, FiniteGraphs.tableOkB_iff",
    "H1: for every raw input, validB decides that every endpoint is below n, and toD? accepts it exactly then, giving back the input through toRaw; every validated graph round-trips through its raw form; symmetricB, isSimpleB and tableOkB decide their propositions. No classical choice is used to build a decision"⟩,
  ⟨"simple_fragment", .proven, "FiniteGraphs.SGraph.uadj_symm, FiniteGraphs.SGraph.uadj_irrefl, FiniteGraphs.uadj_ofTable, FiniteGraphs.ofTable_uadj, FiniteGraphs.UReach.append, FiniteGraphs.UReach.reverse, FiniteGraphs.UReach.refl, FiniteGraphs.UReach.symm, FiniteGraphs.UReach.trans, FiniteGraphs.UReach.one_iff",
    "H2, assuming FiniteGraphs.adj_iff (H7, unknown under the pre-registration): the adjacency of a simple undirected graph is symmetric and irreflexive; an adjacency table that tableOkB accepts round-trips through ofTable, and a simple graph round-trips through its table up to the order of its edges; undirected walks concatenate and reverse, reachability is an equivalence relation, and a walk of one edge exists exactly when uadj holds"⟩,
  ⟨"path_law", .unknown, "unknown under the pre-registration: the stopping-rule cap of H3 (350 lines) is exceeded under the strict reading of README.md (390 lines, Basic.lean counted whole). This judges whether the stopping rule was kept, not whether a proof is correct: kernel-checked Lean proofs exist outside the pre-registration (FiniteGraphs.path_law, FiniteGraphs.reachB_iff, FiniteGraphs.reachWithin_iff)",
    "H3: in every directed multigraph on n vertices, a walk from a to b can be replaced by one of fewer than n edges, and of none when a = b; reachB (n rounds of exploration) is true exactly when some walk of any length exists. The pigeonhole argument is proven here without mathlib"⟩,
  ⟨"multigraph_laws", .unknown, "unknown under the pre-registration: the stopping-rule cap of H4 and H5 (600 lines) is exceeded under the strict reading of README.md (636 lines, Basic.lean counted whole). This judges whether the stopping rule was kept, not whether a proof is correct: kernel-checked Lean proofs exist outside the pre-registration (FiniteGraphs.adj_iff_dreach_one, FiniteGraphs.walk_append, FiniteGraphs.DReach.trans_len, FiniteGraphs.walkCount_zero, FiniteGraphs.walkCount_succ, FiniteGraphs.walkCount_one, FiniteGraphs.loop_walks, FiniteGraphs.dreach_iff_walk)",
    "H4: an edge is a walk of one edge; walks (lists of edge positions) concatenate, their lengths add and their weights add when both exist; the number of walks of d + 1 edges is the sum over the vertices c of the walks of d edges to c times the edges from c to the target; walks of one edge are the edges, repeated edges counted separately; a self-loop gives walks of every length at its vertex"⟩,
  ⟨"undirected", .unknown, "unknown under the pre-registration: the stopping-rule cap of H4 and H5 (600 lines) is exceeded under the strict reading of README.md (636 lines, Basic.lean counted whole). This judges whether the stopping rule was kept, not whether a proof is correct: kernel-checked Lean proofs exist outside the pre-registration (FiniteGraphs.orient_symmetric, FiniteGraphs.symmetricB_orient, FiniteGraphs.uadj_comm, FiniteGraphs.ofSymmetric?_isSome, FiniteGraphs.ofSymmetric?_orient)",
    "H5: the directed reading of every undirected multigraph (both directions per edge, one loop per loop) is symmetric as a multiset, so its adjacency is symmetric; a directed graph is accepted as undirected exactly when it is symmetric as a multiset, and then the directed reading of the result is the input up to the order of its edges"⟩,
  ⟨"identifier_independence", .proven, "FiniteGraphs.relabel_valid, FiniteGraphs.relabelU_isSimple, FiniteGraphs.symmetricB_relabel, FiniteGraphs.adj_relabel, FiniteGraphs.uadj_relabel, FiniteGraphs.dreach_relabel, FiniteGraphs.walkCount_relabel, FiniteGraphs.walkWeight_relabel, FiniteGraphs.minAdj_relabel, FiniteGraphs.relabel_comp, FiniteGraphs.relabel_inv, FiniteGraphs.adj_equiv, FiniteGraphs.dreach_equiv, FiniteGraphs.walkCount_equiv, FiniteGraphs.minAdj_equiv, FiniteGraphs.isSimple_equiv",
    "H6, assuming FiniteGraphs.adj_iff, FiniteGraphs.minAdj_eq_none, FiniteGraphs.minAdj_eq_some (H7, unknown under the pre-registration) and FiniteGraphs.walkCount_zero, FiniteGraphs.walkCount_succ (H4, unknown under the pre-registration): relabelling the vertices by a bijection (given with its inverse) preserves simplicity and symmetry (validity too, but relabel_valid holds for every DGraph, relabelled or not, so it has no content), and maps adjacency, walks of each length, walk counts, walk weights and least weights to those of the relabelled vertices; relabellings compose, and relabelling back gives the same edge list. Permuting the edge list preserves adjacency, walks, walk counts, least weights and simplicity"⟩,
  ⟨"decisions", .unknown, "unknown under the pre-registration: the stopping-rule cap of H7 to H9 (450 lines) is exceeded under the strict reading of README.md (783 lines with Vectors.lean and Basic.lean counted whole; 554 with Vectors.lean alone). This judges whether the stopping rule was kept, not whether a proof is correct: kernel-checked Lean proofs exist outside the pre-registration (FiniteGraphs.adj_iff, FiniteGraphs.edgeCount_pos_iff, FiniteGraphs.minAdj_eq_none, FiniteGraphs.minAdj_eq_some, FiniteGraphs.mem_allIdx, FiniteGraphs.uadj_iff)",
    "H7: adj, uadj and minAdj are their specifications (an edge exists; the unordered pair is an edge; the least weight of the weighted edges, none when there is none); walkCount counts the lists of d edge positions below the number of edges that form a walk (that the enumeration lists each list once is not proven)"⟩,
  ⟨"certifying_bfs", .unknown, "unknown under the pre-registration: the stopping-rule cap of H7 to H9 is exceeded under the strict reading of README.md. This judges whether the stopping rule was kept, not whether a proof is correct: kernel-checked Lean proofs exist outside the pre-registration (FiniteGraphs.dreach_iff_path, FiniteGraphs.reach_iff_reachable, FiniteGraphs.forget_edgesIn)",
    "H8: for every validated graph, a walk of d edges from a to b is exactly a CertifyingBfs.Path of d edges of the graph without weights, reachability is CertifyingBfs.Reachable, and that graph satisfies SemiringGraph.EdgesIn. Not claimed for raw input that is not valid (control invalid_path)"⟩,
  ⟨"semiring_graph", .unknown, "unknown under the pre-registration: the stopping-rule cap of H7 to H9 is exceeded under the strict reading of README.md. This judges whether the stopping rule was kept, not whether a proof is correct: kernel-checked Lean proofs exist outside the pre-registration (FiniteGraphs.toW?_edgesIn, FiniteGraphs.wwalk_iff, FiniteGraphs.boolAdj_forget)",
    "H9: when every edge has a weight, toW? gives a SemiringGraph.WGraph whose edges are within n, and a SemiringGraph.WWalk of k edges and weight c is exactly a walk here of k edges with weight c; the Boolean adjacency of semiring-graph is adj"⟩,
  ⟨"graph_representations", .unknown, "PREREGISTRATION.md, section 4, rule B: pull request #461 was open and not merged when the first .lean file was written",
    "H10 (P-REP): that the edge lists of graph-representations, their multigraph abstraction and minAbs map to DGraph, DGraph.Equiv and minAdj. Not attempted: no dependency on that experiment and no restatement of it"⟩,
  ⟨"negative_controls", .proven, "FiniteGraphs.loop_uadj, FiniteGraphs.loop_walk, FiniteGraphs.loop_not_simple, FiniteGraphs.multi_not_equiv, FiniteGraphs.multi_counts, FiniteGraphs.multi_same_uadj, FiniteGraphs.invalid_refused, FiniteGraphs.invalid_path, FiniteGraphs.collapse_simple, FiniteGraphs.collapse_loop, FiniteGraphs.collapse_not_simple, FiniteGraphs.collapse_no_inverse, FiniteGraphs.asym_refused, FiniteGraphs.asym_no_reach, FiniteGraphs.asym_undirected_reach, FiniteGraphs.weight_minAdj, FiniteGraphs.weight_same_uadj, FiniteGraphs.weight_partial, FiniteGraphs.order_equiv, FiniteGraphs.order_agree, FiniteGraphs.order_drop",
    "on the stated instances, decided by the kernel, three statements being conditional: assuming FiniteGraphs.adj_iff (H7, unknown under the pre-registration), through FiniteGraphs.UReach.one_iff, a loop gives a walk of one edge from 0 to 0 (loop_walk) and the undirected edge {0, 1} gives a walk from 1 to 0 (asym_undirected_reach); assuming FiniteGraphs.reachB_iff (H3, unknown under the pre-registration), the directed edge (0, 1) alone has no walk of any length back (asym_no_reach). Unconditionally: a loop is an edge here and makes a graph not simple; a repeated edge changes the walk count but not uadj; a raw edge to vertex 2 of a graph with n = 2 is refused, while certifying-bfs has a path to it; a map that is not a bijection turns a simple edge into a loop and has no left inverse; an asymmetric directed graph is refused as undirected (reachB from 1 to 0 is false); different weights give different least weights and the same uadj; a walk through an edge without weight has no weight and toW? refuses the graph; two edge lists that differ by a swap are equivalent and agree on adj, reachB, minAdj and walkCount with 2 edges on every pair of vertices (the other values of H6 are not checked by this control); dropping a copy of a repeated edge changes the walk count. Each shows that one condition is used on one instance"⟩,
  ⟨"lean_vectors", .tested, "check.sh: `generate vectors` (the Lean definitions, compiled), with the counts it prints; that the generator's row-by-row computations print reachWithin and walkCount is the support of this claim, outside the pre-registered hypotheses: FiniteGraphs.Vectors.reachRow_eq (the printed rows are reachWithin) and, assuming FiniteGraphs.walkCount_zero and FiniteGraphs.walkCount_succ (H4, unknown under the pre-registration), FiniteGraphs.Vectors.wcRow_eq (the printed rows are walkCount)",
    "the vectors hold 61320 raw directed inputs (n from 0 to 2, at most 3 edges, endpoints 0 to 2, weights none, 0, 2), 1926 of them valid; 16 graphs of the families (paths, cycles, complete graphs with and without loops, stars, two components, repeated edges with different weights, an isolated vertex, up to 16 vertices); 76 simple graphs (every one on 0 to 4 vertices); 259 undirected multigraphs on 2 vertices (at most 3 edges, loops included); 48 relabellings (every permutation of the 8 simple graphs on 3 vertices); 61719 lines in all"⟩,
  ⟨"python_oracle", .tested, "check.sh: check_vectors.py (written from PREREGISTRATION.md, not from the Lean code: direct reading of the edge list, a queue BFS, an enumeration of the walks as sequences of edge positions, its own reading of undirected graphs and relabellings) on `generate vectors`",
    "on the 61719 vector lines, every field equals the oracle (0 mismatches, 139437 fields compared), the BFS agrees with the walk enumeration on 12476 pairs of vertices, and each exhaustive family lists each of its graphs once; a copy of the vectors with one field changed fails with 1 mismatch. Not a statement about other graphs"⟩,
  ⟨"lean_runtime_assumed", .assumed, "none: the Lean compiler and runtime are not verified",
    "the theorems are about the Lean definitions as the kernel reads them; the vectors come from those definitions compiled to native code, and that the compiled code computes what the definitions denote is assumed (check_vectors.py recomputes the vectors in Python)"⟩,
  ⟨"not_covered", .unknown, "none",
    "not attempted: infinite graphs, hyperedges, labels other than optional natural weights, negative or real weights; that walkCount's enumeration lists each list of positions once; relations to graph-generators and reachability-lfp; storage layouts; generated code, GPU execution and any performance claim. The bridge to mathlib is the experiment finite-graphs-mathlib"⟩
]

/-- The target and the layer of every claim: all are about the model. -/
def places : String → Option (Report.Target × Report.Layer)
  | _ => some (.shared, .model)

#guard claimsWellFormed claims []
#guard Report.allPlaced places claims

def manifest : Except String String := do
  return Json.objectLines 0 [
    ("model", Json.str "a formal semantics for finite graphs: raw input with explicit validity, directed multigraphs with self-loops, repeated edges and optional natural weights, undirected graphs through unordered pairs, a simple-graph fragment, with proven adjacency and walk laws, invariance under relabelling and edge order, and proven relations to certifying-bfs and semiring-graph"),
    ("claims", (← Report.placedClaimsJson 1 places claims))]

def main (args : List String) : IO UInt32 := do
  match args with
  | ["vectors"] => vectorsMain
  | ["manifest"] => IO.println (← IO.ofExcept manifest); pure 0
  | ["check", spec] => runCheck claims spec
  | _ =>
    IO.eprintln "usage: generate (vectors | manifest | check SPEC)"
    pure 2
