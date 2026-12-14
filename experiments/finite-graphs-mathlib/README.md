# finite-graphs-mathlib: the bridge from the finite-graph model to mathlib

This experiment relates the executable model of
[`finite-graphs`](../finite-graphs/README.md) to mathlib's `SimpleGraph`, `Sym2` and `Digraph`.
It is pre-registered by [`../finite-graphs/PREREGISTRATION.md`](../finite-graphs/PREREGISTRATION.md)
(sections 3 and 6, hypotheses B1 to B6); the stopping-rule log of both packages is in the README of
`finite-graphs`.

## Boundary

- This package requires mathlib (`v4.19.0`, manifest rev `c44e0c8ee63ca166450922a373c7409c5d26b00b`,
  the same revisions as `experiments/binary32-real`) and `../finite-graphs` by path.
- It defines only maps (`toSimpleGraph`, `toSym2`, `ofSimpleGraph`, `relabelIso`, `toDigraph`) and
  theorems about them; every graph, walk, validity and relabelling notion is imported from the
  model. Nothing in it is `noncomputable`.
- The model does not depend on this package or on mathlib; `check.sh` checks both directions.

## Results

H3 to H5 and H7 to H9 of the executable package exceeded their caps under the strict reading and
are unknown under the pre-registration (README of `finite-graphs`). "Unknown under the
pre-registration" judges whether the stopping rule was kept, not whether a proof is correct.
Section 10 of the pre-registration says: "Hypotheses that depend on it are stated on it as an
explicit premise or recorded unknown with it." So each claim below is stated as "assuming
<theorem> (H<n>, unknown under the pre-registration), …", naming every theorem of H3–H5 or H7–H9
that its proof uses, directly or through H2 or H6 (whose own statements assume `adj_iff`). The
definition `toSimpleGraph` itself uses `uadj_comm` (H5) for its symmetry field, so every claim
about it carries that premise. The status is that of the conditional statement (proven, kernel-
checked, within the bridge cap, 247 / 1000); no premise empties a claim, so none became unknown.

| Hypothesis | Status | Theorems (namespace `FiniteGraphs.Bridge`) | What they say |
|---|---|---|---|
| B1 | proven (conditional) | `toSimpleGraph_adj`, `toSimpleGraph_adj_simple`, `toSym2_injective`, `isLoop_iff_isDiag`, `edgeSet_toSimpleGraph` | Assuming `uadj_comm` (H5, unknown under the pre-registration), `adj_iff` (H7, unknown under the pre-registration; through H2's `uadj_irrefl`) and `uadj_iff` (H7, unknown under the pre-registration): adjacency of `toSimpleGraph` is `a ≠ b ∧ uadj`, exactly `uadj` for a simple graph, and its edge set is the image of the non-loop pairs. Without premise: unordered pairs embed in `Sym2` (`toSym2_injective`) and loops are its diagonal (`isLoop_iff_isDiag`). |
| B2 | proven (conditional) | `walk_iff_simple`, `reach_iff` | Assuming `uadj_comm` (H5, unknown under the pre-registration) and `adj_iff` (H7, unknown under the pre-registration): for a simple graph, walks of `d` edges correspond to mathlib walks of length `d`; for every undirected multigraph, reachability is `SimpleGraph.Reachable`. |
| B3 | proven (conditional) | `toSimpleGraph_ofSimpleGraph`, `ofSimpleGraph_toSimpleGraph` | Assuming `uadj_comm` (H5, unknown under the pre-registration) and `adj_iff` (H7, unknown under the pre-registration; through H2's `uadj_ofTable`, `ofTable_uadj`, `uadj_irrefl`): every `SimpleGraph (Fin n)` with decidable adjacency comes back unchanged; every simple graph of the model comes back up to edge order. |
| B4 | proven (conditional) | `relabelIso`, `relabelIso_apply` | Assuming `uadj_comm` (H5, unknown under the pre-registration) and `adj_iff` (H7, unknown under the pre-registration; through H6's `uadj_relabel`): a relabelling is a `SimpleGraph.Iso` whose function is the relabelling. |
| B5 | proven (conditional in part) | `toDigraph_adj`, `toDigraph_loop`, `toSimpleGraphInclusive_orient` | Without premise: `Digraph` adjacency is `adj` (`toDigraph_adj`). Assuming `adj_iff` (H7, unknown under the pre-registration): loops are kept (`toDigraph_loop`). Assuming `uadj_comm` (H5, unknown under the pre-registration): `toSimpleGraphInclusive` of the directed reading is `toSimpleGraph` (`toSimpleGraphInclusive_orient`). No walk correspondence: no walk notion for `Digraph` was found at this revision. |
| B6 | proven (conditional in part) | `loop_lost`, `multi_lost`, `weight_lost`, `direction_lost` | Assuming `uadj_comm` (H5, unknown under the pre-registration): a loop has no mathlib edge or walk of one edge (`loop_lost`; its executable half `loop_walk` assumes `adj_iff`, H7), and one edge and two copies, and weights `1` and `2`, give the same simple graph (`multi_lost`, `weight_lost`, with the kernel-decided `multi_same_uadj`, `weight_same_uadj`). Without premise: the simple graph of a one-way edge reaches back (`direction_lost`; its executable half `asym_no_reach` assumes `reachB_iff`, H3). |

`Axioms.lean` prints 18 declarations; each depends on `propext`, `Classical.choice` and
`Quot.sound` at most (`check-axioms.py`, 18 reports accepted).

Placement: unit `finite-graphs-mathlib/bridge`, proposed for `shared-math`; as pre-registered,
`math.dependency-closure` is expected unmet while the bridge requires `finite-graphs`.

## Checks

```
bash experiments/finite-graphs-mathlib/check.sh
```

It builds evident-std and evidentc alone; checks that the model, evidentc and evident-std require
neither mathlib nor this package; fetches the mathlib build cache (`lake exe cache get`); builds
this package (every Lean process under a bound of 3 GiB of resident memory, `scripts/lean-mem.py`);
rejects `native_decide`; and checks the axioms (`--count 18`). CI runs it.

In the development environment on 2026-12-06 (x86_64 Linux, 4 logical CPUs, Lean v4.19.0),
`check.sh` was not run, because it downloads the cache. Instead, `.lake/packages` was filled by
hard links to an existing local build of the same revisions (the `rev` lines of this package's
`lake-manifest.json` and of `experiments/binary32-real/lake-manifest.json` were compared
mechanically and are identical), and only `lake build` and the axiom
check were run: both passed. Peak resident memory of one `lake env lean` process (Python
`resource`, children): `Bridge.lean` 1320152 KiB, `Controls.lean` 1280856 KiB, `Axioms.lean`
1262896 KiB, each under `ulimit -v 4194304`. These are observations of one machine.
