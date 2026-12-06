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

| Hypothesis | Status | Theorems (namespace `FiniteGraphs.Bridge`) | What they say |
|---|---|---|---|
| B1 | proven | `toSimpleGraph_adj`, `toSimpleGraph_adj_simple`, `toSym2_injective`, `isLoop_iff_isDiag`, `edgeSet_toSimpleGraph` | Adjacency is `a ≠ b ∧ uadj`, exactly `uadj` for a simple graph; unordered pairs embed in `Sym2`, loops are the diagonal; the edge set is the image of the non-loop pairs. |
| B2 | proven | `walk_iff_simple`, `reach_iff` | For a simple graph, walks of `d` edges correspond to mathlib walks of length `d`; for every undirected multigraph, reachability is `SimpleGraph.Reachable`. |
| B3 | proven | `toSimpleGraph_ofSimpleGraph`, `ofSimpleGraph_toSimpleGraph` | Every `SimpleGraph (Fin n)` with decidable adjacency comes back unchanged; every simple graph of the model comes back up to edge order. |
| B4 | proven | `relabelIso`, `relabelIso_apply` | A relabelling is a `SimpleGraph.Iso` whose function is the relabelling. |
| B5 | proven | `toDigraph_adj`, `toDigraph_loop`, `toSimpleGraphInclusive_orient` | `Digraph` adjacency is `adj`, loops kept; `toSimpleGraphInclusive` of the directed reading is `toSimpleGraph`. No walk correspondence: no walk notion for `Digraph` was found at this revision. |
| B6 | proven | `loop_lost`, `multi_lost`, `weight_lost`, `direction_lost` | A loop has no mathlib edge or walk of one edge; one edge and two copies, and weights `1` and `2`, give the same simple graph; the simple graph of a one-way edge reaches back. With the executable halves in `FiniteGraphs.Controls`. |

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
this package (every Lean process under 4 GiB of virtual memory); rejects `native_decide`; and
checks the axioms (`--count 18`). CI runs it.

In the development environment on 2026-12-06 (x86_64 Linux, 4 logical CPUs, Lean v4.19.0),
`check.sh` was not run, because it downloads the cache. Instead, `.lake/packages` was filled by
hard links to an existing local build of the same revisions (the `rev` lines of this package's
`lake-manifest.json` and of `experiments/binary32-real/lake-manifest.json` were compared
mechanically and are identical), and only `lake build` and the axiom
check were run: both passed. Peak resident memory of one `lake env lean` process (Python
`resource`, children): `Bridge.lean` 1320152 KiB, `Controls.lean` 1280856 KiB, `Axioms.lean`
1262896 KiB, each under `ulimit -v 4194304`. These are observations of one machine.
