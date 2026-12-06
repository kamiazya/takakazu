# finite-graphs: a formal semantics for finite graphs

This experiment answers issue #231 ("Investigate formal mathematical semantics for finite graphs").
What it set out to do, and how it is judged, is fixed in [PREREGISTRATION.md](PREREGISTRATION.md),
which is not edited; every deviation from it is recorded here, with its reason. Its companion
experiment, [`finite-graphs-mathlib`](../finite-graphs-mathlib/README.md), relates this model to
mathlib and is pre-registered by the same document.

The package is the executable model: Lean v4.19.0, Lean core, evidentc (for the manifest only),
`experiments/certifying-bfs` and `experiments/semiring-graph` by Lake path dependencies; no
mathlib and nothing `noncomputable` (checked by `check.sh`).

## Provenance of rule B

- The pre-registration was committed alone as `e16f990` at 2026-12-06T13:26:53Z.
- At 2026-12-06T13:27:18Z, a check through the GitHub API found pull request #461
  (graph-representations) open and not merged.
- The first `.lean` file of this experiment (`FiniteGraphs/Basic.lean`) was created at
  2026-12-06T13:32:51Z, after that check.

So rule B of section 4 of the pre-registration applies, and is kept even if #461 is merged later:
this package does not require `experiments/graph-representations` and restates none of its
definitions; P-REP (H10) is recorded as **unknown, not attempted**.

## Results

| Hypothesis | Status | Theorems (namespace `FiniteGraphs`) | What they say |
|---|---|---|---|
| H1 validity | proven | `Raw.validB_iff`, `Raw.toD?_isSome_iff`, `Raw.toRaw_toD?`, `DGraph.toRaw_valid`, `DGraph.toD?_toRaw`, `DGraph.symmetricB_iff`, `UGraph.isSimpleB_iff`, `tableOkB_iff` | A raw input is accepted exactly when every endpoint is below `n`, and round-trips; every predicate has a `Bool` decision equivalent to it. |
| H2 simple fragment | proven | `SGraph.uadj_symm`, `SGraph.uadj_irrefl`, `uadj_ofTable`, `ofTable_uadj`, `UReach.append`, `UReach.reverse`, `UReach.refl`, `UReach.symm`, `UReach.trans`, `UReach.one_iff` | Adjacency of a simple graph is symmetric and irreflexive; table and graph round-trip (the graph up to edge order); walks concatenate and reverse; reachability is an equivalence. |
| H3 path law | proven | `path_law`, `reachB_iff`, `reachWithin_iff` | A walk can be replaced by one of fewer than `n` edges (none when `a = b`); `reachB` decides reachability. Pigeonhole proven without mathlib. |
| H4 multigraph | proven | `adj_iff_dreach_one`, `walk_append`, `DReach.trans_len`, `walkCount_zero`, `walkCount_succ`, `walkCount_one`, `loop_walks`, `dreach_iff_walk` | Walks as lists of edge positions; concatenation with lengths and weights; the walk-count recurrence by the last edge; repeated edges counted separately; loops give walks of every length. |
| H5 undirected | proven | `orient_symmetric`, `symmetricB_orient`, `uadj_comm`, `ofSymmetric?_isSome`, `ofSymmetric?_orient` | The directed reading of an undirected graph is symmetric as a multiset; a directed graph is accepted as undirected exactly when symmetric, and round-trips up to edge order. |
| H6 identifier independence | proven | `relabel_valid`, `relabelU_isSimple`, `symmetricB_relabel`, `adj_relabel`, `uadj_relabel`, `dreach_relabel`, `walkCount_relabel`, `walkWeight_relabel`, `minAdj_relabel`, `relabel_comp`, `relabel_inv`, `adj_equiv`, `dreach_equiv`, `walkCount_equiv`, `minAdj_equiv`, `isSimple_equiv` | Every value is preserved by a bijection of the vertices and by a permutation of the edge list. |
| H7 decisions | proven | `adj_iff`, `edgeCount_pos_iff`, `minAdj_eq_none`, `minAdj_eq_some`, `mem_allIdx`, `uadj_iff`, `Vectors.reachRow_eq`, `Vectors.wcRow_eq` (and `reachB_iff` of H3) | The decisions are their specifications; the generator's row-by-row computations are the model's values. |
| H8 certifying-bfs | proven | `dreach_iff_path`, `reach_iff_reachable`, `forget_edgesIn` | Walks are `CertifyingBfs.Path`s of the graph without weights; reachability is `CertifyingBfs.Reachable`. |
| H9 semiring-graph | proven | `toW?_edgesIn`, `wwalk_iff`, `boolAdj_forget` | When every edge has a weight, `SemiringGraph.WWalk` is a walk here with that weight; `SemiringGraph.boolAdj` is `adj`. |
| H10 P-REP | unknown, not attempted | — | Rule B (above). |
| Controls (section 7) | proven, by the kernel | `loop_*`, `multi_*`, `invalid_*`, `collapse_*`, `asym_*`, `weight_*`, `order_*` in `Controls.lean` | Section 7 of the pre-registration; the mathlib halves of controls 1, 2, 6 and 7 are in the bridge. |
| H11 agreement | tested | `check.sh`, `check_vectors.py` | On the 61719 vector lines (61320 raw inputs, 1926 valid; 16 family graphs up to 16 vertices; 76 simple graphs; 259 undirected multigraphs; 48 relabellings), every field equals the Python oracle (0 mismatches, 139437 fields), BFS agrees with the walk enumeration on 12476 pairs, each exhaustive family lists each graph once; a copy with one field changed gives 1 mismatch. Not a guarantee for other inputs. |

`Axioms.lean` prints 85 theorems; each depends on `propext`, `Classical.choice` and `Quot.sound`
at most (`check-axioms.py`, 85 reports accepted). No `sorry`, no declared axiom, no native
evaluation.

Not claimed, and why: that the enumeration behind `walkCount` (`allIdx`) lists each list of
positions once is not proven (its members are characterized by `mem_allIdx`, and the recurrence
`walkCount_succ` pins the values; the oracle agrees on the vectors). No numerical error category
exists (weights are exact `Nat`), no target code is generated, and nothing about time is
measured or claimed. Relations to `graph-generators` and `reachability-lfp`: not attempted.

## Deviations from the pre-registration

1. **Order of work and one module more.** The specifications of `adj`, `minAdj` and the
   `walkCount` enumeration (H7, first part) were proven in a module `Spec.lean` before H2, which
   needs them. `Spec.lean` was not in the module list of the counting convention; it was assigned
   to the H7–H9 cap before it was written (log below).
2. **Stronger controls.** Control 4 proves that *no* map is a left inverse of the collapsing map,
   instead of checking the 27 tables; control 5 proves that no walk of *any* length goes back,
   instead of `d ≤ 2`. `relabel_inv` is an equality of edge lists, stronger than `Equiv`.
3. **Names.** `SGraph.ofAdj` of the pre-registration is `ofTable` (with its acceptance proof) and
   `ofTable?` (the option).
4. **Generator.** The first generator computed rounds through closures, which recomputed every
   earlier round; it produced no output in 10 minutes and was stopped. Rows are now arrays
   (`Vectors.Row`), with `reachRow_eq` and `wcRow_eq` proving that the printed values are
   `reachWithin` and `walkCount`. The weights of the undirected multigraphs on 2 vertices are
   `none` and `some 1` (the pre-registration did not fix them).

No hypothesis reached its cap, and no statement was changed.

## Counting convention of the stopping rule

Written before the first `.lean` file, as section 10 of the pre-registration requires.

- Lines are counted with `wc -l` on whole files, comments and blank lines included, at the moment
  of the count.
- **Executable cap** (2600): every `.lean` file of the `FiniteGraphs` library (`FiniteGraphs.lean`
  and the files under `FiniteGraphs/`), except the generator module `FiniteGraphs/Vectors.lean`
  and `Axioms.lean`.
- **Bridge cap** (1000): every `.lean` file of `experiments/finite-graphs-mathlib` except
  `Axioms.lean`.
- **Generator cap** (350): `Main.lean` and `FiniteGraphs/Vectors.lean`; **oracle cap** (350):
  `check_vectors.py`, counted separately.
- **Hypothesis caps.** Each module of the library is assigned to the hypothesis whose theorems it
  holds: `Basic.lean` to H1, `Simple.lean` to H2, `PathLaw.lean` to H3, `Walk.lean` to H4,
  `Undirected.lean` to H5, `Relabel.lean` to H6, `Relate.lean` to H7 to H9, `Controls.lean` to
  the controls, `FiniteGraphs.lean` (the root, imports only) to every cap. Definitions are placed
  in the module of the first hypothesis, in the order of work, that needs them. A module that
  holds theorems of two hypotheses counts toward the cap of each (strict reading). A proof moved
  between files counts where it was first written.
- Caps of the hypotheses: H1 and H2 together 800; H3 350; H4 and H5 together 600; H6 450; H7 to
  H9 450; H10 250 (not applicable under rule B); controls 250.
- At a cap the statement stays as written in the pre-registration and is recorded unknown; at a
  package cap the remaining hypotheses are recorded not done. Nothing is weakened.

## Line-count log

Appended after each hypothesis (UTC time on 2026-12-06, the step finished, the counts that apply).

| UTC | Step | Files counted (lines) | Cap group total / cap | Executable total / 2600 |
|---|---|---|---|---|
| 13:32:51 | first `.lean` file created (`FiniteGraphs/Basic.lean`) | | | |
| 13:34:23 | H1 (except `isSimpleB_iff`, `tableOkB_iff`, which come with H2) | Basic 229, root 2 | H1+H2: 231 / 800 | 363 |
| 13:34:23 | H7, first part (`adj`, `minAdj`, `walkCount` enumeration), before H2: a module `Spec.lean`, not in the list above, assigned to H7 before it was written | Spec 132, root 2 | H7–H9: 134 / 450 | 363 |
| 13:36:57 | H2 (with `isSimpleB_iff`, `tableOkB_iff` of H1) | Basic 229, Simple 359, root 3 | H1+H2: 591 / 800 | 723 |
| 13:37:57 | H3 | PathLaw 152, root 4 | H3: 156 / 350 | 876 |
| 13:39:24 | H4 | Walk 217, root 5 | H4+H5: 222 / 600 | 1094 |
| 13:42:30 | H5 | Walk 217, Undirected 181, root 6 | H4+H5: 404 / 600 | 1276 |
| 13:44:49 | H6 | Relabel 299, root 7 | H6: 306 / 450 | 1576 |
| 13:45:58 | H7 (second part), H8, H9 | Spec 132, Relate 224, root 8 | H7–H9: 364 / 450 | 1801 |
| 13:45:58 | H10: not attempted (rule B) | — | H10: 0 / 250 | 1801 |
| 13:46:43 | controls of the executable package | Controls 113, root 9 | controls: 122 / 250 | 1915 |
| 14:02:21 | generator (first version stopped, see deviation 4) and oracle | Main 89, Vectors 188; `check_vectors.py` 234 | generator: 277 / 350; oracle: 234 / 350 | 1915 |
| 14:05:58 | bridge B1 to B5 (`finite-graphs-mathlib`) | Bridge 201, root 1 | bridge: 202 / 1000 | 1915 |
| 14:06:53 | bridge controls (B6) | Bridge 201, Controls 44, root 2 | bridge: 247 / 1000 | 1915 |
| 14:07:41 | undirected walk counts of 3 edges added to the vectors | Main 89, Vectors 189; `check_vectors.py` 235 | generator: 278 / 350; oracle: 235 / 350 | 1915 |

No cap was reached.

## Checks

```
bash experiments/finite-graphs/check.sh
```

It builds evident-std and evidentc alone, then this package (every Lean process under 4 GiB of
virtual memory); checks the boundary (no `mathlib` in `lake-manifest.json`, no `import Mathlib`, no
`noncomputable` declaration); rejects `native_decide`; checks the axioms (`--count 85`); runs
`lake exe generate vectors` and `manifest`; runs `check_vectors.py` and its negative control (one
field changed, exactly one mismatch); and verifies the tested claims of the manifest
(`scripts/tested-claims.py verify`, with a teeth check). Run on 2026-12-06 on x86_64 Linux with
Lean v4.19.0: all checks passed.

## Files

| File | Content |
|---|---|
| `FiniteGraphs/Basic.lean` | Raw input, `DGraph`, validity, symmetry; the definitions of adjacency, walks, counts, least weights, exploration (H1). |
| `FiniteGraphs/Spec.lean` | Specifications of `adj`, `minAdj`, the `walkCount` enumeration (H7). |
| `FiniteGraphs/Simple.lean` | `UPair`, `UGraph`, `orient`, the simple fragment (H2). |
| `FiniteGraphs/PathLaw.lean` | Path law and `reachB` (H3). |
| `FiniteGraphs/Walk.lean` | Walk laws and counts (H4). |
| `FiniteGraphs/Undirected.lean` | Symmetric readings (H5). |
| `FiniteGraphs/Relabel.lean` | Relabelling and edge order (H6). |
| `FiniteGraphs/Relate.lean` | `uadj_iff` (H7), certifying-bfs (H8), semiring-graph (H9). |
| `FiniteGraphs/Controls.lean` | Negative controls. |
| `FiniteGraphs/Vectors.lean`, `Main.lean` | Generator of the vectors and the manifest. |
| `check_vectors.py` | The independent oracle. |
| `Axioms.lean`, `check.sh`, `tested-claims.txt`, `ci.json` | Checks. |
