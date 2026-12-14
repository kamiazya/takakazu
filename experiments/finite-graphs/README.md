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

- The pre-registration was committed alone as `e16f990` at 2026-12-06T13:26:53Z; the server shows
  it pushed alone at 2026-12-06T13:26:55Z (the next push was at 14:12:36Z).
- At 2026-12-06T13:27:18Z, a check through the GitHub API found pull request #461
  (graph-representations) open and not merged.
- The first `.lean` file of this experiment (`FiniteGraphs/Basic.lean`) was created at
  2026-12-06T13:32:51Z, after that check.

So rule B of section 4 of the pre-registration applies, and is kept even if #461 is merged later:
this package does not require `experiments/graph-representations` and restates none of its
definitions; P-REP (H10) is recorded as **unknown, not attempted**.

## Results

**Under the strict reading, the caps of H3, of H4 and H5, and of H7 to H9 are exceeded, so H3, H4,
H5, H7, H8 and H9 are unknown under the pre-registration (cap exceeded under the strict
reading).** "Unknown under the pre-registration" judges whether the stopping rule was kept, not
whether a proof is correct: the Lean proofs of these hypotheses are kept, checked by the kernel
(`Axioms.lean`), and reported as results outside the pre-registration. H1, H2, H6, the controls
and H11 stay within their caps under both readings.

**Results that depend on those hypotheses are stated on them as explicit premises.** Section 10 of
the pre-registration says: "Hypotheses that depend on it are stated on it as an explicit premise
or recorded unknown with it." So H2, H6, the controls `loop_walk`, `asym_no_reach` and
`asym_undirected_reach`, the support of H11, and B1 to B6 of the bridge are stated as "assuming
<theorem> (H<n>, unknown under the pre-registration), …", naming every theorem of H3–H5 or H7–H9
that their proofs use, directly or through another result. Their status is that of the
conditional statement; no premise empties a statement, so none of them became unknown.

| Cap | Hypotheses it covers | Definitions of `Basic.lean` attributed by line range | `Basic.lean` counted whole (strict) | Status under the pre-registration |
|---|---|---|---|---|
| H1+H2 / 800 | H1, H2 | 535 | 597 | within the cap |
| H3 / 350 | H3 | 173 | 390 | unknown (cap exceeded under the strict reading) |
| H4+H5 / 600 | H4, H5 | 432 | 636 | unknown (cap exceeded under the strict reading) |
| H6 / 450 | H6 | 308 | 308 (holds no definition of H6) | within the cap |
| H7–H9 / 450 | H7, H8, H9 | 394 without `Vectors.lean`, 583 with it | 594 without `Vectors.lean`, 783 with it | unknown (cap exceeded under the strict reading) |
| controls / 250 | controls | 122 | 122 (holds no definition first needed by the controls) | within the cap |

Why `Basic.lean` counts whole under the strict reading: the convention puts each definition in the
module of the first hypothesis that needs it; that rule was not followed (deviation 6), so the
file-level reading cannot be set aside. Why `Vectors.lean` counts toward H7–H9: it holds two
theorems first listed under H7 (below). The pre-registration states H7 as:

> **H7 (decisions).** `adj`, `uadj`, `reachB`, `walkCount` and `minAdj` are the values of their
> specifications (H3, H4; `minAdj g a b` is `none` iff no edge `(a, b, some ·)`, else the least
> such weight).

This README listed `Vectors.reachRow_eq` and `Vectors.wcRow_eq` (the generator's row-by-row
`reachWithin` and `walkCount` are the model's) under H7. By the rule of the counting convention
below, a module holding theorems of two hypotheses counts toward both caps, so
`FiniteGraphs/Vectors.lean` (189 lines) counts toward H7–H9 as well as the generator. Counted
with `wc -l` on the files as they are (root `FiniteGraphs.lean` 9 lines):

| Reading | Files counted | H7–H9 / 450 |
|---|---|---|
| strict (the two theorems are H7's) | Spec 132, Relate 224, root 9, Vectors 189 | 554 |
| the two theorems not H7's | Spec 132, Relate 224, root 9 | 365 |
| strict, with the definitions of item 2 below | as above, plus `Basic.lean` lines 162–170, 197–216 (29) | 583 |
| the two theorems not H7's, with the definitions | as above without Vectors | 394 |

(The log below gave 364 because the root had 8 lines then.) The strict reading exceeds the cap, so
H7, H8 and H9 are recorded **unknown under the pre-registration (cap exceeded under the strict
reading)**. Their Lean proofs are kept and still checked (`Axioms.lean`), but they are outside the
pre-registration and are not counted as results; the manifest says the same. The two generator
theorems are now read as support of H11 (that the printed values are the model's), which is
deviation 5.

The premises are in the rows of H2, H6, the controls and H11 below; those of the bridge are in its
README.

| Hypothesis | Status | Theorems (namespace `FiniteGraphs`) | What they say |
|---|---|---|---|
| H1 validity | proven | `Raw.validB_iff`, `Raw.toD?_isSome_iff`, `Raw.toRaw_toD?`, `DGraph.toRaw_valid`, `DGraph.toD?_toRaw`, `DGraph.symmetricB_iff`, `UGraph.isSimpleB_iff`, `tableOkB_iff` | A raw input is accepted exactly when every endpoint is below `n`, and round-trips; every predicate has a `Bool` decision equivalent to it. |
| H2 simple fragment | proven (conditional) | `SGraph.uadj_symm`, `SGraph.uadj_irrefl`, `uadj_ofTable`, `ofTable_uadj`, `UReach.append`, `UReach.reverse`, `UReach.refl`, `UReach.symm`, `UReach.trans`, `UReach.one_iff` | Assuming `adj_iff` (H7, unknown under the pre-registration): adjacency of a simple graph is symmetric and irreflexive; table and graph round-trip (the graph up to edge order); walks concatenate and reverse; reachability is an equivalence. |
| H3 path law | unknown under the pre-registration (cap exceeded under the strict reading); proofs outside it: | `path_law`, `reachB_iff`, `reachWithin_iff` | A walk can be replaced by one of fewer than `n` edges (none when `a = b`); `reachB` decides reachability. Pigeonhole proven without mathlib. |
| H4 multigraph | unknown under the pre-registration (cap exceeded under the strict reading); proofs outside it: | `adj_iff_dreach_one`, `walk_append`, `DReach.trans_len`, `walkCount_zero`, `walkCount_succ`, `walkCount_one`, `loop_walks`, `dreach_iff_walk` | Walks as lists of edge positions; concatenation with lengths and weights; the walk-count recurrence by the last edge; repeated edges counted separately; loops give walks of every length. |
| H5 undirected | unknown under the pre-registration (cap exceeded under the strict reading); proofs outside it: | `orient_symmetric`, `symmetricB_orient`, `uadj_comm`, `ofSymmetric?_isSome`, `ofSymmetric?_orient` | The directed reading of an undirected graph is symmetric as a multiset; a directed graph is accepted as undirected exactly when symmetric, and round-trips up to edge order. |
| H6 identifier independence | proven (conditional) | `relabel_valid`, `relabelU_isSimple`, `symmetricB_relabel`, `adj_relabel`, `uadj_relabel`, `dreach_relabel`, `walkCount_relabel`, `walkWeight_relabel`, `minAdj_relabel`, `relabel_comp`, `relabel_inv`, `adj_equiv`, `dreach_equiv`, `walkCount_equiv`, `minAdj_equiv`, `isSimple_equiv` | Assuming `adj_iff`, `minAdj_eq_none`, `minAdj_eq_some` (H7, unknown under the pre-registration) and `walkCount_zero`, `walkCount_succ` (H4, unknown under the pre-registration): a bijection of the vertices preserves simplicity and symmetry, and maps `adj`, `uadj`, walks of each length, walk counts, walk weights and `minAdj` to the relabelled vertices; a permutation of the edge list preserves `adj`, walks, walk counts, `minAdj` and simplicity. `relabel_valid` holds for every `DGraph` (relabelled or not: it is `DGraph.toRaw_valid`), so it has no content. |
| H7 decisions | unknown under the pre-registration (cap exceeded under the strict reading) | proofs outside the pre-registration: `adj_iff`, `edgeCount_pos_iff`, `minAdj_eq_none`, `minAdj_eq_some`, `mem_allIdx`, `uadj_iff` | The decisions are their specifications (`reachB_iff` is H3). |
| H8 certifying-bfs | unknown under the pre-registration (cap exceeded under the strict reading) | proofs outside the pre-registration: `dreach_iff_path`, `reach_iff_reachable`, `forget_edgesIn` | Walks are `CertifyingBfs.Path`s of the graph without weights; reachability is `CertifyingBfs.Reachable`. |
| H9 semiring-graph | unknown under the pre-registration (cap exceeded under the strict reading) | proofs outside the pre-registration: `toW?_edgesIn`, `wwalk_iff`, `boolAdj_forget` | When every edge has a weight, `SemiringGraph.WWalk` is a walk here with that weight; `SemiringGraph.boolAdj` is `adj`. |
| H10 P-REP | unknown, not attempted | — | Rule B (above). |
| Controls (section 7) | proven, by the kernel | `loop_*`, `multi_*`, `invalid_*`, `collapse_*`, `asym_*`, `weight_*`, `order_*` in `Controls.lean` | Section 7 of the pre-registration; the mathlib halves of controls 1, 2, 6 and 7 are in the bridge. Every instance is decided by the kernel; three statements are conditional: assuming `adj_iff` (H7, unknown under the pre-registration), through `UReach.one_iff`, `loop_walk` (a walk of one edge from `0` to `0`) and `asym_undirected_reach` (the undirected edge `{0, 1}` has a walk from `1` to `0`) hold; assuming `reachB_iff` (H3, unknown under the pre-registration), `asym_no_reach` (no walk of any length from `1` to `0`) holds. Control 8 (`order_agree`) checks `adj`, `reachB`, `minAdj` and `walkCount` with 2 edges on every pair of `Fin 2`, not every value of H6. |
| H11 agreement | tested | `check.sh`, `check_vectors.py`; support: `Vectors.reachRow_eq` (the printed rows are `reachWithin`) and, assuming `walkCount_zero`, `walkCount_succ` (H4, unknown under the pre-registration), `Vectors.wcRow_eq` (the printed rows are `walkCount`) | On the 61719 vector lines (61320 raw inputs, 1926 valid; 16 family graphs up to 16 vertices; 76 simple graphs; 259 undirected multigraphs; 48 relabellings), every field equals the Python oracle (0 mismatches, 139437 fields), BFS agrees with the walk enumeration on 12476 pairs, each exhaustive family lists each graph once; a copy with one field changed gives 1 mismatch. Not a guarantee for other inputs. |

`Axioms.lean` prints 85 theorems (the 16 of H3 to H5 and the 12 of H7 to H9 among them, kept
as results outside the pre-registration); each depends on `propext`, `Classical.choice` and `Quot.sound` at most
(`check-axioms.py`, 85 reports accepted). No `sorry`, no declared axiom, no native evaluation.

Not claimed, and why: that the enumeration behind `walkCount` (`allIdx`) lists each list of
positions once is not proven (its members are characterized by `mem_allIdx`, and the recurrence
`walkCount_succ` pins the values; the oracle agrees on the vectors). No numerical error category
exists (weights are exact `Nat`), no target code is generated, and no performance is claimed
(one run of `check.sh` is recorded in `records/check-run.json` as an observation, deviation 7). Relations to `graph-generators` and `reachability-lfp`: not attempted.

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
5. **The two generator theorems moved to H11 (after review).** `Vectors.reachRow_eq` and
   `Vectors.wcRow_eq` were first listed under H7; they are now read as support of H11. This does
   not undo the strict reading: H7 to H9 stay unknown (Results).
6. **Definitions placed in `Basic.lean` (H1).** The convention says that definitions go in the
   module of the first hypothesis, in the order of work, that needs them. `Basic.lean` lines
   132–134 and 162–228 hold definitions first needed elsewhere; the files were not moved.
   Attributed by line range (`wc -l` of the files, root 9 lines; `walkCount` is used first by H4's
   theorems and described by H7's `mem_allIdx`, so it counts toward both):

   | Lines of `Basic.lean` | Definitions | First needed by |
   |---|---|---|
   | 132–134 (3, the definition at 133 with its comment) | `DGraph.Equiv` | H5 (`ofSymmetric?_orient`) |
   | 162–170, 197–201, 206–216 (25) | `adj`, `edgeCount`, `allIdx`, `omin`, `minAdj` | H7 (`Spec.lean`, second in the order of work) |
   | 202–205 (4) | `walkCount` | H4 and H7 |
   | 171–178 (8) | `DReach` | H2 (same cap as H1) |
   | 179–196 (18) | `walkEnd`, `walkWeight` | H4 |
   | 217–228 (12) | `stepR`, `reachWithin`, `reachB` | H3 |

   | Cap | As logged (files only) | With the definitions attributed |
   |---|---|---|
   | H1+H2 / 800 | 597 | 535 |
   | H3 / 350 | 161 | 173 |
   | H4+H5 / 600 | 407 | 432 |
   | H7–H9 / 450 | 365 (554 strict) | 394 (583 strict) |

   Attributed by line range, only the H7–H9 cap is exceeded (with `Vectors.lean`). But because
   the placement rule itself was not followed, the file-level reading cannot be set aside
   (reviewer's decision after review): counting the whole of `Basic.lean` (229) toward every
   hypothesis whose definitions it holds gives H3 390 / 350, H4+H5 636 / 600 and H7–H9 594 / 450
   (783 with `Vectors.lean`). This strict reading is applied: H3, H4 and H5 are unknown under the
   pre-registration too (Results).
7. **Measurements not in `records/` at first.** Section 7 of the pre-registration puts build time
   and peak memory of each package in `records/`. They were not recorded during the work; the
   bridge's peak memory is in its README, and the bridge's build time was not recorded at all,
   although section 7 asks for a record per package. After implementation, one run of this
   package's `check.sh` was measured and recorded in `records/check-run.json` (Lean builds already
   up to date, so it is not a clean-build time).
8. **Wording (after review).** H6 and control 8 are now described by the values they check
   (Results); `relabel_valid` is noted to have no content.

Under the strict reading the caps of H3, of H4 and H5, and of H7 to H9 are exceeded (Results). The
other caps were kept under both readings, and no statement was changed.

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
| 14:19:45 | review: `Vectors.lean` counted toward H7–H9 under the strict reading (it held two theorems listed under H7) | Spec 132, Relate 224, root 9, Vectors 189 | H7–H9: 554 / 450 (cap exceeded; 583 with the definitions of deviation 6) | 1915 |

The rows up to 14:07:41 counted only the files assigned in the convention. At review, the strict
reading put `Vectors.lean` into the H7–H9 cap, which it exceeds; H7, H8 and H9 are recorded unknown
under the pre-registration (Results). At the second review, `Basic.lean` was counted whole toward
H3 (390 / 350) and H4+H5 (636 / 600), which exceeds both; H3, H4 and H5 are recorded unknown too.

## Checks

```
bash experiments/finite-graphs/check.sh
```

It builds evident-std and evidentc alone, then this package (every Lean process under a bound of
3 GiB of resident memory, `scripts/lean-mem.py`); checks the boundary (no `mathlib` in
`lake-manifest.json`, no `import Mathlib`, no `noncomputable` declaration); rejects
`native_decide`; checks the axioms (`--count 85`); runs `lake exe generate vectors` and
`manifest`; runs `check_vectors.py` and its negative control (one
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
