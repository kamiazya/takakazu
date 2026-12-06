# graph-generators

The size of a test graph says little about what it exercises. This experiment generates bounded
families of finite directed graphs from choice sequences, proves that every generated graph
belongs to its family, characterizes which graphs each generator can produce separately from how
likely each one is, measures structural coverage against classes whose impossible members are
excluded by proof, shrinks counterexamples without leaving the family, and keeps malformed inputs
apart. The library (`GraphGenerators/`) imports Lean core only; the generator of the vectors and
the manifest (`Main.lean`) also imports the shared evidentc library. No mathlib.

The definitions, hypotheses, predictions, controls and stopping rule were fixed before any code
in [PREREGISTRATION.md](PREREGISTRATION.md), which is not changed afterwards. Deviations are
listed below.

## Graphs and families

A graph (`GraphGenerators.Graph`) has `n` vertices `0, …, n - 1` and a list of directed edges.
Self-loops and repeated edges are representable. A graph is the labelled edge list: the same
edges in another order, or an isomorphic graph, is another value. Nothing is quotiented by edge
order or by isomorphism. A graph is well-formed when `n > 0` and every endpoint is below `n`.

The properties are stated about walks (`GraphGenerators/Graph.lean`), and mention no algorithm
and no generator:

| Property | Definition |
| --- | --- |
| weakly connected | every vertex is joined to `0` by an undirected walk |
| acyclic | no directed walk of at least one edge is closed |
| self-loop | some edge `(v, v)` |
| repeated edge | the edge list has a duplicate |
| isolated source | no edge has the endpoint `0` |

A family (`Spec`) bounds `n` and the number of edges `m`, and requires, forbids or leaves free each
property. `Satisfies spec g` is well-formedness, the bounds and the five constraints. It is
decidable through `satisfiesB`, and `satisfiesB_iff` proves the two equal for every graph. The
decision of connectivity and acyclicity takes `n` rounds over arrays of `n` Booleans; the step from
walks of any length to `n` rounds is a pigeonhole argument (`GraphGenerators/Pigeon.lean`), proven
here because Lean core has none for lists.

## Generators and their support

A generator reads a list of natural numbers; a draw below `b` takes the next number modulo `b`.
The same list always gives the same graph. Seeds become choice sequences through SplitMix64,
which only spreads the choices: no theorem depends on it and no distribution is claimed.

| Generator | Family it supports | Sound | Support |
| --- | --- | --- | --- |
| `genAny` | bounds only | `genAny_sound` | complete: `genAny_complete` |
| `genConnected` (a parent below each vertex, drawn direction, extra edges) | weakly connected required | `genConnected_sound` | refuted: `genConnected_incomplete` (the path `0 – 2 – 1` is never produced) |
| `genDag` (a rank below `n` per vertex, edges from lower to higher rank) | acyclic required, self-loops free or forbidden | `genDag_sound` | complete: `genDag_complete` |
| `genDisconnected` (parts `[0, k)` and `[k, n)`) | weakly connected forbidden | `genDisconnected_sound` | refuted: `genDisconnected_incomplete` (the single edge `(0, 2)` on three vertices is never produced) |
| `filterAt base` (the first of several tries that satisfies the family) | every family | `filterAt_sound` | as complete as its base: `filterAt_complete`, `filterAny_complete` |
| `enumerate` (every edge list within the family's bounds; running it is practical for small bounds only) | every family | `mem_enumerate`: lists a graph if and only if it satisfies the family | the same theorem |

Each constructive generator returns nothing for a family outside its row. Completeness is about
the labelled edge list in its order. The completeness of `genDag` uses a ranking by the longest
walk that starts at each vertex (`dagRank_lt`). `generate`, which the vectors use, is the filter
around the generator that fits the family, and is complete for every family that leaves weak
connectivity free (`generate_complete`).

## Structural coverage

A class (`GraphGenerators/Coverage.lean`) is a size bucket of `n` (`1`, `2–4`, `5–16`, `≥ 17`) and
the five properties: 128 classes. `classOf_feasible` proves that every well-formed graph falls in
one of the 57 classes that `feasible` keeps (`feasibleClasses_length`), so at most 57 classes are
inhabited; that each of the 57 is inhabited is witnessed, not proven. An acyclic graph has no
self-loop. A weakly connected graph with two vertices or more has no isolated source. A graph with
one vertex is weakly connected, and has either no edge or a self-loop. Each of the 57 has a
generated graph in the vectors (tested: `class_witnesses`). The prediction of
PREREGISTRATION.md section 5, at least 50 of the 57 classes generated at least once, held: all 57
are. Malformed graphs are never classified.

### Coverage of the test graphs of certifying-bfs

The test graphs of the experiment `certifying-bfs` (branch `certifying-bfs`, commit
`2a95f763a120553c5e2ffb426b7a2409209ef16f`, not merged) were measured with
`measure-bfs-coverage.sh`. The script runs that branch's own generator in a temporary checkout,
converts its graphs (`adapt_bfs_vectors.py`) and classifies them with `generate classify`. Its
source is moved to label `0` by swapping two labels. Nothing of that branch is copied here, and
this experiment does not need it to build or check. The record is
`records/certifying-bfs.json` (run of 2026-12-06). Of its 713 test graphs, 1 has no vertex and is
malformed. The other 712 cover **49 of the 57** feasible classes. The 8 uncovered classes are:

| Bucket | Weakly connected | Acyclic | Self-loop | Repeated edge | Isolated source |
| --- | --- | --- | --- | --- | --- |
| 2–4 | no | no | no | no | no |
| 2–4 | no | no | no | yes | no |
| 2–4 | no | no | no | yes | yes |
| 2–4 | no | no | yes | no | yes |
| 2–4 | no | yes | no | yes | yes |
| 2–4 | yes | no | no | yes | no |
| 5–16 | yes | yes | no | yes | no |
| ≥ 17 | yes | yes | no | yes | no |

The 3918 graphs of all its cases, including the graphs that its negative controls modify, cover 55
classes. Two are still uncovered: both are in the bucket 2–4, not weakly connected, cyclic, without
self-loop and with a source that is not isolated, one with a repeated edge and one without. These
numbers describe that commit only.

## Shrinking and malformed inputs

The candidates of a graph remove one edge, or one vertex with the labels above it moved down. The
shrinker (`GraphGenerators/Shrink.lean`) moves to the first candidate that still satisfies the
family and still fails. Its result satisfies both (`shrink_sound`). Its size plus the number of
steps is at most the input's size (`shrink_size`). With enough fuel it is a local minimum
(`shrink_localMinimum`). Without the filter, removing an edge keeps acyclicity, the absence of
self-loops and of repeated edges, and an isolated source (`removeEdge_*`). Removing a vertex keeps
acyclicity (`removeVertex_acyclic`). Removing an edge can disconnect a graph: on the vectors, 457
of 5796 single-edge removals from connected graphs do.

The vectors shrink counterexamples of a deliberately wrong connectivity test, which uses directed
reachability from `0`. The shrinking stays inside the family "weakly connected": 114 of the 122
results are the two-vertex graph with the single edge `(1, 0)`, and 8 have three vertices.

Malformed inputs come from their own generator (`GraphGenerators/Malformed.lean`), which has five
kinds: no vertex and no edge; no vertex with edges; a tail out of range; a head out of range; both
ends out of range. Every graph it produces is proven malformed (`malformed_not_wellFormed`). The
vectors hold 201 such graphs, counted apart from the families.

## Controls

- The connected generator without the tree edge of its last vertex produces graphs outside its
  family (48 of 200), and so does the acyclic generator that keeps a pair in its drawn order (135
  of 200). Both are caught by `satisfiesB` and by Python.
- The coverage counter without the dimension "repeated edge" reports 29 distinct classes on the
  vectors, against 57 for the full counter.
- A copy of the vectors with one class bit changed makes `check_vectors.py` report exactly one
  mismatch.
- A manifest with a wrong count fails `scripts/tested-claims.py verify`.

`check_vectors.py` is an independent oracle written from the pre-registration: union-find for
connectivity, Kahn's algorithm for acyclicity, and a brute-force enumerator. It checks every vector
line, including the local minimality of every shrunk graph.

## Deviations from the pre-registration

- **The coverage prediction for certifying-bfs is refuted.** The pre-registration predicted that
  30 to 45 of the 57 feasible classes would be covered; 49 are (`bfs_coverage_prediction`,
  `refuted`). The other three predictions held: one graph is malformed, the three classes with one
  vertex are covered, and the class "weakly connected, acyclic, repeated edge" is uncovered in the
  buckets `5–16` and `≥ 17`.
- **The classes of all cases of certifying-bfs** (its controls included) are measured as well.
  This measurement was not pre-registered.
- **The decision procedures compute one array per round.** The first version kept each round as a
  closure, which the compiled code evaluated again for every lookup, and generating the vectors did
  not finish in ten minutes. This changed how the procedures run, not what they decide; the
  theorems were proven again for the new definitions.

All proof targets of H1–H5 were met within the stopping rule (1819 lines of Lean in the library
under `GraphGenerators/`); none is recorded as unknown in place of a proof.

## Claims

The manifest (`lake exe generate manifest`) lists them with their evidence and scope:

- proven: `decision_procedures`, `generators_sound`, `support_complete`, `enumerator_exact`,
  `classes_feasible`, `shrink_stays_in_family`, `shrink_steps_preserve`, `malformed_rejected`. The
  54 theorems are listed in `Axioms.lean`, each with at most `propext`, `Classical.choice` and
  `Quot.sound`;
- refuted: `connected_generator_complete`, `disconnected_generator_complete` (each by a proven
  counterexample), `bfs_coverage_prediction`;
- tested: `lean_vectors` (1874 graphs of the families, 201 malformed ones), `python_oracle`,
  `class_witnesses`, `negative_controls`, `enumeration_counts`, `shrink_runs`,
  `edge_removal_disconnects`, and `bfs_coverage` (the recorded run);
- assumed: `source_relabelling`, `lean_runtime_assumed`;
- unknown: `distribution`, `not_covered`.

Out of scope (PREREGISTRATION.md, section 9): weighted graphs, isomorphism classes and canonical
forms, a proven or uniform distribution, generation for a particular algorithm, Rust or GPU
generators.

## Running

```sh
bash experiments/graph-generators/check.sh
```

It needs Lean (through `elan`) and Python 3. The coverage of the certifying-bfs graphs is measured
by hand. The script needs the branch `certifying-bfs` fetched as `origin/certifying-bfs` and a
writable `$TMPDIR`:

```sh
bash experiments/graph-generators/measure-bfs-coverage.sh            # compare with the record
bash experiments/graph-generators/measure-bfs-coverage.sh --update   # replace the record
```
