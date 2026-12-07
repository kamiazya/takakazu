# graph-representations: pre-registration of verified graph storage and conversions

This document was written before any definition, proof, generator, Rust or Python code, vector
or measurement of the experiment, on top of the main branch at `b5c4cf1`. It answers the issue
"Investigate verified graph representations and storage conversions" (#232). It fixes the
question, the representations and their abstraction, the policies, the hypotheses with their
predictions, the negative controls with their expected outcomes, the resource limits and the
stopping rule, so that the results in `README.md` can be read against it. It is not updated as the
experiment changes; a later deviation is recorded in `README.md` with its reason.

## 1. Question

An edge list, adjacency lists, a dense adjacency matrix and compressed sparse rows (CSR) can store
the same finite directed graph with different memory and time costs. Can each be given, in Lean
(Lean core and evidentc only, no mathlib), an abstraction map to one stated mathematical graph,
a validity predicate with a Boolean validator proven equivalent to it, conversions in each
direction that are proven to preserve validity and the abstraction, and round-trip theorems
whose scope is stated exactly (which round trips are the identity, and which hold only up to
edge order or up to the duplicate policy)? Can malformed storage (bad offsets, out-of-range
neighbours, wrong dimensions) be rejected by proof rather than read with default values? What
do the representations cost, in closed form, and can a validator or a conversion be lowered to
Rust and WGSL through the shared checked IR without any change to `Evidentc/`?

## 2. What already exists, and what is reused

Searched on `b5c4cf1` and on the open pull request that adds `experiments/semiring-graph`
(#450, approved, not merged when this was written). Nothing below is redefined here when it can
be reused.

- **certifying-bfs** (merged). `CertifyingBfs.Graph` (`n` and `edges : List (Nat × Nat)`, in any
  order, self-loops and repeated edges allowed), `Path g s v d` and `Reachable` over membership in
  the edge list, `IsWalk`. No validity predicate, no adjacency list as data, no matrix, no CSR in
  Lean. `bfs_cert.rs` builds a CSR-like `start`/`adj` array in Rust by counting, keeping the order
  of the edge list and silently skipping out-of-range edges; it is not proven.
- **graph-generators** (merged). A separate `GraphGenerators.Graph` with the same fields;
  `Graph.EdgesIn` (every endpoint below `n`), `WellFormed` (`0 < n` and `EdgesIn`),
  `wellFormedB` with `wellFormedB_iff`; `Adj`, `Walk`; generators driven by choice sequences
  with soundness and support theorems; `malformed` (five kinds of malformed edge lists:
  no vertex, tail, head or both out of range) with `malformed_rejected`; `removeEdge`,
  `removeVertex` and a shrinker. No weights, no CSR, no matrix.
- **reachability-lfp** (merged). Its own `Graph` with a Boolean relation `E`, and
  `encodeRows`: 32 adjacency words, a bit-packed dense matrix for `n ≤ 32`, with
  `encodeRows_bit` and `path_encode` (walks of the words are the walks of the graph). It shows
  that a scalar `Ir.Program` can hold a dense Boolean matrix of at most 32 rows as parameters.
- **semiring-graph** (not merged). `WGraph` (`n`, `edges : List (Nat × Nat × Nat)`),
  `WGraph.EdgesIn`, `toDense S es` (the semiring sum of the values at `(u, v)`; with `minPlus` it
  is the minimum weight, `.inf` for no edge), `wAdj`, `boolAdj_eq_toDense`, `rowEntries`,
  `grouped n es` (the entries of rows `0 … n - 1`, stable inside a row), `Csr α` (`rowPtr`, `col`,
  `val : Array`), `buildCsr` (defined by its result), `csrEntries` (reads a CSR with `getD`
  defaults), `csrEntries_buildCsr` (`csrEntries zero n (buildCsr n es) = grouped n es`),
  `vmulCoo`, `vmulCsr`, `vmulCsr_eq`, `vmulCsr_count`, and a Rust counting-sort `build_csr`
  (stable, tested on its vectors). It has no validity predicate for a CSR: `csrEntries` reads a
  malformed CSR with default values instead of rejecting it, and no round trip from a CSR back
  to its builder's input is stated.
- **Evidentc.** `Ir.IndexedProgram` (one array of `len` `u32` words, `load`, `store`, constant
  loops; every index proven below `len` by `IndexedProgram.checked`), lowered by
  `IndexedProgram.toRust?` and `toWgsl?` with the theorems `toRust?_run` and `toWgsl?_run`;
  `Evidentc/Target/Cost.lean` counts the operations of an emitted function (`static`,
  `per_call`). `Evidentc/Wesl/Package.lean` models WESL packages whose function bodies are
  `U32FnDef`, `ArrayFnDef` or `InPlaceFnDef` only: it has no form for an indexed function.
- **Lean core 4.19.** No graph, matrix or CSR. `List.Perm` (and `List.count`) exist and are used
  for "equal up to order".
- **Upstream, by name only (nothing downloaded or read for this document).** GraphBLAS stores
  sparse matrices in several formats and combines duplicate entries at construction with a
  caller-given operator; LAGraph builds graph algorithms on it and checks the structure of its
  graph objects. These are recollections of their documented design, not verified here, and
  they are cited as prior designs, not as dependencies.

## 3. The dependency rule for semiring-graph (fixed now)

The rule is decided once, when the first `.lean` file of this experiment is written, by whether
`experiments/semiring-graph` is on the main branch at that moment. The decision and the commit
it was read at are recorded in `README.md`. It is not revisited if the pull request merges later.

- **Rule A (merged at the start).** `lakefile.toml` requires `../semiring-graph` by path. The
  weighted edge list is `SemiringGraph.WGraph`; the CSR is `SemiringGraph.Csr Nat`; the builder
  is `buildCsr`; the edge order of a CSR is `csrEntries`, and `grouped` and
  `csrEntries_buildCsr` are used as they are; the min-combined dense matrix is
  `toDense minPlus` (`.inf` for no edge). This experiment adds what is missing there: the
  validity predicate and its validator, the bounds lemmas, the checked reader, the round trips and
  the duplicate policies. The Rust `build_csr` of semiring-graph is compiled as a library and
  tested against this experiment's Lean builder on the vectors (a tested claim).
- **Rule B (not merged at the start).** No dependency on semiring-graph and no copy of its code.
  The weighted edge list, `Csr` and the builder are defined here independently, from
  `CertifyingBfs.Graph` and the definitions of section 4. How they relate to semiring-graph's
  `Csr`, `buildCsr` and `toDense` is recorded as unknown and left to a later pull request.

Under both rules the package requires `../certifying-bfs` (for `Graph` and `Path`) and
`../graph-generators` (for its generators, `Graph.EdgesIn` and `malformed`) by path. Every
statement below is written so that it holds under either rule; where a name differs, the
Rule A name is the semiring-graph one.

## 4. Representations, abstraction and policies

Vertices are `0 … n - 1` (`Nat` in Lean, so the abstraction is over `Fin n` through the
validity predicates); weights are `Nat`; an unweighted graph is stated separately (below).

- **Edge list.** `n` and a list of `(u, v, w)`. Self-loops and repeated edges are allowed.
  Valid: every `u < n` and `v < n` (the weighted form of `Graph.EdgesIn`). `n = 0` with no edge
  is valid here (unlike `WellFormed` of graph-generators).
- **Adjacency lists.** `n` and an array of `n` lists of `(v, w)`, row `u` in its stored order.
  Valid: the array has size `n` and every `v < n`.
- **Dense matrix.** `n` and a flat row-major array of `Option Nat` (`none`: no edge). Valid: its
  size is `n * n`. A Boolean dense matrix is the same with `Bool` entries.
- **CSR.** `n`, `rowPtr`, `col`, and `val`, which is either the weights or empty (an unweighted
  CSR). `CsrValid weighted n c`: `rowPtr.size = n + 1`, `rowPtr[0] = 0`,
  `rowPtr[i] ≤ rowPtr[i + 1]` for every `i < n`, `rowPtr[n] = col.size`, every `col[p] < n`, and
  `val.size = col.size` if `weighted`, `val.size = 0` otherwise. Row `u` is positions
  `rowPtr[u] … rowPtr[u + 1] - 1`.

**The mathematical graph.** Two abstractions, one for each duplicate policy:

- **Multigraph (policy keep-all).** The finite multiset of weighted edges `(u, v, w)` over `Fin n`,
  represented as the edge list up to `List.Perm`. Edge lists, adjacency lists and CSR keep every
  edge, with its multiplicity and its weight; they are compared by this abstraction.
- **Simple weighted graph (policy combine-with-min).** `Fin n → Fin n → Option Nat`: for each
  ordered pair, the least weight of its parallel edges, `none` if there is none. `minAbs` maps a
  multigraph to it. The dense matrix stores exactly this. Its support (`isSome`) is the Boolean
  adjacency, the unweighted graph.
- **Policy reject.** `NoDupPairs`: no two edges of the list have the same `(u, v)`, whatever
  their weights; `noDupPairsB` with its equivalence. Under it the two abstractions determine
  each other, and every round trip below through the dense matrix is exact up to order.
- **Unweighted graphs.** `forget` maps an edge list to `CertifyingBfs.Graph` (weights dropped,
  order kept). The certifying-bfs notions `Path` and `Reachable` are the semantics of reachability.

**Conversions.** `ofEdgeList` to adjacency lists, to CSR (stable grouping by row, Rule A
`buildCsr`) and to the dense matrix (combine-with-min); CSR and adjacency lists to each other; CSR
and adjacency lists to an edge list (row by row, in stored order); dense to CSR, adjacency lists
and edge list (row-major, one edge per `some` entry). A conversion from storage that may be
malformed is `Option`-valued (`toEdgeList? c`), and returns `none` exactly when the input is not
valid; no conversion reads a default value.

**Index bounds.** In Lean every index is a `Nat`. In Rust, vertex ids, offsets and weights are
`u32` in the vector format and `usize` in memory; graphs with `n ≥ 2^32` or `m ≥ 2^32`, or with a
weight of `2^32 - 1` in the Rust dense matrix (whose `none` is the sentinel `u32::MAX`), are
unsupported and rejected by the Rust parser. The dense matrix in the IR needs `n * n < 2^32`.

## 5. Hypotheses and predictions

Each is predicted proven in Lean for every input unless stated otherwise.

- **H1 (validators).** For each of the four representations and for `NoDupPairs`, the Boolean
  validator is `true` exactly when the predicate holds.
- **H2 (offset bounds).** For a valid CSR: `rowPtr[i] ≤ col.size` for every `i ≤ n`, every row
  slice lies inside `col`, and the slices of rows `0 … n - 1` partition `0 … m - 1`, so each
  position is read exactly once by the checked reader. As a consequence, on a valid CSR the
  checked reader and the `getD` reader (Rule A: `csrEntries`) give the same edge list.
- **H3 (conversions are total on valid input and preserve validity).** Every conversion maps a
  valid input to a valid output; every `?`-conversion returns `none` exactly on invalid input.
- **H4 (abstraction preserved).** For a valid edge list `es`: the adjacency lists and the CSR of
  `es` have the same multigraph abstraction (`List.Perm`); the dense matrix of `es` is
  `minAbs es` on every pair; its support is the Boolean adjacency of `forget es`.
- **H5 (adjacency correspondence).** For every valid edge list and every `u < n`, the neighbour
  list of `u` (pairs `(v, w)`, in order) is the same list in the edge list (filtered by `u`), in
  the adjacency lists and in the CSR; for the dense matrix, `v` is a neighbour of `u` exactly
  when some edge `(u, v, ·)` exists, with the least weight. As a corollary, `Path` and
  `Reachable` of certifying-bfs over `forget` are the same for the edge list and for the edge
  list read back from its CSR, its adjacency lists or (unweighted) its dense matrix.
- **H6 (scoped round trips).** Exactly these, each as an equation:
  1. CSR → edge list → CSR, adjacency lists → CSR → adjacency lists, CSR → adjacency lists →
     CSR, and adjacency lists → edge list → adjacency lists: the identity on every valid input.
  2. Edge list → CSR → edge list and edge list → adjacency lists → edge list: the result is
     `grouped n es` (stable by row), always a permutation of `es`, and equal to `es` exactly when
     `es` is sorted by row (stated as an `iff`).
  3. Dense → edge list → dense, dense → CSR → dense: the identity on every valid matrix.
  4. Edge list → dense → edge list: the row-major list of `minAbs es`; it is a permutation of
     `es` exactly when `NoDupPairs es` holds (`iff`).
  5. CSR → dense → CSR: the identity exactly when every row of the CSR has strictly increasing
     columns (canonical CSR) (`iff`); otherwise it sorts each row and combines duplicates.
  No other round trip is claimed.
- **H7 (lowered validator).** For each shape `(n, m)` of section 8, the CSR validator is an
  `Ir.IndexedProgram` over one array of `n + 1 + m + 1` words (offsets, columns, one result
  word), with loops over constant counts and indices `i`, `i + 1` and `n + 1 + p` that are
  bounded statically; it passes `IndexedProgram.checked` and is lowered by `toRust?` and
  `toWgsl?`; the emitted Rust compiles with `rustc -Dwarnings` and naga validates the WGSL.
  Predicted: proven for every input array of the shape that its result word is `1` exactly when
  `csrValidB` holds for the decoded unweighted CSR (the IR has `==` and unsigned `<` and no
  arithmetic is needed, so nothing wraps). The program is generated by a Lean function of
  `(n, m)`; the theorem is stated for every `(n, m)` with `n + m + 2 < 2^32`.
- **H8 (lowered builder, expressibility only).** The counting-sort builder for an unweighted
  edge list of a fixed shape (count, prefix sums, fill) is predicted expressible as a checked
  `IndexedProgram`: indices read from the array (`u + 1`, the fill position) have no static bound,
  so each is clamped explicitly (`select .lt e (.lit N) e (.lit (N - 1))`), which is the identity
  on valid input. Its equality with the Lean builder is tested on the valid vectors, not proven,
  and its behaviour on invalid input is not claimed (the validator runs first).
- **H9 (WESL).** Not feasible without a core change: `Evidentc/Wesl/Package.lean` has no
  function body for an indexed program. Recorded as blocked; WGSL text (H7) is the GPU target, and
  no GPU run is made.
- **H10 (hand-written Rust, tested).** Rust validators and conversions for all four
  representations, written from this document, agree with Lean on every vector: 0 mismatches.
  Under Rule A, semiring-graph's `build_csr` also agrees with this experiment's Lean builder.
- **H11 (independent oracle, tested).** A Python oracle written from this document, not from the
  Lean code (CSR by a stable sort on the row, dense by a dictionary of minima), agrees with Lean on
  validity, every conversion and every round trip of every vector: 0 mismatches.
- **H12 (static costs).** Proven as counting functions equal to closed forms (section 6), in the
  style of semiring-graph's `vmulCsr_count`; for H7, the `per_call` count of
  `Evidentc/Target/Cost.lean` of the emitted validator equals its closed form on every generated
  shape (computed, recorded as tested over those shapes).
- **H13 (timing, measurement only).** Section 7.

## 6. Static costs (closed forms, predicted)

`n` vertices, `m` edges, `d(u)` the out-degree of `u`; one word per index or weight; memory
excludes constant headers except where stated.

| | memory (words) | neighbours of `u` | is `(u, v)` an edge |
| --- | --- | --- | --- |
| edge list, weighted | `3m` | `m` reads | `m` reads |
| adjacency lists, weighted | `2m + n` (one list header each) | `d(u)` | `d(u)` |
| CSR, weighted / unweighted | `n + 1 + 2m` / `n + 1 + m` | `d(u) + 2` | `d(u) + 2` (no sorting assumed) |
| dense, weighted | `n²` | `n` | `1` |
| dense, Boolean bit-packed | `⌈n² / 32⌉` | `⌈n / 32⌉` words | `1` |

Conversions, in reads plus writes of storage words: edge list → CSR (counting sort) `5m + 2n + 2`;
CSR → edge list `3m + n + 1`; edge list → dense `n² + 3m`; dense → edge list `n² + 3k` (`k` the
number of `some` entries); CSR → dense `n² + 3m + n + 1`; dense → CSR `n² + 2k + n + 1`; CSR
validator `2n + m + 2` comparisons. The exact constants are those of the Lean counting
functions; if they differ from these, the Lean value is recorded and the prediction is
reported as refuted on that constant, not adjusted. Break-even predictions: the weighted dense
matrix uses fewer words than the weighted CSR exactly when `n² < n + 1 + 2m`, i.e. density
`m / n²` above about `1/2`; the bit-packed Boolean matrix uses fewer words than the unweighted
CSR when `m > ⌈n² / 32⌉ - n - 1`, i.e. density above about `1/32`. These follow from the table
and are proven as inequalities of the closed forms.

## 7. Timing (optional, measurement only, rule fixed now)

If time allows, `bench.rs` (`rustc -O`, x86_64 Linux, this machine, recorded with the CPU and the
compiler) measures, for `n = 1024` and densities `1/1024`, `1/64`, `1/16`, `1/2`, the time to
visit every neighbour of every vertex in the CSR and in the dense matrix: 11 runs, the median
recorded. Prediction: the CSR is faster at density `≤ 1/16`; at density `1/2` the dense matrix is
faster or within a factor `1.2` of the CSR. A median outside this is recorded as refuted, with the
values. The measurement is not a performance claim and does not enter any claim of section 5.

## 8. Vectors

Generated by the Lean generator; counts printed by it and verified against the manifest.

- **Exhaustive.** Every edge list with `n ≤ 2`, at most 3 edges and weights in `{0, 1}`, in every
  order (1 for `n = 0`, 15 for `n = 1`, 585 for `n = 2`: 601 lists), including repeated edges with
  equal and with different weights and self-loops.
- **Families.** Edge lists from graph-generators' unconstrained generator for `n` up to 64 and
  `m` up to 256 (200 seeds), weights drawn below 16 from the same choice sequence; complete
  graphs, stars both ways, a path of 64 vertices, empty edge sets, `n = 0`.
- **Malformed.** graph-generators' `malformed` kinds 2–4 (50 each); CSR mutants of valid CSRs, 50
  of each kind: `rowPtr` of the wrong size, `rowPtr[0] ≠ 0`, a decreasing offset, `rowPtr[n] ≠ m`,
  a column `≥ n`, `val` of the wrong size; dense matrices of size `n * n ± 1`. The mutators are
  proven to produce invalid storage; every vector is rejected by Lean, Rust and Python.
- **IR shapes for H7, H8, H12.** `(n, m) ∈ {(4, 8), (16, 64), (32, 128)}`, with the valid CSRs and
  the CSR mutants of those shapes.

## 9. Negative controls (expected outcomes)

Kernel-decided (`decide` or `rfl`, no `native_decide`), each a theorem in `Axioms.lean`:

1. **Non-monotone offsets.** `n = 2`, `rowPtr = [0, 2, 1]`, `col = [0]`: `csrValidB = false`,
   `toEdgeList? = none`.
2. **Last offset not `m`.** `n = 2`, `rowPtr = [0, 1, 1]`, `col = [0, 1]`: rejected; the `getD`
   reader (Rule A: `csrEntries`; Rule B: the unchecked reader defined here) silently drops `(·, 1)`.
3. **Out-of-range neighbour.** `n = 2`, `rowPtr = [0, 1, 1]`, `col = [2]`: rejected.
4. **First offset not `0`.** `n = 2`, `rowPtr = [1, 1, 2]`, `col = [0, 1]`: rejected.
5. **Offsets of the wrong length.** `n = 2`, `rowPtr = [0, 1]`, `col = [0]`: rejected.
6. **Duplicates lost under combine-with-min.** `n = 2`, `es = [(0, 1, 5), (0, 1, 3)]`: edge list →
   dense → edge list is `[(0, 1, 3)]`, which is not a permutation of `es`; `noDupPairsB es = false`.
7. **Malformed dense dimension.** `n = 2` with 3 entries: `denseValidB = false`; with 4, `true`.
8. **Out-of-range edge.** `n = 2`, `es = [(0, 2, 1)]`: rejected; `toCsr?` returns `none`.
9. **Non-canonical CSR round trip.** `n = 2`, `rowPtr = [0, 2, 2]`, `col = [1, 0]` (valid):
   CSR → dense → CSR gives `col = [0, 1]`, not the input.
10. **Unsorted edge list round trip.** `es = [(1, 0, 0), (0, 1, 0)]`, `n = 2`: edge list → CSR →
   edge list is `[(0, 1, 0), (1, 0, 0)] ≠ es` (a permutation).

Mutation and teeth controls, expected to be detected on the vectors (count > 0, recorded):

11. A Rust validator without the monotonicity test accepts some CSR mutant.
12. A Rust validator without the `rowPtr[n] = m` test accepts some CSR mutant.
13. The IR validator of H7 with the column comparison replaced by `≤ n` accepts the mutant with
   column `n` (shown by evaluating `IndexedProgram.run` in Lean).
14. Oracle teeth: the vector file with one result flipped fails the Python comparison.
15. Tested-claims teeth: the manifest with one count changed fails `scripts/tested-claims.py verify`.

## 10. What kind of evidence each claim is

- **Model proofs:** H1, H2, H4, H5, H6, the negative controls 1–10 and the cost theorems of H12
  (Lean theorems about the Lean definitions; axioms `propext`, `Classical.choice`, `Quot.sound`).
- **Representation refinement:** H3, H4 and H6 relate each storage to the multigraph or the
  simple-graph abstraction; H7 relates the IR program to `csrValidB` (proven) and, through the
  existing lowering theorems, the emitted Rust and WGSL to the IR, within the scope those
  theorems state (printer faithfulness assumed, as in `Evidentc/Target/Cost.lean`).
- **Numerical errors:** none in scope. Weights are exact (`Nat` in Lean, `u32` in Rust, compared
  and copied, never added); the unsupported ranges of section 4 are rejected, not rounded.
- **Target observations:** H8, H10, H12 (IR counts), rustc and naga acceptance: tested, on the
  stated vectors, tools and platform.
- **Measured performance:** H13 only.

## 11. Resource limits and stopping rule

- Lean core, evidentc and the experiments of section 3 only; no mathlib, no `sorry`, no
  `native_decide`, no `bv_decide`; every Lean process under 4 GiB of virtual memory
  (`ulimit -v 4194304`). No change to `Evidentc/` or to another experiment.
- The Lean source is expected at about 1200 lines; the cap is 2000. Per hypothesis, the caps are
  about 300 lines for H6, 400 for H7 and 200 for H2.
- At a cap, or if a proof needs a change to `Evidentc/` or mathlib, the work on that statement
  stops: the statement stays as written and is recorded as unknown in proof, or as tested with
  the vectors that cover it. It is never weakened, narrowed or replaced by a statement that fits.
  If the whole package reaches 2000 lines, the remaining hypotheses are recorded as not done.
- If H7 is refuted (the validator cannot be written as a checked `IndexedProgram`), the reason is
  recorded and the hand-written Rust of H10 is the only Rust evidence; nothing in `Evidentc/` is
  changed to make it fit.

## 12. Acceptance criteria

1. H1–H6, H7 (if not stopped) and the cost theorems of H12 are Lean theorems for all inputs,
   listed in `Axioms.lean`, reporting only `propext`, `Classical.choice` and `Quot.sound`.
2. H8, H10, H11 and the IR counts of H12: 0 mismatches on all vectors; counts recorded through
   `tested-claims.txt` with a teeth check.
3. Every control of section 9 is detected as stated.
4. `bash experiments/graph-representations/check.sh`,
   `python3 -I scripts/lint-experiments.py --strict .` and
   `bash experiments/placement-policy/check.sh` pass.

A criterion that is not met is reported as unmet, not relaxed.

## 13. Out of scope

CSC and transposition, hypersparse and bitmap formats, undirected (symmetric) storage, sorting
columns inside CSR rows during construction, other combine operators than `min`, floating-point
weights, parallel or incremental construction, GPU runs, a universal graph IR, public packaging,
and any change to `Evidentc/`, to certifying-bfs, graph-generators, reachability-lfp or
semiring-graph.

## 14. Placement

One unit, `graph-representations/package`, proposed for `model-kernel`. It is not placed. The
reason: the unit solves one problem, the storage of a finite directed graph in four forms with
proven validity, conversions and round trips, and its generated validator. It is not
`test-infrastructure`, because it checks no responsibility of other experiments, and not
`shared-math`, because it does not use mathlib. The unit is added in whatever form the main
branch uses when the pull request is opened: an entry of `governance/units.json`, or its own file
`governance/units/graph-representations/package.json` if the units have been split by then.

## 15. What would refute the hypotheses

- H1–H6: a storage value, edge list or pair on which the property fails, reported with it; a
  round trip of H6 that is exact where predicted only up to order, or the reverse.
- H7, H8: a part of the validator or builder that the IR cannot express or the check rejects.
- H10, H11: one vector on which two implementations disagree.
- H12: a counting function whose closed form differs from section 6 (the constant is reported).
- H13: a median outside the range of section 7.
