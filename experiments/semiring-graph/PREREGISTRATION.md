# semiring-graph: pre-registration of graph computation over semirings

This document was written before any definition, proof, code, vector or measurement of the
experiment. It fixes the question, the scope, the definitions, the hypotheses, the claims with
their intended status, the negative controls, the oracle, the vectors, the cost model, the
measurement protocol, the resource limits and the stopping rule, so that the results in
`README.md` can be read against it. It is not updated as the experiment changes; a later
deviation is recorded in `README.md` with its reason.

It answers issue #233 ("Investigate verified semiring-based graph computation"). GraphBLAS and
LAGraph are named there as the reference design (graph algorithms as sparse matrix-vector
products over a chosen semiring); they are cited by name only, and nothing of them is used.

## 1. Question

Breadth-first reachability and bounded shortest walks are, in the GraphBLAS view, powers of an
adjacency matrix over the Boolean semiring `(or, and)` and over the min-plus semiring
`(min, +)`. Can that view be stated in Lean (core and evidentc, no mathlib) so that:

- the semiring laws, with explicit identity elements and an explicit infinity, are proven;
- the matrix-power identities are proven against walks defined independently of any matrix:
  Boolean reachability by a walk of exactly `k` (and of at most `k`) edges, and the least weight
  of such walks in min-plus;
- a sparse realization (an edge list and a CSR layout) is proven equal to the dense semantics,
  and direct traversals (BFS and Bellman-Ford rounds) are related to the same semantics;
- the exact algebraic laws are kept apart from a fixed-width realization (`u32` saturating
  min-plus), whose agreement with the exact one is proven only under a stated bound, and whose
  failure beyond it, and the failure of wrap-around arithmetic, are shown by controls;
- the costs of the realizations are given by static operation counts, proven as closed forms,
  and, separately and optionally, by a timing on one machine?

## 2. What exists, searched before writing this document

- **Lean v4.19.0 core** (`Init`, `Std`): no semiring class (only `Std.Associative`,
  `Std.Commutative`, `Std.IdempotentOp`, `Std.LawfulIdentity` for one operation), no `WithTop`,
  no `ENat`, no matrix type, no saturating `UInt32` addition. mathlib has `Semiring`, `WithTop`,
  `Matrix`, `Tropical`; it is not used (principle 7 of `docs/placement-policy.md`, and the build
  cost).
- **`experiments/certifying-bfs`** (merged): `Graph` (`n` and a list of edges, repeated edges
  and self-loops allowed), `Path g s v d` (a walk of `d` edges from `s` to `v`), `Reachable`,
  the checker `check`, `distAt`, the unproven producer `bfs`, the soundness theorems
  (`check_dist_iff`, `check_shortest`, `check_reachable_iff`), and the Rust `bfs_arrays` in
  `bfs_cert.rs`. These are reused, not redefined (section 3).
- **`experiments/graph-generators`** (merged): its own `Graph`, `Walk`, and generators of
  unweighted families. Not a dependency: it has no weights, and its `Walk` has no length index
  used here. Its families inform the vector families of section 9.
- **`experiments/reachability-lfp`** (open pull request #435, head `ee4ca66`, not merged when
  this was written): a graph as a Boolean relation `E`, `VSet`, the operator `F`, `iter`, `lfp`,
  `iter_iff` (the `k`-th iterate is the set reached by fewer than `k` edges), `iter_of_le` and
  `lfp_iff_reachable`. Its use is conditional (section 4).
- **`experiments/monoid-scan`**: lawful operations through the core classes above, one operation
  at a time. **`experiments/shape-indexed-matmul`**: matrices over `BitVec 32` with the ring
  product modulo `2^32`, no semiring parameter. **`experiments/overflow-policy`**: the `u32`
  saturating sum as an IR expression (`select(s < x, 0xFFFFFFFF, s)`) with its proof. None
  defines a semiring with two operations, an infinity, or a graph semantics over one.
- No experiment defines weighted graphs, weighted walks, min-plus, CSR, or Bellman-Ford.

## 3. Scope and definitions

- **Package.** `experiments/semiring-graph`, Lean v4.19.0, no mathlib. Lake path dependencies:
  the evidentc root (manifests) and `experiments/certifying-bfs` (precedent: `ntt-convolution`
  requires `modular-arithmetic`), plus `experiments/reachability-lfp` only under rule A of
  section 4. Nothing outside `experiments/semiring-graph` changes, except one unit appended to
  `governance/units.json` in the implementation pull request (section 13).
- **Semiring.** `SR α`: a structure (not a class, so that one carrier can carry several
  realizations) with `add`, `mul`, `zero`, `one`. `SR.Lawful S`: `add` associative and
  commutative with identity `zero`; `mul` associative with two-sided identity `one`; `zero`
  annihilates on both sides; `mul` distributes over `add` on both sides. `SR.Idem S`: `add`
  idempotent. A homomorphism `h : α → β` of semirings preserves the four operations.
- **Instances.**
  - `boolSR`: `(Bool, ||, &&, false, true)`.
  - `MinPlus`: an inductive defined here, `fin (w : Nat) | inf`. `minPlus`: `add` is the
    minimum (`inf` the greatest), `mul` the sum with `inf` absorbing, `zero = inf`,
    `one = fin 0`.
  - `sat32`: on `UInt32`, `M = 0xFFFFFFFF` read as infinity; `add` is `min`, `mul` the
    saturating sum `min(a + b, M)`, `zero = M`, `one = 0`.
  - Controls only: `wrap32` (as `sat32` with the wrapping sum), `xorSR` (`(Bool, xor, &&)`), and
    `minPlusBadZero` (as `minPlus` with `zero = fin 0`).
- **Matrices and vectors.** `Mat α := Nat → Nat → α`, `Vec α := Nat → α`, with the dimension `n`
  an explicit argument; equality is pointwise on indices below `n`. `sumR S n f` is the left
  fold of `S.add` over `List.range n` from `S.zero`. `mmul S n A B i j = sumR S n (A i · ⊗ B · j)`,
  `vmul S n x A j = sumR S n (x · ⊗ A · j)`, `ident S` (one on the diagonal, zero elsewhere),
  `mpow S n A k` (`k` products from `ident`), `unit S s` (the row of `ident` at `s`).
- **Adjacency.** For a `CertifyingBfs.Graph g`, `boolAdj g u v = decide ((u, v) ∈ g.edges)`.
  A weighted graph `WGraph`: `n` and a list of edges `(u, v, w)` with `w : Nat`, repeated edges
  and self-loops allowed. `wAdj g u v` is the `minPlus` sum (the minimum) of `fin w` over the
  edges `(u, v, w)` of the list, `inf` if there is none. `EdgesIn g`: every endpoint below `n`.
- **Weighted walks.** `WWalk g s v k w`, defined like `CertifyingBfs.Path`: the empty walk
  `WWalk g s s 0 0`; a walk to `u` followed by an edge `(u, v, c)` of the list gives
  `WWalk g s v (k + 1) (w + c)`. It mentions no matrix.
- **Exact and bounded.** "Exactly `k` edges" is `mpow` of the adjacency; "at most `k` edges" is
  `mpow` of `ident ⊕ adjacency` (entrywise `add`).
- **Sparse realizations.** `vmulCoo S n x es`: for each entry `(u, v, a)` of a list, in order,
  `y v := y v ⊕ (x u ⊗ a)` from `y = zero`. `Csr α`: arrays `rowPtr` (`n + 1` entries), `col`,
  `val`; `buildCsr n es` by counting sort on `u`, stable; `vmulCsr`, the same push by rows.
  `toDense es` is the dense matrix whose entry `(u, v)` is the `add` of the values of the entries
  `(u, v, ·)`. Both adjacencies above are `toDense` of an entry list built from the edges.
- **Direct traversals.** Boolean: `CertifyingBfs.bfs` (an unproven producer) whose certificate
  is accepted by `CertifyingBfs.check`. Min-plus: `bfJacobi g s k`, `k` rounds of
  `d' v = d v ⊕ ⊕_{(u, v, w)} d u ⊗ fin w`, every round reading only the previous `d`; and
  `bfInPlace g s k`, the same rounds updating `d` in place in edge-list order (the usual
  Bellman-Ford loop), defined for the controls and the tests only.
- **Supported inputs.** Weights are natural numbers (no negative weights, so no negative cycle).
  For `sat32`, every weight is at most `M - 1`; a larger weight is refused by the encoder, not
  truncated. The vertex count is unbounded in Lean; the Rust functions take `n < 2^32` and
  `m < 2^32`.

## 4. Dependence on reachability-lfp (open pull request #435)

The proposition **P-LFP**: for a `CertifyingBfs.Graph g` with `EdgesIn g`, `s < n`, every `k`
and `v`, the entry `v` of the at-most-`k` Boolean vector from `unit s` equals
`ReachabilityLfp.iter g' (single s) (k + 1) v`, where `g'` is `⟨g.n, fun u v => decide ((u, v)
∈ g.edges)⟩`; and so, for `n ≥ 1`, the at-most-`(n - 1)` vector is `ReachabilityLfp.lfp g'
(single s)`. That is, the least fixed point of that experiment is a special case of the Boolean
semiring closure.

The rule, decided now. "Implementation starts" means the moment the first `.lean` file of
`experiments/semiring-graph` is written; at that moment it is checked whether
`experiments/reachability-lfp` is on `main`.

- **Rule A, merged.** The lakefile requires `../reachability-lfp`. P-LFP is a hypothesis to be
  proven (H9) against the merged definitions, not against head `ee4ca66`; a difference between
  the two is recorded. The Boolean stabilization (`k ≥ n - 1` changes nothing) is then taken
  from `iter_of_le` through P-LFP, not proven again.
- **Rule B, not merged.** No dependency, and no local restatement of `F`, `iter` or `lfp` (that
  would be a parallel copy, which `common.composition` counts against). P-LFP is recorded as
  **unknown, not attempted** in `README.md`. The Boolean stabilization is then obtained from the
  min-plus one (H8) through the support homomorphism (H1), or left unknown with H8.
- If #435 is merged after implementation starts, the rule chosen at the start is kept; P-LFP is
  added by a later, separate pull request, and that is recorded.

## 5. Hypotheses

Proven hypotheses, for every value of their parameters:

- **H1 (laws).** `SR.Lawful` and `SR.Idem` hold for `boolSR`, `minPlus` and `sat32`. `minPlus`
  and `boolSR` are commutative. Two homomorphisms: `clamp : MinPlus → UInt32` (`inf ↦ M`,
  `fin w ↦ min w M`) onto `sat32`, and `supp : MinPlus → Bool` (`inf ↦ false`, `fin _ ↦ true`)
  onto `boolSR`. Refuted by one triple of values that breaks a law or a preservation.
- **H2 (dense semantics).** For a lawful `S`: `mmul` is associative, `ident` is its identity,
  `mpow S n A (i + j) = mmul (mpow A i) (mpow A j)`, and `k` iterations of `vmul` from `unit s`
  give the row `s` of `mpow A k`. A homomorphism commutes with `sumR`, `mmul`, `vmul` and `mpow`.
  For a lawful idempotent `S`, `mpow (ident ⊕ A) k` is the `add` of `mpow A d` for
  `d ≤ k`. Refuted by a matrix and indices where the equality fails.
- **H3 (Boolean reachability).** With `EdgesIn g`, `s < n`, `v < n`:
  `mpow boolSR n (boolAdj g) k s v = true ↔ CertifyingBfs.Path g s v k`, and the at-most-`k`
  entry is true iff `∃ d ≤ k, Path g s v d`. `k = 0` gives the identity (`s = v`).
- **H4 (min-plus walks).** With `EdgesIn g`, `s < n`, `v < n`: the exactly-`k` entry is `inf`
  iff no `WWalk g s v k w` exists, and is `fin w` iff `WWalk g s v k w` holds and every walk of
  `k` edges from `s` to `v` weighs at least `w`; the same for at most `k` edges. The `supp` image
  of the min-plus adjacency is the Boolean adjacency of the unweighted graph.
- **H5 (sparse = dense).** For a lawful `S` and entries below `n`:
  `vmulCoo S n x es = vmul S n x (toDense es)` on indices below `n`, and
  `vmulCsr (buildCsr n es) x = vmulCoo S n x es`. The edge order and repeated edges do not matter
  (repeated edges enter `toDense` through `add`).
- **H6 (direct traversals).** `bfJacobi g s k` equals the at-most-`k` min-plus row of `s`
  (it is `d ⊕ vmulCoo d` per round). For the Boolean side: if `CertifyingBfs.check g s c = true`,
  then the at-most-`k` entry `v` is true iff `distAt c v = some d` with `d ≤ k` (a composition
  of H3 with `check_dist_iff` and `check_shortest`); the producer `bfs` stays unproven.
- **H7 (finite precision).** For every `WGraph` with weights at most `M - 1` and every `k`: the
  `sat32` power of `clamp ∘ wAdj g` is `clamp` of the `minPlus` power (from H1 and H2); hence an
  entry decodes to the exact value iff the exact value is `inf` or `fin w` with `w < M`; and if
  every weight is at most `c` and `k * c < M`, every entry of the at-most-`k` power decodes to the
  exact one. Refuted by a graph within the stated bound where they differ.
- **H8 (stabilization).** For `WGraph` with `EdgesIn g` and `n ≥ 1`: for every `k ≥ n - 1`, the
  at-most-`k` min-plus row equals the at-most-`(n - 1)` row (natural weights: a walk with a
  repeated vertex has a cycle of non-negative weight that can be cut). Under the cap of
  section 11; if stopped, tested on the vectors and recorded as tested.
- **H9 (P-LFP)**, only under rule A of section 4.
- **H10 (static costs).** Each realization is also written with an operation counter (the
  result unchanged, proven); the counts of `add` and `mul` are the closed forms of section 10.

Tested and measured hypotheses, not proven:

- **H11 (agreement).** On the vectors of section 9: every Lean realization, the hand-written
  Rust functions and the Python oracle agree on every entry; the certificates of `bfs` are
  accepted; `bfInPlace` with `n - 1` rounds equals the at-most-`(n - 1)` row; the BFS visit
  counts satisfy `visits ≤ n + m`.
- **H12 (timing, optional).** The predictions T1 to T3 of section 10, on this machine only.

## 6. Claims and intended status

| Claim | Intended status | Evidence |
|---|---|---|
| H1 to H7, H10 | proven | Lean theorems in `Axioms.lean`: `propext`, `Classical.choice`, `Quot.sound` only |
| H8 | proven, or tested if stopped | as above, or the vectors |
| H9 (P-LFP) | proven under rule A; unknown under rule B | section 4 |
| Negative controls stated in Lean | proven (`decide +kernel` on stated instances) | section 7 |
| H11 | tested | vectors, oracle, `scripts/tested-claims.py` with a teeth check |
| H12 | measured on this machine, never proven | `records/timing.json` |
| rustc compiles the hand-written Rust as written | assumed | not checked |
| Generated code (evidentc IR) for any realization | unknown, not attempted | section 12 |

A static count is a statement about the model; it is never a claim about time. A test passed on
a finite set of vectors is never written as a guarantee for other inputs.

## 7. Negative controls

Each is one concrete instance whose outcome is decided by the kernel (`decide +kernel`), unless
marked as a test, with the values it evaluates to stated in the theorem.

1. **Wrap-around breaks finite precision.** `wrap32` on `n = 3`, source `0`, the single edge
   `(2, 1, 1)`: one `vmul` from `unit 0` gives entry `1` = `M + 1 mod 2^32 = 0`, a reachable
   vertex at distance `0` where `minPlus` gives `inf`. Also `wrap32` violates `zero` annihilation
   (`M ⊗ 1 = 0`): it is not lawful.
2. **Saturation beyond the bound.** `sat32` on the path `0 → 1 → 2` with both weights `2^31`:
   the exact distance to `2` in two edges is `fin 2^32`, the `sat32` entry is `M`, which decodes
   to `inf` (unreachable). This shows the bound of H7 is needed and tight at that instance.
3. **Non-idempotent addition loses reachability.** `xorSR` on the diamond `0 → 1 → 3`,
   `0 → 2 → 3`, `k = 2`: entry `3` is `false` though `Path g 0 3 2` holds. `xorSR` satisfies the
   laws of `SR.Lawful` (proven), so H3 depends on the choice of `add`, not on the laws alone.
4. **Wrong zero.** `minPlusBadZero` on `n = 2` without edges, the adjacency built by `toDense`
   under it: the exactly-`1` entry `(0, 1)` is `fin 0` (distance `0`) where no walk exists.
5. **Out-of-range edge.** The `CertifyingBfs.Graph` with `n = 3` and edges `(0, 5)`, `(5, 1)`:
   `Path g 0 1 2` holds, but the Boolean exactly-`2` entry `(0, 1)` is `false`. H3 needs
   `EdgesIn`.
6. **In-place relaxation is not an edge bound.** `bfInPlace` on the path `0 → 1 → 2` with edges
   listed in that order and weights `1`: after one round, entry `2` is `fin 2`, while the
   at-most-`1` row (and `bfJacobi` with one round) gives `inf`.
7. **Repeated edges dropped.** A sparse builder that keeps only the first of the repeated edges
   `(0, 1, 5)`, `(0, 1, 2)`: its min-plus entry `(0, 1)` is `fin 5`, the dense one `fin 2`; on
   the Boolean side both are `true` (dropping is harmless there only).
8. **Tests.** The vector file with one entry changed, and one with one `inf` changed to a finite
   value, each fails the Python comparison with that line reported; the manifest with one count
   changed fails `scripts/tested-claims.py verify`; Rust mutants (CSR row pointer shifted by one;
   the `inf` test removed from the saturating sum; Jacobi rounds turned into in-place) each fail
   on at least one vector.

A control shows that one condition or term is used on one instance, not how often it matters.

## 8. The oracle

`check_vectors.py`, Python integers, written from this document and not from the Lean code, run
with `python3 -I`:

- for `n ≤ 4` and `k ≤ 4`: enumeration of every walk of exactly `d` edges (`d ≤ k`) as a sequence
  of edge-list positions, giving reachability and least weights without any matrix or recurrence;
- for every vector: the recurrence `best[d + 1][v] = min over edges (u, v, w) of best[d][u] + w`
  with `None` for infinity, a queue BFS for the Boolean distances, and the `u32` saturating and
  wrapping models with explicit masks (`& 0xFFFFFFFF`);
- the counts of section 10 from the formulas of this document.

The two Python methods are compared with each other where both run.

## 9. Vectors

Generated by the Lean generator from a fixed seed (SplitMix64 written in the generator, as in
certifying-bfs; not a claim), state-labelled, not up to isomorphism:

- exhaustive Boolean: every edge set on `n ≤ 3` (512 at `n = 3`), every source, `k ≤ 4`;
- exhaustive weighted: `n = 2`, each ordered pair absent or of weight `0`, `1` or `3` (256
  graphs), plus every such graph with one repeated edge of another weight, `k ≤ 4`;
- families up to `n = 64`: paths, cycles, complete graphs with self-loops, stars in both
  directions, two components, zero-weight cycles, repeated edges with different weights, an
  isolated source, weights near `2^31` and equal to `M - 1` (saturation);
- 300 pseudo-random graphs, `n` in `1..64`, `m` in `0..4n`, weights in `0..1000`;
- `k` per graph: `0`, `1`, `2`, `n - 1`, `n`, `n + 3`.

The counts per family, and the counts of saturated entries, are recorded in the manifest, not
predicted here.

## 10. Cost model, predictions and measurement

Static counts per call (`n` vertices, `m` entries of the edge list, `k` rounds), proven (H10):

| Realization | `mul` | `add` |
|---|---|---|
| dense `vmul` | `n^2` | `n^2` |
| dense `mmul` | `n^3` | `n^3` |
| `k`-step vector, dense | `k n^2` | `k n^2` |
| `k`-step matrix power, dense (`k` products) | `k n^3` | `k n^3` |
| `vmulCoo`, `vmulCsr` | `m` | `m` |
| `bfJacobi`, `k` rounds | `k m` | `k m` |

`vmulCsr` also reads `n + 1` row pointers; `buildCsr` is counted and reported, without a
prediction. BFS visits are tested only (H11), as the producer is unproven. The model ignores
memory traffic, branches and the cost of each operation; it predicts only the ratios.

Model predictions (decided by the kernel on the closed forms): single-source at-most-`(n - 1)`
reachability with `n = 2^10`, `m = 2^12` costs `(n - 1) n^2 = 1072693248` dense multiplications
against `(n - 1) m = 4190208` sparse ones (ratio `n^2 / m = 256`).

**Timing (optional, H12).** If made: hand-written Rust (`rustc -C opt-level=3`), run once by
hand on this machine (not dedicated; machine label, CPU model, logical CPUs, OS and kernel,
rustc version and date recorded in `records/timing.json`); CI does not time anything. One
pseudo-random graph, `n = 2^10`, `m = 2^12`, weights in `0..1000`, source `0`, `k = n - 1`
rounds. One warm-up, then 31 timed runs interleaved across realizations. Two realizations are
*separated* when the `[min, max]` ranges of their 31 runs do not overlap. Before timing, every
result is compared with the dense one; a mismatch stops the run.

- **T1.** Boolean: BFS (`bfs_arrays` of certifying-bfs, reused if it is callable unchanged,
  else written here) is separated and faster than CSR `k`-step, which is separated and faster
  than dense `k`-step. Supported if both hold; refuted if either pair is separated in the other
  order; otherwise not decided.
- **T2.** Min-plus: CSR `bfJacobi` is separated and faster than dense `k`-step. Same rule.
- **T3.** The ratio of the medians, dense over CSR min-plus, is between `64` and `1024` (within a
  factor 4 of the predicted `256`). Refuted outside it.

A refuted prediction stays refuted; the model is not changed after the run to fit it. These say
nothing about other machines, compilers or targets. If the timing is not made, H12 is recorded as
not done, and nothing is claimed.

## 11. Resource limits and stopping rule

- Every Lean process under 4 GiB of virtual memory; no `native_decide`, `bv_decide` or `sorry`;
  no change to `Evidentc/`, to `experiments/certifying-bfs` or to `experiments/reachability-lfp`.
  Kernel decisions only on instances of at most 4 vertices and 4 rounds, except the closed-form
  arithmetic of section 10.
- Proof-size guide (whole modules, `wc -l`): H1 about 200 lines; H2 about 250; H3 and H4 about
  250; H5 about 200 (CSR 120 of it); H6 about 100; H7 about 120; H8 about 250; H9 about 80; H10
  about 100; controls about 120. About 1650 in all.
- Caps: if H1 to H4 together pass 1200 lines, the work stops; what is proven stays and the rest is
  reported as not proven, not weakened. The CSR part of H5 is stopped at 300 lines (then
  `vmulCsr` is tested against `vmulCoo` and labelled tested). H8 is stopped at 350 lines (then
  tested). H9 is stopped at 200 lines (then unknown). The whole package is stopped at 2500 lines.
- Every stop is recorded in `README.md` with the line count reached.
- The timing is made only after H1 to H6 are proven and the vectors pass. The whole timing run is
  planned under 15 minutes; a configuration that makes it longer is dropped and recorded.

## 12. Out of scope

Negative weights and negative cycles; real or floating-point weights and their rounding (the only
finite precision studied is fixed-width `u32`); other semirings (max-times, max-min, counting
walks) beyond the controls; all-pairs closure algorithms (Floyd-Warshall, repeated squaring) as
realizations; Dijkstra; masks, accumulators and descriptors of GraphBLAS; a universal graph IR;
generated code through evidentc and GPU execution; a proof of `bfs`, `bfInPlace` or the Rust
code; public packaging; any speed claim beyond this machine.

## 13. Placement

One unit, `semiring-graph/package`, will be appended to `governance/units.json` in the
implementation pull request, proposed for `model-kernel`. It is not placed. Reason: it solves one
problem, reachability and bounded least-weight walks as semiring matrix powers, with its sparse,
traversal and fixed-width realizations and their proven relations; it requires a model kernel
(certifying-bfs, proposed for `model-kernel`) and no package imports it. Not `shared-math`: no
mathlib. Not `test-infrastructure`: it checks no responsibility for other experiments. Not
`evidentc-core`: the semiring structure is used by this model only; whether it should become
shared is a later assessment, not a claim here.

## 14. What would refute the hypotheses, and deviations

- H1 to H10: a counterexample, reported as such; the statement is not weakened to fit it.
- H11: a vector on which two realizations, or a realization and the oracle, differ, reported with
  the case.
- H12: the refutation conditions of T1 to T3.
- A control that does not behave as stated is reported with its values.

A criterion that is not met is reported as unmet, not relaxed. Any change to a definition,
hypothesis, vector family, cap or prediction after this document is a deviation, recorded in
`README.md` with its reason; this document is not edited.
