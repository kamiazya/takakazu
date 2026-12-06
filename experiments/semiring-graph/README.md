# semiring-graph

Breadth-first reachability and bounded shortest walks can be computed as powers of an adjacency
matrix: over the Boolean semiring `(or, and)` for reachability, and over min-plus `(min, +)` for
least weights. GraphBLAS and LAGraph build graph algorithms this way, on sparse matrices. This
experiment states that view in Lean (core, evidentc and certifying-bfs, no mathlib). It proves the
semiring laws, with the identity elements and the infinity written out. It proves the matrix-power
identities against walks that are defined without matrices. It proves that a sparse realization
(an entry list and a CSR layout) equals the dense one, and relates two direct traversals
(Bellman-Ford rounds and checked BFS certificates) to the same semantics. A `u32` saturating
realization is kept apart from the exact laws: it is proven equal to the exact one only below a
stated bound, and controls show the failures beyond that bound and with wrap-around. The
operation counts are proven as closed forms. Hand-written Rust code is tested against the Lean
rows and an independent Python oracle, and was timed once on one machine.

It answers issue #233, "Investigate verified semiring-based graph computation". The question, the
hypotheses, the controls, the vectors, the cost model, the predictions and the stopping rule were
fixed before the implementation in [PREREGISTRATION.md](PREREGISTRATION.md), which is not changed
afterwards. The deviations are listed below.

## Definitions

- **Semirings** (`SemiringGraph/Semiring.lean`). `SR α` holds `add`, `mul`, `zero` and `one`. It is
  a structure, not a class, because `UInt32` carries two of them (saturating and wrapping).
  `SR.Lawful` lists the ten laws. `boolSR` is `(Bool, ||, &&, false, true)`. `minPlus` is defined
  on `MinPlus` (`fin w | inf`) with `zero = inf` and `one = fin 0`. `sat32` is defined on `UInt32`,
  with `satMax = 2^32 - 1` as infinity, `zero = satMax`, `one = 0` and the saturating sum
  `min(a + b, 2^32 - 1)` as the multiplication. Lean 4.19 core has no semiring class, no `WithTop`,
  no `ENat` and no saturating `UInt32` sum. Those were searched for first, and the search is
  recorded in the module.
- **Matrices** (`Matrix.lean`). A matrix is `Nat → Nat → α`, and the dimension `n` is an argument.
  The definitions are `sumR`, `mmul`, `vmul`, `ident`, `unit`, `mpow` (`k` products from `ident`),
  `viter`, and `atMost S n A k = mpow (ident ⊕ A) k`.
- **Graphs and walks** (`Graph.lean`). The unweighted `Graph` and `Path g s v d` are those of
  certifying-bfs, reused. A `WGraph` has edges `(u, v, w)` with natural weights; repeated edges and
  self-loops are allowed. `WWalk g s v k w` is defined like `Path`. `toDense S es` adds the values
  of the entries at each position. `wAdj` is the min-plus adjacency. `Least P x` says that `x` is
  the least `w` with `P w`, and `inf` when there is none.
- **Sparse realizations** (`Sparse.lean`). `vmulCoo` pushes `y v := y v ⊕ x u ⊗ a` entry by
  entry. `buildCsr` and `vmulCsr` do the same over a CSR layout.
- **Traversals** (`Traversal.lean`). `bfJacobi` runs Bellman-Ford rounds that read only the
  previous labels. `bfInPlace` is the usual in-place loop, and nothing is proven about it.
  `CertifyingBfs.bfs` is the unproven search, and `CertifyingBfs.check` is the proven checker.

## Theorems

All of them hold for every value of their parameters. `Axioms.lean` lists 60 theorems, and each
depends on `propext`, `Classical.choice` and `Quot.sound` only.

| Hypothesis | Theorems | Statement |
|---|---|---|
| H1 laws | `boolSR_lawful`, `minPlus_lawful`, `sat32_lawful`, `*_idem`, `clamp_hom`, `supp_hom`, `decode_clamp_iff` | Boolean, min-plus and `u32` saturating min-plus are semirings with idempotent addition. `clamp` (`inf ↦ 2^32 - 1`, `fin w ↦ min w (2^32 - 1)`) is a homomorphism onto `sat32`, and `supp` (`inf ↦ false`) is one onto `boolSR`. |
| H2 dense | `ident_mul`, `mul_ident`, `mmul_assoc`, `mpow_add`, `viter_unit`, `atMost_eq_sum`, `hom_mpow`, `hom_atMost` | `ident` is a left and right identity of the product on indices below `n`. The product is associative and the powers add up. `k` vector steps give a row of `A^k`. With idempotent addition, `(ident ⊕ A)^k = ⊕_{d ≤ k} A^d`. Homomorphisms commute with the powers. |
| H3 Boolean | `bool_exact`, `bool_atMost` | If every edge has both ends below `n`: `(A^k) s v = true ↔ Path g s v k`, with `k = 0` the identity; and for `v < n`, the at-most entry is true exactly when there is a walk of `d ≤ k` edges. |
| H4 min-plus | `minPlus_exact`, `minPlus_atMost`, `Least.eq_inf_iff`, `Least.eq_fin_iff`, `supp_wAdj` | The entry is `inf` exactly when there is no walk of `k` (at most `k`) edges, and `fin w` exactly when there is one of weight `w` and none lighter. |
| H5 sparse | `vmulCoo_eq`, `vmulCsr_eq`, `csrEntries_buildCsr` | For every lawful semiring and entries whose rows are below `n`: entry list = dense, and CSR = entry list, on every index. |
| H6 traversals | `bfJacobi_eq`, `bfJacobi_least`, `bfs_atMost` | If every edge has both ends below `n` (`EdgesIn`), `k` Jacobi rounds give the at-most-`k` min-plus row (for `v < n`). For an accepted BFS certificate, the at-most-`k` Boolean entry of `v` is true exactly when `dist[v] ≤ k`. |
| H7 precision | `sat_exact`, `sat_atMost`, `sat_decode_iff`, `sat_decode_of_bound` | The `sat32` powers are the clamped exact powers. An entry decodes exactly when the exact value is `inf` or below `2^32 - 1`. If every edge has both ends below `n` (`EdgesIn`), with weights `≤ c` and `k * c < 2^32 - 1`, every at-most-`k` entry of `v < n` decodes exactly. |
| H8 stabilization | `pigeon`, `short_walk`, `minPlus_stable`, `bool_stable` | If every edge has both ends below `n` (`EdgesIn`), for `s, v < n` and `k ≥ n - 1`, the at-most-`k` entry equals the at-most-`(n - 1)` entry, in min-plus and, through `supp`, in Boolean. |
| H10 counts | `dotC_eq`, `vmulC_eq`, `kstepC_eq`, `mmulC_eq`, `mpowC_eq`, `vmulCoo_count`, `vmulCsr_count`, `bfJacobiC_eq`, `prediction_counts` | The counted realizations return the same values, and count: dense `vmul` `n²` additions and `n²` multiplications, `mmul` `n³`, `k` dense vector steps `k n²`, `k` dense products `k n³`, the entry-list and CSR products `m`, `k` Jacobi rounds `k m`. For `n = 2^10` and `m = 2^12`: `(n - 1) n² = 1072693248` against `(n - 1) m = 4190208`. |

H9, the relation to reachability-lfp, is not attempted; see the section on that relation below.

## Negative controls

They are in `SemiringGraph/Controls.lean`, decided by the kernel (`decide +kernel`) on the stated
instances:

| # | Theorem | What it shows |
|---|---|---|
| 1 | `wrap_breaks`, `wrap_not_lawful` | With the wrapping sum, `satMax ⊗ 1 = 0`. One product on the single edge `(2, 1, 1)` gives the unreachable vertex `1` the word `0`. `sat32` gives `satMax` and `minPlus` gives `inf`. |
| 2 | `saturation_beyond_bound` | On the path `0 → 1 → 2` with weights `2^31`, the exact two-edge distance is `fin 2^32`. `sat32` gives `satMax`, which decodes to `inf`, so the bound of H7 is needed. |
| 3 | `xor_loses_reachability`, `diamond_path` | `xorSR` is lawful (`xorSR_lawful`), but on the diamond its two walks of two edges cancel, so H3 depends on the choice of addition. |
| 4 | `bad_zero`, `bad_zero_no_walk` | With the zero `fin 0`, a pair without walks gets the distance `0`. |
| 5 | `out_of_range_edge` | `Path g 0 1 2` goes through vertex `5 ≥ n`, but the matrix entry is `false`, so H3 needs `EdgesIn`. |
| 6 | `inPlace_not_edge_bound` | One in-place round gives vertex `2` the value `fin 2`, while one Jacobi round and the at-most-1 row give `inf`. |
| 7 | `repeated_dropped` | Keeping only the first of two repeated edges gives `fin 5` instead of `fin 2`, and does not change the Boolean entry. |

The tests have teeth as well. A copy of the vectors with one finite entry changed, and one with an
`inf` made `0`, each fail the Python oracle with exactly one mismatched field. The manifest with
one count changed and with one time changed each fail `scripts/tested-claims.py`. Three Rust
variants, each with one fault, differ from the Lean rows on 13462 (`csr-rowptr-shift`, rows read
one position late), 7567 (`sat-no-overflow-test`) and 526 (`jacobi-in-place`) of the 19942 cases.

## Vectors and oracle

`lake exe generate out out` writes 19942 cases, one line per graph, source and `k`:

| Family | Cases |
|---|---|
| every edge set on `n = 1, 2, 3` (weight 1), every source, `k = 0..4` | 7850 |
| `n = 2`, each pair absent or of weight 0, 1 or 3 (256 graphs), sources 0 and 1, `k = 0..4` | 2560 |
| the same with one edge repeated with its weight plus 2 | 7680 |
| 12 named families (paths, cycles, complete, stars, two components, a zero-weight cycle, repeated edges, an isolated source, weights `2^31` and `2^32 - 2`), `k ∈ {0, 1, 2, n - 1, n, n + 3}` | 70 |
| 300 pseudo-random graphs, `n` in `1..64`, `m` in `0..4n`, weights `0..1000` | 1782 |

Each case holds every Lean row: the dense exact and at-most rows, the entry-list, CSR, Jacobi and
in-place rows, the two Boolean rows, the BFS labels and the checker's verdict, and the `sat32` and
`wrap32` rows. The generator evaluates the Lean definitions with each vector stored in an array
between steps (`memoV`, `memoM` in `Main.lean`). Without the arrays they would be evaluated again
at every read. The arrays return the definition's value at every index below `n`. This is argued,
not proven.

`check_vectors.py` is written from the pre-registration, not from the Lean code. For every case it
computes:

- the least walk weights, by the recurrence over the number of edges;
- for the 18168 cases with `n ≤ 4` and `k ≤ 4`, the same weights by enumerating every walk, which
  must agree with the recurrence;
- the Boolean rows, from sets of vertices;
- the BFS labels, from a queue;
- the in-place loop;
- the `u32` rows, from explicit masks;
- the operation counts of section 10, from the formulas, compared with the `counts` field that
  the generator takes from the counted realizations (deviation 9).

Results (tested):

- Every field of every case agrees: 0 mismatched.
- 10 of the 104592 `sat32` entries decode to a value other than the exact one: the `2^31` and
  `2^32 - 2` families, beyond the bound of H7.
- 58554 `wrap32` entries do so.
- At `k = n - 1`, the in-place row equals the at-most row on all 3930 cases.
- The hand-written Rust code (`semiring_graph.rs`, with a counting-sort CSR) agrees on all 19942
  cases, together with the BFS and checker of `certifying-bfs/bfs_cert.rs`.

## Costs and timing

The static counts of H10 are statements about the model: one unit per semiring operation, with no
memory traffic and no branches. The timing (H12) was run once by hand with `measure.sh`, on this
machine only. The machine was a shared container, not dedicated: Intel(R) Xeon(R) Processor, 4
logical CPUs, Linux 6.18.44, rustc 1.97.1 with `-C opt-level=3`, 2026-12-06. The graph was one
pseudo-random graph with `n = 1024`, `m = 4096`, weights `0..1000`, source 0 and `k = 1023`. Each
realization had one warm-up and 31 timed runs, interleaved. All results were compared before
timing. The table gives milliseconds per run (`records/timing.json`, raw in
`records/timing-raw.json`):

| Realization | min | median | max |
|---|---|---|---|
| Boolean BFS (`bfs_arrays`) | 0.041 | 0.046 | 0.084 |
| Boolean CSR at-most-`k` | 2.503 | 2.605 | 4.505 |
| Boolean dense at-most-`k` | 167.348 | 168.593 | 243.408 |
| min-plus CSR Jacobi rounds | 5.264 | 5.328 | 5.815 |
| min-plus dense at-most-`k` | 1673.872 | 6133.438 | 8223.919 |

The pre-registered rule is applied literally. Two realizations are "separated" when their
`[min, max]` ranges do not overlap.

- **T1** (BFS faster than CSR, and CSR faster than dense, each separated): **supported**.
- **T2** (min-plus CSR faster than dense, separated): **supported**.
- **T3** (ratio of the medians, dense over CSR min-plus, between 64 and 1024): **refuted**. The
  ratio is 1151.2. The dense min-plus times vary by a factor of about 5 within the run. The static
  ratio `n² / m = 256` therefore underestimates the measured ratio on this machine. The cost model
  is not changed after the measurement.

These results say nothing about other machines, compilers or targets.

## Relation to reachability-lfp (Rule B)

The timeline, as facts:

- The pre-registration was committed as 980524a at 2026-12-06 09:17:14 UTC.
- The implementation was started right after that, at about 09:17 UTC. At that time pull request
  #435 (experiments/reachability-lfp) was open and not merged; its state had been checked through
  the GitHub API at about 09:11 UTC. So Rule B of the pre-registration (section 4) was chosen.
- #435 was merged into main as 9a73bc7 at 2026-12-06 09:35:47 UTC, after the pre-registration
  and before the implementation commit 8573f4a (10:53:46 UTC).
- The time at which the first `.lean` file was written cannot be verified from git. The file
  system of the working machine, which is not part of the repository, shows: `lakefile.toml`,
  `lean-toolchain` and `lake-manifest.json` created at 09:23:03 UTC, without a dependency on
  reachability-lfp; `SemiringGraph/Semiring.lean` created at 09:34:19 UTC and
  `SemiringGraph/Matrix.lean` at 09:34:54 UTC, before the merge at 09:35:47 UTC. These are
  file-system times, not verifiable from the repository.

Under Rule B:

- reachability-lfp is not a dependency;
- its `F`, `iter` and `lfp` are not restated here;
- the proposition P-LFP is **unknown, not attempted**. It says that the at-most-`k` Boolean vector
  is the `(k + 1)`-th iterate of that experiment, and the at-most-`(n - 1)` vector its least fixed
  point.

The Boolean stabilization is obtained from the min-plus one through `supp` (`bool_stable`). #435
was merged as 9a73bc7. As the pre-registration requires, the rule is not changed, and P-LFP is
left to a separate pull request, whose pre-registration is commit 2f70501 (branch semiring-lfp).

## Stopping rule

The line counts are whole modules, counted with `wc -l`. No cap was reached, and no statement was
weakened.

| Part | Lines | Guide | Cap |
|---|---|---|---|
| H1 `Semiring.lean` | 245 | 200 | |
| H2 `Matrix.lean` | 224 | 250 | |
| H3, H4 `Graph.lean` | 308 | 250 | |
| H1 to H4 together | 777 | | 1200 |
| H5 `Sparse.lean` (the CSR part: 161) | 248 | 200 (CSR 120) | CSR 300 |
| H6 `Traversal.lean` | 80 | 100 | |
| H7 `Precision.lean` | 66 | 120 | |
| H8 `Stable.lean` | 156 | 250 | 350 |
| H9 | 0 (not attempted, Rule B) | 80 | 200 |
| H10 `Cost.lean` | 203 | 100 | |
| Controls `Controls.lean` | 107 | 120 | |
| Package (with `Main.lean` 511, `Axioms.lean` 70, root 9) | 2227 | | 2500 |

## Claims

The claims of `out/manifest.json` and their statuses:

| Status | Claims |
|---|---|
| proven | `semiring_laws`, `dense_semantics`, `bool_reachability`, `minplus_walks`, `sparse_equals_dense`, `traversals`, `finite_precision`, `stabilization`, `static_costs`, `negative_controls` |
| tested | `lean_vectors`, `python_oracle`, `rust_agrees`, `rust_mutants`, `timing_t1`, `timing_t2` (one machine) |
| refuted | `timing_t3` |
| assumed | `rust_compiler_assumed` (rustc compiles the Rust as written) |
| unknown | `lfp_relation` (P-LFP, Rule B), `rust_all_inputs`, `generated_code` |

A test is a statement about the listed vectors, or about one run on one machine. It is not a
guarantee for other inputs.

## Deviations from the pre-registration

1. **`buildCsr` is defined by its result.** It takes the rows in order and keeps the order within
   a row. The pre-registration said "by counting sort". The proof is about this definition. The
   counting sort is the Rust one, and it is tested on the vectors. A Lean counting-sort loop with a
   proof was not written.
2. **The Rust mutant "the `inf` test removed from the saturating sum" became
   `sat-no-overflow-test`.** The saturating sum has no separate `inf` test, because `2^32 - 1` is
   absorbed by the overflow test. Removing that test makes the sum wrap.
3. **The BFS visit counts of H11 ("visits ≤ n + m") were not tested.** The BFS of certifying-bfs
   (Lean `bfs` and Rust `bfs_arrays`) is reused unchanged and has no counter. Adding one would mean
   changing that experiment or writing another BFS. This part of H11 is not done, and it is not
   replaced by a weaker check.
4. **What is timed.** The pre-registration compared the "CSR `k`-step" with the "dense `k`-step"
   without saying which row. The timing uses the at-most-`k` row (`ident ⊕ A`) for both Boolean
   realizations, and the Jacobi rounds for min-plus CSR. The representations are built before
   timing. The CSR Boolean product and the CSR Jacobi rounds skip rows whose label is `false` or
   `inf`. Both are in `semiring_graph.rs`, and both are compared with the `batmost` and `jacobi`
   rows on all vectors.
5. **The record format.** The one recorded run was made with a first version of `measure.sh` that
   wrote a nested JSON object, kept as `records/timing-raw.json`.
   `scripts/tested-claims.py` reads flat string records. The present `measure.sh --convert` turns
   that raw object into `records/timing.json`, and applies the decision rule in code. The
   measurement was not repeated, so that the recorded run is the first and only one. The raw
   object holds the minimum, median, maximum and interquartile range per realization only:
   `bench.rs` printed only these summaries, and the 31 individual times of each realization were
   not written anywhere, so they cannot be added without a new run, which was not made.
6. **The generator writes its three files in one pass** (`generate out DIR`), because each pass
   takes about three minutes. `vectors`, `stats` and `manifest` are still available separately.
7. **`vmulCoo` has no dimension argument.** It needs none, and the dimension enters `vmulCoo_eq`
   through the hypothesis on the entries.
8. **Statements stronger than registered.** `bool_exact` holds without `s < n` and `v < n`. H4 is
   stated with `Least`, and its two "exactly when" forms are the corollaries `Least.eq_inf_iff` and
   `Least.eq_fin_iff`.

9. **The counts of section 10 in the oracle are checked in part.** Section 8 says that the oracle
   computes the counts of section 10 from the formulas. It does, and compares them with the counts
   that the generator obtains from the counted realizations of `Cost.lean` (field `counts`). One
   entry-list product, one CSR product and `k` Jacobi rounds are compared on all 19942 cases. The
   dense `k`-step and matrix-power counts are reported and compared only on the 18168 cases with
   `n ≤ 4` and `k ≤ 4`, because the counted dense realizations hold their vectors in lists, which
   makes them too slow for `n = 64` in the generator. For every `n` and `k` these counts are proven
   (`kstepC_eq`, `mpowC_eq`); the restriction is on the test only.
10. **`buildCsr` is not counted.** Section 10 says "`buildCsr` is counted and reported, without a
    prediction". `buildCsr` is defined by its result (deviation 1), with one filter of the entry
    list per row. A count of that definition would count the specification, not the counting
    sort that the Rust code runs, so it would not report the cost of building the layout. The
    Rust counting sort is not instrumented either. The count was not made, and nothing is claimed
    about the cost of building the CSR layout.

## Not checked

- The generator's arrays and the closures it uses are argued to return the Lean definitions'
  values, not proven to.
- The Rust code is tested on the vectors only (`rust_all_inputs` is unknown).
- No code is generated through the evidentc IR, and nothing runs on a GPU.
- The timing is one run on one shared machine.
- P-LFP is not attempted.

## Running

```sh
bash experiments/semiring-graph/check.sh
```

It needs Lean (through `elan`), Python 3 and rustc (CI's `rust-toolchain`, rustc 1.97.1; run
with `RUSTUP_TOOLCHAIN=1.97.1`). The generator takes about three minutes. The times are measured
by hand:

```sh
bash experiments/semiring-graph/measure.sh   # writes records/timing-raw.json and records/timing.json
```

After a new measurement, update `timing` in `Main.lean`.
