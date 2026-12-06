# semiring-lfp

Two experiments of this repository define single-source reachability in two ways.
`experiments/reachability-lfp` defines it as the least fixed point of a monotone operator `F`,
reached by Kleene iteration (`iter`, `lfp = iter n`). `experiments/semiring-graph` defines it as
the at-most-`k` power of the Boolean adjacency matrix over the semiring `(Bool, ||, &&)`
(`atMost boolSR n (boolAdj g) k`). This experiment proves, against both packages' own definitions
and restating neither, that the first is a special case of the second (P-LFP):

    atMost boolSR g.n (boolAdj g) k s v = ReachabilityLfp.iter g' (single s) (k + 1) v
    atMost boolSR g.n (boolAdj g) (g.n - 1) s v = ReachabilityLfp.lfp g' (single s) v

for every graph `g` of certifying-bfs whose edges have both ends below `n` (`EdgesIn g`), every
`s < g.n`, every `k` and every `v` (`v ≥ n` included), where `g'` is the graph of reachability-lfp
with `n` vertices and the relation `boolAdj g`. It is the proposition that semiring-graph
pre-registered and left unknown.

The question, the statement, the hypotheses, the controls, the tests and the stopping rule were
fixed before the implementation in [PREREGISTRATION.md](PREREGISTRATION.md), which is not changed
afterwards. The deviations are listed below.

## Status

| Claim (manifest id) | Status | Evidence |
|---|---|---|
| H1, walks agree (`lfp_paths`) | proven | `SemiringLfp.path_iff` |
| H2, P-LFP for `v < n` | proven | `SemiringLfp.atMost_eq_iter_lt` |
| H3b, P-LFP for `v ≥ n` | proven | `SemiringLfp.atMost_eq_iter_ge` (with the new lemma `atMost_ge`) |
| P-LFP, every `v` (`plfp`) | proven | `SemiringLfp.atMost_eq_iter` (H2 and H3b) |
| H4, least fixed point (`plfp`) | proven | `SemiringLfp.atMost_eq_lfp`, `SemiringLfp.atMost_eq_lfp_of_le` |
| H5, stabilization re-derived (`stabilization_rederived`) | proven | `SemiringLfp.stable_of_lfp`, and two `example`s that it and `SemiringGraph.bool_stable` prove each other's statement |
| Negative controls (`negative_controls`) | proven | four theorems decided by `decide +kernel` (below) |
| T1, vector agreement (`lean_vectors`, `python_oracle`) | tested | 52376 lines, 0 mismatched (below) |
| Whether `EdgesIn` is needed for `v < n` (`edgesin_below_n`) | unknown, not attempted | |
| Relation to `bfs_atMost` or to reachability-lfp's generated kernels | out of scope | |

`#print axioms` of the 14 theorems of `Axioms.lean`: `propext`, `Classical.choice` and
`Quot.sound` only (checked by `scripts/check-axioms.py`). No `sorry`, `native_decide`,
`bv_decide`, new axiom or mathlib.

A test is a statement about the listed vectors only. It is not a guarantee for other inputs; P-LFP
is proven, so the test adds no evidence for it (section 8 of the pre-registration).

## Definitions and theorems

- `lfpGraph g : ReachabilityLfp.Graph := ⟨g.n, boolAdj g⟩` (`SemiringLfp/Paths.lean`). Its relation
  is `decide ((u, v) ∈ g.edges)` by `rfl` (`lfpGraph_E`).
- H1 `path_iff`: with `EdgesIn g` and `s < g.n`, `CertifyingBfs.Path g s v d ↔
  ReachabilityLfp.Path (lfpGraph g) (single s) v d`, by induction on each walk.
- H2 `atMost_eq_iter_lt` (`SemiringLfp/Lfp.lean`): from `bool_atMost`, `path_iff` and `iter_iff`.
  At most `k` edges is fewer than `k + 1`.
- H3b `atMost_eq_iter_ge`: for `v ≥ n` both sides are `false`, the right one by `iter_lt`, the
  left one by `atMost_ge`. The last factor `ident ⊕ boolAdj g` of the power has no `true` entry in
  a column `v ≥ n` when `EdgesIn g`, and for `k = 0` the entry is `ident s v` with `s < n ≤ v`.
- P-LFP `atMost_eq_iter`: H2 or H3b by the case of `v`.
- H4 `atMost_eq_lfp`: P-LFP at `k = n - 1`, with `(n - 1) + 1 = n` and `lfp = iter n`;
  `atMost_eq_lfp_of_le`: P-LFP and `iter_of_le` for every `k ≥ n - 1`.
- H5 `stable_of_lfp` (`SemiringLfp/Stable.lean`): the hypotheses and conclusion of
  `SemiringGraph.bool_stable`, from H4 only (neither `bool_stable` nor `minPlus_stable` is cited in
  its proof). `example : type_of% @SemiringGraph.bool_stable := @stable_of_lfp` and the converse
  check that the two statements are the same type.

## Negative controls

`SemiringLfp/Controls.lean`, each an instance decided by the kernel, with the values in the
statement:

1. `off_by_one`: on the path `0 → 1 → 2` (`n = 3`, `s = 0`, `k = 1`), the entry of `1` is `true`
   and `iter 1` at `1` is `false`; the entry of `2` is `false` and `iter 3` at `2` is `true`.
2. `out_of_range_edge`: `n = 3`, the edge `(0, 5)` (`outEdge_not_edgesIn`: `EdgesIn` fails): the
   at-most-`1` entry of `5` is `true`, `iter 2` at `5` is `false`.
3. `before_lfp`: on the path, the at-most-`1` entry of `2` is `false`, `lfp` at `2` is `true`.
4. `source_out_of_range`: `n = 3`, no edges, `s = 5`: the at-most-`0` entry of `5` is `true`,
   `iter 1` at `5` is `false`.

A control shows that a condition or an index is used on one instance, not how often it matters.
All four behaved as stated in the pre-registration.

## Vectors and oracle

`lake exe generate out out` writes `out/vectors.txt` (one line per graph, source `s < n`, `k` and
`v ≤ n`, with both evaluations), `out/stats.txt` and `out/manifest.json`. Families: every edge set
on `n ≤ 3` with every source, `k ≤ 4` and `v ≤ n` (31220 lines, evaluated directly with `atMost`
and `iter`); paths and cycles for every `n` from 1 to 16 and two disjoint paths of 8 vertices
(`n = 16`), with every source, `k` in `0, 1, n - 2, n - 1, n, n + 3` (repetitions removed) and
`v ≤ n` (21156 lines, evaluated with rows kept as lists; see deviation 2).

`check_vectors.py` (run with `python3 -I`) is written from the pre-registration: on each line both
columns must be equal, and equal to a queue BFS from `s` with a depth bound `k` (`true` iff
`v < n` and `v` is reached). Observed on 2026-12-06: 52376 lines, 52376 agreeing, 25413 `true`
entries, 9558 lines with `v = n`, 0 mismatched lines. T1 is supported on these lines.

Teeth: `check.sh` flips the `atmost` entry of the first line with `n ≥ 2` and `v = n`; the oracle
must fail with exactly that line. The manifest with the count of lines changed must fail
`scripts/tested-claims.py verify` (`teeth`).

## Stopping rule

Counting convention, fixed before the first `.lean` file was written. PREREGISTRATION.md,
section 9, has two caps, both counted with `wc -l` on whole files:

- **Proof modules, cap 400 (guide about 150).** Every `.lean` file of the package except the
  generator `Main.lean`: the modules under `SemiringLfp/`, the root module `SemiringLfp.lean` and
  `Axioms.lean`. Where the text is ambiguous (whether the root module and `Axioms.lean` are
  "modules"), they are counted (the strict reading).
- **Generator, cap 200 (guide about 80).** `Main.lean`.

Running log (cumulative lines of the proof modules, time in UTC on 2026-12-06). H2, H3b and H4
were written in one file (`Lfp.lean`) before it was first built; their rows give the line at
which each one ends in that file.

| Step | Proof-module lines | Generator lines | Time |
|---|---|---|---|
| start (no `.lean` file) | 0 | 0 | 13:03 |
| H1 (`Paths.lean`, 40) | 40 | 0 | 13:04 |
| H2 (`Lfp.lean` to line 31) | 71 | 0 | 13:04 |
| H3b (`Lfp.lean` to line 63, with `atMost_ge`) | 103 | 0 | 13:04 |
| P-LFP (`Lfp.lean` to line 70) | 110 | 0 | 13:04 |
| H4 (`Lfp.lean`, 83) | 123 | 0 | 13:04 |
| H5 (`Stable.lean`, 27) | 150 | 0 | 13:04 |
| controls (`Controls.lean`, 58) | 208 | 0 | 13:04 |
| root (4) and `Axioms.lean` (20) | 232 | 0 | 13:05 |
| generator (`Main.lean`) | 232 | 138 | 13:07 |

No cap was reached (232 of 400; 138 of 200), so no statement was stopped and none was weakened.
The proof modules exceed the guide of about 150 (controls 58 against about 30, and the root and
`Axioms.lean`, which the guide may not have counted); the guide is not a cap.

## Deviations from the pre-registration

1. **No adaptation of names was needed.** The pre-registration was written against semiring-graph
   at head `7f8a17b`. On `main` the definitions and theorems it names (`boolSR`, `mpow`, `madd`,
   `ident`, `atMost`, `boolAdj`, `EdgesIn`, `bool_atMost`, `bool_sumR`, `bool_stable`) and those of
   reachability-lfp (`Graph`, `F`, `iter`, `lfp`, `single`, `Path`, `iter_iff`, `iter_lt`,
   `iter_of_le`) have the names, indexing and shapes it assumed.
2. **Evaluation of the larger families.** `atMost` and `iter` as written recompute every earlier
   power or iterate at each read, which is exponential in `k`. On the exhaustive family (`n ≤ 3`,
   `k ≤ 4`) they are evaluated as written. On the paths, cycles and two-component graph the
   iterate is evaluated by reachability-lfp's `iterList` (proven equal to `iter` at every vertex by
   `iterList_getD`), and the at-most-`k` entry by `k` vector products from `unit s` with the row
   kept as a list between steps (`rowList` in `Main.lean`; `viter_unit` relates the products to
   `mpow`). That `rowList` gives the values of `atMost` is argued (every product reads only the
   entries below `n`), not proven. The pre-registration did not say how the definitions are
   evaluated.
3. **Families made precise.** "Paths, cycles and a two-component graph up to `n = 16`" is read as
   paths and cycles for every `n` from 1 to 16 and one two-component graph at `n = 16` (the paths
   `0 → … → 7` and `8 → … → 15`). The sources were not stated; every source `s < n` is used.
4. **Claim ids.** P-LFP is the claim `plfp` of this manifest. semiring-graph's manifest keeps its
   claim `lfp_relation` as unknown, because no change is made to that package (section 2).
5. **Additions, not changes.** The lemma `lfpGraph_E` (the relation of `lfpGraph g` by `rfl`) and
   the theorem `outEdge_not_edgesIn` (control 2's graph violates `EdgesIn`). In `stable_of_lfp` the
   hypothesis `v < g.n` is named `_hv` because the proof does not use it; it is kept so that the
   statement is that of `bool_stable`.

## Not checked

- That `rowList` gives the values of `atMost` (deviation 2) is argued, not proven.
- That the proof of `stable_of_lfp` does not use `bool_stable` is read from its source; no tool
  checks it.
- Whether `EdgesIn` is needed for `v < n` is not attempted.
- No code is generated, and nothing is timed.

## Placement

One unit, `semiring-lfp/package`, is proposed for `model-kernel` in `governance/units.json`. It is
not placed. The reason for that destination: it relates two realizations of one problem,
single-source reachability, and requires two model kernels (semiring-graph and reachability-lfp,
both proposed for `model-kernel`); no package imports it. It is not `shared-math` (no mathlib),
not `test-infrastructure` (it checks no responsibility for other experiments) and not
`evidentc-core` (nothing here is shared compilation semantics). Whether it should later be folded
into one of the two packages is an assessment, not a claim here.

## Running

```sh
bash experiments/semiring-lfp/check.sh
```

It needs Lean (through `elan`) and Python 3. It builds evident-std, the evidentc library,
certifying-bfs, semiring-graph and the two core-only modules of reachability-lfp that this
package imports (`Model`, `Vectors`); none of them uses mathlib. The generator takes about 15 seconds.
