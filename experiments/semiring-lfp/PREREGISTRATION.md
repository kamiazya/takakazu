# semiring-lfp: pre-registration of the relation between semiring-graph and reachability-lfp

This document was written before any definition, proof, code or vector of the experiment. It
fixes the question, the ordering rule, the statement, the hypotheses, the claims with their
intended status, the negative controls, the tests, the resource limits and the stopping rule, so
that the results in `README.md` can be read against it. It is not updated as the experiment
changes; a later deviation is recorded in `README.md` with its reason.

It proves the proposition P-LFP that `experiments/semiring-graph` pre-registered (its
`PREREGISTRATION.md`, section 4) and left **unknown, not attempted** under its rule B, deferring it
to a separate pull request. This is that pull request's experiment.

## 1. Question

`experiments/reachability-lfp` defines single-source reachability as the least fixed point of a
monotone operator (`F`, its Kleene iterates `iter`, and `lfp = iter n`). `experiments/semiring-graph`
defines it as the at-most-`k` power of the Boolean adjacency matrix over the semiring
`(Bool, ||, &&)`. Is the least fixed point of the first a special case of the Boolean semiring
closure of the second, as a Lean theorem against both packages' own definitions, with neither
restated?

## 2. Ordering rule

- **Before implementation.** Implementation starts only after the pull request that adds
  `experiments/semiring-graph` (#450) is merged into `main`. "Implementation starts" means the
  moment the first `.lean` file of `experiments/semiring-lfp` is written. Until then only this
  document exists.
- **Dependencies.** The lakefile requires `../semiring-graph` and `../reachability-lfp` by path
  (precedent: `ntt-convolution` requires `../modular-arithmetic`). `experiments/certifying-bfs`
  comes in through semiring-graph; `ci.json` lists all three in `lake-dependencies`, as
  `scripts/lint-experiments.py` asks for experiments required through another one. The root
  evidentc library is required only if the vector generator writes a manifest with it. Neither
  package's definitions (`SR`, `boolSR`, `mpow`, `atMost`, `boolAdj`, `F`, `iter`, `lfp`,
  `single`, either `Path`) are restated here.
- **If #450 changes during review.** The statement of section 4 is written against semiring-graph
  at head `7f8a17b`. If definitions or theorems are renamed, re-indexed or re-shaped before the
  merge, the statement is adapted to the merged definitions, keeping its meaning (the at-most-`k`
  Boolean entry from `s` equals the `(k + 1)`-th iterate; the at-most-`(n - 1)` entry equals
  `lfp`). Each adaptation is recorded in `README.md` as a deviation, with the old and new names.
  If the meaning cannot be kept, that is reported, and P-LFP stays unknown.
- **If #450 is closed without merge.** This experiment is not implemented. This document stays as
  the record of the plan, and P-LFP stays unknown.
- No change is made to `experiments/semiring-graph`, `experiments/reachability-lfp` or
  `experiments/certifying-bfs`. A missing lemma there is proven here, or reported.

## 3. What exists, searched before writing this document

- **reachability-lfp** (`main`, `ReachabilityLfp/Model.lean`, core only): `Graph` (`n`, a
  Boolean relation `E`), `VSet := Nat → Bool`, `post`, `F g S R v = decide (v < n) && (S v ||
  post g R v)`, `iter 0 = ∅`, `iter (k + 1) = F (iter k)`, `lfp g S = iter g S g.n`, its own
  `Path g S v d` (every vertex below `n`), `single s = fun v => v == s`. Theorems reused:
  `iter_iff` (`iter k v ↔ ∃ d < k, Path g S v d`), `iter_lt` (an iterate holds only below `n`),
  `iter_of_le` (`n ≤ m → iter m = lfp`), `lfp_iff_reachable`. Its docstring says its `Path`
  has the meaning of certifying-bfs's `Path` for `s < n` and edges below `n`; that correspondence
  is not proven there.
- **semiring-graph** (#450, head `7f8a17b`, `SemiringGraph/`): `boolSR`, `mpow`, `madd`,
  `ident`, `atMost S n A k = mpow S n (madd S (ident S) A) k`, `boolAdj g u v = decide ((u, v) ∈
  g.edges)`, `EdgesIn g`. Theorems reused: `bool_atMost` (with `EdgesIn g` and `v < n`, the
  at-most-`k` entry `(s, v)` is true iff `∃ d ≤ k, CertifyingBfs.Path g s v d`), `bool_sumR`
  (a Boolean `sumR` is true iff some term below `n` is), `bool_exact`. Compared with, not reused:
  `bool_stable` (for `k ≥ n - 1` the at-most-`k` entry equals the at-most-`(n - 1)` one, derived
  there from min-plus through `supp`). Related, out of scope here: `bfs_atMost`.
- **certifying-bfs** (`main`): `Graph` (`n`, a list of edges), `Path g s v d` with `Path.nil :
  Path g s s 0` (no bound on `s`) and `Path.step` on a listed edge.
- Lean v4.19.0 core has no fixed-point or matrix notion; mathlib is not used.

So the proof is expected to be a bridge between the two `Path` predicates plus a short
composition of `bool_atMost`, `iter_iff`, `iter_lt` and `iter_of_le`.

## 4. Statement

For a `CertifyingBfs.Graph g`, write `g' : ReachabilityLfp.Graph := ⟨g.n, fun u v => decide ((u,
v) ∈ g.edges)⟩` (its relation is `boolAdj g`, by `rfl` if the merged definitions allow it).

**P-LFP.** For every `g` with `EdgesIn g`, every `s < g.n`, every `k` and every `v`:

    atMost boolSR g.n (boolAdj g) k s v = ReachabilityLfp.iter g' (single s) (k + 1) v

and, consequently, for every `v`:

    atMost boolSR g.n (boolAdj g) (g.n - 1) s v = ReachabilityLfp.lfp g' (single s) v.

Indexing made precise (not a change of meaning): semiring-graph's `k` counts edges (at most `k`
edges); reachability-lfp's `iter j` holds the vertices reached by fewer than `j` edges
(`iter_iff`), so the shift is `j = k + 1`. `n ≥ 1` follows from `s < g.n`, and `(g.n - 1) + 1 =
g.n` makes the second line the case `k = n - 1` with `lfp = iter n` by definition. "Every `v`"
includes `v ≥ n`, where both sides are `false`; it is kept as a separate sub-claim (H3b) because
semiring-graph compares vectors below `n` only.

## 5. Hypotheses

Proven hypotheses, for every value of their parameters:

- **H1 (paths).** With `EdgesIn g` and `s < g.n`: `CertifyingBfs.Path g s v d ↔
  ReachabilityLfp.Path g' (single s) v d`. Refuted by a graph, `s`, `v`, `d` where one holds and
  the other does not.
- **H2 (P-LFP below `n`).** The first equation of section 4 for `v < g.n`, from `bool_atMost`,
  H1 and `iter_iff`. Refuted by `g, s, k, v < n` with different sides.
- **H3b (P-LFP at or above `n`).** For `v ≥ g.n` both sides are `false`: the right by `iter_lt`;
  the left by `bool_sumR`, `EdgesIn` and `s < n` (a new lemma, since `bool_atMost` needs
  `v < n`). Refuted by such a `v` with a `true` side.
- **H4 (least fixed point).** The second equation of section 4, from H2 and H3b. And, for every
  `k ≥ g.n - 1`, `atMost … k s v = lfp g' (single s) v`, from P-LFP and `iter_of_le`.
- **H5 (stabilization re-derived, corollary).** A theorem with the same hypotheses and
  conclusion as `bool_stable`, proven from H4 (hence from `iter_of_le`) without citing
  `bool_stable` or `minPlus_stable`; the two theorems are then stated to have the same type (an
  `example` that applies each to the other's goal). This compares two derivations; it adds no
  new fact.

P-LFP is proven only if H2 and H3b are both proven. If only H2 is, `README.md` says "P-LFP below
`n` proven, at or above `n` unknown"; it does not call P-LFP proven.

## 6. Claims and intended status

| Claim | Intended status | Evidence |
|---|---|---|
| H1, H2, H3b, H4 (P-LFP) | proven | Lean theorems; `#print axioms`: `propext`, `Classical.choice`, `Quot.sound` only |
| H5 (corollary) | proven, in scope, dropped first at the cap | as above |
| Negative controls | proven (`decide +kernel` on the stated instances) | section 7 |
| T1 (vector agreement) | tested | section 8 |
| Whether `EdgesIn` is needed for `v < n` | unknown, not attempted | control 2 shows it is used at `v ≥ n` only |
| Relation to `bfs_atMost` or to reachability-lfp's generated kernels | out of scope | |

A test passed on finitely many vectors is never written as a guarantee for other inputs.

## 7. Negative controls

Each is a concrete instance decided by the kernel, with the values stated in the theorem.

1. **Off-by-one index.** The path `0 → 1 → 2` (`n = 3`, `s = 0`). With `k = 1`, `v = 1`: the
   at-most-`1` entry is `true`, `iter 1` is `false` (it holds `s` only). With `k = 1`, `v = 2`:
   the at-most-`1` entry is `false`, `iter 3` is `true`. So neither `iter k` nor `iter (k + 2)`
   can replace `iter (k + 1)`.
2. **Out-of-range edge without `EdgesIn`.** `n = 3`, edges `(0, 5)`: with `s = 0`, `k = 1`,
   `v = 5`, the at-most-`1` entry is `true` (the sum over `l < n` meets `l = 0` and `boolAdj g 0
   5`), while `iter 2` at `5` is `false` (`F` keeps `v < n` only). P-LFP needs `EdgesIn`.
3. **`k < n - 1` is not `lfp`.** The same path, `k = 1 = n - 2`, `v = 2`: the at-most-`1` entry
   is `false`, `lfp` at `2` is `true`. The index `n - 1` of section 4 is needed on this instance
   (mirrors `pathGraph_iter_pred_ne` of reachability-lfp).
4. **Source out of range.** `n = 3`, no edges, `s = 5`, `k = 0`, `v = 5`: the at-most-`0` entry
   is `ident 5 5 = true`, `iter 1 (single 5)` at `5` is `false`. P-LFP needs `s < n`.

A control shows that a condition or index is used on one instance, not how often it matters.

## 8. Tests

Both sides are proven equal (if H2, H3b hold), so a test cannot add evidence for P-LFP. Its role
is narrower: it checks that the compiled evaluation of the two packages' definitions agrees on
concrete inputs (compiler and `implemented_by` paths are outside the kernel), and it gives the
unit the tested evidence that `model-kernel` asks for. The oracle is therefore light.

- **Vectors.** A Lean executable `generate` writes one line per graph, source, `k` and `v`: both
  evaluations. Families: every edge set on `n ≤ 3` (512 at `n = 3`), every source `s < n`,
  `k ≤ 4`, `v ≤ n` (one index at `n` covers H3b); plus paths, cycles and a two-component graph
  up to `n = 16` with `k` in `0, 1, n - 2, n - 1, n, n + 3`.
- **Oracle.** `check_vectors.py`, run with `python3 -I`, written from this document: checks that
  the two columns agree on every line and recomputes each entry by a queue BFS with a depth
  bound. Counts are recorded, not predicted.
- **Teeth.** A copy of the vectors with one entry flipped fails the oracle with that line; the
  manifest with one count changed fails `scripts/tested-claims.py verify`, if a manifest is used.
- **T1.** Supported if every line agrees; refuted by one line that does not (reported, never
  dropped).

## 9. Resource limits and stopping rule

- Every Lean process under 4 GiB of virtual memory (`ulimit -v`); no `native_decide`,
  `bv_decide`, `sorry`, new axioms or mathlib. Kernel decisions only on the instances of section
  7 (vertex indices below 6, `k ≤ 1`, iterates up to `iter 3`).
- Line guide (whole `.lean` modules except the generator, `wc -l`): H1 about 50, H2 and H3b
  about 50, H4 and H5 about 30, controls about 30; about 150 in all. Generator about 80.
- Cap: 400 lines for those modules; 200 for the generator. At the cap the work stops: what is
  proven stays, H5 is dropped first, and whatever of H1 to H4 is not proven is reported as such.
  P-LFP stays **unknown**. No statement is weakened (no extra hypothesis, no restriction to
  `v < n`, no change of index) to finish within the cap. If the generator reaches its cap, T1 is
  recorded as not done.
- Every stop is recorded in `README.md` with the line count reached.

## 10. Placement

One unit, `semiring-lfp/package`, proposed for `model-kernel` (`docs/placement-policy.md`). It is
not placed. Reason: it relates two realizations of one problem, single-source reachability, and
requires two model kernels (semiring-graph and reachability-lfp, both proposed for
`model-kernel`); no package imports it. Not `shared-math`: no mathlib. Not `test-infrastructure`:
it checks no responsibility for other experiments. Not `evidentc-core`: nothing here is shared
compilation semantics. Whether it should instead be folded into one of the two packages later is
an assessment, not a claim here.

The unit is added in the implementation pull request in whatever form `main` uses at that time:
`governance/units.json` may be split into one file per unit before then.

## 11. Out of scope

Weighted graphs and min-plus; the relation of P-LFP to the BFS certificates (`bfs_atMost`) or to
reachability-lfp's frontier BFS and generated Rust and WGSL kernels; multi-source sets other than
`single s`; generated code; timing; any change to the two packages.

## 12. What would refute the hypotheses, and deviations

- H1 to H5: a counterexample, reported as such; the statement is not weakened to fit it.
- T1: a line on which the two evaluations, or an evaluation and the oracle, differ.
- A control that does not behave as stated is reported with its values.

A criterion that is not met is reported as unmet, not relaxed. Any change to a definition,
hypothesis, vector family or cap after this document, including the adaptations of section 2,
is a deviation recorded in `README.md` with its reason; this document is not edited.
