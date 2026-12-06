# reachability-lfp: pre-registration of reachability as a least fixed point

This document was written before any definition, proof, generator or test of the experiment.
It fixes the question, the scope, the hypotheses with their predictions, the acceptance
criteria, the negative controls with their expected outcomes, and the stopping rule, so that the
results in `README.md` can be read against it. It is not updated as the experiment changes; a
later deviation is recorded in `README.md` with its reason.

## 1. Question

Reachability in a finite directed graph is the least fixed point of a monotone operator on sets
of vertices. Can that be stated and proven in Lean (Lean core and evidentc only), with the bound
on the number of iterations made exact, the bounded-depth meaning of each iterate kept apart from
the complete exploration, and can the iteration, for a fixed small bound on the number of
vertices, be written as a program of the existing checked IR of evidentc and lowered to Rust (and
WGSL) by the existing lowering theorems, without any change to `Evidentc/`?

## 2. Scope and semantics

- A graph has `n` vertices `0, 1, …, n - 1` and a Boolean edge relation `E u v`; a graph given as
  an edge list (repeated edges and self-loops allowed) is the instance `E u v = (u, v) ∈ edges`.
  Only vertices below `n` count: an edge with an endpoint at or above `n` is ignored. A source set
  `S` (a Boolean predicate; a single source `s` is the set `{s}`).
- A set of vertices is a Boolean predicate on `Nat`; `R ≤ R'` means every vertex of `R` is in
  `R'`. Equality of sets is pointwise.
- The operator: `F(R) = {v < n | v ∈ S ∨ ∃ u < n, u ∈ R ∧ E u v}`.
- The Kleene iteration: `iter 0 = ∅`, `iter (k + 1) = F(iter k)`.
- Path semantics: an inductive `Path S v d` (a walk of `d` edges from a vertex of `S` to `v`,
  through vertices below `n`) and `Reachable v = ∃ d, Path v d`. These have the same meaning as
  the walk and reachability of the certifying-bfs experiment (an open pull request of this
  repository, not on the main branch) for a single source and a graph whose edges are below `n`;
  they are defined here independently and not imported.
- A scoped BFS realization: a level-synchronous frontier BFS (visited set and frontier; each round
  expands only the frontier and removes what was visited), as a Lean definition.
- The lowered program: for `n ≤ 32`, a set is one `u32` word (bit `v` for vertex `v`), the graph is
  32 adjacency words `adj_u` (bit `v` of `adj_u` is `E u v`), the source set one word `src`, and one
  round is `R' = src | OR_{u ∈ R} adj_u`, run a fixed number of rounds from `R = 0`.
- Lean core and evidentc only (no mathlib); every Lean process under 4 GiB of virtual memory; no
  `native_decide`, no `bv_decide`, no `sorry`. No change to `Evidentc/`.
- Out of scope: incremental reuse (recomputation after an edge is added or removed; recorded as
  not done), graphs above 32 vertices in the lowered program, a queue-based worklist proof, GPU
  runs, weighted or shortest-path semantics, certificates (another experiment), and any claim
  about evidence graphs: the graphs here are data.

## 3. Hypotheses and predictions

- **H1 (monotone).** `F` is monotone: `R ≤ R' → F(R) ≤ F(R')`. Predicted: proven.
- **H2 (bounded depth).** For every `k`, `v ∈ iter k ↔ ∃ d < k, Path v d`: the `k`-th iterate is
  exactly the set of vertices reachable by a walk of at most `k - 1` edges. The iterates form an
  ascending chain. Predicted: proven.
- **H3 (convergence, exact bound).** For every graph, `iter n = iter (n + 1)`, and hence
  `iter m = iter n` for every `m ≥ n`: `n` iterations from `∅` reach the fixed point. The bound is
  tight: for every `n ≥ 1`, on the path `0 → 1 → … → n - 1` with source `{0}`,
  `iter (n - 1) ≠ iter n` (vertex `n - 1` is missing). Predicted: proven, by counting the vertices of
  a strictly ascending chain below `n` (no pigeonhole on walks needed).
- **H4 (least).** `iter n` is a fixed point of `F`, and it is below every pre-fixed point
  (`F(P) ≤ P → iter n ≤ P`), hence below every fixed point: it is the least fixed point.
  Predicted: proven.
- **H5 (path semantics).** `v ∈ iter n ↔ Reachable v`, and, as a corollary, every reachable vertex
  is reachable by a walk of fewer than `n` edges. Predicted: proven.
- **H6 (BFS realization).** After `k` rounds, the visited set of the frontier BFS equals
  `iter (k + 1)` and its frontier is `iter (k + 1) \ iter k`; so `n` rounds give the least fixed
  point. Predicted: proven (if the proof exceeds the stopping rule, it is tested and recorded as
  unknown in proof).
- **H7 (IR expresses the iteration).** Predicted: yes. Reason: the scalar IR (`Ir.Program`) has
  `u32` parameters, mutable declarations, `|`, `&`, constant shifts, `select` and a constant loop
  `loop i count body`, which the existing checked lowerings `Ir.Program.toRust?` and
  `Ir.Program.toWgsl?` translate with proven equality of results. The program has 33 parameters
  (`src`, `adj0` … `adj31`), a loop of 32 rounds, and in each round 32 statements
  `nxt = nxt | select(((r >> u) & 1) == 1, adj_u, 0)` unrolled over `u` (the IR has no array
  indexed by a variable in `Ir.Program`, so the 32 rows are 32 parameters). It is checked by
  `Ir.Program.checked` and needs no change to `Evidentc/`.
- **H8 (lowered program equals the fixed point).** For every `src` and every 32 words `adj`,
  `program.eval (src :: adj)` is the word whose bit `v` is `v ∈ iter 32` of the graph of those words.
  Predicted: proven. The Rust and WGSL functions then return it by the existing lowering
  theorems. The encoding of an edge list with `n ≤ 32` vertices into the 33 words (rows and bits at
  and above `n` zero), and that the 32-vertex fixed point of the encoded graph is the `n`-vertex
  fixed point of the edge list: predicted proven if within the stopping rule, otherwise tested on
  the vectors and labelled tested.
- **H9 (agreement on vectors, tested).** On every vector of section 5, the Lean fixed point
  (`iter n` of the edge list), the emitted Rust function and an independent Python BFS (a queue,
  written from section 2 and not from the Lean code) give the same set: 0 mismatches.
- **H10 (timing, measurement only).** One call of the emitted Rust function (`rustc -O`, x86_64
  Linux) takes a median of about 0.5 µs per graph; the prediction counts as met within a factor
  of 4 (0.125 µs to 2 µs). It is a single run by hand, recorded with the machine and the compiler,
  and is not a performance claim.

## 4. Bounds (resource limits)

- The lowered program supports `n ≤ 32` vertices (the word width), any edge set and any source
  set within them, with a fixed cost per call: 32 rounds of 32 row selections, independent of the
  number of edges. Graphs with more vertices are unsupported by that program (rejected by the
  encoder, not truncated).
- The Lean model and its theorems have no bound on `n`.

## 5. Vectors

Generated by the Lean generator, state labelled (not up to isomorphism):

- exhaustive: every edge relation with self-loops on `n ≤ 3` vertices and every source set (for
  `n = 3`: 512 relations × 8 source sets), and `n = 0`;
- families for `n` up to 32: paths (including the path of 32 vertices), cycles, complete graphs,
  stars in both directions, disjoint unions (disconnected), self-loops only, repeated edges, an
  isolated source, the empty edge set, and pseudo-random sparse and dense graphs from a fixed seed.

The number of vectors is recorded by the checks, not predicted here beyond the exhaustive part.

## 6. Negative controls and expected outcomes

- **One round fewer.** The iteration with `n - 1` rounds instead of `n` differs from the fixed
  point exactly on the graphs that have a vertex at BFS depth `n - 1` from the source set.
  Expected: on the vectors, the number of mismatching vectors equals the number of vectors whose
  maximal BFS depth (computed by the Python oracle) is `n - 1`, and it is at least 1; the minimal
  family is the path of `n` vertices (theorem of H3). For the lowered program, the variant with 31
  rounds mismatches on the 32-vertex path and on every vector of 32 vertices with depth 31, and on
  no other vector.
- **Non-monotone operator.** `G(R) = {v < n | v ∈ S ∨ ∃ u < n, u ∉ R ∧ E u v}` (the complement in
  place of `R`). Expected: a proven counterexample to monotonicity; a graph on which `G` has no
  fixed point at all (one vertex with a self-loop and no source: `G` alternates between `∅` and
  `{0}`), proven; and on the vectors, `n` iterations of `G` differ from the BFS on at least one
  vector (count recorded).
- **Oracle teeth.** The vector file with one result bit flipped fails the Python comparison.
- **Tested-claims teeth.** The manifest with one recorded count changed fails
  `scripts/tested-claims.py verify`.

## 7. Acceptance criteria

1. H1 to H6 and H8 are Lean theorems for all inputs (H3's tightness for every `n ≥ 1`), listed in
   `Axioms.lean`, reporting only `propext`, `Classical.choice` and `Quot.sound`.
2. H7: the program passes `Ir.Program.checked`, and the generator emits Rust and WGSL through the
   checked lowerings; rustc (`-Dwarnings`) compiles the Rust and naga validates the WGSL.
3. H9: 0 mismatches between the three on all vectors; counts recorded in the manifest through
   `tested-claims.txt`, with a teeth check.
4. Every negative control of section 6 is detected as stated.
5. `bash experiments/reachability-lfp/check.sh`, `python3 -I scripts/lint-experiments.py --strict .`
   and `bash experiments/placement-policy/check.sh` pass.

A criterion that is not met is reported as unmet, not relaxed.

## 8. Stopping rule

A proof is abandoned, and its statement recorded as tested (with the vectors) or unknown, when it
needs a change to `Evidentc/`, mathlib, or more than about 600 lines for one hypothesis (H6 and
H8 are the likely candidates; the whole package is expected at 600 to 1200 lines of Lean). If H7
is refuted (the IR cannot express the iteration without a change to `Evidentc/`), the lowered
program is replaced by a hand-written Rust iteration tested against Lean on the vectors and
labelled tested, and the reason is recorded.

## 9. What would refute the hypotheses

- H1 to H6, H8: a graph and a set (or an iterate) where the property fails; it would be reported
  with the counterexample.
- H3's bound: a graph with `iter n ≠ iter (n + 1)`; its tightness: a path of `n` vertices on which
  `n - 1` iterations already reach vertex `n - 1`.
- H7: a part of the iteration that the IR cannot express or the checked lowering rejects.
- H9: one vector on which the three disagree.
- H10: a median outside 0.125 µs to 2 µs; it would be recorded as refuted, with the value.
