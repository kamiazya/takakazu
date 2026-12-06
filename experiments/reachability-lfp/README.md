# reachability-lfp

Reachability in a finite directed graph is the least fixed point of a monotone operator. This
experiment states that in Lean (Lean core and evidentc, no mathlib), proves it with the exact
number of iterations, keeps the bounded-depth meaning of each iterate apart from the complete
exploration, relates it to path semantics and to a frontier BFS, and lowers the iteration for
graphs of at most 32 vertices to Rust and WGSL through the checked IR of evidentc, without any
change to `Evidentc/`. The questions, predictions and controls were fixed beforehand in
[PREREGISTRATION.md](PREREGISTRATION.md).

## The model

A graph has `n` vertices `0, …, n - 1` and a Boolean edge relation `E`; an edge list (repeated
edges and self-loops allowed) is the instance `E u v = (u, v) ∈ edges`. Only vertices below `n`
count: an edge or a source at or above `n` is ignored. A set of vertices is a predicate
`Nat → Bool`. From a source set `S`:

    F(R) = {v < n | v ∈ S ∨ ∃ u < n, u ∈ R ∧ E u v}
    iter 0 = ∅,  iter (k + 1) = F (iter k),  lfp = iter n

`Path g S v d` (a walk of `d` edges from a source to `v`) and `Reachable` are inductive, with
the meaning of the walk and reachability of the certifying-bfs experiment, developed separately,
for a single source `s` with `s < n` and a graph whose edges are below `n` (there `Path.nil`
has no condition on the source, while here a source at or above `n` is ignored). They are defined here independently:
nothing of that experiment or of the graph-generators experiment is imported, copied or required
at build time, so that this package builds and is checked on its own.

## Theorems

| Statement | Theorem (`ReachabilityLfp.`) |
| --- | --- |
| `F` is monotone | `F_mono` |
| Bounded depth: `v ∈ iter k ↔ ∃ d < k, Path v d`; the iterates ascend | `iter_iff`, `iter_mono` |
| Convergence: `iter (n + 1) = iter n`, and `iter m = lfp` for every `m ≥ n` | `iter_succ_n`, `iter_of_le` |
| The bound is exact: on the path of `n ≥ 1` vertices from `{0}`, `iter (n - 1)` misses vertex `n - 1`, which `lfp` contains | `pathGraph_iter_pred_ne` |
| `lfp` is a fixed point, below every pre-fixed point and every fixed point | `lfp_fixed`, `lfp_le_of_pre`, `lfp_le_of_fixed` |
| Path semantics: `v ∈ lfp ↔ Reachable v`; every reachable vertex is reached in fewer than `n` edges | `lfp_iff_reachable`, `reachable_short` |
| Frontier BFS: after `k` rounds, visited `= iter (k + 1)`, frontier `= iter (k + 1) \ iter k`; from round `n - 1` on, visited `= lfp` | `bfs_eq`, `bfs_visited_lfp` |
| `G` (the complement of `R` in place of `R`) is not monotone, and has no fixed point on one vertex with a self-loop | `G_not_mono`, `G_no_fixed` |
| The program of `rounds` rounds returns the word iteration on every input; its bits are the iterates of the graph of the words | `program_eval`, `iterWord_bit` |
| On the encoding of every graph of at most 32 vertices: the walks are those of the graph, the program returns `iter rounds`, and with 32 rounds `lfp` | `path_encode`, `iter_encode`, `program_graph`, `program32_graph` |
| The encoder `encode?` rejects exactly the graphs of more than 32 vertices; on every word list it returns, the 32-round program returns `lfp` | `encode?_eq_none_iff`, `program32_encode?` |
| The Rust and WGSL ASTs of `reach_lfp32` return `lfp` on that encoding | `reachRust_lfp`, `reachWgsl_lfp` |
| 31 rounds (and its Rust AST) miss vertex 31 of the 32-vertex path | `program31_path32`, `rounds31Rust_path32` |
| The generator's iteration gives the iterates of `iter` | `iterList_getD`, `lfpList_getD` |

`Axioms.lean` lists every theorem of the package; check.sh allows `propext`, `Classical.choice`
and `Quot.sound` only (no `native_decide`, no `bv_decide`, no `sorry`).

Convergence is proven by counting: while two consecutive iterates differ, the number of vertices
below `n` grows by at least one, so the chain is stable by iterate `n`. The shortest-walk bound
(`reachable_short`) then follows from the fixed point, with no pigeonhole argument on walks.

**Bounded depth and complete exploration.** `k` iterations (or `k - 1` BFS rounds, or a program
of `k` rounds) give exactly the vertices within depth `k - 1` (`iter_iff`, `program_graph`): a
bounded-depth result, which is the reachable set only when `k ≥ n` (`iter_of_le`). The bound
`n` cannot be lowered (`pathGraph_iter_pred_ne`), so a fixed number of rounds is a complete
exploration only for graphs of at most that many vertices.

## The lowering

The iteration is an `Ir.Program` of the shared scalar IR, `ReachabilityLfp.program rounds`:
parameters `src`, `adj0`, …, `adj31` (`Ir.Program` has no array indexed by a variable, so the
32 rows are 32 parameters), `r = 0`, and a loop of `rounds` rounds whose body is `nxt = src`,
`nxt = nxt | select(((r >> u) & 1) == 1, adj_u, 0)` for `u = 0, …, 31` (unrolled), and
`r = nxt`. The loop counter `_round` is not read; its leading underscore keeps rustc's
`unused_variables` lint quiet. `program 32` passes `Ir.Program.checked` (`program_checked`,
decided by the kernel), so the existing checked lowerings `Ir.Program.toRust?` and
`Ir.Program.toWgsl?` accept it, and their theorems (`Ir.Program.toRust?_eval`,
`Ir.Program.toWgsl?_eval`) carry `program32_graph` to the emitted functions.

The emitted Rust `reach_lfp32(src: u32, adj0: u32, …, adj31: u32) -> u32` and the WGSL function
of the same name compute 32 rounds of 32 row selections, whatever the number of edges
(`cost.json`).

## Vectors, oracle and controls

`lake exe generate vectors` prints graphs, state labelled (not up to isomorphism): every edge
relation with self-loops on 0 to 3 vertices with every source set, named shapes (paths and
cycles of 1 to 32 vertices, complete graphs, stars in both directions, two disjoint paths,
self-loops only, repeated edges, an isolated source, no edges, no source, reversed paths, edges
and sources out of range) and pseudo-random sparse, dense and deep graphs of up to 32 vertices.
For each, compiled Lean prints the 33 words, the least fixed point, `iter (n - 1)` and `n`
iterations of `G`.

- `check_vectors.py`, a queue BFS written from the definition above and not from the Lean code,
  checks the least fixed point, that `iter (n - 1)` is the set of vertices at depth at most
  `n - 2`, and the words of the encoding.
- `vectors_cpu.rs` runs the emitted `reach_lfp32` on the words and compares it with the least
  fixed point of Lean.
- One round fewer: `iter (n - 1)` differs from the least fixed point on exactly the vectors with
  a vertex at BFS depth `n - 1`; the emitted 31-round `reach_rounds31` differs only on the
  vectors of 32 vertices with a vertex at depth 31. The minimal family is the path of `n`
  vertices (proven). check.sh fails unless each control differs on at least one vector and the
  count of `reach_rounds31` equals the count of vectors of 32 vertices with a vertex at depth 31
  from `check_vectors.py`.
- Non-monotone operator: `G` is proven not monotone and without a fixed point on one vertex
  with a self-loop; on the vectors, `n` iterations of `G` differ from the BFS on some of them.
- The oracle has teeth: the vectors with bit 31 of the least fixed point of the 32-vertex path
  cleared fail `check_vectors.py`. The tested claims have teeth (`tested-claims.py teeth`).

## Claims

`lake exe generate manifest` lists every claim with its status, evidence and scope: proven (the
theorems above, and the lowering theorems of evidentc), assumed (the Rust and WGSL semantics and
printers of evidentc), tested (rustc and naga on the emitted code, the vectors against Python and
Rust, the controls, and the timing record), and unknown (values on a GPU, incremental reuse). The
counts of the tested claims are verified by `scripts/tested-claims.py` against what check.sh
observes and against `records/timing.json`.

## Resource limits

- The Lean model and its theorems have no bound on `n`.
- The lowered program supports graphs of at most 32 vertices (the word width); its theorems
  assume `g.n ≤ 32`. Larger graphs are not supported by this program: the encoder `encode?`,
  which `generate vectors` uses, rejects them (`encode?_eq_none_iff`). They would need several
  words per row and an IR with indexed arrays, which this experiment does not attempt.
- The time per call was measured once by hand (`measure.sh`, record `records/timing.json`); the
  claim `timing` gives the median, the machine and the compiler. It is an observation, not a
  performance claim.

## Out of scope

- Incremental reuse (recomputing the fixed point after an edge or a source changes).
- A queue-based worklist in Lean; only the level-synchronous frontier BFS is proven. The Python
  oracle is a queue BFS, tested on the vectors only.
- Running the WGSL function on a GPU.
- Evidence graphs (of claims and checks): the graphs here are data.

## Prior work searched

Lean v4.19.0 core has no graph, walk, reachability, fixed-point or Kleene-iteration notion.
mathlib has `OrderHom.lfp` (Knaster–Tarski on a complete lattice),
`fixedPoints.lfp_eq_sSup_iterate` (Kleene iteration for ω-continuous maps),
`SimpleGraph.Reachable`, `Digraph` and `Relation.ReflTransGen`; none states the exact number of
iterations on a finite vertex set, and this package does not depend on mathlib. GraphBLAS
expresses BFS as repeated masked vector–matrix products over a Boolean semiring, which is what
one round here is, with one word per row.

## Deviations from the pre-registration

- The first timing run linked the library that the shared checker builds without optimisation
  (about 940 ns per call); `measure.sh` was changed to build the measured library with `-O`
  before the run that is recorded. Only the recorded run is claimed.
- The encoding of a graph of at most 32 vertices into the 33 words (H8), which the
  pre-registration allowed to stay tested, is proven (`path_encode`, `iter_encode`).
- The pre-registration (section 4) says that graphs of more than 32 vertices are rejected by the
  encoder, not truncated. The first version of the encoder (`encodeSrc`, `encodeRows`) dropped
  the vertices from 32 upward instead; the theorems assumed `g.n ≤ 32` and no vector had more
  than 32 vertices, so no claim rested on the truncation. Now the generator encodes through
  `encode?`, which returns `none` exactly for more than 32 vertices (`encode?_eq_none_iff`), and
  `generate vectors` fails on such a graph. `encodeSrc` and `encodeRows` themselves still drop
  those vertices; only `encode?` rejects.

## Placement

The package is proposed for `model-kernel` (one problem, its realization and generated code,
with its claims), as the unit `reachability-lfp/package` (`governance/units/reachability-lfp/package.json`). It is not
proposed for `evidentc-core`: it adds nothing to the IR or the lowerings, and uses them as they
are.

## Running

```sh
bash experiments/reachability-lfp/check.sh
RUSTUP_TOOLCHAIN=1.97.1 bash experiments/reachability-lfp/measure.sh   # by hand; rewrites records/timing.json
```

`check.sh` needs Lean (elan), Python 3, rustc 1.97.1 and naga-cli 30.0.2.
