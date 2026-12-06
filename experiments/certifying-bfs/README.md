# certifying-bfs

A certifying algorithm returns, with its answer, a witness that a small checker validates without
trusting the algorithm. This experiment applies that idea to breadth-first search (BFS) on a
finite directed graph: the search returns a distance label and a parent for every vertex, and a
checker defined in Lean accepts the certificate only if it is correct. The soundness of the
checker is proven for every graph, source and certificate, so the searches that produce the
certificates, one in Lean and one in Rust, need no proof. A hand-written Rust checker is tested
against the Lean checker on vectors.

The question, the hypotheses, the acceptance criteria, the negative controls, the test graphs,
the cost prediction and the stopping rule were fixed before the implementation in
[PREREGISTRATION.md](PREREGISTRATION.md), which is not changed afterwards. Deviations are listed
below.

## Graphs, walks and certificates

A graph (`CertifyingBfs.Graph`) has `n` vertices, `0, 1, …, n - 1`, and a list of directed edges in
any order; self-loops and repeated edges are allowed. Every edge has length 1. Walks and
reachability are defined without reference to any certificate (`CertifyingBfs/Graph.lean`):
`Path g s v d` (a walk of `d` edges from `s` to `v`, inductively), `Reachable g s v` (some such
walk) and `IsWalk g p` (a list of vertices whose consecutive pairs are edges).

**Negative cycles are excluded, not handled.** With unit lengths every cycle has positive length,
so shortest paths exist and are those that BFS finds. Weighted graphs and their certificates
(potentials, negative-cycle witnesses) are not part of this experiment.

**The graph without vertices** has no source. The checker rejects every certificate for it
(`check_empty`), and the BFS refuses it.

A certificate (`CertifyingBfs.Cert`) holds `dist` (`none` for unreachable, or `some d`), `parent`
(`none` or `some u`) and a digest. `check g s c` (`CertifyingBfs/Checker.lean`) accepts exactly
when: `n` and the number of edges `m` are below `2^32` and `s < n`; both arrays have `n`
entries; every edge has both ends below `n`; `dist[s] = some 0` and `parent[s] = none`; every
other vertex is unlabelled with no parent, or has `dist[v] = some d`, `parent[v] = some u`, an
edge `(u, v)` and `dist[u] = some du` with `d = du + 1`; every edge `(u, v)` with `u` labelled has
`v` labelled with `dist[v] ≤ dist[u] + 1`; and the digest is the binding digest of `(g, s)`.

The existence of the parent edge is checked in linear time: one pass over the edges marks every
`v` for which some edge `(u, v)` has `parent[v] = some u`, and the vertex pass reads the mark.
The checker makes one pass over the vertices and two over the edges, with constant-time array
reads, and hashes `3 + 2m` words: `O(n + m)` steps. This is an argument about the code, not a
theorem (`checker_linear_time` is `assumed`).

### Binding

The binding digest is SHA-256 of the four bytes `BFS1` and the 32-bit little-endian words `n`,
`s`, `m` and the two ends of every edge, in the order of the list. Below `2^32` this encoding is
injective: the first three words fix `n`, `s` and `m`, and the following `2m` words fix the edge
list. So a certificate computed for one graph and source and presented with another is rejected,
unless SHA-256 has a collision on the two encodings (`binding_collision_free`, `assumed`). The
digest is integrity against mix-ups, not authentication: anyone can compute the digest of any
graph. Forged certificates are rejected by the structural conditions, whose soundness does not
use the digest at all; the digest only ties an honest certificate to its own graph.

## Theorems

In `CertifyingBfs/Soundness.lean`, for every graph `g`, source `s` and certificate `c` with
`check g s c = true` (`distAt c v` is `dist[v]`, and `none` for a vertex out of range):

| Theorem | Statement |
| --- | --- |
| `check_chain` | if `distAt c v = some d`, the parent chain `chain c v d` has `d + 1` vertices, starts at `s`, ends at `v`, and `IsWalk g` holds for it |
| `check_path` | if `distAt c v = some d`, then `Path g s v d` |
| `check_shortest` | if `distAt c v = some d` and `Path g s v k`, then `d ≤ k` |
| `check_dist_iff` | `distAt c v = some d ↔ Path g s v d ∧ ∀ k, Path g s v k → d ≤ k` |
| `check_none_iff` | `distAt c v = none ↔ ¬ Reachable g s v`, for every `v` |
| `check_reachable_iff` | `Reachable g s v ↔ ∃ d, distAt c v = some d` |
| `check_edge` | for every edge `(u, v)` with `u` reachable: `v` reachable, and `dist[v] ≤ dist[u] + 1` |
| `check_binding` | `c.digest = bindingDigest g s` |
| `check_shape` | `s < n`, both arrays have `n` entries, and every edge has both ends below `n` |
| `check_empty` | if `n = 0`, `check g s c = false` |

The first seven use only the structural part `checkCore` (`checkCore_chain`, `checkCore_path`,
`checkCore_le_path`). `CertifyingBfs/Example.lean` decides, by the kernel (`decide`), that the
structural part accepts the certificate of a 5-vertex graph with a self-loop, a repeated edge and
an unreachable vertex, and rejects it with one label shifted (`shifted_rejected`) and with the
unreachable vertex claimed through a missing edge (`unreachable_claimed_rejected`). `four_unreachable` is conditional: it derives that vertex 4
is unreachable from `check g 0 cert = true`, and that the full check (with the digest) accepts
the certificate is shown only by a `#guard`, that is by compiled code, not by the kernel. `Axioms.lean`
lists 27 theorems; each depends on `propext`, `Classical.choice` and `Quot.sound` at most.

Completeness, that `check` accepts the certificate of every correct BFS, is not proven
(`checker_complete`, `unknown`); it is tested on the vectors only.

## Producers, vectors and controls

`CertifyingBfs.bfs` (Lean) and `bfs` in `bfs_cert.rs` (Rust) are ordinary, unproven searches with
a queue, over adjacency lists that keep the order of the edge list.

The generator (`lake exe generate vectors`, SplitMix64 from a fixed seed) makes 713 graphs:
200 dense (`n` in 1..24, every ordered pair an edge with probability 1/2), 300 sparse (`n` in
1..64, `m` in 0..2n, uniform ends), 200 disconnected (`n` in 2..48, two parts with the source in
the first, edges inside each part and 0 to 4 from the second into the first) and 13 edge cases
(`n = 0`; one vertex without edges, with one and with three self-loops; three copies of one edge;
only the reverse edge; an isolated source; a directed path of 64 vertices from either end; a
complete graph of 8 vertices with self-loops; out- and in-stars; the source the last vertex).
Together: 18142 vertices, 36970 edges, 1930 self-loops, 495 repeated edges, 5360 reached and 12782
unreached vertices. The manifest (`lean_vectors`) states these counts, and `check.sh` verifies
them against what the generator printed.

Each graph with a vertex gives its honest certificate and every control that applies to it; the
vertex a control changes is chosen pseudo-randomly among the candidates. The structural controls
recompute the digest for the graph presented, so that only the structural conditions can catch
them:

| Control | Change | Cases | Rejected (Lean, Rust) |
| --- | --- | --- | --- |
| shift | a reached `v ≠ s` labelled one more | 443 | 443, 443 |
| parent-not-edge | every copy of the parent edge of a reached `v ≠ s` removed from the graph | 443 | 443, 443 |
| unreachable-claimed | an unreached `v` labelled 1 with parent `s` | 527 | 527, 527 |
| reachable-claimed | a reached `v ≠ s` without label and parent | 443 | 443, 443 |
| other-graph | the honest certificate with the graph plus a copy of one edge (a self-loop at `s` when there is no edge), digest unchanged | 712 | 712, 712 |
| too-small (added) | a reached `v ≠ s` labelled one less | 443 | 443, 443 |
| longer-tree (added) | the labels and parents of a stack-order search, where they differ from the BFS's | 194 | 194, 194 |
| empty-graph | `n = 0` with empty arrays | 1 | 1, 1 |

The structural part alone accepts all 712 other-graph cases (the distances do not change), so
the digest is what rejects them. All 712 honest certificates are accepted by the Lean checker.

Three independent observers read the same vectors (`check.sh`):

- `check_vectors.py`, written from the pre-registration and not from the Lean code, finds every
  honest certificate equal to the distances of its own BFS, every parent an edge one level closer,
  and every digest equal to that of `hashlib`; on all 3918 cases, the digest is that of the graph
  presented exactly when the control is not other-graph (`python_oracle`).
- `vectors_cpu.rs` with `bfs_cert.rs` finds the Rust checker's verdict equal to the Lean
  checker's on all 3918 cases (0 mismatched), the structural verdicts equal too, the Rust BFS
  labels equal to the Lean BFS labels on all 712 graphs, and the Rust checker accepting every
  Rust BFS certificate (`rust_checker_agrees`). Its SHA-256 is checked on the FIPS 180-4
  examples first.
- The binding digest of the example graph is the same in Lean (a `#guard`), Python and Rust.

Two negative controls show that the comparison has teeth: a copy of the vectors with one verdict
flipped is rejected with exactly one mismatch, and each variant of the Rust checker with one
condition left out gives another verdict than Lean's on some case (`rust_checker_mutants`):
skip-parent-edge on 691 cases, skip-edge-inequality on 194, skip-level on 273, skip-digest on 712
(of 3918).

The Rust checker is not generated. The IR of evidentc (`Evidentc.Ir.IndexedProgram`) has loops of
constant counts over one array of fixed length, so it cannot express a checker for graphs of any
size without changes to the IR, which this experiment does not make. Its agreement with the Lean
checker is tested, not proven (`rust_checker_all_inputs`, `unknown`). No WGSL checker was made
(`wgsl_checker`, `unknown`).

## Cost

`measure.py`, run by hand and not in CI, times the Rust BFS (the adjacency built from the edge
list and the traversal), the digest, the checker without the digest and the full checker, 11
repetitions on each timing graph, and writes `records/timing.json`. The run of 2026-12-06 was on
x86_64 Linux, an Intel(R) Xeon(R) Processor with 4 logical CPUs, rustc 1.97.1 with `-O`, on a
machine shared with other work. Medians in milliseconds:

| Graph | n | m | BFS | checker without digest | digest | full checker | without digest / BFS | full / BFS |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| sparse | 2^20 | 2^22 | 176.3 | 81.0 | 145.6 | 223.1 | 0.46 | 1.27 |
| dense | 2^11 | 2^21 | 11.5 | 4.9 | 63.4 | 68.2 | 0.43 | 5.94 |
| half-unreachable | 2^20 | 2^22 | 110.3 | 57.2 | 141.1 | 195.2 | 0.52 | 1.77 |
| path | 2^20 | 2^20 - 1 | 28.1 | 10.5 | 32.3 | 38.6 | 0.37 | 1.38 |

The pre-registered prediction (H9) had two parts. The checker without the digest within 1.0 times
the BFS held on every timing graph, at most 0.52 (`checker_cost`). The full checker within 3.0
times the BFS is refuted on the dense graph, 5.94 (`checker_cost_with_digest`, `refuted`): SHA-256
over the 2^21 edges costs more than the search over 2^11 vertices. These are one run on one
machine; the claims say so, and no check has a time threshold. `check.sh` runs the timing
program once on graphs 2^8 times smaller, to check that it builds and that the checker accepts.

## Deviations from the pre-registration

- **Two controls added.** The four variants of the Rust checker (an addition, not
  pre-registered) showed that the pre-registered controls do not exercise two conditions:
  without the controls too-small and longer-tree, skip-edge-inequality and skip-level gave the
  same verdicts as the Lean checker on every case, because every pre-registered control is also
  caught by another condition. too-small (a label one below the distance) and longer-tree (a
  stack-order search tree, whose walks are valid but not all shortest, so only the edge inequality
  rejects it) were added; with them every variant is detected.
- **SHA-256 in Rust processes whole slices.** The first version copied the input into the block
  buffer one byte at a time. After a smoke run of the timing program, before the recorded
  measurement, the update was changed to copy whole slices. The digests are unchanged (the vectors
  and the FIPS examples check them). The refuted part of H9 was refuted with either version on the
  smoke run.
- **H9 is refuted in part**, as above; the refuted part stays recorded.

## Claims

The manifest (`lake exe generate manifest`) lists them with their evidence and scope:

- proven: `path_witness`, `shortest_distance`, `reachability_labels`, `edge_inequality`,
  `binding_and_shape`, `example_decided`;
- assumed: `binding_collision_free` (SHA-256), `checker_linear_time` (an argument about the code);
- tested: `lean_vectors`, `python_oracle`, `rust_checker_agrees`, `rust_checker_mutants` (on
  x86_64 Linux with rustc 1.97.1, on the vectors above), `checker_cost` (one recorded run);
- refuted: `checker_cost_with_digest`;
- unknown: `checker_complete`, `rust_checker_all_inputs`, `wgsl_checker`.

Not in this experiment (PREREGISTRATION.md, section 9): weighted graphs, Dijkstra or Bellman-Ford
certificates, topological order, bipartiteness, flow and cut, spanning trees, a proof of the
producers, and GPU execution.

## Running

```sh
bash experiments/certifying-bfs/check.sh
```

It needs Lean (through `elan`), Python 3 and rustc (CI's `rust-toolchain`, rustc 1.97.1; run
with `RUSTUP_TOOLCHAIN=1.97.1`). The times are measured by hand, in this directory:

```sh
python3 measure.py 11   # writes records/timing.json; then update `timing` in Main.lean
```
