# certifying-bfs: pre-registration of a certificate checker for breadth-first search

This document was written before any definition, proof or code of the experiment. It fixes the
question, the scope, the definitions, the hypotheses, the acceptance criteria, the negative
controls, the generator of the test graphs, a prediction of the checker's cost and the stopping
rule, so that the results in `README.md` can be read against it. It is not updated as the
experiment changes; a later deviation is recorded in `README.md` with its reason.

## 1. Question

A certifying algorithm returns, with its answer, a witness that a small checker can validate
without trusting the algorithm. For single-source reachability and unweighted shortest paths, the
answer of breadth-first search (BFS) is a distance label for every vertex (or "unreachable") and
a parent for every reached vertex. Can a checker for such certificates be defined in Lean, with a
theorem that every certificate it accepts is correct, so that the BFS that produced it (in Lean
or in Rust) needs no proof at all? And can a hand-written Rust version of the checker, its
binding of a certificate to its graph and its cost be shown, by tests, to behave as stated?

## 2. Scope

- A finite directed graph: a number of vertices `n` (the vertices are `0, 1, …, n - 1`) and a
  list of edges `(u, v)`, in any order; self-loops and repeated edges (multi-edges) are allowed.
  Edges are unweighted: every edge has length 1. One source vertex `s`.
- A certificate: `dist`, an array of `n` entries, each `none` (unreachable) or `some d`; `parent`,
  an array of `n` entries, each `none` or `some u`; and a digest that binds the certificate to
  the graph and the source it was computed for (section 3.3).
- The producers are ordinary, unproven BFS implementations: one written in Lean (used to make the
  test vectors) and one written in Rust. Nothing is proven about either.
- The checker is a Lean definition (`Bool`-valued). The soundness theorems are about it. A Rust
  checker is written by hand from section 3; its agreement with the Lean checker is tested on
  vectors, not proven. The generated-code IR of this repository (Evidentc) is not changed. If it
  cannot express the checker for graphs of any size, the Rust checker stays hand-written, and the
  reason is recorded.
- Lean core and the shared evidentc library only (its SHA-256); no mathlib; every Lean process
  under 4 GiB of virtual memory; no `native_decide`, no `bv_decide`, no `sorry`.

### Negative cycles

They are excluded by construction, not handled. Every edge has length 1, so every cycle has a
positive length and shortest paths are well defined. Weighted graphs, negative edges and the
certificates for them (potentials, negative-cycle witnesses) are out of scope (section 9).

### The empty graph

`n = 0` has no vertex, hence no source. It is not a supported input: the checker rejects every
certificate for it (the source must be below `n`), and the BFS refuses it.

## 3. Definitions

### 3.1 Paths and reachability, independent of the checker

- `Path g s v d`: there is a walk of `d` edges of `g` from `s` to `v` (inductively: the empty walk
  from `s` to `s` has length 0; a walk to `u` of length `d` followed by an edge `(u, v)` is a walk
  to `v` of length `d + 1`).
- `Reachable g s v`: there is some `d` with `Path g s v d`.
- `IsWalk g p`: a list of vertices `p` in which every two consecutive vertices `a, b` form an edge
  `(a, b)` of `g`. This states a concrete path witness as data.

These definitions do not mention the checker or the certificate.

### 3.2 The checker

`check g s c` accepts exactly when all of the following hold:

1. `n < 2^32`, the number of edges `m < 2^32`, and `s < n` (so `n ≥ 1`);
2. `dist` and `parent` both have `n` entries;
3. every edge `(u, v)` has `u < n` and `v < n`;
4. `dist[s] = some 0` and `parent[s] = none`;
5. for every vertex `v ≠ s`: either `dist[v] = none` and `parent[v] = none`, or `dist[v] = some d`,
   `parent[v] = some u`, `(u, v)` is an edge of the graph, `dist[u] = some du` and `d = du + 1`;
6. for every edge `(u, v)` with `dist[u] = some du`: `dist[v] = some dv` with `dv ≤ du + 1`;
7. the digest of the certificate equals the binding digest of `(n, s, edges)` (3.3).

Condition 5 needs "`(u, v)` is an edge" for one `u` per vertex. To keep the checker linear, it
is computed in one pass over the edges, which marks every `v` for which some edge `(u, v)` has
`parent[v] = some u`; the vertex pass then reads the mark. The checker therefore runs in
`O(n + m)` steps (one pass over the vertices, two over the edges, and the digest over an encoding
of `3 + 2m` words, see 3.3), with array reads in constant time. This bound is an argument about the code, not a Lean theorem; there is no cost model in
Lean here.

### 3.3 Binding

The binding digest is SHA-256 (FIPS 180-4) of the bytes of the four ASCII characters `BFS1`
followed by the 32-bit little-endian words `n`, `s`, `m`, `u0`, `v0`, `u1`, `v1`, … in the order of
the edge list. Condition 1 keeps every word below `2^32`, so different `(n, s, edges)` give
different byte strings. What this guarantees is integrity against mix-ups: a certificate computed
for one graph and presented with another is rejected unless the two encodings collide under
SHA-256. It is not an authentication: anyone can recompute the digest of any graph, so it does
not stop an adversary who forges a certificate for the graph presented; that case is handled by
the soundness of conditions 1 to 6, which does not depend on the digest. That no collision occurs
is an assumption about SHA-256, not a theorem.

## 4. Hypotheses

- **H1 (path witness).** If `check g s c` accepts and `dist[v] = some d`, then `Path g s v d`, and
  following `parent` from `v` for `d` steps gives a list of `d + 1` vertices from `s` to `v` with
  `IsWalk g` (the parent chain is an actual path).
- **H2 (no shorter path).** If `check g s c` accepts, `dist[v] = some d` and `Path g s v k`, then
  `d ≤ k`. With H1, `d` is the length of a shortest path.
- **H3 (labels).** If `check g s c` accepts, then for every vertex `v`, `dist[v] = none` (or `v`
  out of range) if and only if `v` is not reachable from `s`; equivalently, `dist[v]` is `some`
  exactly for the reachable vertices.
- **H4 (edge inequality).** If `check g s c` accepts, then for every edge `(u, v)` with `u`
  reachable, `v` is reachable and `dist[v] ≤ dist[u] + 1`.
- **H5 (binding).** If `check g s c` accepts, the digest of `c` is the binding digest of
  `(g, s)`; and the checker rejects `n = 0`.
- **H6 (honest certificates).** On every test graph with `n ≥ 1`, the certificate of the Lean BFS
  is accepted by the Lean checker, and the certificate of the Rust BFS by the Rust checker; their
  `dist` arrays are equal, and equal to the distances of a third BFS written in Python, whose
  digests come from Python's `hashlib`. (Tested on the vectors only; completeness, that the
  checker accepts the certificate of a correct BFS on every graph, is optional for this slice and
  is proven only if it is cheap, section 8.)
- **H7 (Rust checker).** The hand-written Rust checker returns the same verdict as the Lean
  checker on every certificate of the vectors, honest and mutated (0 mismatches). Tested only.
- **H8 (controls).** Each negative control of section 6 is rejected by the Lean checker and by the
  Rust checker on every vector where it applies.
- **H9 (cost).** On the timing graphs of section 7, the median time of the Rust checker without
  the digest is at most 1.0 times the median time of the Rust BFS (building the adjacency from the
  edge list and the traversal), and the median time of the full Rust checker, digest included, is
  at most 3.0 times it.

H1 to H5 are to be Lean theorems for every graph, source and certificate, not for samples.

## 5. Acceptance criteria

1. H1 to H5 are Lean theorems; every theorem is listed in `Axioms.lean`, and only `propext`,
   `Classical.choice` and `Quot.sound` are reported.
2. A small concrete certificate is accepted and a mutated one rejected by evaluation in Lean at
   build time.
3. The Lean generator (compiled) prints the vectors: every graph of section 7 with its honest
   certificate and every applicable control, with the Lean checker's verdict. The counts per
   family and per control are printed and recorded in the manifest.
4. A Python program, written from sections 2 and 3 and not from the Lean code, recomputes the
   distances by its own BFS and the digests with `hashlib`, and finds every honest certificate of
   the vectors equal to them.
5. The Rust programs, compiled with `rustc -Dwarnings`, find: the Rust checker's verdict equal to
   the Lean verdict on every case (0 mismatches); the Rust BFS's `dist` equal to the Lean BFS's on
   every graph; the Rust checker accepting every certificate of the Rust BFS.
6. Every control of section 6 is counted as rejected on every vector where it applies, by both
   checkers. A control that is accepted somewhere refutes H8 and is reported with the case.
7. The tested claims of the manifest are verified by `scripts/tested-claims.py`, with a teeth
   check; `bash experiments/certifying-bfs/check.sh`, `python3 -I scripts/lint-experiments.py
   --strict .` and `experiments/placement-policy/check.sh` pass.
8. The timings of H9 are measured by hand (not in CI, which shares machines) and committed as a
   record with the machine, the compiler, the number of repetitions and min, median and max per
   measurement. The claim about them states exactly that; no check has a time threshold.

A criterion that is not met is reported as unmet, not relaxed.

## 6. Negative controls

Each control changes an honest certificate (or the graph it is presented with) so that it is
wrong. For the structural controls (the first four), the digest is recomputed for the graph
presented, so that only conditions 1 to 6 can catch them; for the last, only the digest can.

- **dist shifted**: for a reached vertex `v ≠ s`, `dist[v]` is increased by one.
- **parent not an edge**: for a reached vertex `v ≠ s` with `parent[v] = some u`, every copy of the
  edge `(u, v)` is removed from the graph presented.
- **unreachable claimed reachable**: for an unreached vertex `v`, `dist[v] = some 1` and
  `parent[v] = some s` (consistent labels, but `(s, v)` is not an edge, else `v` would be reached).
- **reachable claimed unreachable**: for a reached vertex `v ≠ s`, `dist[v] = none` and
  `parent[v] = none`.
- **bound to another graph**: the honest certificate of a graph is presented with another graph:
  the same graph with one more edge, a copy of an existing edge (a self-loop at `s` when there is
  none), with the original digest. The distances of the two graphs are equal, so the structural
  conditions alone accept; the number of such cases in which conditions 1 to 6 alone accept is
  recorded, to show that the digest is what rejects them.

Also: the empty graph (`n = 0`) with empty arrays is rejected. A control applies to a graph when
the vertex it needs exists (for example, no unreached vertex: the third does not apply); the
vertex is chosen pseudo-randomly among the candidates.

## 7. Test graphs and timing graphs

Vectors, from a fixed seed (SplitMix64), the source uniform among the vertices:

- **dense**: 200 graphs, `n` uniform in `1..24`, every ordered pair `(u, v)`, `u = v` included,
  an edge with probability 1/2;
- **sparse**: 300 graphs, `n` uniform in `1..64`, `m` uniform in `0..2n`, both ends uniform (so
  self-loops and multi-edges occur);
- **disconnected**: 200 graphs, `n` uniform in `2..48`, the vertices split into two nonempty parts,
  the source in the first; edges inside each part, and some edges from the second part into the
  first (so some unreached vertices have edges into reached ones);
- **edge cases**, a fixed list: `n = 0`; `n = 1` without edges; `n = 1` with one and with three
  self-loops; two vertices with three copies of one edge; two vertices with only the reverse edge;
  an isolated source in a graph with other edges; a directed path of 64 vertices from either end;
  a complete graph with self-loops; out- and in-stars; the source the last vertex.

The counts of graphs, vertices, edges, reached and unreached vertices, self-loops and multi-edges
are recorded in the manifest.

Timing (Rust only, by hand, at least 11 repetitions, median reported): a sparse random graph of
`2^20` vertices and `2^22` edges; a dense random graph of `2^11` vertices and `2^21` edges; a
graph of `2^20` vertices whose second half is unreachable; and a directed path of `2^20` vertices.
The machine (CPU model, cores), the operating system and `rustc --version` are recorded.

## 8. Stopping rule

- The proof is expected to need under 600 lines of Lean. If the soundness module passes 1200
  lines, or any Lean process needs more than 4 GiB, the work stops; what is proven is reported,
  and the rest is reported as not proven, not weakened.
- Completeness is attempted only if it takes under 200 more lines; otherwise it is recorded as not
  done, and H6 rests on the tests.
- WGSL is not produced in this slice unless the existing IR expresses the checker without changes;
  it is recorded as not done.

## 9. Out of scope

Weighted graphs and Dijkstra or Bellman-Ford certificates (potentials, negative cycles),
undirected graphs as a separate type, topological order, bipartiteness, flow and cut, spanning
trees, a proof of the BFS producers, a proof that the Rust checker equals the Lean checker, a
proof of the `O(n + m)` bound, GPU execution, and any packaging of the checker.

## 10. What would refute the hypotheses

- H1 to H5: an accepted certificate for which the property fails; the proof is then impossible,
  and the counterexample is reported.
- H6, H7, H8: a vector on which the stated agreement or rejection fails; it is reported with the
  case.
- H9: a median ratio above the registered bound on any timing graph; it is reported as refuted,
  with the measured ratio.
