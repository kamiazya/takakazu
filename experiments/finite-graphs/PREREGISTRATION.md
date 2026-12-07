# finite-graphs: pre-registration of a formal semantics for finite graphs

This document was written before any definition, proof, code, vector or measurement of the
experiment. It fixes the question, the package split, the definitions, the hypotheses, the claims
with their intended status, the negative controls, the oracle, the vectors, the resource limits
and the stopping rule, so that the results in `README.md` can be read against it. It is not
updated as the experiment changes; a later deviation is recorded in `README.md` with its reason.

It answers issue #231 ("Investigate formal mathematical semantics for finite graphs"). mathlib's
`SimpleGraph` is named there as the reference; it is cited by name, and related to this model
only in the separate bridge package of section 3.

## 1. Question

Several experiments already define graphs, each for its own purpose: `certifying-bfs` (`Graph`,
`Path`, `Reachable`), `graph-generators` (its own `Graph` and `Walk`), `reachability-lfp` (a
Boolean edge relation), `semiring-graph` (`WGraph`, `WWalk`, `boolAdj`, `EdgesIn`), and, in an
open pull request, `graph-representations` (edge lists, adjacency lists, dense matrices, CSR).
Can one meaning of "finite graph" be stated in Lean so that:

- vertex validity and edge validity are explicit, decidable and proven equivalent to their
  propositional forms, and a raw input is either refused or turned into a validated graph;
- directed and undirected graphs, self-loops, repeated edges and optional natural weights all
  have a stated meaning, starting with a small simple-graph fragment;
- basic adjacency and walk laws are proven, and the meaning does not depend on vertex
  identifiers (relabelling by a bijection) or on the order and identity of stored edges;
- the earlier experiments' graphs are related to it by proven maps, not restated;
- the executable model contains nothing noncomputable and no mathlib, while a separate package
  relates it to mathlib's `SimpleGraph` and `Digraph` and proves exactly what carries over and
  what does not?

## 2. What exists, searched before writing this document

- **Lean v4.19.0 core** (`Init`, `Std`): `List.Perm` and its lemmas, `Fin`, `Decidable`; no
  graph, no unordered pair, no `Equiv` (a relabelling is defined here, section 3).
- **mathlib**, at the revision the other experiments pin (`v4.19.0`, manifest rev
  `c44e0c8ee63ca166450922a373c7409c5d26b00b`), read for API names only:
  `SimpleGraph` (`Adj`, symmetric and irreflexive), `SimpleGraph.fromRel`,
  `SimpleGraph.fromEdgeSet`, `SimpleGraph.edgeSet` (a set of `Sym2 V`), `SimpleGraph.Walk` with
  `Walk.length`, `SimpleGraph.Reachable`, `SimpleGraph.reachable_iff_reflTransGen`,
  `SimpleGraph.Iso` (`≃g`), `SimpleGraph.map`, `SimpleGraph.adjMatrix` and
  `adjMatrix_pow_apply_eq_card_walk`; `Digraph` (`Adj`, self-loops allowed), `Digraph.mk'`,
  `Digraph.toSimpleGraphInclusive`, `Digraph.toSimpleGraphStrict`; `Sym2`, `Sym2.mk`,
  `Sym2.IsDiag`. No walk notion for `Digraph` was found in `Mathlib/Combinatorics/Digraph` at
  this revision. Multigraph notions elsewhere in mathlib (for example quivers) were not examined;
  whether they fit is recorded as unknown.
- **`experiments/certifying-bfs`** (merged): `Graph` (`n` and a list of `Nat × Nat`, repeated
  edges and self-loops allowed, validity not part of the type), `Path g s v d`, `Reachable`,
  `IsWalk`. Reused as a target (section 5, H8).
- **`experiments/semiring-graph`** (merged): `WGraph` (edges `(u, v, w)`, `w : Nat`), `WWalk`,
  `WGraph.EdgesIn`, `EdgesIn`, `boolAdj`. Reused as a target (H9).
- **`experiments/graph-generators`** (merged): a `Graph` with the same fields as certifying-bfs
  and a `Walk` predicate. Not a dependency; no relation is attempted (section 12).
- **`experiments/reachability-lfp`** (merged): `Graph` with `E : Nat → Nat → Bool`, a `Path`
  from a source set. Not a dependency; no relation is attempted (section 12).
- **`experiments/graph-representations`** (open pull request #461, not merged when this was
  written): `EdgeList` (`n`, edges `(u, v, w)`), `EdgeList.Valid`, `validB_iff`, the multigraph
  abstraction (edge lists up to `List.Perm`), `minAbs : EdgeList → Nat → Nat → Option Nat`
  (combine-with-min), `forget` to `CertifyingBfs.Graph`. Its use is conditional (section 4).

## 3. Package split and boundary

Two experiments, each with its own Lake package, `check.sh`, `ci.json` and `README.md`; this
document pre-registers both, and the README of the second points here.

- **`experiments/finite-graphs`** (the executable model). Lean v4.19.0, no mathlib. Lake path
  dependencies: `../certifying-bfs` and `../semiring-graph` (which brings evidentc), and
  `../graph-representations` only under rule A of section 4. It holds every definition of the
  model, every decision procedure, every law of section 5 (H1 to H10) and the generator of the
  vectors. Nothing in it is marked `noncomputable`, no definition uses `Classical` to produce
  data, and every predicate of section 3 has a `Bool` decision proven equivalent to it. Proofs
  may use the axioms `propext`, `Classical.choice` and `Quot.sound` only.
- **`experiments/finite-graphs-mathlib`** (the bridge). Lean v4.19.0, mathlib at the pinned
  revision, and `../finite-graphs` by path. It defines only maps between the model and mathlib
  types and states correspondence and loss theorems (B1 to B6). It defines no graph, walk,
  validity or relabelling notion of its own, and does not restate a law of the model; a law it
  needs is imported. Its maps out of mathlib may require `DecidableRel G.Adj`; they may be
  `noncomputable` only if recorded with the reason.
- **Direction of dependency.** The bridge reads the executable package; the executable package
  never imports the bridge or mathlib. `check.sh` of `finite-graphs` checks that its
  `lake-manifest.json` lists no `mathlib` and that no source contains `noncomputable` or
  `import Mathlib`.
- **mathlib handling.** The bridge requires mathlib exactly as `experiments/binary32-real` does
  (`git`, `rev = "v4.19.0"`, manifest rev `c44e0c8…`). In the development environment nothing is
  downloaded and `lake exe cache get` is not run: `.lake/packages/mathlib` is filled by
  hard-linking an existing local build of the same revision, and the bridge's checks are run there
  with `lake build` only. CI runs the bridge's `check.sh`, which fetches the build cache like the
  other mathlib experiments; its `ci.json` has a timeout of at least 60 minutes and lists
  `finite-graphs` among its `lake-dependencies`. Only the needed modules are imported
  (`Mathlib.Combinatorics.SimpleGraph.*`, `Mathlib.Combinatorics.Digraph.*`, `Mathlib.Data.Sym.*`),
  never `import Mathlib`.

Definitions of the executable package (names are indicative; the README lists the final ones):

- **Raw input.** `Raw`: `n : Nat` and `edges : List (Nat × Nat × Option Nat)` (source, target,
  optional weight). `Raw.Valid`: every endpoint is below `n`; `Raw.validB` with `validB_iff`.
- **Directed multigraph.** `DGraph n`: `edges : List (Fin n × Fin n × Option Nat)`. Self-loops and
  repeated edges (equal or different weights) are allowed; the position of an edge in the list is
  its identifier. `Raw.toD? r : Option (DGraph r.n)` is `some` exactly when `r` is valid, and
  `DGraph.toRaw` is its inverse on valid inputs.
- **Edge-order independence.** `DGraph.Equiv g h`: `g.edges` is a permutation of `h.edges`. This
  is the multigraph meaning; a graph is its edge list up to `List.Perm`.
- **Adjacency and walks.** `adj g a b : Bool` (some edge `(a, b, ·)`). `Walk g a b` as data: a list
  of edge positions forming a chain from `a` to `b`, with `length` and `weight : Option Nat` (the
  sum when every weight on it is `some`, else `none`). `DReach g a b d : Prop` (a walk of `d`
  edges), `walkCount g a b d : Nat` (the number of walks of `d` edges, multiedges counted
  separately), and the decision `reachB g a b` (bounded iteration of `n` rounds).
- **Unordered pairs.** `UPair n`: a pair `(a, b)` of `Fin n` with `a ≤ b`, built by `UPair.mk a b`
  from either order (`mk a b = mk b a`); `UPair.IsLoop` when `a = b`. Defined here, not taken from
  `Sym2`; the bridge relates them (B1).
- **Undirected multigraph.** `UGraph n`: `edges : List (UPair n × Option Nat)`. `orient g` is the
  directed multigraph with both directions of each non-loop edge and one directed loop per loop
  edge (a fixed convention; degree conventions are outside the scope). `uadj`, undirected walks,
  `UReach` are those of `orient g`. A raw directed input read as undirected is accepted by
  `ofSymmetric? : DGraph n → Option (UGraph n)` only when its edge list is symmetric as a multiset
  (`symmetricB`); a self-loop is read once.
- **Simple fragment.** `UGraph.IsSimple g`: no loop, no repeated pair, every weight `none`, with
  `isSimpleB`. `SGraph n`: a `UGraph n` with a proof of `IsSimple`. `SGraph.ofAdj` builds one from
  an adjacency table `Fin n → Fin n → Bool` that is checked symmetric and irreflexive.
- **Relabelling.** `Relabel n`: `f g : Fin n → Fin n` with `f ∘ g = id` and `g ∘ f = id`;
  `relabel σ` maps every endpoint by `f`. `Relabel.comp`, `Relabel.inv`, `Relabel.id`. A map
  without an inverse (`f` alone) is `rename f`, used by the controls only.
- **Forgetful maps.** `forget : DGraph n → CertifyingBfs.Graph` (endpoints as `Nat`, weights
  dropped, order kept). `toW? : DGraph n → Option SemiringGraph.WGraph`: `some` exactly when every
  weight is `some`.

Supported inputs: finite `n` of any size in Lean; weights are natural numbers, so the weight sums
are exact and there is no numerical error category in this experiment. Unsupported: infinite
vertex sets, hyperedges, labels other than `Option Nat`, negative, rational or floating-point
weights, graphs that change over time.

## 4. Dependence on graph-representations (open pull request #461)

The proposition **P-REP**: for an `EdgeList g` of that experiment with `g.Valid`, the map into
`DGraph g.n` (every weight `some w`) sends its multigraph abstraction to `DGraph.Equiv` (two edge
lists that are permutations of each other map to equivalent graphs, and conversely), its `forget`
to this experiment's `forget`, and its `minAbs g u v` to the combine-with-min projection
`minAdj : DGraph n → Fin n → Fin n → Option Nat` defined here.

The rule, decided now. "Implementation starts" means the moment the first `.lean` file of
`experiments/finite-graphs` is written; at that moment it is checked whether
`experiments/graph-representations` is on `main`.

- **Rule A, merged.** The lakefile requires `../graph-representations` (and through it
  `graph-generators`, added to `lake-dependencies`). P-REP is hypothesis H10, proven against the
  merged definitions, not against the head of #461; a difference between the two is recorded.
- **Rule B, not merged.** No dependency, and no local restatement of `EdgeList`, `minAbs` or the
  CSR and dense layouts (a parallel copy, which `common.composition` counts against). `minAdj` is
  still defined here as part of the model. P-REP is recorded as **unknown, not attempted**.
- The rule chosen at the start is kept if #461 is merged later; P-REP is then a later, separate
  pull request, and that is recorded.

## 5. Hypotheses of the executable package

Proven, for every value of their parameters, in the order they are worked on:

- **H1 (validity).** `validB_iff`; `toD? r = some g` iff `r.Valid` (and then `g.toRaw = r`);
  `toRaw` of a `DGraph` is valid; `isSimpleB`, `symmetricB` and the check in `SGraph.ofAdj` are
  equivalent to their propositions. Every predicate of section 3 has a `Decidable` instance built
  from these, with no classical choice. Refuted by an input where a decision and its
  proposition differ.
- **H2 (simple fragment, first).** For `SGraph n`: `uadj` is symmetric and irreflexive;
  `SGraph.ofAdj` and `uadj` are inverse (the table round-trips, and the graph round-trips up to
  `Equiv`); undirected walks concatenate (lengths add) and reverse (same length); `UReach` is
  reflexive, symmetric and transitive; a walk of one edge exists iff `uadj` holds.
- **H3 (path law).** For `DGraph n`: if `DReach g a b d` then `DReach g a b d'` for some
  `d' < n` when `a ≠ b`, and `d' = 0` when `a = b` (a walk with a repeated vertex can be cut);
  hence `reachB g a b = true` iff `∃ d, DReach g a b d`. Under the cap of section 10.
- **H4 (multigraph).** For `DGraph n`: `adj g a b = true` iff `DReach g a b 1`; walks of
  `d₁` and `d₂` edges concatenate to `d₁ + d₂`, with weights adding when both are `some`;
  `walkCount g a b 0 = if a = b then 1 else 0` and `walkCount g a b (d + 1)` is the sum over
  vertices `c` of `walkCount g a c d` times the number of edges `(c, b, ·)`; repeated edges are
  counted separately and self-loops give walks of every length at their vertex.
- **H5 (undirected).** `orient g` is symmetric as a multiset; `uadj g a b = uadj g b a`; for every
  directed `h`, `ofSymmetric? h = some u` iff `symmetricB h` and then `orient u` is `Equiv` to `h`.
- **H6 (identifier independence).** For `σ : Relabel n`: `relabel σ` preserves validity,
  `IsSimple`, `symmetricB`; `adj (relabel σ g) (σ.f a) (σ.f b) = adj g a b`, and the same for
  `uadj`, `DReach` (with the length), `walkCount`, walk weights and `minAdj`;
  `relabel (σ.comp τ) = relabel σ ∘ relabel τ` and `relabel σ.inv` undoes `relabel σ` up to
  `Equiv`. For `Equiv g h`: `adj`, `DReach`, `walkCount`, `minAdj` and `IsSimple` agree. Refuted
  by a bijection or a permutation of edges and a pair `(a, b)` where an equality fails.
- **H7 (decisions).** `adj`, `uadj`, `reachB`, `walkCount` and `minAdj` are the values of their
  specifications (H3, H4; `minAdj g a b` is `none` iff no edge `(a, b, some ·)`, else the least
  such weight).
- **H8 (certifying-bfs).** For `g : DGraph n`, `a b : Fin n`, every `d`: `DReach g a b d` iff
  `CertifyingBfs.Path (forget g) a b d`; `Reachable` likewise; `SemiringGraph.EdgesIn (forget g)`
  holds. For a raw invalid input the correspondence is not claimed (control 3).
- **H9 (semiring-graph).** If `toW? g = some w`, then `SemiringGraph.WGraph.EdgesIn w`, and
  `SemiringGraph.WWalk w a b k c` iff some walk of `g` from `a` to `b` has `k` edges and weight
  `some c`; and `SemiringGraph.boolAdj (forget g) a b = adj g a b`.
- **H10 (P-REP)**, only under rule A of section 4.

Tested, not proven:

- **H11 (agreement with an independent oracle).** On the vectors of section 8, the values of
  `validB`, `isSimpleB`, `symmetricB`, `adj`, `reachB`, `walkCount` (for `d ≤ 3`) and `minAdj`
  emitted by the generator equal those of the Python oracle. This checks that the definitions
  compute what this document says they mean, which the proofs cannot check (a proof is about the
  definition as written). It is not a guarantee for other inputs.

## 6. Hypotheses of the bridge package

Proven, for every `n`, in this order:

- **B1 (adjacency and edges).** `toSimpleGraph : UGraph n → SimpleGraph (Fin n)` with
  `Adj a b ↔ a ≠ b ∧ uadj g a b = true`, and a `DecidableRel` instance computed from `uadj`. For
  `IsSimple g`, `Adj a b ↔ uadj g a b = true`. `toSym2 : UPair n → Sym2 (Fin n)` is injective,
  `IsLoop p ↔ (toSym2 p).IsDiag`, and the `edgeSet` of `toSimpleGraph g` is the image under
  `toSym2` of the non-loop pairs of `g`.
- **B2 (walks and reachability).** For `IsSimple g`: an undirected walk of `d` edges from `a` to
  `b` exists iff `∃ p : (toSimpleGraph g).Walk a b, p.length = d`. For every `g` (loops and
  multiedges allowed): `UReach` from `a` to `b` iff `(toSimpleGraph g).Reachable a b`.
- **B3 (back from mathlib).** For `G : SimpleGraph (Fin n)` with `DecidableRel G.Adj`,
  `ofSimpleGraph G : SGraph n` (through `SGraph.ofAdj`) satisfies
  `toSimpleGraph (ofSimpleGraph G).1 = G`, and for `s : SGraph n`,
  `ofSimpleGraph (toSimpleGraph s.1)` is `Equiv` to `s`.
- **B4 (relabelling is isomorphism).** Every `σ : Relabel n` gives an isomorphism
  `toSimpleGraph g ≃g toSimpleGraph (relabel σ g)` whose function is `σ.f`.
- **B5 (Digraph).** `toDigraph : DGraph n → Digraph (Fin n)` with `Adj a b ↔ adj g a b = true`
  (self-loops kept); `(toDigraph (orient u)).toSimpleGraphInclusive = toSimpleGraph u`. No walk
  correspondence is attempted for `Digraph` (no walk notion found at this revision).
- **B6 (what does not map).** The maps lose exactly what they are stated to lose: loops (B1),
  multiplicity, weights and, for directed input read through `toSimpleGraphInclusive`, direction.
  Stated as the controls 1, 2, 6 and 7 of section 7, each with its bridge-side theorem.

## 7. Claims, intended status and negative controls

| Claim | Intended status | Evidence |
|---|---|---|
| H1, H2, H4 to H9 | proven | theorems in `Axioms.lean` of `finite-graphs`: `propext`, `Classical.choice`, `Quot.sound` only |
| H3 | proven, or unknown if stopped | as above |
| H10 | proven under rule A; unknown under rule B | section 4 |
| B1 to B6 | proven, or unknown if stopped | theorems in `Axioms.lean` of `finite-graphs-mathlib`, same axioms |
| No mathlib and nothing noncomputable in `finite-graphs` | proven by a mechanical check of the revision | `check.sh` (manifest and source scan) |
| Controls below | proven (`decide +kernel` on stated instances, or a theorem whose proof reduces to one) | this section |
| H11 | tested | vectors, oracle, `scripts/tested-claims.py` with a teeth check |
| Build time and peak memory of each package | measured on one machine, never proven | `records/` |
| Generated code, GPU execution, any speed | unknown, not attempted | section 12 |

Negative controls. Each is one concrete instance; the executable side is decided by the kernel
(`decide +kernel`) with the values stated in the theorem; a bridge side is a theorem proven by
rewriting to the executable side.

1. **A loop that `SimpleGraph` cannot express.** `UGraph 1` with the loop at `0`: `uadj 0 0`
   is `true` and a walk of one edge from `0` to `0` exists; in the bridge,
   `¬ (toSimpleGraph g).Adj 0 0` and no `Walk 0 0` of length `1` exists. B2 needs `IsSimple`.
2. **A multiedge lost by the map.** `g₁` with one edge `{0, 1}` and `g₂` with two: they are not
   `Equiv` and `walkCount g₂ 0 1 1 = 2 ≠ 1 = walkCount g₁ 0 1 1`; in the bridge,
   `toSimpleGraph g₁ = toSimpleGraph g₂`. The map is not injective.
3. **An invalid vertex index.** `Raw` with `n = 2` and the edge `(0, 2, none)`: `validB` is
   `false` and `toD?` is `none`; the certifying-bfs graph with the same fields has
   `CertifyingBfs.Path · 0 2 1` although `2` is not a vertex, so H8 needs validity.
4. **A relabelling that is not a bijection.** `rename f` with `f = (0 ↦ 0, 1 ↦ 2, 2 ↦ 2)` on the
   simple graph on 3 vertices with the edge `{1, 2}`: the image has a loop at `2`
   (`uadj · 2 2 = true` while `uadj g 1 1 = false`), is not simple, and none of the 27 maps
   `Fin 3 → Fin 3` (enumerated as tables) is a left inverse of `f`. H6 needs `Relabel`.
5. **Asymmetric undirected input.** The directed graph with the single edge `(0, 1, none)`:
   `symmetricB` is `false`, `ofSymmetric?` is `none`, and `DReach g 1 0 d` fails for `d ≤ 2` while
   the undirected reading would reach `0` from `1`.
6. **Weights lost and partial weights refused.** Two graphs with the edge `(0, 1)` of weights
   `some 1` and `some 2`: `minAdj` differs (`some 1`, `some 2`) and `toSimpleGraph` of their
   undirected readings is equal; a graph with weights `some 1` and `none` on a walk has walk weight
   `none` and `toW?` gives `none`.
7. **Direction lost.** The directed graph with the single edge `(0, 1, none)`: no `DReach` from
   `1` to `0`, while `(toDigraph g).toSimpleGraphInclusive` has `Reachable 1 0`.
8. **Edge identity, not edge order.** Two edge lists that differ by a swap are `Equiv` and agree
   on every value of H6 on all pairs (decided at `n = 2`); two lists that differ by dropping one
   copy of a repeated edge are not `Equiv` and differ in `walkCount`.
9. **Tests.** The vector file with one value changed fails the oracle comparison with the line
   reported; the manifest with one count changed fails `scripts/tested-claims.py verify`.

A control shows that one condition is used on one instance, not how often it matters.

## 8. Oracle and vectors

`check_vectors.py`, Python integers, written from this document and not from the Lean code, run
with `python3 -I`: validity, simplicity and symmetry by direct reading of the edge list;
adjacency and minimal weights by scanning the edges; reachability by a queue BFS; walk counts by
enumerating every sequence of edge positions of length `d ≤ 3`. Two oracle methods are compared
where both apply (the BFS against the walk enumeration for `d ≤ 3`).

Vectors, written by the Lean generator (`lake exe generate`), state-labelled:

- every raw directed input with `n ≤ 2`, up to 3 edges, endpoints in `0..2` (so invalid indices
  occur) and weights in `{none, some 0, some 2}`;
- every simple graph on `n ≤ 4` (64 at `n = 4`) and every relabelling of `Fin 3` applied to every
  graph on `n = 3`;
- every undirected multigraph on `n = 2` with up to 3 edges, loops included;
- families up to `n = 16`: paths, cycles, complete graphs with and without loops, stars, two
  components, repeated edges with different weights, an isolated vertex.

The counts per family are recorded in the manifest, not predicted here.

## 9. Resource limits

- Every Lean process under 4 GiB of virtual memory, including the bridge, whose imports of mathlib
  modules load a large closure of `.olean` files; the peak of each bridge module is measured and
  recorded. A module that cannot be checked under the limit is a stop for that module (section 10),
  not a reason to raise the limit.
- No `native_decide`, `bv_decide`, `decide +native` or `sorry`; no declared axiom; no change
  outside `experiments/finite-graphs` and `experiments/finite-graphs-mathlib`, except one unit per
  experiment added to the governance unit records (section 11).
- Kernel decisions on instances of at most 4 vertices and 3 edges per graph in the controls,
  except the enumeration of the 27 maps in control 4.
- No download in the development environment; mathlib as in section 3.

## 10. Stopping rule

**Counting convention.** Lines are counted with `wc -l` on whole files, comments and blank lines
included, at the moment of the count.

- The **executable cap** counts every `.lean` file of the `FiniteGraphs` library of
  `experiments/finite-graphs` (the root module and the modules under its directory), except the
  generator module(s) and `Axioms.lean`.
- The **bridge cap** counts every `.lean` file of `experiments/finite-graphs-mathlib` except
  `Axioms.lean`.
- The **generator cap** counts `Main.lean` and the vector module(s) of `experiments/finite-graphs`
  and, separately, `check_vectors.py`.
- Strict reading: a file whose classification is ambiguous (a module holding both laws and
  generator code, a helper used by two packages) counts toward every cap it could belong to. A
  proof moved between files to stay under a cap counts where it was first written.

**Caps.**

| Part | Guide | Cap |
|---|---|---|
| H1 and H2 together (validity and the simple fragment) | 450 | 800 |
| H3 (path law) | 200 | 350 |
| H4, H5 | 350 | 600 |
| H6 (relabelling and edge order) | 250 | 450 |
| H7 to H9 | 250 | 450 |
| H10 (rule A only) | 120 | 250 |
| Controls of the executable package | 150 | 250 |
| Whole executable package | 1750 | 2600 |
| Whole bridge package (B1 to B6 and its controls) | 600 | 1000 |
| Generator (Lean) | 200 | 350 |
| Oracle (`check_vectors.py`) | 200 | 350 |

**Action at a cap.**

- At the cap of one hypothesis, its statement stays as written in this document and is recorded
  as **unknown** in `README.md`, with the line count reached; it is not weakened, narrowed or
  replaced by a test to count as done. Hypotheses that depend on it are stated on it as an explicit
  premise or recorded unknown with it.
- At the cap of a whole package, the hypotheses of that package not yet proven are recorded as
  **not done (package cap)**, with the count; what is proven stays. A cap of the bridge does not
  stop the executable package, and a cap of the executable package stops the bridge hypotheses that
  need the missing laws.
- At the generator or oracle cap, H11 is recorded as **not done** for the families not yet
  generated; the proven claims are unaffected.
- A module that exceeds the memory limit of section 9 is a stop of the hypotheses it holds, under
  the same rules.
- Every stop is recorded in `README.md` with the count and the files counted.

## 11. Placement

Two units, appended in the implementation pull request to the governance unit records in the form
`main` has then (`governance/units.json`, or one file per unit such as
`governance/units/<experiment>/<unit>.json` if that layout is on `main` by then). Neither is placed.

- **`finite-graphs/package`**, proposed for `model-kernel`: one problem, the meaning of a finite
  graph and its decisions, with proven relations to the earlier graph experiments. Not
  `evidentc-core`: it requires experiments. Whether it should become shared is a later assessment.
- **`finite-graphs-mathlib/bridge`**, proposed for `shared-math`: reusable statements relating the
  model to mathlib. Expected gap, recorded now: `math.dependency-closure` is not met while it
  requires `finite-graphs` (and through it certifying-bfs, semiring-graph and evidentc); the
  assessment will list it as unmet, and it is not relaxed.

## 12. Out of scope

A universal graph IR; public packaging; generated code through evidentc; GPU execution; any
performance claim (build time and memory are recorded as observations of one machine only);
storage layouts (edge lists, CSR, dense) beyond the relation P-REP; relations to `graph-generators`
and `reachability-lfp` (recorded unknown, not attempted: a later pull request may state them);
`Digraph` walks; mathlib's multigraph or quiver notions; degree, coloring, connectivity beyond
reachability; algorithms other than the decision `reachB`; numerical error (weights are exact
`Nat`); target observations (no target code is produced).

## 13. What would refute the hypotheses, and deviations

- H1 to H10, B1 to B6: a counterexample, reported as such; the statement is not weakened to fit it.
- H11: a vector on which the generator and the oracle differ, or the two oracle methods differ,
  reported with the case.
- A control that does not behave as stated is reported with its values.
- A finding that the executable package needs mathlib or a noncomputable definition for some
  hypothesis is reported as such, and that hypothesis is recorded unknown; the boundary of
  section 3 is not moved.

A criterion that is not met is reported as unmet, not relaxed. Any change to a definition,
hypothesis, vector family, cap or rule after this document is a deviation, recorded in `README.md`
with its reason; this document is not edited.
