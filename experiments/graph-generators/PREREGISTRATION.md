# graph-generators: pre-registration

This document was written before any definition, proof, generator or check of the experiment,
and before the graphs of the test generator of `experiments/certifying-bfs` (on the branch
`certifying-bfs`, not merged) were generated or looked at. Of that branch, only its README was
read, for its stated distribution of test graphs (713 graphs: 200 dense, 300 sparse, 200
"disconnected" with two parts, 13 edge cases, one of which has no vertex). The document fixes the
question, the definitions, the hypotheses, the predictions with numbers, the controls and the
stopping rule, so that the results in `README.md` can be read against it. It is not updated as the
experiment changes; a later deviation is recorded in `README.md` with its reason.

## 1. Question

The size of a test graph says little about what it exercises: topology (connected or not, with
or without cycles), self-loops, repeated edges and an isolated source matter. Can generators of
bounded families of finite directed graphs be written in Lean so that:

- every graph they produce is proven to satisfy a stated family specification (soundness);
- which graphs they can produce at all (support) is characterized separately from how likely
  each graph is (distribution), proven where cheap and otherwise refuted or left unknown;
- a structural coverage measure tells which classes of graphs a set of test graphs exercises,
  with the classes that no graph can belong to excluded by proof;
- shrinking keeps a counterexample inside its family;
- malformed inputs are generated and counted separately from the well-formed families?

## 2. Definitions (fixed before any code)

- **Graph.** `n : Nat` vertices `0, …, n - 1` and a list of directed edges `(u, v)`. Self-loops
  `(v, v)` and repeated edges (the same ordered pair more than once) are representable; whether a
  family allows them is part of its specification. A graph is the labelled edge list: two lists
  with the same edges in another order are different values, and isomorphic graphs are different
  values. Nothing is quotiented by edge order or by isomorphism in this experiment.
- **Well-formed.** `0 < n` and every endpoint is below `n`. Every other graph is malformed.
- **Walk.** A list of vertices in which every two consecutive vertices are joined by an edge
  (directed walk) or by an edge in either direction (undirected walk).
- **Weakly connected.** For every `v < n`, some undirected walk goes from `0` to `v`.
- **Acyclic.** No directed walk of at least one edge starts and ends at the same vertex.
- **Self-loop.** Some edge `(v, v)`. **Repeated edge.** The edge list has a duplicate.
- **Isolated source.** No edge has the endpoint `0` (vertex `0` is the designated source).
- **Family specification.** Bounds `minN ≤ n ≤ maxN` and `m ≤ maxM` (`m` the length of the edge
  list) and, for each of the five properties above, required, forbidden or unconstrained.
  `Satisfies spec g` is well-formedness, the bounds and the five constraints, and is decidable.
  These definitions are stated as propositions about walks, not by an algorithm, and do not
  mention any generator. Decision procedures are separate functions with proven equivalences.
- **Choice sequence.** A generator reads a list of natural numbers; a draw below `b` takes the
  next number modulo `b`. A seed is expanded into a choice sequence by a fixed pseudo-random
  generator, so every vector is reproducible from its seed.
- **Structural class.** A size bucket of `n` (`1`, `2–4`, `5–16`, `≥ 17`) and the five properties
  (weakly connected, acyclic, self-loop, repeated edge, isolated source): 4 × 2^5 = 128 classes.
  Classes are taken of well-formed graphs only.

## 3. Hypotheses

- **H1 (decision).** Bool decision procedures for weak connectivity and acyclicity (iterated
  neighbourhoods, at most `n` rounds) are proven equivalent to the definitions of section 2, for
  every graph. The equivalence needs a pigeonhole argument (a walk with more than `n - 1` edges
  over `n` vertices repeats a vertex).
- **H2 (soundness).** For each generator and every choice sequence, every graph it returns
  satisfies the specification it is run with, for the specifications it supports:
  - an unconstrained generator (`n`, `m`, endpoints drawn directly) for specifications with only
    bounds;
  - a connected generator (vertex `v ≥ 1` joined to a parent `p < v` in a drawn direction, then
    extra edges) for "weakly connected required";
  - an acyclic generator (a drawn rank below `n` for each vertex; a drawn pair becomes the edge
    from the lower to the higher rank, and is dropped when the ranks are equal) for "acyclic
    required";
  - a disconnected generator (vertices split into `[0, k)` and `[k, n)` with `1 ≤ k < n`, edges
    only inside each part) for "weakly connected forbidden";
  - a filter around a base generator (rejection with a bounded number of tries) for every
    specification.
  A specification outside a generator's supported set is refused (the generator returns nothing),
  not approximated.
- **H3 (support, separately from distribution).**
  - The unconstrained generator is complete: every well-formed graph within the bounds is the
    output of some choice sequence (proven).
  - The acyclic generator is complete: every acyclic graph within the bounds is the output of some
    choice sequence, as a labelled edge list in its order (target: proven, through a ranking by
    the longest walk ending at each vertex).
  - The connected and disconnected generators are not complete for labelled graphs: a proven
    counterexample each (the path `0 – 2 – 1` on three vertices is weakly connected, but vertex `1`
    has no neighbour below it; the graph on three vertices with the edge `(0, 2)` is disconnected,
    but its parts are not intervals).
  - The filter around a complete base generator is complete for every specification, given enough
    tries (proven).
  - An exhaustive enumerator for small bounds lists exactly the graphs that satisfy a
    specification (`g` is listed if and only if `Satisfies spec g`, proven), as labelled edge
    lists.
  - Distribution is not proven. It is measured and recorded only: acceptance rates of the filter
    and the histogram of classes of the generated vectors.
- **H4 (classes).** Every well-formed graph falls in one of exactly 57 feasible classes (proven:
  the other 71 are impossible, because an acyclic graph has no self-loop, a weakly connected graph
  with `n ≥ 2` has no isolated source, and a graph with one vertex is weakly connected and either
  has no edge or only self-loops). Each of the 57 is witnessed by a generated graph (tested).
- **H5 (shrinking).** A shrinker that tries removing an edge and removing a vertex (with the
  vertices above it relabelled down by one) accepts a candidate only if it still satisfies the
  specification and still fails the property under test; its result satisfies both (proven) and
  is smaller. Removing an edge preserves acyclicity, the absence of self-loops and of repeated
  edges and an isolated source, and removing a vertex preserves acyclicity (target: proven;
  otherwise tested and labelled tested). Removing an edge can break weak connectivity; how often
  it does on the vectors is measured.
- **H6 (independent oracle).** A Python checker written from section 2, not from the Lean code
  (union-find for weak connectivity, Kahn's algorithm for acyclicity), finds the class that Lean
  computed for every vector, every valid vector satisfying its specification, and every malformed
  vector malformed: 0 mismatches.
- **H7 (malformed inputs).** A separate generator makes 201 malformed vectors: 1 graph with
  `n = 0` and no edge, and 50 each with `n = 0` and edges, a tail out of range, a head out of
  range, and both out of range. The validator rejects every one (proven for the generator; tested
  on the vectors in Lean and Python). They are counted separately and never classified.

## 4. Prediction: coverage of the test graphs of certifying-bfs

The 713 graphs of the generator of `experiments/certifying-bfs` (branch `certifying-bfs`, at the
commit that is measured, recorded with it) are generated by running that branch's generator in a
temporary checkout outside this experiment, converted, and classified by this experiment's
classifier. Its source vertex is moved to label `0` by swapping the labels `0` and `s` (an
isomorphism, which changes no other property). Nothing of that branch is copied into this
experiment, and this experiment does not depend on it to build or check.

Predictions:

- exactly 1 of the 713 graphs is malformed (`n = 0`), and 712 are classified;
- between 30 and 45 of the 57 feasible classes are covered;
- all 3 feasible classes with `n = 1` are covered;
- the class "weakly connected, acyclic, no self-loop, repeated edge, source not isolated" is not
  covered in either of the buckets `5–16` and `≥ 17`.

A prediction that fails is reported as refuted, with the observed numbers.

## 5. Vectors

For each of the 57 feasible classes, a specification that requires exactly that class (its five
properties required or forbidden, `n` in the bucket intersected with `1–24`, `maxM = 2 · maxN`) is
run through the filter around the base generator that fits it (acyclic, connected, disconnected
or unconstrained) for 20 seeds, at most 400 tries each. Prediction: at least 50 of the 57 classes
are generated at least once. Unconstrained families (only bounds) and the four constructive
generators are also run on 200 seeds each. Every count is printed by the generator and verified
against the manifest.

## 6. Negative controls

- **Connected generator without its tree edge to the last vertex**: the vectors of the mutant
  must contain graphs that the Satisfies check rejects (count > 0).
- **Acyclic generator that keeps a pair in drawn order regardless of rank**: the same (count > 0).
- **Coverage counter with the dimension "repeated edge" removed**: on the same vectors it must
  report fewer distinct classes than the full counter.
- **Oracle teeth**: a copy of the vectors with one class bit flipped must make the Python checker
  report exactly one mismatch.
- **Tested-claims teeth**: a manifest with one count changed must fail verification.

## 7. Acceptance criteria

1. The theorems of H1–H5 that are targets hold in Lean, for every graph, specification and choice
   sequence, listed in `Axioms.lean`, with only `propext`, `Classical.choice` and `Quot.sound`.
   No `sorry`, no `native_decide`, no `bv_decide`. Lean core and evidentc only, no mathlib.
2. H6 and H7 hold on the vectors with 0 mismatches.
3. Every control of section 6 detects its change.
4. `check.sh`, `python3 -I scripts/lint-experiments.py --strict .` and
   `experiments/placement-policy/check.sh` pass.

A criterion that is not met is reported as unmet, not relaxed.

## 8. Stopping rule

- The Lean source is expected to need about 1500 lines. If it passes 2500 lines, or any Lean
  process needs more than 4 GiB, the work stops; what is proven is reported, and the rest is
  reported as not proven.
- H1 (the pigeonhole argument) and the completeness of the acyclic generator are each attempted
  within about 250 lines. Past that, the statement is recorded as unknown, the decision
  procedures are then the definitions used by the classifier, and the Python oracle is their only
  evidence; this is reported as a deviation.
- Vertex removal preserving acyclicity is attempted within about 150 lines; otherwise tested.

## 9. Out of scope

Weighted graphs, undirected graph types, isomorphism classes (nauty-style canonical forms) and
counting up to isomorphism, uniform sampling or any proven distribution, generation of graphs
for a particular algorithm under test, GPU execution, Rust generators, and any change to
Evidentc or to the certifying-bfs branch.
