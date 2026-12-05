# batch-failures: pre-registration

This document was written before any definition or proof of the experiment. It fixes the
hypotheses, the scope, the acceptance criteria and the falsification controls of the first
phase, so that the results in `README.md` can be read against it. It is not updated as the
experiment changes; a later deviation is recorded in `README.md` with its reason.

## 1. Question

A scalar computation can return a declared success or failure (experiments/failure-outcomes:
`Outcome`, `Decl`, first-error precedence, `Satisfies`). When many such computations run as a
batch, possibly concurrently and in an unknown order, what is observed, and which
observations are faithful to a sequential reference? Can partial success, the scope of
invalidation, propagation to dependent computations and the aggregation of several failures
be stated as definitions in ordinary Lean, with theorems that hold for every permitted
schedule, and with controls that each fail the stated property?

## 2. Scope (phase 1)

- A batch is a list of inputs and a scalar implementation `α → Outcome β ε` of
  failure-outcomes. The scalar outcome, its failure identity (the name) and payload are
  reused; no second scalar error language is defined.
- The sequential reference is the scalar implementation applied to each element in input
  order. A schedule is a list of element indices in the order in which invocations complete;
  a grouping is a list of groups of indices. Concurrent execution is modelled, as in
  experiments/storage-lowering, by sequential orders of whole invocations: every invocation
  writes only its own cell. A permitted schedule holds every index of the batch; a
  permutation is one example, and a schedule that repeats an index models duplicate
  processing.
- Observations: per-element results; an all-or-nothing result (all values, or the failure
  at the minimum failing input index with its identity and payload); aggregate-only results.
- Invalidation scope: element, group, dispatch; and a dependent stage whose output reads a
  declared list of inputs of the previous stage.
- Precedence: scalar precedence (inside one element: failure-outcomes' first-error),
  input-index precedence (across elements: the smallest failing index), completion order
  (across elements: the first to complete), which is schedule dependent.
- Aggregations: any-error; union of failure identities as a bit set over declared
  positions; a count bounded by saturation; the minimum failing input index with an
  identity element (an `Option`, and a sentinel outside the index range); first error by
  completion order as a control.
- Proofs in Lean core with evidentc, failure-outcomes and monoid-scan as path dependencies;
  no mathlib.

Out of scope for this phase, stated as deferred in `README.md`: a declarative notation for
scope and propagation, Rust and WGSL/WESL realizations and their status layouts, workgroup
synchronization and barriers, recovery and staged re-execution, host/device transitions,
measured costs, maximum severity, external WebGPU and device failures.

## 3. Hypotheses

- **H1 (schedule independence of per-element results).** For every scalar implementation,
  every batch and every schedule that holds each index of the batch (in any order, any
  grouping, with repetitions), the per-element observation equals the sequential reference.
  In particular, a successful element is observed with its value whatever the other
  elements return.
- **H2 (scalar correctness lifts).** If the scalar implementation satisfies a declaration
  (`Satisfies`) and every element is in the declared space, every observed cell is admitted
  by the declaration at its input.
- **H3 (precedence).** The all-or-nothing observation computed from the per-element store of
  any permitted schedule equals the sequential early-exit reference (input-index
  precedence). First error by completion order is not schedule independent.
- **H4 (invalidation and dependency).** Under each invalidation scope, an observed success is
  a success of the reference and every failure of the reference is observed (not lost, not
  replaced). A dependent output is a success exactly when every input it reads succeeded,
  and then its value depends only on those inputs (partial success is valid for it); an
  output that reads a failed input is never a success.
- **H5 (information).** An aggregate-only observation loses information: there are two
  batches with the same aggregate and different per-element observations; so it is not a
  realization of the per-element contract, but it realizes the coarser contracts that
  factor through it.
- **H6 (laws).** Any-error, union, saturating count and minimum index are associative,
  commutative, and have an identity; any-error, union and minimum index are idempotent;
  saturating count is not idempotent; first error by completion order is associative with an
  identity, idempotent, and not commutative. With associativity, commutativity and an
  identity, the fold over any permutation and any grouping equals the sequential fold; with
  idempotence as well, duplicate processing does not change it.

## 4. Acceptance criteria

1. H1, H2, H3 (first part), H4 and H6 (positive parts) are theorems for all batches and
   schedules of the stated kind, not for samples.
2. Every falsification control of section 5 has a theorem that the property it targets
   fails for it, with a concrete counterexample decided by the kernel or a general proof.
3. `Axioms.lean` reports only `propext`, `Classical.choice` and `Quot.sound`; no
   `native_decide`, no mathlib, no `sorry`; every Lean process under 4 GiB.
4. Each module stays at about 50 theorems or fewer.

A criterion that is not met is reported as unmet, not relaxed.

## 5. Falsification controls

- **lost errors**: a schedule that omits an index; an any-error impostor that reports no
  error.
- **reordered precedence**: first error by completion order against input-index precedence.
- **all-error impostor**: invalidating the whole dispatch where element scope is declared
  (successful independent outputs are lost).
- **all-success impostor**: an observation that replaces failures by a default value.
- **invalid partial results**: a dependent stage that substitutes a default for a failed
  input and reports a success.
- **order-dependent aggregation**: first error by completion order (not commutative).
- **count overflow**: a count that wraps modulo its bound reports no failure for a batch
  with failures.
- **sentinel collisions**: a minimum-index aggregate whose "no failure" sentinel is an index
  in range.
- **duplicate processing**: a schedule that processes an element twice changes the
  saturating count.
- **too narrow identity set**: a failure identity without a bit position is lost from the
  union.

## 6. What would refute the hypotheses

- H1 or H2 is refuted by a permitted schedule whose observation differs from the reference
  or is not admitted.
- H3 or H4 is refuted by a schedule or batch where the stated equality or implication fails.
- H6 is refuted for an operation by a counterexample to a law claimed for it, and the
  schedule-independence claim by a permutation or grouping with a different fold.

## Note added 2026-12-05 (dependencies)

This note does not change the hypotheses, the scope, the criteria or the controls above. Section
2 names monoid-scan as a path dependency. The package no longer requires it: the summary of a
group and the fold lemmas that this package used from `MonoidScan.Scan` are now
proven in `BatchFailures.Laws` (`summary`, `op_foldl`, `op_summary`), with the statements of
`foldl_groups` and `schedule_independent` unchanged up to that name. The remaining path
dependencies are evidentc and failure-outcomes.

## Note added 2026-12-05 (failure outcomes from evidentc)

This note does not change the hypotheses, the scope, the criteria or the controls above.
Sections 1 and 2 and the note above name failure-outcomes as a path dependency. Its semantics
(`Outcome`, `Decl`, `Decl.Admits`, `Satisfies`, `checkAt`) moved to the shared evidentc library
as `Evidentc.Outcomes`, unchanged except for the namespace (`FailureOutcomes` became
`Evidentc.Outcomes`). The package now imports `Evidentc.Outcomes` and requires evidentc only;
the statements of the theorems are unchanged up to that namespace.

## Addendum, 2026-12-05: a lowered batch with result buffer and aggregates

Written before any definition or proof of this phase. The sections and notes above are
unchanged and still govern the first phase; this addendum adds a second phase and does not
replace any hypothesis, criterion or control above. Of the items that section 2 leaves out,
this phase takes up one part of "Rust and WGSL/WESL realizations and their status layouts":
a sequential realization, in one array of `u32` words, of the per-element observation, of the
union of failure identities as a bit mask and of the minimum failing index with a sentinel.
Every other item left out above stays out.

### B.1 Question and scope

Can the observation model of the first phase be realized in the indexed `u32` programs of the
shared evidentc library (`Evidentc.Ir.IndexedProgram`), lowered to Rust and WGSL by the checked
lowerings of that library, with a theorem that the lowered code leaves in its buffer exactly
the per-element observation (`observe`) and the aggregates (`failureSet`, `minSentinel`) of
the first phase?

- Element: a pair `(a, b)` of `u32` words; scalar computation `a + b` with two declared
  failures in this order of precedence: `overflow` (the sum wraps; payload the wrapped sum),
  then `limit` (the sum exceeds a constant bound `L`; payload the excess over `L`); otherwise
  success with the sum. The outcome is `Evidentc.Outcomes.Outcome`, as in the first phase.
- Layout: one array of `4N + 2` words for a batch of `N` elements: the `N` first operands, the
  `N` second operands, `N` status words (`0` for success, `k + 1` for the identity at position
  `k` of the declared list `[overflow, limit]`), `N` value words (the value, or the payload of a
  failure), one bit-mask word and one sentinel word.
- Program: one loop over the elements writes the status and value words; a second loop reads
  the status words back and folds them into the bit mask (bitwise or) and the minimum failing
  index, with the sentinel `N` for "no failure"; the two words are then stored.
- Proofs for every `N` with `1 ≤ N` and `4N + 2 < 2^32`, and every content of the array
  (the output words included, so that no initialization of the result buffer is assumed).
  Runs with `N = 8`.
- Execution is sequential: the Rust function takes `&mut [u32; 4N + 2]`, the WGSL function a
  `ptr<function, array<u32, 4N + 2>>`, both called once. No storage buffer, no invocation per
  element, no workgroup, no barrier, no atomic, and no GPU run.
- Lean core and evidentc only, as in the first phase; the Rust driver and the independent
  oracle are written in this experiment; nothing from another experiment is used.

### B.2 Hypotheses

- **H7 (the lowered buffer realizes the observation; first phase H1, H2).** For every `N` and
  every array of `4N + 2` words, the IR program leaves the operand words unchanged, and the
  status and value words decode to the reference over the batch of operand pairs; hence, for
  every schedule that covers the batch, the decoded cells are the per-element observation
  `observe (run f xs σ) N` of the first phase (`observe_run`).
- **H8 (the lowered aggregates; first phase H5, H6 and `failureSet_bit`,
  `minSentinel_decode`).** In the same run, the bit-mask word is `failureSet` of the reference
  for the declared identities (so its bit `k` is set exactly when some element failed with the
  identity at position `k`), and the sentinel word is `minSentinel N` of the reference, which
  decodes to `minFailingIndex`. The same holds for the program whose aggregation loop visits
  the elements in reverse order, as the laws of the first phase predict for associative,
  commutative operations with an identity.
- **H9 (targets).** Proven: whenever the checked lowerings of evidentc succeed, the Rust and
  WGSL functions leave the words of the IR program (from `toRust?_run`, `toWgsl?_run`), for
  every `N`; the lowerings succeed for `N = 8` (decided by the kernel). Tested: rustc
  (`-Dwarnings`) compiles the Rust; a driver written in this experiment runs it on vectors
  printed from the Lean reference and reports the verdict `pass`; a Python implementation
  written from the specification above, not from the Lean model, computes the same words for
  every vector; naga validates the WGSL. The WGSL is not executed.
- **H10 (controls).** Each control of B.4 is refuted in Lean on a concrete batch decided by the
  kernel, and the driver reports the verdict `fail` for it.

### B.3 Acceptance criteria

1. H7, H8 and the proven part of H9 are theorems for every `N` in the range of B.1 and every
   array, not for samples; the lowering succeeds for `N = 8` by a theorem.
2. The tested part of H9 and the driver verdicts of H10 are checked by `check.sh` and recorded
   with `scripts/tested-claims.py`, with a teeth check (a recorded count changed by one must
   fail verification).
3. Every control of B.4 has a theorem and a driver verdict `fail`; a control that passes is
   reported as such, not removed.
4. The criteria 3 and 4 of section 4 apply to the new modules; every theorem and claim of the
   first phase stays, with the same statement.
5. The dependency closure of the unit of this phase for `evidentc-core` is `evidentc` and
   `evident-std` only (`scripts/placement-collect.py graph`).

A criterion that is not met is reported as unmet, not relaxed.

### B.4 Falsification controls

- **lost failure**: the aggregation loop runs over `N - 1` elements; on a batch whose only
  failure is the last element, the bit mask and the sentinel report no failure.
- **reordered non-commutative aggregation**: an aggregate that keeps the status of the first
  failing element it visits (first error by completion order of the first phase), with the
  visiting loop in reverse order; on a batch with different failures at the first and the last
  element it reports the last identity, not the one at the minimum failing index. The same
  aggregate visited in input order is compared as the contrast.
- **sentinel collision**: the sentinel `N - 1`, inside the index range; a batch with no failure
  and a batch whose only failure is the last element give the same sentinel word.

### B.5 What will not be claimed

Nothing about concurrent or GPU execution, the WGSL memory model, storage buffers, atomics or
workgroups; nothing about the WGSL function's behaviour beyond the WGSL AST semantics of
evidentc and naga's validation; nothing about other element types, other scalar computations,
sizes other than those proven or run, sparse failure records, recovery, or the printers of the
lowerings (which are not proven).
