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
