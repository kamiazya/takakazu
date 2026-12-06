# stateful-lifecycle: pre-registration of the lifecycle contract on the CPU

This document was written before any definition, proof or host code of the experiment. It fixes
the question, the scope, the semantics, the hypotheses, the acceptance criteria and the negative
controls of the first part (a Lean model of the lifecycle and a CPU host), and names the controls
that are left to a later run on a GPU, so that the results in `README.md` can be read against it.
It is not updated as the experiment changes; a later deviation is recorded in `README.md` with its
reason.

## 1. Question

A generated kernel computes one step of a bounded iterative computation, here one explicit step of
the 1-D heat equation of `experiments/heat-grid` (`HeatGrid.next`). An application calls it
repeatedly and keeps the state between the calls. Can the lifecycle of such a stateful component
(create an instance, step it, query it, reset it, dispose of it) be stated as a small contract in
Lean, with:

- instance identity: an operation names the instance it is for, and never changes another one;
- a step split into three distinct points: submitted, completed and committed, so that only a
  committed step is observable, and a step that failed or did not complete never advances the
  committed state;
- a representation relation over histories: the committed state of an instance equals the
  reference (`HeatGrid.steps`) applied to its initial state as many times as steps were committed
  since it was created or last reset;
- explicit, typed failures for every unsupported transition, which leave the component unchanged;

with the invariant proven to hold after every prefix of every sequence of operations (queries
interleaved), and can a hand-written CPU host that calls the generated Rust step be shown, by a
differential test against the Lean model, to give the same observations and failures, with each
negative control below detected?

## 2. Scope

- The step is `HeatGrid.next` of `experiments/heat-grid`, required as a Lake path dependency
  (Lean core and evidentc only, no mathlib). It is not redefined. The model is stated for every
  parameters `P : HeatGrid.Params`; the CPU host and the differential test use the shipped
  parameters `HeatGrid.defaultParams` (8 cells, `p = 64`, `s = 8`, held ends) and the Rust function
  `heat_advance` that the checked lowering of heat-grid produces for them (`HeatGrid.advanceRust_run`
  proves that its AST leaves `HeatGrid.next` in the array).
- One component holds any number of instances, numbered `0, 1, 2, …` in the order of creation.
  Tickets of submitted steps are numbered `0, 1, 2, …` across all instances of the component.
- Out of this part: a GPU host, buffers on a device, synchronization with a device queue,
  measurements of any kind, derived values that may be cached or evicted, partial commits, retry,
  device loss and allocation failures. The failure of a step here is a single outcome, `faulted`,
  reported at completion; the only transition it allows is that the committed state is unchanged.
- Lean core, evidentc and heat-grid only; every Lean process under 4 GiB of virtual memory; no
  `native_decide`, no `bv_decide`, no `sorry`.

## 3. Semantics

A component starts with no instances and the next ticket `0`. An operation returns either an
observation or a failure. Every failure leaves the component exactly as it was. Except `init`,
every operation names an instance `id`, which is resolved first:

- `id` was never created: failure `uninitialized`;
- `id` was disposed of: failure `disposed`;
- otherwise the operation acts on that live instance, which has its initial cells, its committed
  cells, its version (the number of steps committed since creation or the last reset) and at most
  one pending step: none, `submitted t`, `completed t` (with its result) or `faulted t`.

| Operation | Pending step / condition | Result | Effect |
|---|---|---|---|
| `init u` | `u` has `n` cells | `created id`, `id` the number of instances created before | new instance: initial and committed cells `u`, version 0, no pending step |
| `init u` | otherwise | failure `bad_init` | none |
| `submit id` | none | `submitted t`, `t` the next ticket | pending `submitted t`; next ticket `t + 1` |
| `submit id` | any | failure `busy` | none |
| `complete id t ok` | `submitted t`, `ok` true | `completed t` | pending `completed t` with result `HeatGrid.next P committed` |
| `complete id t ok` | `submitted t`, `ok` false | `faulted t` | pending `faulted t` |
| `complete id t ok` | `completed t` or `faulted t` | failure `already_completed` | none |
| `commit id t` | `completed t` (result `r`) | `committed v + 1`, `v` the version | committed cells `r`, version `v + 1`, no pending step |
| `commit id t` | `submitted t` | failure `not_completed` | none |
| `commit id t` | `faulted t` | failure `step_failed` | none |
| `discard id t` | `completed t` or `faulted t` | `discarded t` | no pending step |
| `discard id t` | `submitted t` | failure `busy` | none |
| `complete`, `commit`, `discard` with ticket `t` | none | failure `idle` | none |
| `complete`, `commit`, `discard` with ticket `t` | a pending step with another ticket | failure `stale_ticket` | none |
| `query id v` | `v` equals the version | `state v cells` (the committed cells) | none |
| `query id v` | `v` below the version | failure `stale_version` | none |
| `query id v` | `v` above the version | failure `not_committed` | none |
| `reset id` | `submitted t` | failure `busy` | none |
| `reset id` | otherwise | `reset` | committed cells the initial cells, version 0, no pending step |
| `dispose id` | `submitted t` | failure `busy` | none |
| `dispose id` | otherwise | `disposed` | the instance is disposed of |

`complete` is the report of the device (or of the CPU standing in for it) that the work of a
submitted step has finished, with success or with a fault; it is not issued by the submitter's
wish. A submitted step that has not completed blocks `reset` and `dispose`, as work in flight
that still reads and writes the instance's state would.

## 4. Hypotheses

- **H1 (inductive preservation).** An invariant `Inv` of the component (the representation
  relation for every live instance, every initial state of `n` cells, every pending result equal
  to `HeatGrid.next P` of the committed cells, every pending ticket below the next ticket and
  distinct between instances, and the instances created being exactly those below the count)
  holds for the empty component and is preserved by every operation, valid or not. Hence it holds
  after every prefix of every sequence of operations.
- **H2 (observations).** Every `state v cells` observed in any sequence of operations from the
  empty component is `HeatGrid.steps P v` of the initial cells of that instance; a `query` changes
  nothing.
- **H3 (explicit failures).** Every failure leaves the component unchanged. Each unsupported
  transition of the table returns its failure: an operation on an instance never created
  (`uninitialized`) or disposed of (`disposed`, and an instance once disposed of stays so under
  every later operation); `submit` while a step is pending, and `reset`, `dispose` or `discard`
  while one is submitted (`busy`); `commit` of a submitted step (`not_completed`) and of a faulted
  one (`step_failed`); `query` of a version above the committed one (`not_committed`); a ticket
  that is not the instance's pending one (`stale_ticket`, `idle`), including every ticket pending
  at another instance.
- **H4 (no advance without a completed step).** An operation changes the committed cells or the
  version of a live instance only if it is a `commit` of that instance's completed step (and then
  the committed cells become its result and the version grows by one) or a `reset` of that
  instance (and then they become the initial cells and version 0). In particular, while the
  pending step is submitted or faulted, no operation advances the version.
- **H5 (instance identity).** An operation that names instance `a` leaves every other instance
  unchanged; `init` changes no existing instance.
- **H6 (reset).** After a `reset`, the committed cells are the initial cells and a `query` of
  version 0 returns them.
- **H7 (CPU realization, tested).** A hand-written Rust host, written from section 3 and not from
  the Lean code, keeps each instance in two buffers (committed and scratch; a completed step is
  computed into scratch by the generated `heat_advance`, and a commit swaps the two), and returns,
  on every operation of the test sequences, the same observation or failure as the Lean model.

## 5. Acceptance criteria

1. H1 to H6 are Lean theorems for every parameters, every component satisfying `Inv` and every
   operation (H1, H2: every sequence of operations), not for samples. Every theorem is listed in
   `Axioms.lean`, and only `propext`, `Classical.choice` and `Quot.sound` are reported.
2. A concrete sequence (create, submit, query of the next version, complete, query, commit,
   query) is decided by the kernel (`decide` or `rfl`) and shows the three points distinct: the
   next version is `not_committed` after the submission and after the completion, and observable
   only after the commit.
3. The Lean model, compiled (`lake exe`), produces the expected trace of 1000 pseudo-random
   sequences of 64 operations each (from a fixed seed, with up to 4 instances, valid and invalid
   operations mixed, and initial states of 7, 8 and 9 cells). The trace covers every operation,
   every observation and every failure of section 3 at least once; the counts are printed and
   recorded.
4. The Rust host, compiled with `rustc -Dwarnings` together with the emitted `heat_advance`,
   gives the same observation or failure as the trace on every operation: 0 mismatches.
5. Every negative control of section 6 makes the differential test report at least one mismatching
   sequence; the number is recorded. A copy of the trace with one observation changed must fail
   the comparison.
6. The tested claims of the manifest are verified by `scripts/tested-claims.py`, with a teeth
   check; `bash experiments/stateful-lifecycle/check.sh` and
   `python3 -I scripts/lint-experiments.py --strict .` pass.

A criterion that is not met is reported as unmet, not relaxed.

## 6. Negative controls

Tested in this part, each as a variant of the CPU host selected by a command-line option and run
on the same trace (each must be detected by the comparison, criterion 5):

- **stale state**: the step computes from the scratch buffer as left by the last swap (the state
  of the previous version) instead of from the committed cells;
- **wrong instance**: `commit` stores the result into the instance created last instead of the
  named one;
- **uninitialized buffer**: `init` leaves the committed buffer zero-filled instead of copying the
  initial cells (safe Rust has no uninitialized memory; zero is the stand-in);
- **overlapping step**: `submit` is accepted while a step is pending, replacing it;
- **missing completion**: `commit` of a submitted step that has not completed is accepted, and
  publishes the scratch buffer as it is;
- **failed-state commit**: `commit` of a faulted step is accepted, and publishes the scratch
  buffer, which the fault left partly written;
- **reset**: `reset` sets the version to 0 but keeps the committed cells;
- **use after dispose**: `dispose` reports success but leaves the instance live.

Deferred to the GPU part (not run here, and not claimed): an uninitialized device buffer, missing
synchronization between a queue submission and a read of its result (a submission taken as its
completion), overlapping writes of two submissions to one buffer, outstanding readers of a buffer
that is reused, wrong binding of another instance's buffer, device loss, allocation failure, and
the comparison of fresh allocation and transfer, resident ping-pong and in-place updates, measured
on Mesa lavapipe and labelled as software Vulkan; a physical GPU is recorded as not run.

## 7. What would refute the hypotheses

- H1 to H6 are refuted by a component satisfying `Inv` and an operation (or a sequence of
  operations) for which the stated property fails; such a counterexample would make the proof
  impossible, and the experiment reports the property as refuted with the counterexample.
- H7 is refuted, for the tested sequences, by an operation on which the Rust host and the Lean
  model differ; it is then reported with the sequence and the operation.
- The controls are inconclusive if a variant of section 6 is not detected; the trace is then not
  strong enough for that control, which is reported, not hidden.
