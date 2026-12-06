# failure-transitions

A computation of a stateful component can end in more ways than success and one fault: a failure
that its input determines, a retry inside a declared budget, a stale cache entry, a refused
allocation, a device fault after which the device is usable, and a device loss after which it is
not. This experiment states, in Lean, which transition of the component each of those outcomes is
allowed to make, proves for every sequence of operations that no failed or incomplete computation
advances committed state or publishes a cache entry outside that transition, and tests a
hand-written CPU host that injects each outcome against the Lean model.

The question, the hypotheses H1 to H16, the acceptance criteria and the negative controls were
fixed before the implementation in [PREREGISTRATION.md](PREREGISTRATION.md), which is not changed
afterwards; the deviations are listed [below](#deviations-from-the-pre-registration).

## Composition

The component has two parts, which are the components of two earlier experiments, required as
Lake path dependencies and not redefined:

- the **heat part** (`Comp.heat`) is a `StatefulLifecycle.Comp` of
  [`experiments/stateful-lifecycle`](../stateful-lifecycle/README.md): instances whose committed
  cells are the heat state of [`experiments/heat-grid`](../heat-grid/README.md);
- the **pattern part** (`Comp.pat`) is a `DerivedReuse.Comp` of
  [`experiments/derived-reuse`](../derived-reuse/README.md): instances with the tile pattern of
  [`experiments/tile-pattern`](../tile-pattern/README.md), their computations and the cache.

A transition of this layer (`FailureTransitions.transition`, `FailureTransitions/Model.lean`)
returns, besides its observation, the operations of the two parts that it applies (`Eff.hops`,
`Eff.pops`); `Comp.run` applies them with `StatefulLifecycle.final` and `DerivedReuse.final`. So
each part changes only through its own `apply`, and the invariants and observation theorems of the
two experiments hold for the parts by their own proofs (`heat_reachable`, `pat_reachable`,
`heat_inv`, `pat_inv`, `observed_state_sound`, `observed_value_sound` in
`FailureTransitions/Compose.lean`). What the layer adds:

- **heat jobs** of `k` steps (`1 ≤ k ≤ K`) with a commit mode `all` or `prefix`; a commit of `n`
  steps applies `n` cycles `submit`, `complete true`, `commit` of stateful-lifecycle;
- the **declared failure** of the step: `stepDecl`, an `Evidentc.Outcomes.Decl` over the committed
  cells with one failure `range` of kind `realization` (a cell at or above `2^(32 - s)`, the first
  such cell as payload), decided from the state, not injected;
- **injected outcomes**: `ok`, `retry r` (within or beyond the bound `R`), `fault j` at a
  completion; `ok` or `resource` at an allocation; `lose` as an operation;
- a **stale-cache policy** (`recompute`, the behaviour of derived-reuse, or `fail`);
- **lost instances** of each part, on which every operation but `reinit` and `dispose` fails with
  `device_lost`.

Composition gaps, recorded as the pre-registration asks:

- **No refinement against stateful-lifecycle's pending step.** The single pending step of
  stateful-lifecycle is the fragment of this layer with `k = 1`, mode `all` and the injections
  `ok` and `fault`; no theorem here relates the two. The layer holds its jobs itself and the heat
  part never has a pending step of its own (a field of `Inv`).
- **No cache of values derived from the heat part.** The two parts are side by side; the cache
  holds pattern values only, and a commit invalidates nothing. A cache over the committed heat
  state would need its own model.

## Theorems

Every theorem below is for every heat-grid parameters `P`, every `R` and `K`, and every component
that satisfies `Inv` (where it takes one); the theorems of the sequence form are for every sequence
of operations. `Axioms.lean` lists all 139 theorems of the package; each depends only on
`propext`, `Classical.choice` and `Quot.sound` (27 on all three, the rest on fewer).

| Hypothesis | Theorems | Statement |
|---|---|---|
| H1 | `empty_inv`, `transition_inv`, `apply_inv`, `final_inv`, `prefix_inv`; `empty_fullInv`, `transition_fullInv`, `apply_fullInv`, `final_fullInv`, `prefix_fullInv` (`FailureTransitions/Liveness.lean`) | `Inv` and `FullInv` hold for the empty component, are preserved by every operation (valid or not), and hold after every prefix of every sequence. `Inv` contains `StatefulLifecycle.Comp.Inv P` and `DerivedReuse.Comp.Inv` of the parts, no pending step in the heat part, heat jobs of at least 1 step with tickets below the counter, and the range facts used by H11; `FullInv` adds heat jobs of at most `K` steps, heat jobs only on live heat instances, and lost flags of each part only on live instances of that part |
| H2 | `heat_reachable`, `pat_reachable`, `heat_inv`, `pat_inv`, `observed_state_sound`, `observed_value_sound` | the heat part after a sequence is `StatefulLifecycle.final P empty (hopsOf …)` and the pattern part `DerivedReuse.final empty (popsOf …)`; through `StatefulLifecycle.final_inv`, `StatefulLifecycle.query_sound`, `DerivedReuse.final_inv` and `DerivedReuse.query_value`, every heat state observed is `steps v` of the initial cells, and every pattern value observed is `ref` of the current state |
| H3 | `heat_step`, `advance_only`, `incomplete_no_advance` | the committed cells or the version of a heat instance change only by a commit of a job with `commitSteps = some n` (then exactly `n` steps), a `reset_heat`, or a `reinit_heat` of a lost instance (initial cells, version 0); while the job may not be committed, the version does not grow |
| H4 | `commitSteps_spec`, `commit_prefix`, `commit_failed`, `declScan_spec`, `fault_position` | a commit after `failed t j … prefix`, `j ≥ 1`, leaves `steps j` and version `v + j`; after `failed … all` or `j = 0`, `step_failed`; the reported position is the declared position if it is at or before the fault, else the fault. `fault_position` closes by `rfl`: nearly by definition |
| H5 | `new_entry`, `publish_after_failure`, `completed_only_good` (through `DerivedReuse.new_entry`, `DerivedReuse.publish_faulted`, `complete_true_only`, `dr_completed_only`) | an entry enters the cache only by a `publish` of a computation that completed in derived-reuse with the current stamps, or a `query_value` miss with `ok`; after an operation, a computation is completed in derived-reuse only if it was before or the operation is `completeValue` of its instance with `ok` or `retry r`, `r ≤ R`; a computation completed with `retry r > R` or `fault j` is faulted in derived-reuse and its `publish` fails with `step_failed` |
| H6 | `transition_norm`, `retry_eq` | replacing every `retry r`, `r ≤ R`, by `ok` gives the same results and the same component after every prefix of every sequence. This holds almost by definition (the model reads an injection only through `Inj.good`); the evidence that a host realizes it is the control `retry-double-apply` |
| H7 | `stale_fails`, `query_ref`, `stale_not_served` (through `DerivedReuse.stale_not_served`) | under `fail`, a query that finds an entry of its key with other stamps fails with `stale_cache`; under both policies a successful query answers `ref`, and a hit never serves a stale entry |
| H8 | `refused_unchanged`, `query_resource`, `query_ref` | an `init`, `submit` or `reinit` with `resource` fails and changes nothing; a `query_value` with `resource` gives the result of `ok`, the same component but the cache, and no new entry |
| H9 | `lose_heat`, `lose_pat`, `lost_heat_fails`, `lost_pat_fails`, `lost_heat_seq`, `lost_pat_seq`, `reinit_not_served` (through `DerivedReuse.stale_never_served_after_update`) | after `lose` every live instance is lost and heat jobs are dropped; along every later sequence in which every `reinit` and `dispose` of a lost instance fails, it stays lost and every other operation naming it fails with `device_lost`; after a successful `reinit_pattern`, no later hit, after any later sequence, serves an entry stored before it |
| H10 | `reset_restores`, `reinit_restores`, `reset_restores_pat`, `reinit_restores_pat` | after a successful reset or reinit of a heat instance: no job, the initial cells at version 0, `query_state id 0` returns them; of a pattern instance: no computation, its initial values, every `query_value` answers `ref` of that state |
| H11 | `step_satisfies`, `committed_exact` (through `HeatGrid.maxPrinciple_steps`) | `stepDecl P` and `stepOutcome P` satisfy `Evidentc.Outcomes.Satisfies` for the requirement that allows exactly `range`, for `n ≥ 1` and `1 ≤ s < 32` (nearly by definition: `transition` does not call `stepOutcome`; it finds the declared failure with `declPos`); under `P.stable` and `s < 32`, an instance of version at least 1 has initial cells below `2^(32 - s)` and its committed cells are the exact steps over `Nat` |
| H12 | `apply_error`, `heat_frame`, `pat_frame` | every failure leaves the component unchanged; an operation naming a heat instance leaves every other heat instance (slot, job, loss flag) and the pattern part unchanged; one naming a pattern instance leaves every other pattern slot and loss flag and the heat part unchanged |
| H13 | `example_decided` (`rfl`) | the sequence of section 4 of the pre-registration with `defaultParams`, `R = 2`, `K = 3` (`FailureTransitions/Example.lean`) |
| H14 | `commitOnFailure_refuted`, `lossRecoverable_refuted` (`rfl`) | the variant whose commit of a job failed in mode `all` applies its `k` steps commits version 2; the variant whose lost instance answers `query_state` answers it; the contract fails in both (`FailureTransitions/Mutants.lean`) |

## The CPU host and the differential test

`host.rs` is written from the tables of section 3 of the pre-registration, not from the Lean code.
It links the Rust functions emitted by the checked lowerings of the earlier experiments:
`heat_advance` (`lake exe generate rust-heat`, `HeatGrid.advanceRust_run`) and
`tile_pattern_masked_pixel` (`lake exe generate rust-pixel`, `TilePattern.pixelRust_eval`). It
realizes each injection rather than only its observation:

- memory comes from a capped allocator (`Vec::try_reserve_exact` against a budget); `resource`
  sets the budget to zero for that allocation, which is then refused;
- a heat job allocates a scratch buffer and a checkpoint and runs the steps one at a time,
  checking the declared failure on the input of each; `retry r` runs `min(r, R + 1)` attempts that
  each write the scratch buffer and are rejected, then, if `r ≤ R`, one from the committed cells;
  `fault j` stops while running step `min(j, k - 1)` and overwrites half of the scratch buffer; a
  commit takes the scratch buffer (all steps) or the checkpoint (a declared prefix);
- `lose` poisons every buffer of every live instance and marks it lost; `reinit` allocates new
  buffers and writes the host-held initial data into them.

`lake exe generate trace` runs 1000 pseudo-random sequences of 64 operations (SplitMix64 from a
fixed seed, at most 3 instances of each part, heat states of 7, 8 and 9 cells, about one state in
four with a cell at or above `2^24`, images of 1 to 3 pixels on a side) on the compiled Lean model.
On x86_64 Linux with rustc 1.97.1:

| | count |
|---|---|
| operations | 64000, 0 mismatched |
| direct mismatches on `query_value` | 0 |
| kinds covered (`generate coverage`, recounted by the host from the trace and its own state) | 86 of 86 |
| commits of a declared prefix | 29 |
| `query_value` misses whose key had an entry stored before the last `reinit_pattern` | 31 |
| `stale_cache` | 110 |

The kinds are the 23 operations, the injections, allocations, policies and modes, the three
causes, every observation and every failure, and the two situations of criterion 5.2 above.
A copy of the trace with the last cell of one heat state changed, and a copy with one
`device_fault` reported as `retry_exhausted`, are each rejected with exactly one mismatched
operation.

### Negative controls

Each variant is `host.rs --mutant VARIANT` on the same trace. Channels: **result** (another
observation or failure), **value** (another heat state or pattern value), **hit** (the same value
with the other hit flag), **direct** (a pattern value other than a direct call on the host's own
state).

| Variant | Sequences (of 1000) | result | value | hit | direct | Expected by section 6 |
|---|---|---|---|---|---|---|
| `commit-on-failure` | 276 | 1634 | 1 | 0 | 0 | result, then value — observed |
| `publish-on-failure` | 45 | 77 | 3 | 3 | 3 | result, then value and direct — observed |
| `retry-double-apply` | 52 | 128 | 26 | 0 | 0 | value on the heat part — observed |
| `stale-served` | 152 | 110 | 21 | 65 | 48 | result; value and direct — observed |
| `loss-recoverable` | 435 | 5305 | 69 | 28 | 0 | result — observed |
| `prefix-overcommit` | 28 | 81 | 7 | 0 | 0 | result and value — observed |
| `recovery-keeps-faulted-state` | 293 | 218 | 749 | 0 | 0 | value, and direct at the next miss — **direct not observed** |
| `fallback-in-place` | 279 | 1679 | 87 | 0 | 0 | result, then value — observed |

`recovery-keeps-faulted-state` is detected (by value and result), but not by the channel direct
that section 6 expected: the host's own pattern state keeps the poisoned values after the faulty
reinit, so a direct call on it agrees with the host's answer. Only the comparison with the model
sees the difference.

### Measured, for information

From the same run (not claimed; no prediction was made): per injection at a completion, the
operations and the calls of the two functions — `ok` 4733 operations, 1368 `heat_advance`, 302
`tile_pattern_masked_pixel`; `retry` within the bound 1155, 574, 174; beyond it 1209, 681, 261;
`fault` 2399, 561, 0. Losses dropped 69 committed steps (the sum of the versions of the heat
instances lost) and left 670 cache entries of lost pattern instances.

## Deviations from the pre-registration

1. **Ending the pattern computations of a loss.** Section 3 says that `lose` applies B `complete
   id t false` to every submitted pattern computation. The model and the host do it when the lost
   instance is reinitialized or disposed of (`drain`, then B `reset` or `dispose`), not at `lose`.
   In between the instance answers only `device_lost`, so no observation differs, but that
   equivalence is not proven. The host defers the drain in the same way, so on this point it is
   not independent of the model: the differential test cannot detect a difference that both
   share.
2. **H9 over sequences** (resolved). `lost_heat_seq` and `lost_pat_seq` take every sequence in
   which every `reinit` and `dispose` of the lost instance fails, as section 3 states ("until a
   `reinit` or `dispose` of that instance succeeds"); refused ones close with `refused_unchanged`.
3. **H10 for a lost pattern instance is stated for a successful `reinit_pattern`.** That it always
   succeeds (after `drain`, B `reset` finds no submitted computation) is not proven; the trace has
   no failed `reinit` of a lost pattern instance with `ok`.
4. **H12 on the pattern part** states the slots and loss flags of the other instances; the cache
   is shared, and a publication or a query of an instance replaces only the entry of its own key,
   as in derived-reuse, which is not restated here.
5. **H5** is three theorems: `new_entry` (an entry comes from a B `publish` of a B-completed
   computation, or a miss with `ok`), `completed_only_good` (an operation makes a computation
   B-completed only as a `completeValue` of its instance with `ok` or `retry r ≤ R`), and
   `publish_after_failure` (a completion with `retry r > R` or `fault j` makes the `publish`
   fail). They are per operation; their composition over a sequence is not a single theorem.
6. **The host runs the failing step of a declared failure.** On the step whose input is in
   `range`, the host runs `heat_advance` (the `u32` result may wrap) and keeps it in the scratch
   buffer, uncommitted; the checkpoint keeps the cells before it. The variant `prefix-overcommit`
   commits that buffer.
7. **The channel of `recovery-keeps-faulted-state`**: see above.
8. **The second situation of criterion 5.2** is counted as a `query_value` miss whose key had an
   entry stored before the last successful `reinit_pattern` of its instance (both the generator,
   from the model's cache, and the host, from its own).
9. **A `query_value` with `resource` in the host does not go through the capped allocator.** The
   host computes the value and removes the key from its cache (`query_value` in `host.rs`)
   instead of attempting an insertion that the allocator refuses. The observation is the same,
   but the refusal of a cache insertion by the allocator is not exercised.

## What is proven, tested and assumed

| Claim | Status | Evidence |
|---|---|---|
| H1 to H14 | proven | the theorems above; `Axioms.lean` |
| the Rust ASTs of `heat_advance` and `tile_pattern_masked_pixel` denote the models | proven | `HeatGrid.advanceRust_run`, `TilePattern.pixelRust_eval` |
| the Rust semantics of evidentc agree with rustc; the printers print the ASTs | assumed | as in heat-grid and tile-pattern |
| the emitted Rust compiles without warnings | tested | `scripts/check-generated.sh rust` |
| the host gives the model's results and the direct values on the trace (H15) | tested | `host.rs` on 64000 operations |
| each variant of the host is detected (H16) | tested | `host.rs --mutant`, with the channel noted above |
| the host realizes the contract on every sequence | unknown | the host is not proven |
| a reinit of a lost pattern instance always succeeds | unknown | not proven (deviation 3) |
| ending the pattern computations of a lost instance at its reinit or dispose observes the same as at `lose` | unknown | not proven (deviation 1) |
| failure transitions on a GPU (a device refusal, fault or loss on lavapipe or a physical GPU) | unknown | not run; left to a later pre-registration |

## Running

```bash
bash experiments/failure-transitions/check.sh
```

It needs Lean (elan), rustc and naga. It builds the package with every Lean process under
4 GiB of virtual memory, prints the axioms of the 139 theorems, generates the two Rust functions,
the trace, the coverage and the manifest, runs the host and its variants, and verifies the tested
claims of the manifest (`tested-claims.txt`).
