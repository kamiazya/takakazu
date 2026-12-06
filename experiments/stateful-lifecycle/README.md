# stateful-lifecycle

A compiled step is usually called once per invocation. An application that iterates a computation
calls it repeatedly and keeps the state between the calls. This experiment states the lifecycle of
such a stateful component as a contract in Lean, over the explicit step of the 1-D heat equation of
[`experiments/heat-grid`](../heat-grid/README.md) (`HeatGrid.next`, required as a Lake path
dependency and not redefined), proves its invariant over every sequence of operations, and tests a
hand-written CPU host that calls the generated Rust step, and GPU hosts that keep the state in
GPU buffers and run the generated WGSL step, against the Lean model.

The question, the hypotheses, the acceptance criteria and the negative controls were fixed before
the implementation in [PREREGISTRATION.md](PREREGISTRATION.md), and those of the GPU part, which
it deferred, before the GPU host in [PREREGISTRATION-gpu.md](PREREGISTRATION-gpu.md). Neither is
changed afterwards.

## The contract

A component holds instances, numbered in the order of creation. A live instance keeps its initial
cells, its committed cells, its version (the number of steps committed since creation or the last
reset) and at most one pending step. A step passes three distinct points:

- **submitted**: `submit` hands out a ticket, numbered across the whole component;
- **completed**: `complete` is the report that the work of the submitted step finished, with
  success (the result is `HeatGrid.next` of the committed cells) or with a fault (no result);
- **committed**: `commit` of a completed step makes its result the committed state and adds one to
  the version. `discard` drops a completed or faulted step instead.

`query id v` observes the committed state of version `v` only; `reset` restores the initial cells
at version 0; `dispose` ends the instance. Every unsupported transition returns a typed failure and
leaves the component unchanged: `uninitialized`, `disposed`, `bad_init`, `busy`, `idle`,
`stale_ticket`, `already_completed`, `not_completed`, `step_failed`, `not_committed`,
`stale_version`. The full table is section 3 of PREREGISTRATION.md; the Lean definition is
`StatefulLifecycle.transition` (`StatefulLifecycle/Model.lean`), and `StatefulLifecycle.apply`
returns the old component with every failure, so no failure can change it.

A submitted step blocks `reset`, `dispose` and `discard` (`busy`), as work in flight that still
reads and writes the instance's state would. A fault has exactly one permitted transition here:
the committed state stays as it was.

## Theorems

`Comp.Inv P` (`StatefulLifecycle/Theorems.lean`) is the invariant: for every live instance, the
initial cells have `P.n` cells and the committed cells equal `HeatGrid.steps P version init` (the
representation relation over the history of committed steps); a completed result equals
`HeatGrid.next P` of the committed cells; pending tickets are below the next ticket and differ
between instances; the slots never created are exactly those numbered `count` or more. Every
theorem holds for every parameters `P` of heat-grid.

| Theorem | Statement |
|---|---|
| `empty_inv`, `transition_inv`, `apply_inv` | the empty component satisfies `Inv`, and every operation, valid or not, preserves it |
| `final_inv`, `prefix_inv` | `Inv` holds after every prefix of every sequence of operations from the empty component, queries interleaved anywhere |
| `observed_state_sound` | every state observed in any sequence from the empty component answers a `query` of version `v` of a live instance and equals `HeatGrid.steps P v` of its initial cells (through `results_getElem?`, `state_of_query`, `query_sound`) |
| `query_unchanged` | a `query` changes nothing |
| `apply_error` | every failure leaves the component unchanged |
| `fresh_fails`, `disposed_fails`, `disposed_stays` | an operation on an instance never created fails with `uninitialized`, on one disposed of with `disposed`; a disposed instance stays disposed under every operation |
| `init_bad`, `submit_busy`, `submitted_busy`, `commit_submitted`, `commit_faulted`, `complete_twice`, `ticket_fails`, `query_uncommitted` | each unsupported transition of the table returns its failure |
| `advance_only_by_commit_or_reset` | under `Inv`, an operation changes the committed cells or the version of an instance only by committing that instance's completed step (its result, version + 1) or by resetting it (initial cells, version 0) |
| `incomplete_no_advance` | while the pending step is submitted or faulted no operation advances the version; while it is submitted none changes the committed cells or the version |
| `frame`, `init_frame`, `foreign_ticket_fails` | an operation that names one instance leaves every other unchanged; `init` changes only the slot it creates; the ticket pending at one instance fails `complete`, `commit` and `discard` at every other |
| `reset_restores` | after a `reset`, the instance holds its initial cells at version 0, and a `query` of version 0 returns them |
| `three_points_distinct` | for `HeatGrid.defaultParams` and the cells `[0, 0, 0, 256, 0, 0, 0, 0]`: version 1 is `not_committed` after the submission and after the completion, and after the commit it is `[0, 0, 64, 128, 64, 0, 0, 0]` (`rfl`, decided by the kernel) |

The proofs use Lean core only, with the axioms `propext`, `Classical.choice` and `Quot.sound`; no
`native_decide`, `bv_decide` or `sorry`. The step itself is the Rust function `heat_advance` that
heat-grid lowers from `HeatGrid.loopProgram HeatGrid.defaultParams`; `HeatGrid.advanceRust_run`
proves that its AST leaves `HeatGrid.next` in the array. Nothing is proven about the host that
calls it.

## The CPU host and the differential test

`host.rs` is written by hand from the table of PREREGISTRATION.md, not from the Lean code. Each
instance keeps two buffers: the committed one and a scratch buffer. A successful `complete` copies
the committed cells into scratch and runs the generated `heat_advance` on it; a fault leaves scratch
partly written; `commit` swaps the two buffers (ping-pong). The Rust host and the Lean model share
only the text format of the trace.

`lake exe generate trace` runs 1000 pseudo-random sequences of 64 operations each on the compiled
Lean model (`StatefulLifecycle.apply`) and prints every operation with its expected result.
SplitMix64 from a fixed seed drives the choices, which read the component so that valid operations
are frequent: mostly a live instance, mostly its pending ticket and its current version, with other
instances, tickets, versions and initial states of 7 and 9 cells mixed in; at most 4 instances are
created per sequence. `host.rs` runs each sequence on a new host and compares every result. The
trace must contain every operation, observation and failure of the contract, and `host.rs` counts
them independently of `generate coverage`; the two counts must agree.

The negative controls are variants of the host, selected with `--mutant`, each of which must
differ from the trace in at least one sequence:

| Variant | What it breaks |
|---|---|
| `stale-state` | the step computes from the scratch buffer as the last swap left it, not from the committed cells |
| `wrong-instance` | `commit` stores the result into the instance created last |
| `uninitialized-buffer` | `init` leaves the committed buffer zero-filled (safe Rust has no uninitialized memory; zero stands in) |
| `overlapping-step` | `submit` is accepted while a step is pending |
| `missing-completion` | `commit` of a step that has not completed publishes the scratch buffer |
| `failed-commit` | `commit` of a faulted step publishes the partly written scratch buffer |
| `reset-keeps-state` | `reset` sets version 0 but keeps the committed cells |
| `use-after-dispose` | `dispose` leaves the instance live |

A copy of the trace with one result changed must also fail the comparison, with exactly one
mismatched operation.

The generator's weights were changed once, after the first count of the coverage (in which half of
the operations named an instance never created) and before the host was first run; the
pre-registration fixes the size and the coverage of the trace, not its distribution.

## The GPU hosts

`experiments/gpu-conformance/run-lifecycle.sh` (run by hand on Mesa lavapipe, not in CI; the
details are in the section on stateful-lifecycle of
[the README of gpu-conformance](../gpu-conformance/README.md)) runs `src/bin/lifecycle.rs` of
gpu-conformance on the same trace. The step there is the WGSL `heat_advance` that heat-grid
generates (`HeatGrid.advanceWgsl_run` proves its AST), unchanged, in a hand-written compute entry.
The contract's bookkeeping (instances, versions, tickets, failures) is written once; where the
cells live is a realization:

- **resident**: each instance owns two storage buffers (ping-pong) and a staging buffer, from
  `init` to `dispose`. A ticket is bound to the queue submission of its dispatch. `complete`
  blocks on that submission (`Device::poll`, `PollType::Wait` with its index) and reports only once
  the `Queue::on_submitted_work_done` callback of that submission has run, so a submission is
  never taken as a completion. An injected fault overwrites half of the scratch buffer after the
  work completed and leaves the committed buffer alone; `commit` swaps the roles of the buffers.
- **fresh**: the cells on the host, three buffers allocated and the cells uploaded and read back
  per step; the completion signal is the map callback of the staging buffer.
- **in place**: one buffer, written at `submit`. It cannot meet the contract (a query after
  `complete`, a `discard` or a fault must still see the committed cells); it is a negative control
  on the trace and is only measured where every step is committed at once.

Both the resident and the fresh host give the model's result on all 64000 operations (0
mismatched, cells bit for bit) and report no completion without its signal. The nine variants of
section 5 of PREREGISTRATION-gpu.md are detected: eight by the trace, and
`submission-as-completion` only by the count of completions without a signal, because on the
single queue of wgpu every later copy or dispatch is ordered after the step: the observations
cannot show a missing wait. That count varies between runs (wgpu also runs work-done callbacks
during later submissions), so the record keeps what detected each variant and puts the count under
the keys `measured.`, which are not compared. Criterion 5 of PREREGISTRATION-gpu.md put only the
times under those keys; this count was added to them after the second run gave another number,
and is a deviation from it. The 0 completions without a signal of the resident and the fresh host
are compared, and a measured run fails on any. A second deviation: section 2 says that every
submission belongs to exactly one ticket, query or reset, but `reset` writes the committed buffer
with `Queue::write_buffer`, which makes no submission of its own (wgpu runs the write before the
next submission on the queue). `PREREGISTRATION-gpu.md` was committed one second before the
implementation, so the history of the branch does not show that it was written first.

The measured device work per step is fixed (fresh: 3 buffers, 1 upload, 1 readback, 1 dispatch,
1 submission; resident and in place: 1 dispatch and 1 submission, no allocation or transfer) for
8, 16 and 32 cells and 16 and 256 steps, with the final cells equal to the CPU's. The times per
step are information about lavapipe (software Vulkan on the CPU of the machine of the run), kept
under the keys `measured.` of `experiments/gpu-conformance/records/lifecycle.json`; with one
invocation per step they are dominated by the submission and the wait, and they are not a result
about GPUs. heat-grid's generator refuses grids of 48 and 64 cells, so 32 is the largest.

## Claims

`lake exe generate manifest` prints the claims, each placed by target and layer
(`Evidentc.Report.placedClaimsJson`): proven claims of the model (`lifecycle_invariant`,
`observations_committed_only`, `three_points_distinct`, `failures_explicit`,
`no_advance_without_completion`, `instance_identity`, `reset_restores`), the proven Rust AST of the
step from heat-grid (`rust_ast_denotes_model`) with the assumed faithfulness of the Rust semantics
and printer, the tested claims `rust_output_parses`, `cpu_host_matches_model` and
`cpu_host_negative_controls` (with the counts that `check.sh` verifies through
`scripts/tested-claims.py`), the tested GPU claims `gpu_host_matches_model`,
`gpu_host_negative_controls` and `gpu_realization_counts` (verified against the committed record
`experiments/gpu-conformance/records/lifecycle.json` of run-lifecycle.sh, which CI does not
repeat), and claims of status `unknown`: that the hosts realize the contract on every sequence
(`host_contract_all_sequences`; they are tested on the sequences above only), the GPU claims on a
physical GPU (`gpu_physical_device`), and device loss, allocation failure and outstanding readers
of a mapped buffer (`gpu_device_loss_allocation_failure`).

Not covered here: device loss, allocation failure and outstanding readers (wgpu validation rejects
a copy into a mapped buffer); a physical GPU; another Vulkan driver; derived values that may be
cached or evicted; partial commits, retries and the outcomes of declared failures beyond
"unchanged". wgpu zero-fills a new buffer, so the variant uninitialized-device-buffer reads zeros,
not undefined memory. The model is about one component in one process; nothing persists across a
process restart or a device loss.

## Running

```sh
bash experiments/stateful-lifecycle/check.sh
```

It builds the proofs, checks the axioms of the 48 theorems of `Axioms.lean`, compiles the emitted
`heat_advance` with rustc (`scripts/check-generated.sh`), runs `host.rs` against the trace, the
changed trace and the eight variants, and verifies the tested claims of the manifest with
negative controls, the GPU claims against the committed record of
`experiments/gpu-conformance/run-lifecycle.sh` (run it by hand, on lavapipe, to renew the record:
`bash experiments/gpu-conformance/run-lifecycle.sh`; when it differs, copy its
`out/lifecycle-record.json` over the record and update `gpuRunDate`, `gpuPlatform` and
`gpuMutantDetections` in `Main.lean`). It needs rustc 1.97.1 (`RUSTUP_TOOLCHAIN=1.97.1`, the version CI pins) and naga
(for the self-test of the shared checker).
