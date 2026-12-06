# stateful-lifecycle

A compiled step is usually called once per invocation. An application that iterates a computation
calls it repeatedly and keeps the state between the calls. This experiment states the lifecycle of
such a stateful component as a contract in Lean, over the explicit step of the 1-D heat equation of
[`experiments/heat-grid`](../heat-grid/README.md) (`HeatGrid.next`, required as a Lake path
dependency and not redefined), proves its invariant over every sequence of operations, and tests a
hand-written CPU host that calls the generated Rust step against the Lean model.

The question, the hypotheses, the acceptance criteria and the negative controls were fixed before
the implementation in [PREREGISTRATION.md](PREREGISTRATION.md), which is not changed afterwards.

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

## Claims

`lake exe generate manifest` prints the claims, each placed by target and layer
(`Evidentc.Report.placedClaimsJson`): proven claims of the model (`lifecycle_invariant`,
`observations_committed_only`, `three_points_distinct`, `failures_explicit`,
`no_advance_without_completion`, `instance_identity`, `reset_restores`), the proven Rust AST of the
step from heat-grid (`rust_ast_denotes_model`) with the assumed faithfulness of the Rust semantics
and printer, the tested claims `rust_output_parses`, `cpu_host_matches_model` and
`cpu_host_negative_controls` (with the counts that `check.sh` verifies through
`scripts/tested-claims.py`), and two claims of status `unknown`: that the host realizes the contract
on every sequence (`host_contract_all_sequences`; it is tested on the sequences above only), and a
host that keeps the state resident in GPU buffers (`gpu_resident_lifecycle`).

Not covered here: the GPU host and its controls (an uninitialized device buffer, a queue submission
taken as its completion, overlapping writes of two submissions, outstanding readers, another
instance's buffer, device loss, allocation failure) and every measurement; derived values that may
be cached or evicted; partial commits, retries and the outcomes of declared failures beyond
"unchanged". The model is about one component in one process; nothing persists across a process
restart or a device loss.

## Running

```sh
bash experiments/stateful-lifecycle/check.sh
```

It builds the proofs, checks the axioms of the 48 theorems of `Axioms.lean`, compiles the emitted
`heat_advance` with rustc (`scripts/check-generated.sh`), runs `host.rs` against the trace, the
changed trace and the eight variants, and verifies the tested claims of the manifest with a
negative control. It needs rustc 1.97.1 (`RUSTUP_TOOLCHAIN=1.97.1`, the version CI pins) and naga
(for the self-test of the shared checker).
