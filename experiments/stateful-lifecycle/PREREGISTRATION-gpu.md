# stateful-lifecycle: pre-registration of the GPU part

This document was written after the Lean model, the proofs and the CPU host of
[PREREGISTRATION.md](PREREGISTRATION.md) and before any code of the GPU host. It fixes the
question, the design choices, the hypotheses, the acceptance criteria, the negative controls and the
measurements of the GPU part, which section 6 of PREREGISTRATION.md deferred. PREREGISTRATION.md is
not changed. This document is not updated as the experiment changes either; a later deviation is
recorded in `README.md` with its reason.

## 1. Question

Can a hand-written Rust host that keeps the state of each instance in GPU buffers, and runs the WGSL
`heat_advance` that `experiments/heat-grid` generates, realize the same lifecycle contract (section 3
of PREREGISTRATION.md, unchanged: the same operations, observations and failures, the same trace
format), with `complete` tied to the real completion of the GPU work and never to its submission;
are the GPU-specific mistakes of such a host detected; and what do repeated calls cost in buffer
allocations, transfers, dispatches and time for a fresh allocation per step, resident ping-pong
buffers and an in-place update, measured on Mesa lavapipe (software Vulkan)?

## 2. Scope and design

- The device is Mesa lavapipe through wgpu 30.0.2 (the versions that `experiments/gpu-conformance`
  pins in its Cargo.lock), Vulkan backend. It is software Vulkan running on the CPU; nothing here is
  evidence about a physical GPU, which is recorded as not run.
- The step is the WGSL `heat_advance` of `lake exe generate wesl` of experiments/heat-grid
  (`HeatGrid.defaultParams`: 8 cells, held ends; `--n 16` and `--n 32` for the measurements), not
  edited. A hand-written compute entry wraps it: one invocation copies the source buffer into a
  function variable, calls `heat_advance` on it, and stores the variable into the destination
  buffer (a second entry for the in-place realization reads and writes one buffer).
- The host is a new binary of `experiments/gpu-conformance` (`src/bin/lifecycle.rs`), run by a new
  opt-in script `run-lifecycle.sh` with its own record `records/lifecycle.json`. It is written from
  section 3 of PREREGISTRATION.md and from this document, not from the Lean code or `host.rs`.
- **Buffer ownership.** The resident host owns, per instance, two storage buffers (ping-pong:
  committed and scratch), two bind groups (one per direction) and one staging buffer for queries;
  they are created at `init` and destroyed at `dispose`. Buffers are not shared between instances.
  The initial cells stay on the host (for `reset`).
- **Tickets and submissions.** `submit` encodes one dispatch (committed to scratch) and submits it
  to the queue; the ticket is bound to that submission and to a flag set by
  `Queue::on_submitted_work_done` registered right after it. Every submission belongs to exactly one
  ticket, query or reset.
- **Completion.** `complete id t ok` waits for the submission of ticket `t`
  (`Device::poll` with `PollType::Wait` for its submission index) and requires the work-done flag to
  be set before it reports anything. A submission is never taken as its completion. With `ok` 0 a
  fault is injected after the work completed: the second half of the scratch buffer is overwritten
  (`0xDEADBEEF`, as in `host.rs`) and `faulted t` is reported; the committed buffer is not touched.
- **Commit** swaps the roles of the two buffers (no copy); `discard` drops the pending step;
  `query` copies the committed buffer into the staging buffer, waits for its mapping and compares
  nothing on the device; `reset` writes the initial cells into the committed buffer.
- **Fresh realization.** A second host keeps the committed and scratch cells on the host and, per
  `submit`, allocates a source buffer (uploading the committed cells), a destination buffer and a
  staging buffer, dispatches and copies the result to staging; `complete` waits for the mapping of
  the staging buffer (the completion signal here is the buffer map callback) and reads it back.
- **In place.** A third realization keeps one buffer per instance and computes into it at `submit`.
  It cannot meet the contract (a query between `complete` and `commit`, a `discard` or a fault must
  still see the committed cells), so it is run on the trace only as a negative control and measured
  only on the workload of section 6, where every step is committed before anything else happens.
- Not in this part: device loss, allocation failure, outstanding readers of a mapped buffer (wgpu
  validation rejects a copy into a mapped buffer), a physical GPU, derived values that may be cached,
  partial commits and retries. These stay `unknown` in the manifest.

## 3. Hypotheses

- **G1 (GPU realization, tested).** On every operation of the trace of PREREGISTRATION.md
  (`lake exe generate trace`, 1000 sequences of 64 operations), the resident host and the fresh host
  each give the same observation or failure as the Lean model; observed cells are equal bit for bit.
- **G2 (completion, tested).** Every `complete` that reports `completed` or `faulted` returns only
  after the work-done flag (resident) or the map callback (fresh) of the ticket's submission is set;
  the host counts the reports for which it was not, and the count is 0.
- **G3 (controls).** Each variant of section 5 is detected.
- **G4 (measurements, information only).** On the workload of section 6, the three realizations
  reach the same final cells as the CPU iteration of the generated Rust `heat_advance`, and the
  counts of allocations, transfers, dispatches and submissions are those of section 6.

## 4. Acceptance criteria

1. `run-lifecycle.sh` builds the host with `cargo build --release --locked` and runs it on lavapipe.
2. G1: 0 mismatched operations for both the resident and the fresh host, with every kind of
   operation, observation and failure covered and the same counts per kind as `generate coverage`.
   A copy of the trace with one result changed fails with exactly one mismatched operation.
3. G2: the count of reports without a completion signal is 0 for both hosts.
4. G3: every variant is detected: by the comparison with the trace (at least one sequence differs),
   or, for `submission-as-completion` only, by the count of G2 (above 0). Which of the two detected
   each variant is recorded.
5. G4: 0 mismatched cells for every realization, grid size and step count; the counts per step equal
   those of section 6. Times are recorded under keys `measured.` and are not compared between runs.
6. The record of the run equals the committed `records/lifecycle.json`, the date and the keys
   `measured.` apart. The tested GPU claims of the manifest of stateful-lifecycle cite the record
   and are verified by `scripts/tested-claims.py`, with a teeth check, in
   `experiments/stateful-lifecycle/check.sh`.

A criterion that is not met is reported as unmet, not relaxed.

## 5. Negative controls (variants of the resident host)

- **uninitialized-device-buffer**: `init` creates the committed buffer without writing the initial
  cells into it (wgpu zero-fills a new buffer, so zero is what is read; uninitialized device memory
  is not reachable through wgpu);
- **submission-as-completion** (missing synchronization): `complete` reports without waiting for the
  ticket's submission;
- **shared-scratch** (overlapping writes): every instance's step writes one scratch buffer of the
  component, and `commit` copies it into the instance's committed buffer, so that two submitted
  steps of two instances write the same buffer;
- **in-place** (premature reuse of the ping-pong buffer): the step writes the committed buffer
  itself at `submit`;
- **stale-bind-group** (missing ping-pong flip): `submit` always uses the bind group of the first
  direction, so after an odd number of commits it reads the old state and writes the committed
  buffer;
- **stale-read**: `query` reads the buffer that was committed before the last `commit`;
- **failed-commit**: `commit` of a faulted step is accepted and publishes the scratch buffer that
  the injected fault overwrote;
- **fault-in-committed**: the injected fault overwrites the committed buffer instead of the scratch
  buffer (a fault that changes committed state);
- **wrong-binding**: `submit` binds the committed buffer of the instance created last as the source.

The controls are inconclusive if a variant is not detected; that is reported, not hidden.

## 6. Measurements

For grids of 8, 16 and 32 cells (held ends, `p = 64`, `s = 8`) and 16 and 256 steps, one instance is
created from fixed pseudo-random cells below 2^24 and taken through `steps` cycles of `submit`,
`complete` (success) and `commit`, then queried once. Each configuration is run 5 times; the median
time per step (from the first `submit` to the end of the final `query`) is recorded. The counts per
step, from the hosts' counters, are expected to be:

| Realization | Buffers created | Uploads | Readbacks | Dispatches | Submissions |
|---|---|---|---|---|---|
| fresh | 3 | 1 | 1 | 1 | 1 |
| resident ping-pong | 0 | 0 | 0 | 1 | 1 |
| in place | 0 | 0 | 0 | 1 | 1 |

plus, once per run, what `init` and the final `query` need: for the resident host 3 buffers (two
storage buffers and the staging buffer) and 1 upload at `init`, and 1 readback with 1 submission for
the `query`; for the in-place host the same with one storage buffer fewer; for the fresh host
nothing (its cells stay on the host). The totals per run are recorded and compared.
The times are information about lavapipe on the machine that ran it (software Vulkan on a CPU), not
a property of the realizations on a GPU.
