# failure-transitions: pre-registration of failure-dependent transitions of a stateful component

This document was written before any definition, proof or host code of the experiment. It fixes
the question, the scope, the semantics, the hypotheses, the acceptance criteria and the negative
controls, so that the results in `README.md` can be read against it. It is not updated as the
experiment changes; a later deviation is recorded in `README.md` with its reason.

## 1. Question

`experiments/stateful-lifecycle` states the lifecycle of a component whose instances keep
**semantic state** (the cells of the heat step of `experiments/heat-grid`) that only a committed
step changes; a step there fails in one way only, `faulted`, and its one permitted transition is
that the committed state stays as it was. `experiments/derived-reuse` attaches a cache of
**derived values** (the per-pixel tile pattern of `experiments/tile-pattern`) whose entries a
completed computation **publishes**, and a faulted computation never does.

A computation can end in more ways than success and one fault. `experiments/failure-outcomes`
(now `Evidentc.Outcomes`) declares failures of a function with a predicate, a payload and a kind
(`mathematical`, `realization`, `resource`) and first-error precedence; it separates them from
external faults, which it does not model. `experiments/batch-failures` distinguishes
all-or-nothing from partial results and input-index precedence from completion order. Neither
models a state that persists across calls.

Can the outcomes of a computation of such a component be distinguished:

- **success**;
- a **declared failure** of the step, determined by its input through an `Evidentc.Outcomes.Decl`
  (not chosen by the host);
- an **internal retry** that succeeds within a declared bound, or exhausts it;
- a **stale cache** entry, detected and recomputed, or failed explicitly, by a declared policy;
- a **resource failure** (an allocation refused);
- an **external device fault**, after which the device is still usable;
- a **device loss**, after which no device state of the instances it held is usable;

each with a declared transition of the component (state unchanged; a declared partial commit of
a prefix of steps; reinitialization required; or an explicit failure), such that, proven in Lean
for every sequence of operations, no failed or incomplete computation advances committed state
or publishes a valid cache entry outside its declared transition, a retry is observationally one
successful attempt, a reset or a reinitialization restores the required semantics, a lost
instance fails explicitly until it is reinitialized or disposed of, and the invariants of
stateful-lifecycle and derived-reuse still hold? And does a hand-written CPU host that injects
each outcome, compared with the Lean model on a differential trace, detect each negative control
of section 6?

## 2. Scope

- **Composition, not a third mirror.** The package requires `experiments/stateful-lifecycle` and
  `experiments/derived-reuse` as Lake path dependencies (and through them heat-grid and
  tile-pattern), and changes neither. The component of this experiment has two parts:
  - the **heat part** is a `StatefulLifecycle.Comp`. It is changed only by
    `StatefulLifecycle.apply` with operations of that experiment;
  - the **pattern part** is a `DerivedReuse.Comp` (instances, semantic state, jobs and the cache).
    It is changed only by `DerivedReuse.apply` with operations of that experiment.

  The model of this experiment adds a layer that decides, from the outcome of each computation,
  which operations of the two parts to apply. So the invariants and theorems of both experiments
  hold for the two parts by their own proofs (H2), not by re-proving them here.
- **What the layer adds of its own.** The pending work of the heat part is held by the layer,
  not by `StatefulLifecycle.Pending`: a job of `k` steps carries its outcome and its commit mode,
  which `Pending` (one step, completed or faulted) cannot express. When the layer commits `j`
  steps, it applies `j` cycles `submit`, `complete ok`, `commit` of stateful-lifecycle to the heat
  part. The single pending step of stateful-lifecycle, with its outcomes `completed` and
  `faulted`, is the fragment of this layer with `k = 1`, mode `all` and the injections `ok` and
  `fault`; this experiment does not prove a refinement between the two, and the README records
  that as a gap. The pattern part keeps its own jobs; the layer forwards them.
- **The two parts are side by side.** Heat instances and pattern instances are separate, and
  each operation names its part. The cache holds values derived from the pattern part only. A
  cache of values derived from the committed heat state, where a commit would invalidate entries,
  would need a model of its own (a third mirror); it is not modelled, and the README records it as
  a gap. The two parts share one device: a device loss affects both.
- **The declared failure.** The step `HeatGrid.next` is declared, as an `Evidentc.Outcomes.Decl`
  over the committed cells, with one failure `range` of kind `realization`: some cell is at or
  above `2^(32 - s)`, with the index of the first such cell as payload. That is the complement of
  the domain where heat-grid proves that the `u32` step is the exact step (`cellNext_toNat`) and
  keeps the bound (`maxPrinciple_steps`), under `P.stable` and `s < 32`. The declaration is
  conservative: on some inputs in `range` the `u32` step still equals the exact one, so
  `Decl.Justified` is not claimed. The pixel function of tile-pattern is total and has no declared
  failure. No failure of kind `mathematical` arises in these workloads; one is not invented.
- **External outcomes are injected.** The outcomes that the environment decides (a retry, a
  resource failure, a device fault, a device loss) are inputs of the operations of the trace, as
  `ok` of `complete` is in stateful-lifecycle. A declared failure is not an input: the model and
  the host decide it from the state.
- **CPU only.** The host runs on the CPU and simulates the device: its buffers, its allocator
  (a budget that the injection exhausts) and its loss (a flag that poisons the buffers of every
  instance). Nothing in this part is evidence about a GPU. A GPU host on Mesa lavapipe is left to
  a later pre-registration (`PREREGISTRATION-gpu.md`), if one is written: an allocation refused
  through lowered device limits, captured as a validation error, would be a limit refusal, not
  memory exhaustion; a loss induced by `Device::destroy` would be one the application caused,
  not a driver fault; a real loss, hang or reset of a device cannot be induced on lavapipe and is
  recorded as `unknown`. A physical GPU is not run.
- Out of scope: concurrency between host threads; several devices; durable state across a
  process restart or a device loss (only the host-held initial data survive a loss); batches of
  independent elements with per-element failures (batch-failures); safety-gated compilation and
  certificates; the execution safety of the host itself (it is hand-written and tested, not
  proven); a numerical error bound (the values are exact integers).
- Lean core, evidentc, stateful-lifecycle and derived-reuse (with heat-grid and tile-pattern)
  only, no mathlib: nothing here needs real analysis or a library of mathlib. Every Lean process
  under 4 GiB of virtual memory; no `sorry`, `admit`, `native_decide`, `bv_decide` or new axioms.

## 3. Semantics

A component holds a heat part, a pattern part, a set of **lost** instances of each part, and the
heat jobs. Operations name their part: an instance number is that of `StatefulLifecycle` for the
heat part and that of `DerivedReuse` for the pattern part. Two constants are fixed for every
theorem: the retry bound `R` and the largest number of steps of a job `K`; the trace uses
`R = 2` and `K = 3`.

**Injections**, inputs of an operation:

- at `complete`: `ok`; `retry r` (`r ≥ 1` attempts failed transiently, then one succeeded);
  `fault j` (the device reported a fault while running step `j`, counted from 0; steps before `j`
  completed);
- at `init`, `submit` and `reinit` (an allocation), and at `query_value` (a cache insertion):
  `ok` or `resource`;
- `lose` is an operation of its own: the environment reports the loss of the device.

**Causes**, reported by a failed job: `declared name payload kind` (from the `Decl` of the step;
here `range`, the index of a cell, `realization`), `retry_exhausted` (kind `resource`: the
declared budget `R` was exceeded; as the budget of `experiments/failure-execution`, a handled
failure, not a crash), and `device_fault` (external). A device loss is not a cause of a job: it
ends every job of the instances it held.

**Resolution.** Every operation that names an instance resolves it as its part does
(`uninitialized`, `disposed`); then, if the instance is lost, every operation but `reinit` and
`dispose` fails with `device_lost` and changes nothing. Every failure leaves the whole component
unchanged. In the table, "A" is `StatefulLifecycle.apply` on the heat part and "B" is
`DerivedReuse.apply` on the pattern part, and `steps` is `HeatGrid.steps P`.

### Heat part

A live heat instance has at most one job: `submitted t k mode`, `completed t k mode`, or
`failed t j cause mode`, where `j` is the number of steps that completed before the failing one.
The **declared position** `d` of a job is the first `i < k` such that the `Decl` of the step
reports a failure on `steps i committed`, if any.

| Operation | Condition | Result | Effect |
|---|---|---|---|
| `init_heat u inj` | `inj = resource` | failure `out_of_memory` | none |
| `init_heat u ok` | otherwise | as A `init u` (`created id` or `bad_init`) | A `init u` |
| `submit_step id k mode inj` | `k = 0` or `k > K` | failure `unsupported` | none |
| `submit_step id k mode inj` | a job is pending | failure `busy` | none |
| `submit_step id k mode resource` | no job | failure `out_of_memory` | none |
| `submit_step id k mode ok` | no job | `submitted t`, `t` the next heat ticket | job `submitted t k mode` |
| `complete id t inj` | `t` not the job's ticket, or no job | failure `stale_ticket` or `idle` | none |
| `complete id t inj` | job completed or failed | failure `already_completed` | none |
| `complete id t (ok or retry r, r ≤ R)` | submitted, no declared position | `completed t` | job `completed` |
| `complete id t (ok or retry r, r ≤ R)` | submitted, declared position `d` | `failed t d (declared range i realization)`, `i` the first cell of `steps d committed` at or above `2^(32 - s)` | job `failed t d …` |
| `complete id t (retry r)`, `r > R` | submitted | `failed t 0 retry_exhausted` | job `failed t 0 …` |
| `complete id t (fault j)` | submitted; `j' = min j (k - 1)` | the earlier of `d` and `j'` fails: `failed t d (declared …)` if `d ≤ j'`, else `failed t j' device_fault` | job `failed` |
| `commit id t` | job `completed t k mode` | `committed (v + k)` | `k` cycles of A (`submit`, `complete ok`, `commit`); no job |
| `commit id t` | job `failed t j cause prefix`, `j ≥ 1` | `committed (v + j)` | `j` cycles of A; no job |
| `commit id t` | job `failed t j cause mode`, mode `all` or `j = 0` | failure `step_failed` | none |
| `commit id t` | job submitted | failure `not_completed` | none |
| `discard id t` | job completed or failed | `discarded t` | no job |
| `discard id t` | job submitted | failure `busy` | none |
| `query_state id v` | — | as A `query id v` | none |
| `reset id` | job submitted | failure `busy` | none |
| `reset id` | otherwise | `reset` | no job; A `reset id` |
| `reinit id inj` | not lost | failure `not_lost` | none |
| `reinit id resource` | lost | failure `out_of_memory` | none (still lost) |
| `reinit id ok` | lost | `reinitialized` | not lost; A `reset id`: the initial cells, version 0 |
| `dispose id` | job submitted, not lost | failure `busy` | none |
| `dispose id` | otherwise | `disposed` | no job, not lost; A `dispose id` |

`v` is the committed version of A. A commit applies the cycles of A to the committed cells, so
the committed cells after a commit of `j` steps are `steps j` of those before it (A's
representation relation); the partial result of the failing step is never committed. A `reset`
or `reinit` gives version 0, as in stateful-lifecycle, and the initial cells are host data that
a loss does not destroy.

### Pattern part

| Operation | Condition | Result | Effect |
|---|---|---|---|
| `init_pattern params image inj` | `inj = resource` | failure `out_of_memory` | none |
| `init_pattern …` `ok`, `set`, `write`, `invalidate`, `publish`, `discard`, `evict` | — | as B | B |
| `query_value id x y prof policy inj` | `policy = fail`, the cache holds an entry of the key `(id, x, y, prof)` whose stamps are not the current ones | failure `stale_cache` | none |
| `query_value id x y prof policy ok` | otherwise | as B `query` (a hit, or a miss that inserts `ref`) | B `query` |
| `query_value id x y prof policy resource` | otherwise | as B `query` | B `query`; after a miss, B `evict` of the key (the value is answered, the entry is not kept) |
| `submit_value id x y prof inj` | `inj = resource` (and the request in range) | failure `out_of_memory` | none |
| `submit_value id x y prof ok` | — | as B `submit` | B |
| `complete id t (ok or retry r, r ≤ R)` | B accepts | `completed t` | B `complete id t true` |
| `complete id t (retry r)`, `r > R` | B accepts | `failed t 0 retry_exhausted` | B `complete id t false` |
| `complete id t (fault j)` | B accepts | `failed t 0 device_fault` | B `complete id t false` |
| `reset id`, `dispose id` | not lost | as B | B |
| `reinit id inj` | not lost | failure `not_lost` | none |
| `reinit id resource` | lost | failure `out_of_memory` | none (still lost) |
| `reinit id ok` | lost | `reinitialized` | not lost; B `reset id`: the initial parameters and image, one fresh stamp |
| `dispose id` | lost | `disposed` | not lost; B `dispose id` |

The policy `recompute` is the behaviour of derived-reuse: an entry whose stamps are not current
is never served, and the value is recomputed. The policy `fail` reports such an entry instead.
A publication of a computation whose stamps changed fails with B's `stale_version` under both.

### Device loss

| Operation | Condition | Result | Effect |
|---|---|---|---|
| `lose` | — | `lost` | every live instance of both parts becomes lost; every heat job is dropped; every submitted pattern job gets B `complete id t false` |

A lost instance keeps its slot in its part. Its committed state there is not observable: every
operation on it but `reinit` and `dispose` fails with `device_lost`. `init_heat` and
`init_pattern` are accepted after a loss (the host is taken to have a new device); instances
created after the loss are not lost. `evict` names a key and no instance, and is accepted.

## 4. Hypotheses

Proven in Lean, for every heat-grid parameters `P` (with `P.stable` and `s < 32` where H11 says
so), every `R` and `K`, every component that satisfies the invariant and every operation, and,
where stated, every sequence of operations from the empty component:

- **H1 (inductive preservation).** An invariant `Inv` of the component holds for the empty
  component, is preserved by every operation, valid or not, and holds after every prefix of every
  sequence. It includes the invariants of the two parts (`StatefulLifecycle.Comp.Inv P` and
  `DerivedReuse.Comp.Inv`), that the heat part has no pending step of its own, that heat jobs and
  lost sets name live instances only, and that the tickets of heat jobs are below the heat ticket
  counter.
- **H2 (composition).** For every sequence of operations there are a sequence of operations of
  stateful-lifecycle and one of derived-reuse, computed by a function of the sequence, such that
  the heat part after the sequence is `StatefulLifecycle.final P Comp.empty` of the first and the
  pattern part is `DerivedReuse.final Comp.empty` of the second; and every `state` and every
  `value` observed is the result of the corresponding operation there. Hence
  `StatefulLifecycle.observed_state_sound` (a state observed is `steps v` of the initial cells)
  and `DerivedReuse.observed_value_sound` (a value observed is `ref` of the current state) hold
  for every observation of this component.
- **H3 (no advance outside the declared transition).** An operation changes the committed cells
  or the version of a heat instance only if it is a `commit` of a job that completed (`k` steps)
  or failed in mode `prefix` after `j ≥ 1` steps (then `j` steps, and no more), a `reset`, or a
  `reinit` of a lost instance. In particular a job whose outcome is a declared failure, a retry
  beyond `R`, a device fault, or a loss, never advances the committed state beyond its declared
  prefix, and a submitted job never advances it.
- **H4 (the declared prefix).** A commit after `failed t j cause prefix` leaves the committed
  cells `steps j` of those before and the version `v + j`; a commit after `failed … all` fails
  with `step_failed`; the reported `j` is the earliest failing position (the declared position
  before a fault at the same step: first-error precedence over the steps of the job).
- **H5 (no publication from a failure).** An operation adds an entry to the cache only by a
  `publish` of a pattern job that the layer completed with `ok` or `retry r`, `r ≤ R`, whose stamps
  are current, or by a `query_value` miss with `inj = ok`. A job completed with `retry r`,
  `r > R`, or `fault j` is faulted in the pattern part, and its `publish` fails with
  `step_failed`. A `query_value` with `inj = resource` leaves no new entry.
- **H6 (retry).** For `r ≤ R`, replacing `retry r` by `ok` in any operation of any sequence gives
  the same results and the same component after every prefix. This is close to a definition of
  the model; that a host realizes it is H15, with the control `retry-double-apply`.
- **H7 (stale cache).** Under both policies, no `query_value` serves an entry whose stamps are not
  current (from `DerivedReuse`, through H2). Under `fail`, a query that finds such an entry fails
  with `stale_cache` and changes nothing; under `recompute`, it answers `ref`.
- **H8 (resource failure).** `out_of_memory` leaves the component unchanged (no instance, no job,
  no ticket, still lost); a `resource` at a `query_value` answers the same value as `ok` and
  changes nothing but the cache. No resource failure changes a profile or answers a value other
  than `ref`.
- **H9 (device loss).** After `lose`, for every later sequence, every operation that names an
  instance lost by it, other than `reinit` and `dispose`, fails with `device_lost` and changes
  nothing, until a `reinit` or `dispose` of that instance succeeds. No job of a lost instance is
  ever committed or published. After a successful `reinit`, no cache entry stored before the loss
  for that instance is served (from `DerivedReuse.stale_never_served_after_update`, through the
  fresh stamp of B's `reset`).
- **H10 (reset and recovery).** After `reset` or a successful `reinit` of a heat instance, it has
  no job, its committed cells are its initial cells at version 0, and `query_state id 0` returns
  them; of a pattern instance, it has no job and every `query_value` answers `ref` of its initial
  state. A faulted or failed job, or the state that a loss left, is never observable after it.
- **H11 (the declared failure).** The `Decl` of the step and the implementation
  `stepOutcome P u` (the failure `range` if a cell is at or above `2^(32 - s)`, else `ok (next P u)`)
  satisfy `Evidentc.Outcomes.Satisfies` for the requirement that allows exactly `range`, over the
  states of `n` cells, for `n ≥ 1` and `1 ≤ s < 32`. Under `P.stable` and `s < 32`, every heat
  instance of version at least 1 has initial cells below `2^(32 - s)`, so its committed cells are
  the exact steps over `Nat` of heat-grid (`maxPrinciple_steps`).
- **H12 (failures and identity).** Every failure leaves the component unchanged; an operation
  that names an instance leaves every other instance of both parts unchanged, except `lose`.
- **H13 (a decided example).** A concrete sequence is decided by the kernel (`decide` or `rfl`):
  a job of 2 steps in mode `prefix` with `fault 1` commits 1 step; the same in mode `all` fails
  with `step_failed`; `retry 2` commits as `ok` and `retry 3` fails with `retry_exhausted`; an
  initial cell `2^24` (with `s = 8`) gives `failed t 0 (declared range 0 realization)`; after
  `lose`, `query_state` and `query_value` fail with `device_lost`; after `reinit`, version 0 holds
  the initial cells and a pattern entry from before the loss is not served; `stale_cache` under
  `fail`.
- **H14 (mutant models refuted).** At least two variants of the layer, written as Lean transition
  functions, are refuted by a concrete sequence decided by the kernel: `commit-on-failure`
  (a commit of a job failed in mode `all` applies its `k` steps) and `loss-recoverable` (a lost
  instance answers `query_state`).

Tested (stated for the sequences run, not for all):

- **H15 (CPU realization).** A Rust host written from section 3, not from the Lean code, with the
  emitted `heat_advance` of heat-grid and `tile_pattern_masked_pixel` of tile-pattern, ping-pong
  buffers per heat instance and a hash-map cache, that realizes each injection (section 5), gives
  on every operation of the trace the same observation, hit flag or failure as the Lean model, and
  on every `query_value` a value equal to a direct call of the generated function on its own
  semantic state.
- **H16 (controls).** Every variant of section 6 is detected, by the channel recorded for it.

Measured, for information only (no prediction is a criterion): per injection, the numbers of
operations and of calls of each generated function; the steps lost by losses (the sum of the
versions of the instances lost); the cache entries orphaned by losses and not yet evicted.

## 5. Acceptance criteria

1. H1 to H14 are Lean theorems (H1, H2, H6, H9: for every sequence), not
   samples. Every theorem is listed in `Axioms.lean`, and only `propext`, `Classical.choice` and
   `Quot.sound` are reported. H2 cites the theorems of stateful-lifecycle and derived-reuse by
   name; none of them is restated with a new proof.
2. The compiled Lean model (`lake exe generate trace`) produces the expected trace of 1000
   pseudo-random sequences of 64 operations each from a fixed seed (SplitMix64), with at most 3
   heat and 3 pattern instances per sequence, heat states of 7, 8 and 9 cells with some cells at
   or above `2^24`, pattern images of 1 to 3 pixels on a side, and valid and invalid operations
   mixed. The trace covers every operation, every injection, every cause, every observation and
   every failure of section 3 at least once, a commit of a prefix, a `stale_cache`, and a
   `reinit` after which a pre-loss entry would be a hit for a cache without stamps; the counts
   are printed by the generator and counted independently by the host, and the two must agree.
3. The host realizes each injection, not only its observation: `retry r` runs `r` attempts that
   each write the scratch buffer and are rejected, then one from the committed cells; `fault j`
   runs `j` steps and overwrites part of the scratch buffer; `resource` is a refusal of a capped
   allocator (`Vec::try_reserve_exact` against a budget the injection sets to zero); `lose` poisons
   every buffer of every live instance and marks it lost; `reinit` allocates new buffers and
   writes the host-held initial data into them.
4. The Rust host, compiled with `rustc -Dwarnings` together with the two emitted functions,
   gives the same result as the trace on every operation: 0 mismatches; and on every
   `query_value` its value equals the direct call: 0 mismatches.
5. A copy of the trace with one heat state changed, and a copy with one cause changed, each fail
   with exactly one mismatched operation.
6. Every variant of section 6 is detected on at least one sequence, and the record states the
   channel that detected it. A variant detected only by a channel other than the expected one is
   reported as such.
7. The tested claims of the manifest are verified by `scripts/tested-claims.py` with a teeth
   check; `bash experiments/failure-transitions/check.sh` and
   `python3 -I scripts/lint-experiments.py --strict .` pass; one unit is appended to
   `governance/units.json`.

A criterion that is not met is reported as unmet, not relaxed.

## 6. Negative controls

Each is a variant of the CPU host, selected with `--mutant`, run on the same trace. The channels:
**result** (another observation or failure than the trace's), **value** (another heat state or
pattern value), **hit** (the same value with the other hit flag), **direct** (a pattern value
other than the direct call on the host's own semantic state).

| Variant | What it breaks | Expected detection |
|---|---|---|
| `commit-on-failure` | `commit` of a job failed in mode `all` (or with `j = 0`) is accepted and publishes the scratch buffer | result (`step_failed` expected), then value at a later `query_state` |
| `publish-on-failure` | `publish` of a pattern job completed with `fault j` or `retry r > R` is accepted and inserts the partial value | result (`step_failed` expected), then value and direct at a later hit |
| `retry-double-apply` | after a rejected attempt, the next attempt starts from the scratch buffer that the rejected one wrote, not from the committed cells | value (`steps 2` where `steps 1` is expected) at a later `query_state`; not detectable on the pattern part, whose function is pure, and on heat states that are fixed points of the step |
| `stale-served` | under `fail`, a stale entry is served instead of `stale_cache`; under `recompute`, the stamps of the parameters are not compared | result (`stale_cache` expected); value and direct where the stale value differs |
| `loss-recoverable` | after `lose`, the host keeps its buffers and answers as before the loss | result (`device_lost` expected) |
| `prefix-overcommit` | a commit in mode `prefix` commits `j + 1` steps, the failing one included (its scratch result) | result (the version) and value |
| `recovery-keeps-faulted-state` | `reinit` clears the lost flag and the version but does not write the initial data into the new buffers, so the poisoned cells of the loss remain | value at `query_state id 0`, direct at the next pattern miss |
| `fallback-in-place` | when the scratch allocation of `submit_step` is refused, the host steps in place in the committed buffer and reports `submitted` | result (`out_of_memory` expected), then value at a `query_state` before a commit |

The Lean variants of H14 are the model-level counterparts of two of these; the host variants are
tested independently of them. The controls of stateful-lifecycle and derived-reuse are not
repeated: those parts are reached only through their own `apply` (H2).

## 7. What would refute the hypotheses

- H1 to H14 are refuted by a component satisfying `Inv` and an operation, or a
  sequence, on which the stated property fails; the experiment reports the property as refuted with
  the counterexample. If a property needs an assumption not stated here (for example that `lose`
  never occurs while a pattern job is being published), the theorem is stated with it and the
  assumption is reported.
- H2 is refuted if a part can only be kept consistent by an operation that its own experiment does
  not have (for example a `reset` of stateful-lifecycle while a step is submitted, or a way to end
  a submitted pattern job other than B `complete false`); the composition is then reported as not
  achieved, with the operation that is missing, and a mirror is not substituted silently.
- H11 is refuted for a parameter set on which `Satisfies` fails; the side conditions are then
  reported as they are, not widened.
- H15 is refuted, for the tested sequences, by an operation on which the host and the model
  differ, or a `query_value` on which the host differs from the direct call; it is reported with
  the sequence.
- H16 is inconclusive for a variant that is not detected; the trace is then too weak for that
  control, which is reported, not hidden.
