# derived-reuse: pre-registration of a derived-value cache on a pure repeated workload

This document was written before any definition, proof or host code of the experiment. It fixes
the question, the scope, the semantics, the hypotheses, the acceptance criteria and the negative
controls, so that the results in `README.md` can be read against it. It is not updated as the
experiment changes; a later deviation is recorded in `README.md` with its reason.

## 1. Question

`experiments/stateful-lifecycle` states the lifecycle of a component whose instances keep
**semantic state** between calls (state that is needed to continue the computation, and that only
a committed step may change). A pure repeated workload has another kind of reusable data: values
**derived** from the semantic state, which may be kept to avoid recomputation and dropped at any
time without changing what the component answers.

The workload is the per-pixel tile pattern of `experiments/tile-pattern`
(`TilePattern.referencePixel`, realized by the generated Rust function
`tile_pattern_masked_pixel`, whose AST is proven to return the model by `pixelRust_eval`). An
application applies it to the pixels of an image frame after frame; between frames, a few pixels
of the input or a parameter of the pattern change. Can a cache of the output pixel values be
attached to a component of the shape of stateful-lifecycle, with validity stated in terms of

- the **dependencies** of a value: the five pattern parameters `g0`, `g1`, `mask`, `scale`,
  `amp` of the instance and the input pixel at `(x, y)`;
- the **versions** of those dependencies (stamps), unique over the whole component, so that a
  reset or a new instance never makes an old stamp current again;
- the **realization profile** of the request (here the requested precision, section 3);
- the **instance** that owns the dependencies;

such that, proven in Lean for every sequence of operations: every answer equals recomputation by
the reference semantics; eviction is always safe and never touches semantic state; a stale entry
is never served; and only a completed, successful computation publishes an entry? And does a
hand-written CPU host with a real cache, compared with the Lean model on a differential trace and
with direct recomputation on every query, detect each negative control below?

## 2. Scope

- The reference semantics of a value is `TilePattern.referencePixel` of `experiments/tile-pattern`,
  required as a Lake path dependency (Lean core and evidentc only, no mathlib) and not redefined.
  The host computes values with the generated `tile_pattern_masked_pixel` emitted by tile-pattern
  (`generate rust-pixel`), not with a hand-written copy; `pixelRust_eval` is the proven link from
  that AST to the model, under the assumptions on the Rust semantics and printer that tile-pattern
  already lists.
- **Lifecycle vocabulary.** The component mirrors the vocabulary and the transition table of
  stateful-lifecycle (instances numbered in creation order; slots fresh, live, disposed; tickets
  numbered across the component; the points submitted, completed (with a result or a fault) and
  committed; `discard`; `reset`, `dispose`; typed failures that leave the component unchanged,
  with the same failure names where the meaning is the same). It is **mirrored, not imported**:
  `StatefulLifecycle.Inst`, `Pending` and `transition` are fixed to the heat cells and
  `HeatGrid.next`, and making them generic would change `experiments/stateful-lifecycle`, which is
  outside this slice. The README records this as a composition gap (one generic lifecycle for both
  slices) rather than claiming a shared definition.
- **What "commit" means here.** In stateful-lifecycle a committed step changes semantic state. In
  this slice a completed computation of a derived value is **published** into the cache and never
  changes semantic state; semantic state changes only by the explicit updates of section 3. Keeping
  the two apart is the point of the slice.
- Exact integer values: there is no numerical error to bound, and none is claimed.
- The model is stated for every image size and every input. The trace and the host use small
  images (section 5) so that hits, stale entries and collisions are frequent.
- **GPU deferred.** A reusable derived buffer on lavapipe is not part of this slice. The GPU host
  of stateful-lifecycle (`experiments/gpu-conformance/run-lifecycle.sh`) is not used by this slice. The
  cache of this slice is on the CPU only; a GPU-resident derived buffer is recorded as `unknown`.
  A physical GPU is not run.
- Out of scope: the failure-dependent transitions of the next slice (partial commit, retry,
  stale-cache as a declared outcome, resource failure, device loss, allocation failure; here a
  computation's failure is the single outcome `faulted`, which publishes nothing); concurrency
  between host threads; capacity policies beyond explicit eviction (the measured run uses one
  bounded policy for information only); a second level of derived values (for example the pattern
  bit of a cell, which depends on `g0`, `g1`, `scale` only) and incremental update laws of the
  kind studied for incremental updates in general; persistence across processes or device loss.
- Lean core, evidentc and tile-pattern only; every Lean process under 4 GiB of virtual memory; no
  `sorry`, `admit`, `native_decide`, `bv_decide` or new axioms.

## 3. Semantics

A component starts with no instances, the next ticket `0` and the next stamp `0`. Stamps are
drawn from one counter of the component and never reused. An operation returns an observation or
a failure; every failure leaves the component exactly as it was. Except `init`, every operation
names an instance, resolved as in stateful-lifecycle (`uninitialized`, `disposed`).

A live instance holds:

- **semantic state**: its initial parameters and image, its current parameters `g0`, `g1`,
  `mask`, `scale`, `amp` and its current image (`width × height` pixel words), and a stamp for each
  parameter and each pixel (the stamp drawn at its last write, creation or reset);
- **lifecycle state**: its pending computations, each with its ticket, the request `(x, y, prof)`,
  the stamps of its dependencies as they were at submission, and a phase: `submitted`,
  `completed` with its result, or `faulted`.

The component also holds a **cache**, which is not part of any instance's semantic state: a finite
set of entries `(id, x, y, prof, stamps) ↦ value`, where `stamps` are the stamps of the six
dependencies of the value. An entry is **valid** in a component when `id` is live, `(x, y)` is in
its image, and `stamps` equal the current stamps of the six dependencies. `prof` is matched
exactly by a lookup.

The **profile** is the requested precision: `exact` (the value is `referencePixel` of the current
parameters and pixel) or `preview` (the same with the amplitude rounded down to a multiple of 16,
`amp / 16 * 16`, a declared lower-precision request computed by the same generated function with
another argument). The two give different values on some inputs, so a cache that confuses them
can be observed. The target (CPU or GPU) is not part of the profile in this slice, because only the
CPU realizes it; for this exact integer function `pixelRust_eval` and `pixelWgsl_eval` already
prove that both targets give the same value.

`ref s x y prof` denotes the value that the reference gives for the semantic state `s` of an
instance. A query answer is a value and a hit flag; the hit flag is not part of the requested
observation, and theorems about observations compare values only.

| Operation | Condition | Result | Effect |
|---|---|---|---|
| `init params image` | `width, height ≥ 1`, `image` has `width × height` words | `created id` | new instance; every dependency gets a fresh stamp |
| `init …` | otherwise | failure `bad_init` | none |
| `set id param value` | — | `updated` | that parameter changes and gets a fresh stamp |
| `write id x y value` | `(x, y)` in the image | `updated` | that pixel changes and gets a fresh stamp |
| `write`, `invalidate`, `query`, `submit` | `(x, y)` outside the image | failure `out_of_range` | none |
| `invalidate id x y` | `(x, y)` in the image | `invalidated` | the pixel keeps its value and gets a fresh stamp (the host's notice that it may have been written outside the tracked updates) |
| `query id x y prof` | a valid entry `(id, x, y, prof, current stamps)` | `value v hit` | none |
| `query id x y prof` | no such entry | `value (ref s x y prof) miss` | the entry is inserted (a computation that completes successfully within the operation) |
| `submit id x y prof` | — | `submitted t` | pending `submitted` with the current stamps |
| `complete id t ok` | `t` submitted at `id`, `ok` | `completed t` | phase `completed` with result `ref` of the dependencies as they were at submission |
| `complete id t ok` | `t` submitted at `id`, not `ok` | `faulted t` | phase `faulted` |
| `complete id t ok` | `t` completed or faulted | failure `already_completed` | none |
| `publish id t` | `t` completed, its stamps still current | `published t` | the entry is inserted; `t` is no longer pending |
| `publish id t` | `t` completed, a stamp changed since submission | failure `stale_version` | none (the host discards it) |
| `publish id t` | `t` submitted | failure `not_completed` | none |
| `publish id t` | `t` faulted | failure `step_failed` | none |
| `discard id t` | `t` completed or faulted | `discarded t` | `t` is no longer pending |
| `discard id t` | `t` submitted | failure `busy` | none |
| `complete`, `publish`, `discard` | `t` not pending at `id` | failure `stale_ticket` | none |
| `evict key` | any key, present or not | `evicted` | that entry, if any, is removed; nothing else changes |
| `reset id` | a computation of `id` is submitted | failure `busy` | none |
| `reset id` | otherwise | `reset` | the initial parameters and image are restored, with fresh stamps; no pending computations |
| `dispose id` | a computation of `id` is submitted | failure `busy` | none |
| `dispose id` | otherwise | `disposed` | the instance is disposed of |

Several computations may be pending at one instance (they are for different requests); this
differs from the single pending step of stateful-lifecycle, and the table reports a ticket that is
not pending at the instance as `stale_ticket` (there is no `idle`). `evict` is an operation of the
trace so that the model stays deterministic; it names a key and no instance, and it is never a
failure. Entries of a reset or disposed instance stay in the cache until evicted, but are never
valid again (their stamps are never current again).

## 4. Hypotheses

Proven in Lean (for every component satisfying the invariant, every operation and, where stated,
every sequence of operations from the empty component):

- **H1 (inductive preservation).** An invariant `Inv` (every valid cache entry holds `ref` of the
  current semantic state of its instance; every completed computation whose stamps are current
  holds `ref` of that state; every stamp in an entry, a computation or an instance is below the
  stamp counter, and every ticket below the ticket counter; the fresh slots are those numbered
  `count` or more) holds for the empty component,
  is preserved by every operation, valid or not, and holds after every prefix of every sequence.
- **H2 (observational transparency).** In every sequence from the empty component, every
  `value v _` answered by `query id x y prof`, hit or miss, is `ref s x y prof` of the semantic
  state `s` of `id` at that point.
- **H3 (eviction is safe and separate).** `evict` changes only the cache. The non-cache part of
  the component (semantic and lifecycle state, counters) after any operation is a function of its
  non-cache part before and of the operation, independent of the cache. Hence two components that
  satisfy `Inv` and differ only in their caches give, on every sequence of operations, the same
  results except for hit flags; in particular removing any entries at any point changes no
  observed value and no failure.
- **H4 (no stale entry is served).** A `query` that hits uses an entry of the same instance, the
  same `(x, y)`, the same profile, and the current stamps of all six dependencies. After a `set`,
  `write`, `invalidate` or `reset` that changes a stamp of a dependency, no entry stored before it
  is served for that value again, including after any number of later operations (stamps are never
  reused, so a reset or a new instance cannot revive one).
- **H5 (only completed successful computations publish).** An operation adds an entry to the cache
  only if it is a `publish` of a completed computation whose stamps are current (or a query miss,
  which inserts `ref` of the current state); `publish` of a submitted computation fails with
  `not_completed`, of a faulted one with `step_failed`, of a stale one with `stale_version`, and
  each leaves the cache unchanged. No operation of the cache (`query`, `publish`, `evict`) changes
  the semantic state.
- **H6 (explicit failures and identity).** Every failure leaves the component unchanged; an
  operation that names instance `a` changes no other instance's semantic or lifecycle state.
- **H7 (a decided example).** A concrete sequence is decided by the kernel (`decide` or `rfl`): a
  miss, then a hit; `exact` and `preview` give different values for the same pixel; after a
  `write` the same query misses and returns the new value; after a `reset` and as many updates
  as before, an entry from before the reset is not served.
- **H8 (mutant models refuted).** At least the variants `ignores-dependency` and `publish-stale`
  of section 6, written as Lean transition functions, are refuted by a concrete sequence decided
  by the kernel on which they answer a value other than `ref`.

Tested (stated for the sequences and inputs run, not for all):

- **H9 (CPU realization).** A Rust host written from section 3, not from the Lean code, with a
  hash-map cache, gives on every operation of the trace the same observation, hit flag or failure
  as the Lean model, and on every query its value equals a direct call of the generated function
  on its semantic state.
- **H10 (controls).** Every variant of section 6 is detected (section 5, criterion 5).

Measured, for information only (no prediction is a criterion): on a repeated workload, the number
of calls of the generated function with and without the cache, hits and misses, peak entries and
bytes, and wall-clock time on the machine of the run.

Prediction for the measurement: with sparse updates (about 1% of the pixels per frame, a
parameter change every few dozen frames), most queries hit and the calls of the generated
function fall to a few percent of recomputation; a parameter change invalidates every entry of the
instance, so the saving falls with the frequency of parameter changes. Whether the cache saves
time at all is not predicted: one call of the pixel function is a few dozen integer operations,
and a hash-map lookup may cost as much.

## 5. Acceptance criteria

1. H1 to H8 are Lean theorems (H2, H3: for every sequence; the others for every component
   satisfying `Inv` and every operation), not samples. Every theorem is listed in `Axioms.lean`,
   and only `propext`, `Classical.choice` and `Quot.sound` are reported.
2. The compiled Lean model (`lake exe generate trace`) produces the expected trace of 1000
   pseudo-random sequences of 64 operations each from a fixed seed (SplitMix64), with at most 3
   instances per sequence, images of 1 to 4 pixels on a side, parameters drawn from small sets so
   that values collide and differ, and valid and invalid operations mixed. The trace covers every
   operation, every observation (with both hit flags) and every failure of section 3 at least
   once, and a hit after a `reset` would be possible for a cache without stamps; the counts are
   printed by the generator and counted independently by the host, and the two must agree.
3. The Rust host, compiled with `rustc -Dwarnings` together with the emitted
   `tile_pattern_masked_pixel`, gives the same result as the trace on every operation (values, hit
   flags and failures): 0 mismatches; and on every query its value equals the direct call: 0
   mismatches.
4. A copy of the trace with one value changed fails with exactly one mismatch, and a copy with one
   hit flag changed fails with exactly one mismatch.
5. Every variant of section 6 is detected on at least one sequence. The record states, for each,
   by which check: a value differing from the trace or from direct recomputation (semantic), a hit
   flag or failure differing from the trace (cache conformance), or an explicit check named in
   section 6. A variant detected only by a hit flag is reported as such, not as a semantic error.
6. The measured run of section 4 completes with 0 mismatches against direct recomputation on every
   query, and its numbers are recorded with the machine, rustc version and profile.
7. The tested claims of the manifest are verified by `scripts/tested-claims.py` with a teeth check;
   `bash experiments/derived-reuse/check.sh` and `python3 -I scripts/lint-experiments.py --strict .`
   pass; one unit is appended to `governance/units.json`.

A criterion that is not met is reported as unmet, not relaxed.

## 6. Negative controls

Each is a variant of the CPU host, selected with `--mutant`, run on the same trace (and, where it
says so, with the direct recomputation):

| Variant | What it breaks | Expected detection |
|---|---|---|
| `ignores-dependency` | validity does not compare the stamp of `mask` | value (a hit after `set mask`) |
| `ignores-version` | entries are keyed by `(id, x, y, prof)` and served without comparing stamps | value |
| `version-reuse` | stamps are per instance and restart at 0 on `reset`, as the versions of stateful-lifecycle do | value (a hit of a pre-reset entry after as many updates) |
| `ignores-profile` | the key leaves out the profile | value (`exact` answered with `preview`) |
| `wrong-instance` | the key leaves out the instance | value (two instances with other parameters) |
| `serves-after-invalidate` | `invalidate` draws no fresh stamp | hit flag only: the pixel's value did not change, so the served value is still right; reported as a cache-conformance failure |
| `publish-incomplete` | `publish` of a submitted computation is accepted and inserts a zero value | failure (`not_completed` expected) and value at a later hit |
| `publish-failed` | `publish` of a faulted computation is accepted and inserts the partly computed value | failure (`step_failed` expected) and value at a later hit |
| `publish-stale` | `publish` records the stamps current at publication, not at submission | value (a hit on a result of the old dependencies) |
| `evicts-semantic-state` | `evict` of an entry also clears the input pixel it depends on | value (at the next recomputation of that pixel) |

The Lean variants of H8 are the model-level counterparts of two of these; the host variants are
tested independently of them.

## 7. What would refute the hypotheses

- H1 to H8 are refuted by a component satisfying `Inv` and an operation, or a sequence, on which
  the stated property fails; the experiment then reports the property as refuted with the
  counterexample. In particular, if transparency needs an assumption not stated here (for example
  that `evict` never names a key of a pending computation), the theorem is stated with it and the
  assumption is reported.
- H9 is refuted, for the tested sequences, by an operation on which the host and the model differ,
  or a query on which the host differs from the direct call; it is reported with the sequence.
- H10 is inconclusive for a variant that is not detected; the trace is then too weak for that
  control, which is reported, not hidden.
- A measurement in which the cache saves no calls of the generated function on the repeated
  workload would contradict the prediction of section 4; it is recorded, not a failure of the
  experiment.
