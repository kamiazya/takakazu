# derived-reuse

An application that applies a pure computation to the same data frame after frame can keep the
values it computed and answer later requests from them, as long as nothing they depend on has
changed. This experiment states such a cache of **derived values** in Lean, attached to a
stateful component of the shape of [`experiments/stateful-lifecycle`](../stateful-lifecycle/README.md),
proves that it never changes what the component answers, and tests a hand-written CPU host with a
hash-map cache against the Lean model and against direct recomputation.

The workload is the per-pixel tile pattern of [`experiments/tile-pattern`](../tile-pattern/README.md):
the value of the pixel at `(x, y)` is `TilePattern.referencePixel g0 g1 x y mask scale amp pixel`,
required as a Lake path dependency and not redefined, and computed in the host by the Rust function
`tile_pattern_masked_pixel` that tile-pattern's checked lowering emits from `TilePattern.programPixel`
(`TilePattern.pixelRust_eval` proves that its AST returns `referencePixel`).

The question, the hypotheses, the acceptance criteria and the negative controls were fixed before
the implementation in [PREREGISTRATION.md](PREREGISTRATION.md), which is not changed afterwards;
the deviations are listed [below](#deviations-from-the-pre-registration).

## Semantic state, lifecycle state and the cache

A component holds instances numbered in the order of creation (slots fresh, live and disposed),
tickets numbered across the component and typed failures that leave the component unchanged, as
in stateful-lifecycle. A live instance (`DerivedReuse.Inst`, `DerivedReuse/Model.lean`) keeps:

- **semantic state**: the image size, and the initial and current values of its **dependencies**:
  `0` to `4` are the parameters `g0`, `g1`, `mask`, `scale`, `amp`, and `5 + y * w + x` is the
  input pixel at `(x, y)`. Each dependency has a **stamp**, drawn at its last write, creation or
  reset from one counter of the component (`Comp.nextStamp`). Stamps are never reused, so a reset
  or a new instance never makes an old stamp current again;
- **lifecycle state**: its pending computations (`Job`), each `submitted`, then `completed` with a
  result or `faulted`, with the stamps and values of its six dependencies as they were at
  submission.

The **cache** (`Comp.cache`) is part of the component, not of any instance: one entry per key
`(instance, x, y, profile)`, with the stamps of the six dependencies of the value and the value.
The **profile** is the requested precision: `exact`, or `preview`, the same function with the
amplitude rounded down to a multiple of 16. A query is answered from the entry of its key when the
entry's stamps are the current stamps (a hit), and otherwise by the reference `ref`, which is then
inserted (a miss). A computation is a second way to fill the cache: `submit` records the
dependencies, `complete` reports the result (or a fault), and `publish` inserts the result, only if
the computation completed without a fault and its stamps are still current. `evict` removes the
entry of a key at any time. In stateful-lifecycle a completed step is *committed* into semantic
state; here a completed computation is *published* into the cache and never changes semantic
state, which only `set`, `write`, `invalidate` and `reset` change.

`DerivedReuse.transition` is the table of section 3 of PREREGISTRATION.md. Its failures are
`uninitialized`, `disposed`, `bad_init`, `out_of_range`, `busy`, `stale_ticket`,
`already_completed`, `not_completed`, `step_failed` and `stale_version`. Several computations may
be pending at one instance, so a ticket that is not pending at the instance is `stale_ticket`
(there is no `idle`). `DerivedReuse.apply` returns the old component with every failure.

**Mirrored, not imported.** The vocabulary and the transition table of stateful-lifecycle are
mirrored here, not imported: `StatefulLifecycle.Inst`, `Pending` and `transition` are fixed to the
heat cells and `HeatGrid.next`, and making them generic would change that experiment. So there are
two definitions of one lifecycle. A generic lifecycle that both slices instantiate (with the step
and the result type as parameters) is the composition that is missing.

## Theorems

`Comp.Inv` (`DerivedReuse/Theorems.lean`) is the invariant:

- the slots never created are exactly those numbered `count` or more;
- every stamp of a live instance, of a pending computation and of a cache entry is below the
  stamp counter, and every ticket is below the ticket counter;
- a pending computation whose stamps are current holds the current values of its dependencies,
  and a completed one holds `eval` of its values;
- a cache entry whose instance is live and whose stamps are the current stamps of its six
  dependencies holds `ref` of the current state.

The proofs rest on one lemma, `evolve_cur`. Every operation leaves each dependency either with its
stamp and its value, or with the fresh stamp `c.nextStamp` (`Evolves`). So stamps that were all
drawn earlier and equal the current stamps after the operation were already the current stamps
before it, with the same values.

| Hypothesis | Theorems | Statement |
|---|---|---|
| H1 | `empty_inv`, `transition_inv`, `apply_inv`, `final_inv`, `prefix_inv` | `Inv` holds for the empty component, every operation preserves it (valid or not), and it holds after every prefix of every sequence |
| H2 | `query_value`, `value_of_query`, `results_getElem?`, `observed_value_sound` | in every sequence from the empty component, every value observed answers a query of a live instance and equals `ref` of its state at that point, whether it was a hit or a miss |
| H3 | `transition_dropCache_rest`, `apply_dropCache_rest`, `transition_dropCache`, `apply_dropCache`, `results_dropCache`, `evict_any_safe`, `evict_all_safe`, `evict_only_cache`, `cache_ops_keep_semantic` | for every component, with no invariant, whether an operation fails and what it does to everything but the cache are the same with an empty cache (`apply_dropCache_rest`: `(apply c op).1.dropCache = (apply c.dropCache op).1.dropCache`). Under `Inv`, its result with the hit flag cleared is the same too. So two components that satisfy `Inv` and differ only in their caches give the same results up to hit flags on every sequence. Evicting any entries at any point changes no observed value and no failure. `evict` changes only the cache and never fails, and `query`, `publish` and `evict` change no semantic state |
| H4 | `stale_never_served_after_update` (from `stale_after_update`, `stale_final`, `stale_not_served`, `query_hit_valid`, `slots_evolve`, `stale_step`) | under `Inv`, after a successful `set`, `write` or `invalidate` of a dependency of an entry in the cache, or a `reset` of its instance, no later sequence of operations serves that entry: a hit for its key at any later point uses an entry with other stamps. The parts: a hit uses an entry of the same instance, `(x, y)` and profile with the current stamps of all six dependencies; such an update makes the entry stale; an entry once stale stays stale under every later sequence |
| H5 | `new_entry`, `publish_submitted`, `publish_faulted`, `publish_stale` | an operation adds an entry only by publishing a completed computation of a live instance whose stamps are current (the entry holds `ref`), or by a query that missed. `publish` of a submitted computation fails with `not_completed`, of a faulted one with `step_failed`, and of a stale one with `stale_version` |
| H6 | `apply_error`, `transition_slots_ne`, `frame` | every failure leaves the component unchanged; an operation that names instance `a` leaves every other slot unchanged |
| H7 | `example_decided` (`rfl`, decided by the kernel) | on a one-pixel image: a miss then a hit; `exact` and `preview` differ; a `write` makes the next query miss with the new value; after a `reset` and a `write` the entry from before the reset is not served; `publish` before completion fails and after it succeeds and is then served; a faulted computation is not published; after `evict` the query misses with the same value |
| H8 | `ignoresDependency_refuted`, `publishStale_refuted` (`rfl`) | two variants of `transition` (`DerivedReuse/Mutants.lean`): one leaves the stamp of `mask` out of a lookup and serves `0x24242424` after `mask` is set to 0, where the contract answers `0x10101010`. The other records the stamps current at publication, so it publishes a result computed before a `write` and serves it, where the contract fails with `stale_version` and recomputes |

H3 holds as pre-registered, with no extra assumption. Its first half, that the rest of the
component does not depend on the cache, needs no invariant (`apply_dropCache_rest`). Its second
half, that the observed values do not depend on it either, has the premise `Inv` (of the
component with the cache, and of the other component in `results_dropCache`): without `Inv` a
cache could hold any value. A component with a subset of the entries of one that
satisfies `Inv` satisfies it too (`evict_any_safe`).

The 64 theorems of `Axioms.lean` use the axioms `propext`, `Classical.choice` and `Quot.sound`
only; none uses `native_decide`, `bv_decide` or `sorry`. The proofs use Lean core, evidentc and
tile-pattern (no mathlib), Lean v4.19.0.

## The CPU host and the differential test

`host.rs` is written by hand from the table of PREREGISTRATION.md, not from the Lean code. The
host and the model share only the text format of the trace. Each instance is a pair of vectors
(values and stamps) and a list of jobs. The cache is a `HashMap` from `(instance, x, y, profile)`
to the six stamps and the value. Values are computed by the emitted `tile_pattern_masked_pixel`,
compiled by rustc 1.97.1.

`lake exe generate trace` runs 1000 pseudo-random sequences of 64 operations each on the compiled
Lean model (`DerivedReuse.apply`) and prints every operation with its expected result. SplitMix64
from a fixed seed drives the choices, which read the component: mostly a live instance,
coordinates in its image, one of its pending tickets and a key in the cache. At most 3 instances
are created per sequence, images have 1 to 4 pixels on a side, and values come from small sets so
that they collide and differ. The host runs each sequence on a new host and compares every result:
the value, the hit flag and the failure. On every query it also compares the answered value with a
direct call of the emitted function on its own semantic state.

| | count |
|---|---|
| operations | 64000, 0 mismatched |
| direct mismatches | 0 |
| kinds covered (`generate coverage`, recounted by the host) | 35 of 35 |
| queries answered from the cache / recomputed | 1951 / 13022 |
| published / failed with `stale_version`, `not_completed`, `step_failed` | 170 / 469, 2160, 173 |

A copy of the trace with one value changed and a copy with one hit flag changed each fail with
exactly one mismatched operation.

### Negative controls

Each variant of the host is selected with `--mutant` and run on the same trace. The checks count
operations of four kinds: **value** (a value other than the trace's), **hit** (the same value with
the other hit flag), **result** (another observation or a failure) and **direct** (a value other
than the direct call on the host's own semantic state).

| Variant | What it breaks | Sequences (of 1000) | value | hit | result | direct |
|---|---|---|---|---|---|---|
| `ignores-dependency` | validity leaves the stamp of `mask` out | 121 | 75 | 92 | 0 | 75 |
| `ignores-version` | entries served without comparing stamps | 818 | 1233 | 1157 | 0 | 1233 |
| `version-reuse` | stamps per instance, back to 0 on `reset` (as the versions of stateful-lifecycle) | 100 | 4 | 122 | 0 | 4 |
| `ignores-profile` | the key leaves the profile out | 756 | 549 | 977 | 0 | 549 |
| `wrong-instance` | the key leaves the instance out | 78 | 0 | 91 | 0 | 0 |
| `serves-after-invalidate` | `invalidate` draws no fresh stamp | 83 | 0 | 95 | 17 | 0 |
| `publish-incomplete` | `publish` of a submitted computation inserts 0 | 812 | 279 | 36 | 5226 | 146 |
| `publish-failed` | `publish` of a faulted computation inserts a partial value | 116 | 6 | 1 | 229 | 6 |
| `publish-stale` | `publish` records the stamps current at publication | 297 | 37 | 20 | 656 | 37 |
| `evicts-semantic-state` | `evict` also clears the input pixel of the entry | 520 | 1162 | 0 | 0 | 55 |

Every variant is detected. Two of them never change a value:

- `wrong-instance`: the stamps are unique across the component, so an entry of another instance
  never has the current stamps of this one, and the variant is never served a wrong value. It is
  detected only because one instance's insertion replaces another instance's entry of the same
  coordinates and profile (hit flags). The instance in the key is therefore needed for hits, not
  for correctness.
- `serves-after-invalidate`: `invalidate` does not change the value. The variant is detected by
  hit flags, and by `publish` results, since a computation submitted before the `invalidate`
  publishes where the contract fails with `stale_version`.

`version-reuse` gives a wrong value on 4 operations: a hit on an entry from before a `reset`
after the same pattern of updates. A pure function cannot fault halfway, so `publish-failed`
stands in for a partially computed value with the low lanes of the input pixel.

## Measurement

`host --measure` runs, for information only, the repeated workload of section 4. The image has
128 × 128 pixels and the run lasts 600 frames. In each frame about 1% of the pixels are written
and every pixel is queried in the profile `exact`; every tenth frame also queries every pixel in
`preview`, and a parameter is set every 50 frames. That makes 10813440 queries. Every answer is
compared with a direct call (0 mismatches). An entry is 88 bytes of key and value, without the
overhead of the hash map.

| Run | calls of the function | hits | misses | peak entries | evicted | seconds |
|---|---|---|---|---|---|---|
| recompute | 10813440 | – | – | 0 | 0 | 0.086 |
| cache, unbounded | 579218 (5.4%) | 10234222 | 579218 | 32768 | 0 | 1.082 |
| cache, 4096 entries, oldest key evicted first | 10813440 | 0 | 10813440 | 4096 | 10809344 | 1.595 |

The seconds are from one run of `check.sh` on an Intel Xeon processor at 2.10 GHz, x86_64 Linux,
4 cores, with rustc 1.97.1 `-O` and both the host and the emitted function optimized. An earlier
run on the same machine under load gave 0.081, 1.590 and 2.223. They are not claimed.

What this shows:

- **Recomputation work.** The pre-registered prediction about the count is confirmed: the cache
  cuts the calls of the generated function to 5.4% of recomputation.
- **Time.** The cache is about 10–20× *slower* than recomputation on this machine. The ratio is
  the seconds of the unbounded cache divided by those of `recompute` in the same run: 1.082 / 0.086
  ≈ 13 in the run of the table, and 1.590 / 0.081 ≈ 20 in the earlier run under load. One call of the pixel
  function is a few dozen integer operations (about 8 ns here). A lookup in a `HashMap` with the
  default hasher, and the comparison of six stamps, cost more than that.
- **Bounded cache.** A cache smaller than the image that evicts the oldest key first never hits on
  this scan order.

For a function this cheap, the reuse that pays is a coarser one: whole tiles or frames, or a
second level such as the pattern bit of a cell, which depends on `g0`, `g1` and `scale` only.
Neither is part of this slice.

## Deviations from the pre-registration

- **Section 6, expected detection of `wrong-instance`.** The pre-registration expected a wrong
  value. The variant is detected by hit flags only, because the stamps of the component are unique
  (see above). The control is detected, and its kind is recorded as observed.
- **Section 6, `serves-after-invalidate`.** As predicted, it is detected by hit flags. It is also
  detected by `publish` results (17 operations), which the pre-registration did not foresee.
- **Section 5, criterion 2 ("a hit after a `reset` would be possible for a cache without
  stamps").** This is shown by the detection of `version-reuse` with wrong values (4 operations),
  not by a count printed by the generator.
- **Section 4, measurement.** The cache of 4096 entries evicts the oldest inserted key first; the
  pre-registration did not name a policy.
- **Section 3, fresh stamps.** The pre-registration says that at `init` "every dependency gets a
  fresh stamp". `init` and `reset` draw *one* fresh stamp and give it to every dependency of the
  instance. The observations are the same: the stamp was never used before and is never reused,
  so no entry stored earlier can have it. The Lean model (`transition`, `.init` and `.reset`) and
  the host (`Host::fresh`, called once by `init` and `reset`) read it the same way.
- The generator's weights were not changed after the first run.

## What is proven, tested and assumed

| Claim | Status | Evidence |
|---|---|---|
| the invariant over every sequence (H1) | proven | `prefix_inv` and the theorems of H1 |
| observational transparency (H2) | proven | `observed_value_sound` |
| eviction is safe and separate from semantic state (H3) | proven | `apply_dropCache_rest` (no invariant), `results_dropCache`, `evict_any_safe`, `cache_ops_keep_semantic` |
| a stale entry is never served (H4) | proven | `stale_never_served_after_update` |
| only completed, current computations publish (H5) | proven | `new_entry`, `publish_submitted`, `publish_faulted`, `publish_stale` |
| failures change nothing; instance identity (H6) | proven | `apply_error`, `frame` |
| the decided example (H7) and the refuted model variants (H8) | proven | `example_decided`, `ignoresDependency_refuted`, `publishStale_refuted` |
| the Rust AST of `tile_pattern_masked_pixel` returns `referencePixel` | proven | `TilePattern.pixelRust_eval` (tile-pattern) |
| the Rust semantics of evidentc agree with rustc on the emitted subset; the printer prints the AST | assumed | as in tile-pattern |
| the emitted Rust compiles without warnings | tested | `scripts/check-generated.sh rust` |
| the CPU host gives the model's results and the direct value on the trace | tested | `host.rs` on 64000 operations |
| each variant of the host is detected | tested | `host.rs --mutant` |
| the counts of the measured workload | tested | `host.rs --measure`; the times are recorded above, not claimed |
| the host realizes the contract on every sequence | unknown | the host is not proven |
| a reusable derived buffer on a GPU (lavapipe or a physical GPU) | unknown | not run in this slice |

`lake exe generate manifest` prints these claims with their targets and layers (the `places`
table of `Main.lean`; the model claims are `shared`/`model`, the host's `rust`/`execution`, the GPU
buffer `wesl`/`execution`). `check.sh` verifies the tested ones through
`scripts/tested-claims.py` and `tested-claims.txt`, with negative controls on three counts.

Not covered: the failure-dependent transitions of the next slice (partial commit, retry, stale
cache as a declared outcome, resource failure, device loss); concurrency between host threads;
eviction policies other than explicit `evict` (and the FIFO of the measurement); a GPU-resident
cache. The model is about one component in one process. Nothing persists across a process
restart or a device loss.

## Running

```sh
bash experiments/derived-reuse/check.sh
```

The script builds the proofs, checks the axioms of the 64 theorems of `Axioms.lean`, and compiles
the emitted `tile_pattern_masked_pixel` with rustc (`scripts/check-generated.sh`). It runs
`host.rs` against the trace, the two changed traces and the ten variants, runs the measured
workload, and verifies the tested claims of the manifest with negative controls. It needs rustc
1.97.1 (`RUSTUP_TOOLCHAIN=1.97.1`, the version CI pins) and naga (for the self-test of the shared
checker).
