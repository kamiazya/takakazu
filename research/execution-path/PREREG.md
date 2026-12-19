# P3 pre-registration: per-call execution-path records

Research-only prototype, not adoption. Nothing is committed, so this file is frozen by its sha256 and UTC time
(`PREREG-SHA256.txt`) and then made read-only.

Before this file was written, the following were done:
- reading the issue, the X1 record (report, generator, runtime, test double, harness) and the E1 case-E record
  (report, generator, async runtime, generated crates, hand-written consumers);
- counting with `grep` in the shared reference vectors: 9 cases with an empty input and 62 cases that expect a model
  error. Together with the large input this gives 308 calls per run.

No P3 code, generated crate, build or run existed when this file was written.

## Terms

- **Call**: one call of a generated root (`normalize`) on one input. One run has 308 calls: the 307 reference cases
  plus the 70000-element input, in the order of the vectors file.
- **Event**: one fact emitted while a call executes. The events are listed under Design.
- **Record**: the ordered events of one call, written by the harness together with facts the harness observes
  itself:
  - the input length;
  - the outcome: `ok`, `model_err` or `device_err`;
  - the digest and length of the returned value;
  - the claim made by the API or the caller (X1's `Ran` label, or the site the caller named).
- **Path class**: derived from a record. Rust's `path::class` computes it inside the generated crate; the checker
  computes it independently. The classes are:
  - `host_early:<validation|empty_input|other:<reason>>`: the GPU entry was called and the call finished without a
    dispatch;
  - `dispatched_not_read`: work was dispatched but no readback happened (device error after submission);
  - `device_read_back_used`: work was dispatched, read back, and the value read back was used;
  - `declared_cpu:<caller_chose|no_device|after_gpu_error>`: a declared CPU realisation was used;
  - `invalid`: the record breaks a rule below.

  "The GPU entry was called" is not a class of its own. It is the `GpuEntry` event, which is present in every
  `host_early`, `dispatched_not_read`, `device_read_back_used` record and in `declared_cpu:after_gpu_error`.
- **GPU evidence**: a call whose class is `device_read_back_used`, in a run whose adapter is not the test double.
  Evidence from a software Vulkan adapter (lavapipe) is labelled as scoped to that environment.

## Design (fixed here)

Where the record lives:
- The events are emitted by the generated root (entry, validation return, result used, exit, declared CPU
  realisation) and by the fixed runtime text carried by the generator (empty input, other host returns, dispatch,
  readback, device error).
- They go into a **caller-owned sink** passed as a generic `&mut S` with `S: path::Sink`. The caller owns the record
  and decides its lifetime.
- The types (`Event`, `Sink`, `Record`, `class`, `digest`) are a fixed module `path.rs` that the generator writes
  into the generated crate that every root crate already depends on (`pipe`). There is no new crate and no external
  dependency.
- The existing entry points keep their signatures and call `*_traced(..., &mut ())`. The sink `()` has the
  associated constant `ON = false`, so digests are not computed for it.
- The generated code does not read the sink. No value computed by the model depends on it.

Events:
- `GpuEntry`;
- `CpuEntry(why)`;
- `HostReturn(reason)`, where `reason` is one of `validation`, `empty_input`, `device_lost`, `too_large`,
  `unknown_stage`;
- `Dispatched{stages, len}`, emitted after `queue.submit`;
- `ReadBack{len, digest}`, emitted after the mapped range was copied out;
- `DeviceError(kind)`;
- `ResultUsed{len, digest}`, emitted by the generated root on the value it takes from the segment;
- `Exit(ok{len, digest} | model_err | device_err)`.

The digest is a 64-bit FNV-1a over the u32 words.

Fixtures:
- **E-kernel** and **E-prekernel**: E1 case E, design (M), the plans `gpu-kernel` and `gpu-pre-kernel`. There is no
  fallback. The CPU site is used through `pipe_cpu::normalize_traced(.., CpuWhy::CallerChose, ..)`.
- **X1-Bfb**: X1's plan `gpu-kernel-fb`, a declared CPU realisation chosen at run time, with the `Ran` label. It is
  reproduced only to re-count X1's run. It is not proposed as a design.

Execution here:
- CPU only. The `gpu` module is replaced by a hand-written **test double** that follows the runtime's branch order
  (lost → empty → too large → unknown stage → dispatch → readback) and computes stages with CPU copies.
- The double's dispatch and readback events are a harness for the record logic. They are **not GPU evidence**.
- The real runtimes, with and without the control mutations, are only type-checked (`cargo check`). Nothing runs on
  a GPU.

Modes:
- E: `gpu` (double OK), `gpu-lost` (double with the device lost), `cpu`.
- X1-Bfb: `device` (double OK), `lost`, `none`.

## Checker rules (record-level; any break makes the record `invalid`)

- **missing / dup**: every call id `0..N-1` of the header's `calls` must appear exactly once.
- **frame**: the first event is `GpuEntry` or `CpuEntry`, and the last event is the only `Exit`.
- **exit**: the outcome of `Exit` equals the outcome the harness saw. For `ok`, the length and digest equal the
  harness's.
- **host-vs-dispatch**: within one GPU attempt, `HostReturn` and `Dispatched` do not both occur. A GPU attempt runs
  from `GpuEntry` to the next `CpuEntry` or `Exit`.
- **dispatch-len**: `Dispatched.len >= 1`, `stages >= 1`, and `len` equals the harness input length.
  - Fixture fact: every stage before the segment preserves the length, and a validation error ends the call before
    the segment.
- **empty**: `HostReturn(empty_input)` requires an input length of 0.
- **model-error**: an outcome of `model_err` requires `HostReturn(validation)` and no `Dispatched` in that attempt.
  - Fixture fact, and X1 rule r2: a GPU stage cannot fail, and no fallible stage follows a segment.
- **dispatch-unresolved**: every `Dispatched` is followed by `ReadBack` or `DeviceError` in the same attempt.
- **readback**: `ReadBack` follows a `Dispatched`, with an equal `len`.
- **used**: every `ResultUsed` follows a `ReadBack` with an equal `len` and `digest`, or follows
  `HostReturn(empty_input)` with `len` 0. Otherwise the record breaks the rule `used-without-readback` or
  `used-digest-mismatch`.
- **cpu-why**: `CpuEntry(no_device)` or `CpuEntry(caller_chose)` must be the first event. `CpuEntry(after_gpu_error)`
  must follow a GPU attempt that ended with `HostReturn(other)` or `DeviceError`.

Claim-level: a claim of GPU execution (`Ran::Gpu`, or the caller's site `gpu`) on a call whose class is not
`device_read_back_used` is counted as **claim-unsupported**. That call does not make the run invalid.

## Hypotheses and falsifiers

- **H1 (complete, consistent records).** The unmutated runs have 308 records each and 0 rule violations:
  - E-kernel and E-prekernel in `gpu`, `gpu-lost` and `cpu`;
  - X1-Bfb in `device`, `lost` and `none`.

  Falsified by any missing record or violation.
- **H2 (re-count by path).** Predicted class counts:
  - E-* `gpu` and X1-Bfb `device`:
    - `host_early:validation` 62, `host_early:empty_input` 9, `device_read_back_used` 237 (test double);
    - claim-unsupported 71 (X1-Bfb: 308 `Ran::Gpu` labels, of which 71 are unsupported).
  - E-* `gpu-lost`: `host_early:validation` 62, `host_early:other:device_lost` 246.
  - E-* `cpu`: `declared_cpu:caller_chose` 308.
  - X1-Bfb `lost`:
    - `host_early:validation` 62 (these carry `Ran::Gpu` and are claim-unsupported, which reproduces X1's 62);
    - `declared_cpu:after_gpu_error` 246.
  - X1-Bfb `none`: `declared_cpu:no_device` 308; claim-unsupported 0.
  - GPU evidence counted in every P3 run: 0, because the adapter is the test double.

  Falsified by any count that differs.
- **H3 (values unchanged).**
  - For every call of every unmutated run, the traced result equals the untraced result.
  - Calls without a device error match the Lean reference values: 0 mismatches.
  - Generation is deterministic: two generations are byte-equal.

  Falsified by any difference.
- **H4 (no mandatory dependency, additive API).**
  - `cargo tree -e normal -p cpu_only` contains only `cpu_only`, `pipe_cpu` and `pipe`.
  - `app` (E1's hand-written consumer, unchanged) shows no GPU package with default features, and compiles
    unchanged against the P3 crates with the default features, `gpu` and `blocking`.

  Falsified otherwise.
- **H5 (overhead, CPU mode, release build).** Measured as the median of 7 trials of ns per call over the 308 inputs:
  - P3's untraced `pipe_cpu::normalize` is within ±5% of E1's original `pipe_cpu::normalize`;
  - the traced CPU path is at most 2.0× the untraced one.

  The traced and untraced GPU paths on the test double are reported, with no threshold. Falsified if a bound is
  exceeded. The noise of the shared machine is a known threat; the trial spread is reported.
- **H6 (negative controls caught).** Each control is a mutation applied by `tools/mutate.py`. The mutation must hit
  its target text exactly once, otherwise the control is NOT RUN. Each control must be caught as follows:
  - **N1a**, an early return on empty input reported as dispatched. The runtime (double here, `gpu.rs` on lavapipe)
    emits `Dispatched{len 0}` and `ReadBack` instead of `HostReturn(empty_input)`. E-kernel `gpu`: 9 records break
    `dispatch-len`.
  - **N1b**, a validation early return reported as dispatched. In the generated root, `HostReturn(validation)`
    becomes `Dispatched{1, len}`. E-kernel `gpu`: 62 records break `model-error` (and `dispatch-unresolved`).
  - **N2a**, a dispatch whose result is not read back but is used. The runtime returns the input right after
    `Dispatched`, with no `ReadBack`. E-kernel `gpu`: 237 records break `used-without-readback`.
  - **N2b**, a readback emitted but a different vector used. The runtime returns the input after `ReadBack`.
    E-kernel `gpu`: 237 records break `used-digest-mismatch`. Fewer is allowed only if an output equals its input;
    that is checked and reported.
  - **N3**, a fallback reported as a GPU run. In X1-Bfb's selector, `CpuNoDevice` and `CpuAfterGpuError` both
    become `Ran::Gpu`:
    - `none`: 308 claim-unsupported, all of class `declared_cpu:no_device`;
    - `lost`: 308 claim-unsupported (62 `host_early:validation` + 246 `declared_cpu:after_gpu_error`);
    - GPU evidence 0.
  - **N4a**, a missing record. The record of call 17 is deleted from the record file of E-kernel `gpu`: 1 `missing`.
  - **N4b**, a missing exit. In the generated root, the `Exit` on the validation path is removed. E-kernel `gpu`:
    62 records break `frame`.

  Falsified if any control is not caught with exactly the stated count and rule (N2b: at most 237 and at least 1,
  explained).
- **H7 (two classifiers agree).** For every valid record, the Rust `path::class` and the checker's class are equal.
- **H8 (GPU code type-checks).** The following pass `cargo check` with 0 warnings:
  - E-kernel and E-prekernel workspaces with the default features, `--features gpu` and `--features blocking`,
    using the real traced async runtime;
  - X1-Bfb with the real traced sync runtime;
  - the harnesses against the real runtimes.

  The mutated real-runtime variants (N1a, N1b, N2a, N2b, N3, N4b) must pass `cargo check` (exit 0); warnings are
  allowed there, for example unreachable code. Falsified by an error.

## Not claimed

- No GPU execution.
- No meaning of the WGSL.
- No claim that a record which lies consistently in every event and in the returned value can be detected. The rules
  detect inconsistency and contradiction with facts the harness observes itself.
- For an independent witness on lavapipe, `HANDOFF.md` proposes a Vulkan API trace; this is untested.

## Limits and stop rules

- `df` is checked before every build; work stops below 150 MB free.
- Only `cargo check` is run for wgpu code; no wgpu rlib is built.
- The toolchain is `cargo +1.97.1` with `CARGO_INCREMENTAL=0` and `CARGO_PROFILE_DEV_DEBUG=0`. The target directory
  is a shared one outside this directory.
