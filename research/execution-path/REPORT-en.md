# P3: per-call execution-path records (research prototype, not adoption)

Environment:
- rustc/cargo 1.97.1, Python 3, naga 30.0.2;
- wgpu =30.0.2 and pollster =1.0.3, type-checked only;
- Linux x86-64, 4 CPUs.

The Rust comes from research generators (copies of E1's `e1gen` and X1's `x1gen`) and from fixed runtime text. No
Evidentc guarantee applies to any of it.

Evidence labels:
- **proof**: none in this record;
- **measured (CPU, test double)**: runs on this machine, where the GPU module is a hand-written test double;
- **measured (type check)**;
- **code reading**;
- **inference**;
- **prediction** (for the GPU team);
- **not run**.

This record was revised after an independent review that said "pass after fixes". Every change from the review is
marked **[post-review]**. The runs, controls, type checks and determinism check were repeated after the fixes; the
results in §3 are from that repetition. The overhead measurement (§3.5) was not repeated.

## 0. Summary

- **Nothing ran on a GPU. GPU evidence counted in this record: 0.**
  - The real runtimes, with and without the control mutations, were only type-checked.
  - Dispatch and readback events on this machine come from a test double. They exercise the record logic and the
    checker, and they are not GPU evidence. The checker labels them `harness_only`.
- Design:
  - the generated root and the fixed runtime text emit events into a **caller-owned sink** (`&mut S`,
    `S: path::Sink`);
  - the types are a fixed module `path.rs` that the generator writes into the generated crate every root crate
    already depends on, so there is no new crate and no external dependency;
  - existing entry points keep their signatures and call `*_traced(.., &mut ())`.
- Re-count of X1's run [measured (CPU, test double)]. On the 308 calls of X1's plan with a declared CPU realisation:
  - the generated `Ran` label said `Gpu` 308 times;
  - the records give `host_early:validation` 62, `host_early:empty_input` 9, `device_read_back_used` 237 (double);
  - the 71 claims without a dispatch and a readback are flagged.

  With the device lost, the label said `Gpu` on the 62 validation errors. The records classify them as
  `host_early:validation`, and the other 246 calls as `declared_cpu:after_gpu_error`. This reproduces both defects of
  X1.
- **All 7 pre-registered negative controls (8 runs; N3 has two) were caught** with exactly the pre-registered rule and
  count. N2b was caught 236 times out of 237; the one exception was explained in advance as allowed (§3.6).
- Values are unchanged [measured (CPU, test double), sampled]:
  - traced and untraced results are equal on all calls of all runs;
  - 0 mismatches against Lean's reference values;
  - generation is deterministic.
- **H5 refuted (the untraced vs E1 part holds)** [measured, release, CPU]:
  - untraced P3 against E1's original: −4.9% over all 308 calls. This is within the ±5% criterion, but the trial
    spread is about ±15%, so the result is only "not contradicted";
  - **the traced CPU path costs 2.08× the untraced one; the pre-registered bound was 2.0×** (§3.5).

## 1. Pre-registration

- `PREREG.md` sha256 `4596793f267320f3d2268cddbcc748d29fb1fe89a007b2a37e959713c2973f66`, 2026-12-18T02:03:44Z
  (`PREREG-SHA256.txt`). Both files are read-only.
- **[post-review]** The time is self-reported: it is the local clock and file mtime only, and nothing outside this
  directory witnessed it. The hash was posted publicly at
  https://github.com/kamiazya/takakazu/issues/764#issuecomment-7828013445. That post came after the prototype and
  the first review, so it anchors the file only from that time on, not from the stated time.
- Done before it: reading the issue, the X1 and E1 records and code, and counting the empty cases (9) and the error
  cases (62) in the reference vectors with `grep`.
- No P3 code existed before it.

## 2. Design

### 2.1 Events and classes [code reading: `tools/path_record.rs`]

Events:
- `GpuEntry`;
- `CpuEntry(caller_chose | no_device | after_gpu_error)`;
- `HostReturn(validation | empty_input | device_lost | too_large | unknown_stage)`;
- `Dispatched{stages, len}`, after `queue.submit`;
- `ReadBack{len, digest}`, after the mapped range was copied out;
- `DeviceError` (without a kind: a deviation from PREREG, §5);
- `ResultUsed{len, digest}`, emitted by the generated root on the value it takes from the segment;
- `Exit(ok{len, digest} | model_err | device_err)`.

The digest is a 64-bit FNV-1a over the u32 words.

Path classes (the Rust `path::class` and the checker compute them independently):

| requested class | representation |
|---|---|
| the GPU entry was called | event `GpuEntry`; present in every class below except `declared_cpu:caller_chose/no_device` |
| early host return + reason | `host_early:validation`, `host_early:empty_input`, `host_early:other:<device_lost/too_large/unknown_stage>` |
| dispatched to the device | `Dispatched`. A call that was dispatched but not read back is `dispatched_not_read` |
| the device result was read back and used | `device_read_back_used`: `Dispatched`, then `ReadBack`, then `ResultUsed` with an equal digest |
| a declared CPU realisation was used, and why | `declared_cpu:<caller_chose/no_device/after_gpu_error>`. A GPU attempt before it stays in the record |

There are also two classes for incomplete records: the checker's `dispatched_not_used` and Rust's
`Class::Incomplete`. They are not in PREREG's terms (§5).

**GPU evidence** is a `device_read_back_used` call that meets all of these:
- it is in a run with no rule violation;
- its runtime is a real device, not the test double. **[post-review]** The header must carry the build mark
  `p3_double: false` and `runtime: device` (§2.4);
- it is labelled with the adapter. Software Vulkan (wgpu device type `Cpu`, for example lavapipe) is labelled
  environment-scoped.

### 2.2 Where the record lives [code reading; inference for the alternatives]

- **Emitted by the generated code and by the runtime.**
  - Only the generated root sees the validation return and the "result used" fact.
  - Only the runtime sees the empty-input skip, dispatch, readback and device errors.
  - A record kept only in the runtime would miss the 62 validation returns, which happen before the runtime is called.
    That is exactly X1's defect.
- **Kept by the caller.** The sink is a generic `&mut S` passed to `<root>_traced`. The caller owns the record and its
  lifetime, in line with the decision that ownership and lifetime belong to the runtime or downstream. There is no
  global state.
- **Not returned to the caller.** Returning the record would change the return type of every root, as X1's `Ran`
  did. It would also force every caller to carry it.
- **Types in the generated shared crate.** The generator chooses the crate that every root crate is or depends on
  (`pipe` here), so the CPU and GPU crates emit one type. No new crate, no dependency. `cargo tree -e normal -p
  cpu_only` is {cpu_only, pipe_cpu, pipe} [measured].
- **Values cannot depend on the record.** The generated code never reads the sink, and the no-op sink `()` has
  `ON = false`, so no digest is computed for it [code reading]. The diff against E1 and X1 changes:
  1. the error branches: events are added before the same `return`;
  2. the segment call: `match` instead of `?`, with the same error propagation;
  3. **[post-review]** the runtimes' wait and readback after dispatch. The `?` chain became a checked `match`, so that
     `DeviceError` can be emitted before the error is returned. In the sync runtime the chain moved into a closure
     (`gpu.rs`, the part after `queue.submit`).

  The WGSL is byte-identical [measured: `diff`].
- **[post-review]** That these rewrites preserve the values rests on **code reading** and on the value equality
  measured with the **test double** (§3.3). The rewritten runtime code itself was never executed.
- The class is derived from the events and is not stored by the code under test. A stored class would be a
  self-report like `Ran`. The checker recomputes it.

### 2.3 Generator and runtime changes [code reading]

- `tools/e1gen.py` (a copy of E1's): `root_template` emits `<root>` plus `<root>_traced` for both sites;
  `generate` writes `path.rs` into the common crate and replaces `@@PATH@@`.
- `tools/x1gen.py` (a copy of X1's): only for `"fallback": "cpu"`. The selector and its `Ran` label stay as in X1,
  because the label is the claim under test. `_on_gpu` and `_on_cpu` take the sink.
- **[post-review]** Both generators reject a crate that already has an item named `path`, which would collide with
  the module. This was tested on strings only (§4).
- `tools/gpu_runtime_async.rs` and `tools/gpu_runtime.rs` (copies): `run_segment` = `run_segment_traced(.., &mut ())`.
- `m3gen.py` is unchanged.
- `orig/SOURCES.sha256` holds the sha256 values of the copied generators and runtimes. `orig/E-kernel` and
  `orig/X1-Bfb` hold the original generated crates. **[post-review]** Added: E1's `M-prekernel` as
  `orig/E-prekernel`, and the hashes of E1's `hand/app` and `hand/cpu_only` and of that run. The copies in `hand/`
  are byte-identical to E1's.
- **[post-review]** Paths in `orig/SOURCES.sha256` are the original paths. They map to this directory as follows:
  - `e1-case-e/tools/{e1gen,x1gen,m3gen}.py` → `tools/` (e1gen and x1gen modified; m3gen unchanged);
  - `e1-case-e/tools/gpu_runtime_async.rs` and `x1/tools/gpu_runtime.rs` → `tools/` (modified);
  - `e1-case-e/gen/M-prekernel/*` → `orig/E-prekernel/*` (unchanged);
  - `e1-case-e/hand/{app,cpu_only}/*` → `hand/{app,cpu_only}/*` (unchanged).

  The modified copies therefore do not match their hashes. The hashes identify the originals.

### 2.4 Checker [code reading: `tools/check_paths.py`]

Record rules (pre-registered):
- `missing`/`dup`: every call id appears exactly once;
- `frame`: an entry first and one `Exit` last;
- `exit`: the outcome, length and digest agree with what the harness saw, using the harness's own FNV code;
- `host-vs-dispatch`;
- `dispatch-len`: `len ≥ 1` and equal to the input length;
- `empty`;
- `model-error`: a model error needs `HostReturn(validation)` and no dispatch, by r2;
- `dispatch-unresolved`;
- `readback`;
- `used-without-readback` / `used-digest-mismatch`;
- `cpu-why`.

Claim level: a GPU claim (`Ran::Gpu`, or the caller's site `gpu`) on a class other than `device_read_back_used` is
**claim-unsupported**. It does not invalidate the run.

Two fixture facts are written by the harness into the header and are assumptions, not derived: the stages before the
segment preserve length, and no fallible stage follows a segment.

**[post-review]** Header fields:
- `p3_double`: true when the harness was compiled with the Cargo feature `p3_double`. Only `tools/assemble.sh double`
  makes that feature a default.
- `stages`: the compiled crate's stage names, from `pipe_gpu::STAGES` (E) or from the compiled WGSL (X1).

The checker counts evidence only when `p3_double` is present and false, `runtime` is `device`, and the adapter is not
the test double. `tools/verdict.py` compares `stages` with the expected list.

The run scripts now:
- remove the harness binary before each build;
- stop when a build fails (`pipefail`, `PIPESTATUS`).

**[post-review, second round]** They also:
- delete the earlier record, summary, check and verdict files at the start;
- exit non-zero, without writing a check or a verdict, when any build failed.

This was tested on a copy of this directory with `compile_error!` in `hand/run_e`. The script exited 1. All 8 E
builds were reported `NOT RUN`, no E record and no check or verdict file remained, and the X1 runs ran
(`out/failtest.log`). The copy was then deleted. A real re-run afterwards gave outputs byte-identical to the earlier
ones (43 files; `run.log` differs only in build times and free space).

Before this fix, a failed build could leave a stale binary that then ran under another fixture's name.

## 3. Results

These are the post-review repetition: `out/cpu/run.log`, `check.txt` and `verdict.txt`. Before the fixes, the same
counts were obtained.

### 3.1 Records complete and consistent (H1 holds) [measured (CPU, test double)]

The 9 unmutated runs all have 308/308 records and 0 violations:
- E-kernel and E-prekernel in `gpu`, `gpu`+lost and `cpu`;
- X1-Bfb in `device`, `device`+lost and `none`.

The headers name the expected stages: `["stage_kernel"]`, and `["stage_kernel", "stage_pre"]` for E-prekernel.

### 3.2 Re-count by path (H2 holds) [measured (CPU, test double); 308 sampled calls]

| run | X1 label / caller claim | classes from the records | claims unsupported |
|---|---|---|---|
| X1-Bfb `device` | `gpu` 308 | `host_early:validation` 62, `host_early:empty_input` 9, `device_read_back_used` 237 (double) | 71 |
| X1-Bfb `device`, lost | `gpu` 62, `cpu:after_gpu_error` 246 | `host_early:validation` 62, `declared_cpu:after_gpu_error` 246 | 62 |
| X1-Bfb `none` | `cpu:no_device` 308 | `declared_cpu:no_device` 308 | 0 |
| E-kernel / E-prekernel `gpu` | `gpu` 308 | 62 / 9 / 237 (double) | 71 |
| E-kernel / E-prekernel `gpu`, lost | `gpu` 308 | `host_early:validation` 62, `host_early:other:device_lost` 246 | 308 |
| E-kernel / E-prekernel `cpu` | `cpu` 308 | `declared_cpu:caller_chose` 308 | 0 |

- GPU evidence counted: 0 in every run (`harness_only`).
- E-prekernel's 237 dispatches have `stages: 2`, one segment of two GPU stages.
- The "claims unsupported 308" of the lost E runs was not written in PREREG. It follows from its definitions (§5).

### 3.3 Values (H3 holds) [measured (CPU, test double), sampled; code reading for the diff]

- Traced result = untraced result on every call (9 runs × 308; X1-Bfb also compares the `Ran` labels).
- 0 mismatches against Lean's reference values on every call without a device error.
- Two generations were byte-equal, before and after the review fixes. The fixes did not change the generated files.

### 3.4 Dependencies and API (H4 holds) [measured]

- `cpu_only`: {cpu_only, pipe_cpu, pipe}.
- `app` with default features: no GPU package. `--features gpu` adds wgpu, wgpu-core, wgpu-hal, wgpu-types, naga,
  naga-types, wgpu-naga-bridge and wgpu-core-deps-windows-linux-android; `blocking` adds pollster as well.
- E1's `hand/app` and `hand/cpu_only` are byte-identical to E1's.
  - With the real runtime they were **type-checked** (`cargo check`) with the default features, `gpu` and
    `blocking`.
  - **[post-review correction]** Their tests (2 + 2) ran only with the default features, in the test-double workspace.

### 3.5 Overhead (H5 refuted; the untraced vs E1 part holds) [measured, release, CPU; `out/bench/bench.txt`]

Median of 7 trials of ns/call, with [min, max]. Measured before the review; not repeated. The fixes added one
boolean branch to the test double, which affects only the two rows that use the double.

| row | all 308 calls | 307 small calls (exploratory) |
|---|---|---|
| E1 `pipe_cpu::normalize` (baseline) | 1293.9 [1149.0, 1450.0] | 147.9 [146.0, 156.8] |
| P3 `pipe_cpu::normalize` (untraced) | 1230.1 [1147.7, 1473.8] | 146.6 [145.3, 153.6] |
| P3 `pipe_cpu::normalize_traced` (Record) | 2564.3 [2464.4, 2715.1] | 279.9 [278.2, 286.4] |
| P3 `pipe_gpu::normalize` (untraced, test double) | 1338.9 [1278.6, 1470.0] | 181.8 [165.5, 186.2] |
| P3 `pipe_gpu::normalize_traced` (Record, test double) | 5280.3 [5095.4, 5886.8] | 510.4 [491.8, 538.2] |

- Untraced against E1, all calls: −4.9%. This meets the ±5% criterion. **[post-review wording]** The trial spread
  (about ±15%) is wider than the criterion, so the result is reported as "not contradicted", not as a confirmation.
- Traced against untraced (CPU), all calls: **2.08×**. The pre-registered bound was ≤ 2.0×, so this part is
  **refuted**.
- **[post-review]** The 307-small-call split was not pre-registered, so it is exploratory: −0.9% and 1.91×.
- Cause [inference, not measured separately]:
  - the byte-wise FNV-1a over the output;
  - one `Vec` per record.

  The GPU path on the test double digests three times (readback, used, exit); 3.9× there has no threshold. Against a
  real dispatch the ratio is unknown [not run].
- Possible remedies, untested: a word-wise digest, or digesting only `ReadBack`.

### 3.6 Negative controls: 7 controls in 8 runs (H6 holds) [measured (CPU, test double); records-only for N4a]

| control (run) | mutation (tools/mutate.py) | caught as | pre-registered |
|---|---|---|---|
| N1a empty-input return reported as dispatched | runtime/double | `dispatch-len` 9 | 9 |
| N1b validation return reported as dispatched | generated root | `model-error` 62 (+ `dispatch-unresolved` 62) | 62 |
| N2a dispatched, not read back, output used | runtime/double | `used-without-readback` 237 (+ `dispatch-unresolved` 237) | 237 |
| N2b readback reported, other vector used | runtime/double | `used-digest-mismatch` 236 | 1..237, explained |
| N3, run 1: fallback reported as GPU (`none`) | X1 selector | claim-unsupported 308 (`declared_cpu:no_device`) | 308 |
| N3, run 2: (`device`, lost) | X1 selector | claim-unsupported 308 (62 `host_early:validation` + 246 `declared_cpu:after_gpu_error`) | 308 |
| N4a missing record | record file | `missing` 1 | 1 |
| N4b missing exit | generated root | `frame` 62 | 62 |

- GPU evidence counted under every control: 0.
- N2b's one uncaught call is call 1 (input `[0]`, k = 0). There `kernel(0, 0) = 0`, so the substituted vector equals
  the value read back. It is a real blind spot: a substitution with an equal value cannot be seen, and it is
  harmless for the value.
- The runtime controls ran on the double, which uses the runtime's text at the mutated points. On the device they apply
  to the real `gpu.rs`. They were type-checked (exit 0) but not run.
- **[post-review]** N4a now also writes `control: "N4a"` into the header of the edited record file.

### 3.7 Classifiers agree (H7 holds) [measured (CPU, test double)]

On every valid record of every run, the Rust `path::class` equals the checker's class (0 disagreements).

### 3.8 GPU code type-checks (H8 holds) [measured (type check)]

- `cargo check` exit 0, 0 warnings:
  - E-kernel and E-prekernel with the real async runtime (`--workspace`; `app/gpu`; `app/blocking`), including `run_e`;
  - X1-Bfb with the real sync runtime, including `run_x1`.
- The mutated real-runtime workspaces: exit 0.
  - N1b: 1 warning (unused import).
  - N2a: 2 warnings (unreachable statement, unused variable).
  - The log's counts include cargo's summary line.
- `naga` accepted the three `kernel.wgsl` files (byte-identical to E1 and X1).
- Repeated after the review fixes with the same results (`out/types/check.log`).

### 3.9 [post-review] Exploratory, outside PREREG: a device error after dispatch [measured (CPU, test double)]

`P3_DOUBLE=fail_after_dispatch` makes the double emit `DeviceError` after `Dispatched` and return a device error. The
predictions (`tools/expect-exploratory.json`) were written before these runs, after PREREG.
**[post-review]** "Before these runs" rests on local file times only (self-reported): the expectation file is older
than the record files. No outside party witnessed it.

| run | classes | claims unsupported | violations |
|---|---|---|---|
| E-kernel `gpu` | `host_early:validation` 62, `host_early:empty_input` 9, `dispatched_not_read` 237 | 308 | 0 |
| X1-Bfb `device` | `host_early:validation` 62, `host_early:empty_input` 9, `declared_cpu:after_gpu_error` 237 | 71 | 0 |

Both runs matched their predictions. These runs exercise in the checker and the generated code:
- `DeviceError`;
- `dispatched_not_read`;
- `after_gpu_error` after a `DeviceError`;
- the `device_err` exit rule.

They do not exercise the real runtime's error paths.

## 4. Not checked / limits

- **GPU execution** of anything [not run]:
  - the traced runtimes;
  - the busy-spin `block_on` with a real device;
  - the meaning of the WGSL;
  - whether `vkQueueSubmit` and the `Dispatched` records agree. `HANDOFF.md` §5 proposes the check; it is untested.
- **[post-review]** The device error paths after dispatch were **not tested** under the pre-registration. That covers
  `DeviceError`, `dispatched_not_read`, `after_gpu_error` after `DeviceError`, and the `device_err` exit rule. They ran
  only in the exploratory double mode of §3.9, and never in the real runtime.
- A record that lies consistently in every event and in the returned value is not detectable. The checker finds
  inconsistencies and contradictions with facts the harness observes itself (input length, outcome, its own digest of
  the result).
  - **[post-review]** A concrete undetected case: the generated root replaces the segment value *after* emitting
    `ResultUsed` (in `pipe_gpu/lib.rs`, between the `ResultUsed` line and the `post` stage). `ReadBack` and
    `ResultUsed` agree, and `Exit` agrees with the returned value, so the checker passes it.
- **[post-review]** The boundary between double and device is a mark the harness writes into its own header:
  - the Cargo feature `p3_double`;
  - the `runtime` label;
  - the adapter string.

  A forged or hand-edited header with `p3_double: false` and `runtime: device` is counted as evidence. A test on
  forged headers over double data counted 237 with `false` and 0 with `true` or a missing field
  (`out/cpu/scope-test.txt`, made by `tools/scope-test.py` [post-review, second round]; it reproduced the earlier
  file byte for byte). The mark guards against mistakes, not against a dishonest harness.
- `Dispatched` means "submitted". Whether the shader wrote the buffer is a value question for the value check, not a
  path question.
- The fixture facts (length-preserving before the segment, no fallible stage after it) are hard-coded in the harness
  header and are not derived from the generator report.
- **[post-review]** The check against an item named `path` was tested on strings only. No fixture has such an item.
- FNV-1a is not collision resistant.
- `Send` of the generic futures was not checked.
- The overhead was not re-measured after the review fixes.
- One model, one root, 308 sampled calls, two plans.

## 5. Deviations

1. `tools/expect.json` is written after PREREG. It transcribes H1, H2 and H6, and adds one number that PREREG did not
   state: E `gpu`+lost has 308 claim-unsupported, which follows from PREREG's definitions.
2. The checker withholds all GPU evidence from a run with any violation. This is stricter than PREREG's wording.
3. Extra informational run: X1-Bfb `device` + N3. Without a fallback, the mutation changes nothing; 71 unsupported.
4. `--features app/gpu` was used instead of `--features gpu` (workspace syntax).
5. Absolute paths in the logs were replaced by `<target-dir>` or by relative paths.
6. The `x1gen` copy traces only the `fallback: cpu` plan shape. Other X1 plan shapes are generated untraced.
7. **[post-review, previously undisclosed]** PREREG lists `DeviceError(kind)`; the implementation has `DeviceError`
   without a kind. The record does not say which device error happened; the caller still gets the `GpuError`.
8. **[post-review, previously undisclosed]** The checker's class `dispatched_not_used` and Rust's `Class::Incomplete`
   are not in PREREG's terms. Neither occurred in any valid record; Rust's `Incomplete` appeared on the 62
   invalid records of N4b.
9. **[post-review]** These were added after the review:
   - the build mark `p3_double`, `stages` in the header and the expectations, and the build-failure guard;
   - the N4a header fix and the `path` collision check;
   - the exploratory double mode `fail_after_dispatch` and its two runs.

## 6. Environment and disk

- The shared target directory held the wgpu chain's metadata from E1. `cargo check` reused it.
- The P3 builds added 206 files (11.5 MB) there, counted as the files newer than `PREREG.md` after the post-review
  repetition. They were not deleted.
- Free space stayed ≥ 337 MB; the limit was 150 MB. No wgpu rlib was built.
- The assembled workspaces (`build/`) were deleted after the runs. They can be regenerated with `tools/assemble.sh`.

## 7. Files

- `PREREG.md`, `PREREG-SHA256.txt`, `REPORT.md`, `REPORT-en.md`, `HANDOFF.md`.
- `inputs/`: dumps, export, layout, sites, rule, X1 plan, reference vectors. `lock/Cargo.lock`.
- `tools/`:
  - generators and runtimes (`e1gen.py`, `x1gen.py`, `m3gen.py`, `gpu_runtime_async.rs`, `gpu_runtime.rs`,
    `path_record.rs`);
  - `gen-all.sh`, `assemble.sh`, `mutate.py`;
  - `run-cpu.sh`, `run-gpu.sh` (not run);
  - `check-types.sh`, `bench.sh`;
  - `check_paths.py`, `verdict.py`, `expect.json`, `expect-gpu.json`, `expect-exploratory.json` [post-review],
    `scope-test.py` [post-review],
    `env.sh`.
- `hand/`:
  - harnesses `run_e`, `run_x1`, `common/harness.rs`;
  - test doubles in `double/`;
  - `bench/`;
  - E1's `app` and `cpu_only` (unchanged).
- `gen/`: E-kernel, E-prekernel, X1-Bfb.
- `orig/`: the E1 and X1 originals, including `E-prekernel` [post-review], and their sha256 values.
- `out/cpu/` (records, summaries, `check.txt`, `check.json`, `verdict.txt`, `run.log`, `scope-test.txt`
  [post-review]), `out/failtest.log` [post-review], `out/types/check.log`, `out/bench/bench.txt`.

The `Cargo.lock` files next to each `Cargo.toml` under `gen/`, `orig/` and `hand/` were added after the review for repository governance only; they do not change the generated sources or the recorded outputs.
