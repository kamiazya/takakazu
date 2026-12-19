# P3 hand-off: re-counting X1 by path and running the controls on a Vulkan device

This is for the team that can run a GPU (or lavapipe). Nothing in this directory has run on a GPU.
- All commands are relative to this research directory.
- Paths into the operating system (the Vulkan ICD file) depend on the distribution and are given as placeholders.

## 0. What you get

| item | what it is |
|---|---|
| `gen/E-kernel`, `gen/E-prekernel` | E1 case-E crates with path records: `pipe` (shared, holds `path.rs`), `pipe_cpu`, `pipe_gpu`. The real async runtime is `pipe_gpu/gpu.rs`. |
| `gen/X1-Bfb` | X1's plan `gpu-kernel-fb` (a declared CPU realisation chosen at run time, with the `Ran` label), with path records. The real sync runtime is `pipe/gpu.rs`. Used only to re-count X1's run. |
| `hand/run_e`, `hand/run_x1` | harnesses: one JSON record per call on stdout, a summary on stderr |
| `tools/assemble.sh <fixture> device [<control>]` | makes `build/<fixture>-device[-<control>]/`, a Cargo workspace with the **real** runtime |
| `tools/run-gpu.sh` | runs everything below in one go (never run by P3; only `bash -n`) |
| `tools/check_paths.py` | the evidence checker |
| `tools/verdict.py` + `tools/expect-gpu.json` | compare with the predicted counts |

Changes to the harness relative to X1's recording harness (all in `hand/run_x1`):
- every call runs twice: once with `normalize_traced(.., &mut Record)` and once with the untraced `normalize`;
- the two results and the two `Ran` labels are compared;
- one record line is written per call, holding the input length, the outcome, the harness's own digest of the
  returned value, the `Ran` label as the claim, the class computed by Rust, and the events;
- the adapter string goes into the header.
- post-review additions: the header also holds `p3_double` (true only when the harness was compiled with the Cargo
  feature `p3_double`, which only `tools/assemble.sh double` sets) and `stages` (the compiled crate's stage names).
  The checker counts GPU evidence only when `p3_double` is present and false and `runtime` is `device`;
  `tools/verdict.py` compares `stages` with the expected list, so a stale binary of another fixture shows.

The CPU test double is **not** used in `device` workspaces.

## 1. Prerequisites

- Rust 1.97.1 (`cargo +1.97.1`), Python 3, a Vulkan loader and Mesa's lavapipe ICD. `naga` is optional.
- The crate registry must contain `wgpu =30.0.2` and `pollster =1.0.3` (pinned in `lock/Cargo.lock`).
  - `tools/env.sh` runs cargo `--offline`.
  - If your registry cache is empty, run once: `ws=$(tools/assemble.sh E-kernel device) && (cd "$ws" && cargo +1.97.1 fetch)`.
- A target directory outside this directory: `export CARGO_TARGET_DIR=<dir>`.
  - A debug build of wgpu needs several hundred MB. X1 measured 249 MB before it was stopped.
- Make lavapipe the only adapter: `export VK_ICD_FILENAMES=<path to lvp_icd.*.json>`.
  - Record `vulkaninfo --summary` in `out/gpu/vulkaninfo.txt`.
  - The runtime asks wgpu for any Vulkan adapter. The adapter actually used is written into every record file's
    header (`adapter`). The checker labels `device type Cpu` as a software adapter.

## 2. Check that you run what P3 ran

```bash
sha256sum PREREG.md; cat PREREG-SHA256.txt          # must match
tools/gen-all.sh out/regen >/dev/null && diff -r gen out/regen  # the generator is deterministic: no output expected
```

## 3. Re-count X1's 308 calls by path (X1-Bfb)

```bash
source tools/env.sh
ws=$(tools/assemble.sh X1-Bfb device)
(cd "$ws" && c build -p run_x1)
mkdir -p out/gpu
"$CARGO_TARGET_DIR/debug/run_x1" X1-Bfb device > out/gpu/X1-Bfb-device.jsonl 2> out/gpu/X1-Bfb-device.summary
"$CARGO_TARGET_DIR/debug/run_x1" X1-Bfb none   > out/gpu/X1-Bfb-none.jsonl   2> out/gpu/X1-Bfb-none.summary
python3 tools/check_paths.py out/gpu/X1-Bfb-device.jsonl out/gpu/X1-Bfb-none.jsonl
```

The 308 calls are X1's: the 307 reference cases plus the 70000-element input, in the order of `inputs/vectors.rs`.
Each record carries the call index and the input length, so the 62 cases that expect an error and the 9 empty
inputs can be listed: `outcome == "model_err"` and `in_len == 0`.

**Prediction** for `device` (inference from the code and the CPU run; not measured on a device):
- `Ran` labels: `gpu` 308, as in X1.
- Classes:
  - `host_early:validation` 62;
  - `host_early:empty_input` 9;
  - `device_read_back_used` 237.
- Claims unsupported: 71.
- GPU evidence counted: 237. This is evidence for this adapter only: lavapipe is software, so the result is scoped to
  that environment.

The summary also reports "lean mismatches". The checker does **not** judge values. The WGSL has never been executed:
- a non-zero mismatch count is a value finding, separate from the path count;
- please report it.

X1's third mode, the "failing mock device", has no device counterpart unless a fault is injected. P3 reproduces it
only with the test double (`out/cpu/X1-Bfb-device-lost.jsonl`):
- 62 `Ran::Gpu` labels with class `host_early:validation`;
- 246 `declared_cpu:after_gpu_error`.

## 4. All runs and controls in one go

```bash
CARGO_TARGET_DIR=<dir> tools/run-gpu.sh
```

It runs:
- `E-kernel` and `E-prekernel` in modes `gpu` and `cpu`;
- `X1-Bfb` in modes `device` and `none`;
- the controls:
  - N1a, N1b, N2a, N2b and N4b on `E-kernel` `gpu`;
  - N3 on `X1-Bfb` `none` and `device`;
  - N4a on the `E-kernel` `gpu` records.

Then it runs the checker (`out/gpu/check.txt`, `out/gpu/check.json`) and the verdict (`out/gpu/verdict.txt`).

**[post-review]** The script deletes earlier record, summary, check and verdict files in `out/gpu/` at the start. If
any build fails, it writes no check or verdict and exits non-zero. A build marked `NOT RUN` must be fixed and the
script run again.

`tools/mutate.py` applies each control. On the device, the runtime controls change the **real** `gpu.rs`:

| control | file | change |
|---|---|---|
| N1a | `gpu.rs` | the empty-input return emits `Dispatched{len 0}` and `ReadBack` instead of `HostReturn(empty_input)` |
| N1b | `pipe_gpu/lib.rs` | the validation return emits `Dispatched{1, len}` instead of `HostReturn(validation)` |
| N2a | `gpu.rs` | `return Ok(input.to_vec())` right after `Dispatched`, so there is no map and no readback |
| N2b | `gpu.rs` | after `ReadBack`, the function returns the input instead of the value read back |
| N3 | `pipe/lib.rs` (X1-Bfb) | `CpuNoDevice` and `CpuAfterGpuError` become `Ran::Gpu` |
| N4a | record file | the record of call 17 is deleted |
| N4b | `pipe_gpu/lib.rs` | the `Exit` on the validation path is removed |

- A mutation that does not hit its text exactly once is reported as `NOT RUN` (exit 5).
- P3 type-checked every mutated real-runtime workspace (`out/types/check.log`; exit 0). N1b and N2a give expected
  warnings: an unused import, unreachable code, and an unused variable.

**Predicted verdict** (`tools/expect-gpu.json`) [inference, not measured on a device]. Every line `HOLDS`:
- N1a: 9 × `dispatch-len`;
- N1b: 62 × `model-error`;
- N2a: 237 × `used-without-readback`;
- N2b: between 1 and 237 × `used-digest-mismatch`. On the CPU it was 236: for call 1 (`[0]`, k = 0) the kernel's
  output equals its input;
- N3 `none`: 308 claim-unsupported;
- N4a: 1 × `missing`;
- N4b: 62 × `frame`.

Under N2a and N2b the values are wrong as well. The control is about the checker catching it from the records alone.

## 5. Optional independent witness (untested)

The records are self-reports of the code under test. A record that lies consistently in every event and in the
returned value is not detectable by the checker. An outside witness on lavapipe is the Vulkan API dump layer, if it is
installed:

```bash
source tools/env.sh
ws=$(tools/assemble.sh E-kernel device) && (cd "$ws" && c build -p run_e)   # unmutated build (run-gpu.sh leaves a mutated one)
VK_INSTANCE_LAYERS=VK_LAYER_LUNARG_api_dump VK_APIDUMP_OUTPUT_FORMAT=text \
VK_APIDUMP_LOG_FILENAME=out/gpu/apidump-E-kernel.txt \
  "$CARGO_TARGET_DIR/debug/run_e" E-kernel gpu > out/gpu/E-kernel-gpu-dump.jsonl 2>/dev/null
grep -c 'vkQueueSubmit' out/gpu/apidump-E-kernel.txt
grep -c 'vkCmdDispatch' out/gpu/apidump-E-kernel.txt
python3 -c "import json;r=[json.loads(l) for l in open('out/gpu/E-kernel-gpu-dump.jsonl')][1:];print(sum(e['e']=='dispatched' for x in r for e in x['events']))"
```

Expected relation (inference):
- the harness calls every input twice (traced and untraced), so `vkCmdDispatch` = 2 × the sum of `stages` over the
  `dispatched` events;
- `vkQueueSubmit` ≥ 2 × the number of `dispatched` events. wgpu may submit internally as well.

Report the numbers. Do not treat a difference as a failure before it has been explained.

## 6. What to send back

- `out/gpu/*.jsonl`, `out/gpu/*.summary`, `out/gpu/check.txt`, `out/gpu/check.json`, `out/gpu/verdict.txt`;
- `out/gpu/vulkaninfo.txt`;
- the `adapter` string;
- `sha256sum tools/* gen/*/*/*` and `find hand -type f -exec sha256sum {} +`.

State the adapter in every claim. Evidence from lavapipe holds for lavapipe only.
