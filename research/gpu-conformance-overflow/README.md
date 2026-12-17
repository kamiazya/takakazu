# gpu-conformance: release build versus release with overflow checks

Research record. Base revision: `c47bd75`. This branch changes no product code, no test
suite and no CI setting; everything it writes is under `research/gpu-conformance-overflow/`.
It does not propose a change to the required CI settings; it only records evidence for that
decision.

## 1. Question

`tests/gpu-conformance` builds its programs with `cargo build --release --locked`, and the
experiment programs include the emitted Rust of an experiment as a module
(`tests/gpu-conformance/src/bin/overflow_policy.rs:25`,
`tests/gpu-conformance/src/bin/scalar_params_u32.rs:24`). The release profile has
`overflow-checks = false`, so a `wrapping_add` printed as `+`, or a dropped shift mask `& 31u32`,
computes the same value as the correct code on the CPU side of the comparison, and the
CPU-GPU comparison cannot see it.

What changes, for a small subset of gpu-conformance, if the same release build is made with
overflow checks on: correctness on the unmodified emitted code, detection of planted defects in
the emitted Rust, build and run time, and binary size?

## 2. Configurations

- **R**: as in the repository, `cargo build --release --locked --features F --bin B`.
- **R+OC**: the same command with `CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=true` in the
  environment. Nothing else changes (`debug-assertions` stays off, `opt-level` stays 3). The
  setting applies to every crate of the build, dependencies included (wgpu, naga, wesl).
- **D** (optional, only if the budget allows): `cargo build --locked` (dev profile). If it is
  not run, section 5 says so.

Toolchain: `cargo +1.97.1` for every configuration (the crate's `rust-version` is 1.97.1; the
default toolchain of the machine is 1.97.0). Lavapipe through
`VK_DRIVER_FILES=VK_ICD_FILENAMES=/usr/share/vulkan/icd.d/lvp_icd.json`, as the run scripts set
it. `CARGO_BUILD_JOBS=3`. Each configuration has its own `CARGO_TARGET_DIR`, so that switching
between them does not rebuild the other.

## 3. Subset and harness

Programs (chosen because they are the experiment programs of gpu-conformance whose emitted Rust
has wrapping arithmetic, and the second has the only run-time masked shift of any experiment,
`.shrBy ... (.and s 31)` in `experiments/scalar-params/ScalarParams/U32Heat.lean`):

| Program | Feature | Emitted Rust | Inputs |
|---|---|---|---|
| `overflow_policy` | `overflow-policy` | `experiments/overflow-policy`: `lake exe generate rust` | vectors (from `generate vectors`) + the `random` set at the default count, 4194304 |
| `scalar_params_u32` | `scalar-params-u32` | `experiments/scalar-params`: `lake exe generate u32-rust` | the 7 parameter sets of `generate u32-vectors`, each with its vector states and the default 65536 + 65536 random states |
| `gpu-conformance` (main) | none | `tests/generation/expected` (committed) | vectors + the default `random` set; a no-false-positive control only (constant shifts, no wrapping arithmetic), no defects planted |

The bins reach the emitted file by a relative `#[path]`. To plant defects without editing
`tests/gpu-conformance` or the experiments, each run uses a scratch tree outside the repository
that mirrors the layout: a copy of `tests/gpu-conformance` (sources, `Cargo.toml`,
`Cargo.lock`, `shaders/`; no `target/`), a symbolic link to `tests/generation`, and
`experiments/<name>/out/...` holding the emitted file (unmodified or with one planted defect).
The WGSL passed to the program is always the unmodified emitted WESL. The unmodified runs also
use the scratch tree, so that every configuration builds the same sources.

## 4. Metrics

### 4.1 Correctness on the unmodified emitted code

Per program and configuration: the exit status, and every line the program prints per set
(items, mismatched words, FNV-1a 64 hashes of input, CPU output and GPU output). R and R+OC
must agree on all of them; a panic in R+OC on unmodified code is a false positive (from the
emitted code, the harness in `src/bin/*.rs`, or a dependency).

### 4.2 Detection power

Defects planted in the scratch copy of the emitted Rust, one per build, each replacing exactly
one site (the planting fails if the pattern does not match exactly once):

| Defect | Program | Change |
|---|---|---|
| `plus` | `overflow_policy` | the `wrapping_add` of `u32_wrapping_add` printed as `+` |
| `plus` | `scalar_params_u32` | one `wrapping_add` of `heat_advance` printed as `+` (the one chosen is named in section 5) |
| `mask` | `scalar_params_u32` | `(s & 31u32)` written `s`, if the emitted file has the mask |
| `control` | both | the same `wrapping_add` as in `plus` written `wrapping_sub` (a value change, to show the comparison is not vacuous) |

Per defect and configuration: the exit status, whether it panicked and with which message, and
for a panic the set and input that triggered it (from the panic message and the last line
printed); otherwise the mismatch counts per set.

### 4.3 Cost

- Cold build: one build per configuration of each program into an empty target directory,
  order R, R+OC (the dependency build dominates; one repetition only, so no spread).
- Rebuild of the program crate only (`touch` of the bin source, then the build): 5 interleaved
  repetitions per configuration (R, R+OC, R, R+OC, ...), wall time; report min, median, max.
- Run time of the unmodified program at the default counts: 5 interleaved repetitions per
  configuration, wall time; min, median, max. The run includes the GPU dispatch on lavapipe,
  which overflow checks do not change, so the CPU-side difference is diluted by it.
- Binary size of the stripped and unstripped binary, optional.

## 5. Predictions and what refutes them

1. **No false positive.** R and R+OC give the same exit status (0) and the same printed lines,
   hashes included, on every unmodified program. Refuted by any difference, or by any panic in
   R+OC.
2. **R is blind to `plus` and `mask`.** In R the defective builds exit 0 with the same lines as
   the unmodified build (`+` on `u32` wraps in release; `x >> s` with `s >= 32` masks the amount
   in release). Refuted by a mismatch or a different hash in R.
3. **R+OC detects `plus` and `mask`.** The defective builds panic (`attempt to add with
   overflow`, `attempt to shift right with overflow`), with exit status 101, on the first input
   whose CPU evaluation overflows: for `overflow_policy` `plus`, a vectors pair with
   `a + b >= 2^32`; for `scalar_params_u32` `mask`, the first state of the set `shift_40`
   (`s = 40`). Refuted by an exit without a panic.
4. **The controls are detected in both** (exit 1, mismatched words in every set where the
   changed function's value changes). Refuted by exit 0 in either configuration.
5. **Cost.** Cold build of R+OC within 15% of R; rebuild of the program crate within 15% of R;
   run time within 10% of R (the CPU part is small next to the lavapipe dispatch); binary size
   within 10%. A difference larger than these, outside the spread of the repetitions, refutes
   the prediction; it is a measurement on one machine, not a bound.

The predictions say nothing about defects other than the two planted kinds, programs other
than the three above, or a defect that overflows only on inputs that the sets do not contain.
