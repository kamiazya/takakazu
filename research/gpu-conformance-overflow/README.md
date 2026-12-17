# gpu-conformance: release build versus release with overflow checks

Research record. Base revision: `c47bd75`. This branch changes no product code, no test
suite and no CI setting; everything it writes is under `research/gpu-conformance-overflow/`.
It does not propose a change to the required CI settings; it only records evidence for that
decision. It answers the comparison the maintainer asked for in kamiazya/takakazu#705.

Pre-registration: sections 1 to 5 were committed in `a4da189` before any lake or cargo run of
this record. The evidence is that commit's local commit time, 2026-12-17T01:23:54Z, and that it
contains only this README; the commit was not pushed at that time, so no third party can
confirm the order. After the run, one sentence of section 2 was corrected for a typo (the
two environment variables were written as one, `VK_DRIVER_FILES=VK_ICD_FILENAMES=...`); its
meaning is unchanged, and `git diff a4da189 HEAD` shows every later change to sections 1 to 5.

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
`VK_DRIVER_FILES` and `VK_ICD_FILENAMES`, both set to
`/usr/share/vulkan/icd.d/lvp_icd.json`, as the run scripts set them. `CARGO_BUILD_JOBS=3`. Each configuration has its own `CARGO_TARGET_DIR`, so that switching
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

## 6. Results

Observed on 2026-12-17, x86_64 Linux (4 CPUs, shared with other jobs), rustc 1.97.1 (LLVM
22.1.6), Mesa lavapipe `mesa-vulkan-drivers` 25.2.8-0ubuntu0.24.04.5, adapter "llvmpipe (LLVM
20.1.2, 256 bits)", wgpu 30.0.2 (`results/environment.txt`, with the sha256 of the emitted
files, which were generated with `lake exe generate` from the unmodified sources of `c47bd75`;
copies of the two emitted Rust files are in `results/emitted/`). Raw data:
`results/observe.json`, `results/cost.json` (R, R+OC) and `results/observe-D.json`,
`results/cost-D.json` (D).

Commands. SCRATCH is an absolute path to a directory outside the repository. The emitted files
are generated from the repository root (`export PATH=$HOME/.elan/bin:$PATH` first):

```sh
mkdir -p SCRATCH/emitted
(cd experiments/overflow-policy && lake build generate \
  && lake exe generate rust > SCRATCH/emitted/overflow_policy.rs \
  && lake exe generate wesl > SCRATCH/emitted/overflow_policy.wesl \
  && lake exe generate vectors > SCRATCH/emitted/overflow_policy_vectors.txt)
(cd experiments/scalar-params && lake build generate \
  && lake exe generate u32-rust > SCRATCH/emitted/scalar_params_u32.rs \
  && lake exe generate u32-wesl > SCRATCH/emitted/scalar_params_u32.wesl \
  && lake exe generate u32-vectors > SCRATCH/emitted/scalar_params_u32_vectors.txt)
```

The rest runs from `research/gpu-conformance-overflow/`:

```sh
export SITE_U32='[".wrapping_add(r.wrapping_mul(p))", " + r.wrapping_mul(p)", ".wrapping_sub(r.wrapping_mul(p))"]'
python3 -I harness/run.py setup SCRATCH
python3 -I harness/run.py observe SCRATCH results/observe.json
python3 -I harness/run.py cost SCRATCH results/cost.json
CONFS=D python3 -I harness/run.py observe SCRATCH results/observe-D.json
CONFS=D python3 -I harness/run.py cost SCRATCH results/cost-D.json
python3 -I harness/triggers.py SCRATCH/emitted > results/triggers.txt
```

### 6.1 Correctness on the unmodified emitted code (prediction 1: held)

| Program | Sets (inputs) | R | R+OC | D |
|---|---|---|---|---|
| `overflow_policy` | vectors 4292, random 4194304 | exit 0, 0 mismatched | exit 0, identical lines | exit 0, identical lines |
| `scalar_params_u32` | 7 sets x 131105 states | exit 0, 0 mismatched | exit 0, identical lines | exit 0, identical lines |
| `gpu-conformance` | vectors 3075, random 4194304 | exit 0, 0 mismatched | exit 0, identical lines | exit 0, identical lines |

"Identical lines" means every printed line per set, the FNV-1a 64 hashes of input, CPU output
and GPU output included, equals the R run. No panic in any configuration: no false positive
from the emitted code, the harness of `src/bin/*.rs`, or wgpu/naga/wesl, on these inputs.

### 6.2 Detection power (predictions 2, 3, 4: held)

| Program | Defect (one site) | R | R+OC | D |
|---|---|---|---|---|
| `overflow_policy` | `plus`: `a.wrapping_add(b)` -> `(a + b)` in `u32_wrapping_add` | exit 0, lines identical to unmodified (BLIND) | exit 101, `attempt to add with overflow` at `overflow_policy.rs:14:5`, in the vectors set | as R+OC |
| `scalar_params_u32` | `plus`: outer `.wrapping_add(r.wrapping_mul(p))` -> `+ r.wrapping_mul(p)` | exit 0, identical (BLIND) | exit 101, `attempt to add with overflow` at `scalar_params_u32.rs:15:48`, in the set `default` | as R+OC |
| `scalar_params_u32` | `mask`: `>> (s & 31u32)` -> `>> s` | exit 0, identical (BLIND) | exit 101, `attempt to shift right with overflow` at `:15:48`, after the sets `default`, `r_eighth`, `small` were printed, i.e. in `shift_40` | as R+OC |
| `overflow_policy` | `control`: `wrapping_add` -> `wrapping_sub` (same site) | exit 1; 4264 of 4292 and 4194304 of 4194304 mismatched | identical to R | identical to R |
| `scalar_params_u32` | `control`: the same site as `plus`, `wrapping_sub` | exit 1; mismatches in all 7 sets | identical to R | identical to R |

Triggering inputs. The panic names the source line, not the input. That the panic is in the
vectors set (overflow_policy) and in the set `default` (scalar_params_u32 `plus`) follows from no
set line being printed before it; `shift_40` for `mask` from three set lines being printed. The
input within the set is not observed. For the two `plus` defects it is from a model of the Rust
code (`harness/triggers.py`, `results/triggers.txt`): for overflow_policy `plus`, 1605 of the 4292 vector pairs
overflow, the first being input 27, `(1, 4294967295)`; for scalar_params_u32 `plus`, 16 to 32 of
the 33 vector states of each set overflow, the first being state 1 of `default` (all cells
`4294967295`). For `mask` it is inferred, not modelled (`triggers.py` does not cover it): Rust's
shift check depends on the amount alone, so every state of `shift_40` and `shift_max` should
panic and the first should be state 0 of `shift_40`.

### 6.3 Cost (prediction 5: held)

Wall seconds. Rebuild and run: 5 repetitions interleaved R, R+OC; min / median / max. D was
measured afterwards, interleaved with nothing (section 7).

| Measure | R | R+OC | D |
|---|---|---|---|
| cold build, dependencies + `overflow_policy` (1 repetition) | 91.7 | 91.5 | 44.9 |
| rebuild `overflow_policy` | 0.63 / 0.68 / 0.77 | 0.67 / 0.72 / 0.74 | 0.43 / 0.46 / 0.49 |
| rebuild `scalar_params_u32` | 0.61 / 0.66 / 0.72 | 0.62 / 0.66 / 0.70 | 0.47 / 0.48 / 0.52 |
| rebuild `gpu-conformance` | 0.98 / 1.06 / 1.12 | 0.95 / 1.01 / 1.03 | 0.72 / 0.82 / 0.88 |
| run `overflow_policy` | 1.90 / 1.97 / 2.05 | 1.86 / 2.00 / 2.06 | 13.49 / 13.75 / 14.67 |
| run `scalar_params_u32` | 0.42 / 0.43 / 0.46 | 0.40 / 0.42 / 0.46 | 3.64 / 3.81 / 3.87 |
| run `gpu-conformance` | 0.19 / 0.19 / 0.21 | 0.19 / 0.20 / 0.21 | 1.24 / 1.25 / 1.27 |
| stripped size `overflow_policy` (bytes) | 4989440 | 5155480 (+3.3%) | 13230992 |
| stripped size `scalar_params_u32` | 4988112 | 5154168 (+3.3%) | 13227960 |
| stripped size `gpu-conformance` | 8442192 | 8652008 (+2.5%) | 25125936 |

In rebuild and run time, R and R+OC differ by less than the spread of the repetitions (the cold
build had one repetition, so no spread); the
stripped binaries are 2.5-3.3% larger. D builds in about half the cold time and runs 6.5 to 9
times slower.

## 7. Deviations from the pre-registration

- Cold build: one empty target directory per configuration, not per program. The first program
  built (`overflow_policy`) carries the whole dependency build; the other two then built in
  0.7-1.3 s, which are rebuilds of their own crate, not cold builds, and are left out of the
  table (they are in `results/cost.json`).
- D was added to `harness/run.py` (the `CONFS` variable) after the R and R+OC runs, and run
  separately, so its times are not interleaved with R and R+OC.
- The scalar_params_u32 `plus` site is named in sections 6.2 and 7, not in section 5 as the
  pre-registration said. It was chosen after generation: the outer `wrapping_add` of
  the stencil sum (the emitted file has two `wrapping_add` in the sum and three in the
  indices).
- The triggering input within a set is modelled, not observed (section 6.2).
- Only the programs were run, not the run scripts: no record check, no WGSL negative control.
  This host has Mesa 25.2.8, not the 26.2.4 of the committed records, so the record checks
  would fail on the driver version regardless of the configuration.

## 8. Limitations

- Three programs, one machine, one driver; the other experiment programs of gpu-conformance
  (wave, splitmix64, exp, prefix_xor, two_sum, fixed_point, posterize, storage, scalar_params,
  conversions) were not built with overflow checks, so a false positive there (in their harness
  code or emitted code) is not excluded.
- Detection needs an input on which the planted operation overflows. The defects here overflow
  on many inputs of the existing sets; a `+` at a site whose operands never overflow on the sets
  is not detected by R+OC either. Only `+` for `wrapping_add` and a dropped `& 31u32` were
  planted; `wrapping_sub`/`wrapping_mul` printed as `-`/`*` and left shifts were not.
- Under R these defects change no value: release `+` on `u32` wraps and release `>>` masks the
  amount. The defect is a printed text that no longer says what the IR says, which any debug
  build (or other build with overflow checks) would see as a panic on an overflowing input.
- In R+OC a detected defect is a panic (exit 101) that stops the program at the first
  overflowing input, so the sets after it are not compared and the mismatch counts are not
  printed. The run scripts fail on any nonzero exit of the main run (`set -euo pipefail`, the
  program piped into `tee`), but their negative controls require exit 1 exactly; that interaction was not
  run.
- Cold build times are one repetition on a machine shared with other jobs.

## 9. Decisions for the maintainer (not proposed here)

- Whether to build gpu-conformance's programs with overflow checks (environment variable or a
  profile in `Cargo.toml`), given no false positive and no measurable time cost on this subset.
- If so, whether to first run the remaining programs under R+OC to look for false positives.
- Whether a panic (exit 101) should be reported as its own outcome by the run scripts, distinct
  from a mismatch (exit 1).

## 10. Second round: the remaining programs (pre-registration)

Written and committed before any lake or cargo run of this round. Every result of this round is
stated for this host only: the rustc named in section 11, Mesa lavapipe 25.2.8 (the package of
section 6), x86_64 Linux. Nothing in it is claimed for another toolchain, driver or machine.

### 10.1 Programs

The binaries of `tests/gpu-conformance/src/bin` at `c47bd75` are 13; round one covered
`overflow_policy` and `scalar_params_u32` (and the main program). The other 11, with the run
script that runs each and its negative controls (all of them change the WGSL or WESL that the
GPU runs, never the Rust):

| Program | Script | Inputs of the main run (the script's defaults) | Negative controls (expected: exit 1 and the script's condition on the printed lines) |
|---|---|---|---|
| `conversions` | `run-conversions.sh` | vectors + random | `conversions_zero_extend`, `conversions_or1` |
| `exp` | `run-exp.sh` | vectors + 16777216 random | the coefficient 1/7! times ten |
| `fixed_point` | `run-fixed-point.sh` | vectors + random | `fixed_point_shift12`, `fixed_point_noparity` |
| `posterize` | `run-posterize.sh` | vectors + all 2^32 f32 bit patterns | the clamp bound compared as 2 |
| `prefix_xor` | `run-prefix-xor.sh` | vectors + random | `prefix_xor_shift`, `prefix_xor_carry` |
| `scalar_params` | `run-scalar-params.sh` | every parameter set of the vectors | the mutated lowerings `swap`, `as_element` |
| `splitmix64` | `run-splitmix64.sh` | vectors + random | `splitmix64_carry`, `splitmix64_const` |
| `storage` | `run-storage.sh` | 8 x 8 and 64 x 64 grids, default counts | the coefficient 0.2 changed to 0.21 |
| `storage_uniform` | `run-storage.sh` | the wave and gather vectors | `swap-fields`, `same-field`, `as-element`, `gather-swap-fields` |
| `two_sum` | `run-two-sum.sh` | vectors + random (exit 0 or 1 both accepted) | the last Dekker term `al * bh` |
| `wave` | `run-wave.sh` | vectors, unit and scaled sets | `wave_coef_mutant`, `wave_index_mutant` |

That is 20 negative controls. `storage` and `storage_uniform` are built by one cargo command.

### 10.2 Method

- **Inputs.** The emitted files are generated with `lake build generate` and `lake exe generate`
  as each experiment's `check.sh` does. `wave-grid` and `exp-f32` require mathlib in their
  `lakefile.toml`, and this host has no copy of it; their generators do not import mathlib
  (`exp-f32/Main.lean` says so; `wave-grid`'s `generate` imports `WaveGrid` and `Evidentc`).
  If lake cannot resolve the manifest without fetching mathlib, they are generated from a
  scratch copy of the experiment's sources whose `lakefile.toml` keeps only the generator's
  libraries and the path requirement on evidentc; section 11 then says so. `run-storage.sh`
  generates its own inputs in `experiments/storage-lowering/out/` (an ignored directory).
- **Scratch mirrors.** As in round one, one mirror tree per configuration outside the
  repository: a copy of `tests/gpu-conformance` (sources, `Cargo.toml`, `Cargo.lock`, `shaders/`,
  `records/`, the scripts; no `target/` or `out/`), `scripts/` as a symbolic link, and
  `experiments/<name>/out/...` holding the generated files (for `storage-lowering`, a symbolic
  link to the experiment, since its script runs lake there). The run scripts read
  `target/release/<bin>`, so each configuration needs its own mirror; R+OC is the same mirror
  content with `CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=true` in the environment of every cargo
  call. `tests/gpu-conformance` itself is not edited.
- **Toolchain.** The scripts call `cargo` and `rustc` of the default toolchain, which is
  rustc 1.97.0 on this host, while the crate declares `rust-version = "1.97.1"`. If cargo 1.97.0
  refuses to build the crate for that reason, every build of this round uses 1.97.1
  (`RUSTUP_TOOLCHAIN=1.97.1`, as round one did with `cargo +1.97.1`), and the results are stated
  for 1.97.1, not 1.97.0. `--ignore-rust-version` is not used.
- **Observations.** A harness (`harness/round2.py`) runs, per configuration, the main run and
  every negative control with the arguments the script uses, and records the exit status,
  the printed lines and any panic message. It applies the script's own condition to each
  control. Then each run script is run once per configuration in its mirror, and its log and
  exit status are kept, to see how the script itself judges the runs. The scripts are
  expected to fail at their last step, the comparison with the committed record, because the
  records name Mesa 26.2.4; that failure is separated from R versus R+OC by comparing the two
  configurations' printed lines directly.
- **Comparison (b).** Every line a program prints, minus the lines that name the adapter and
  driver (identical in both, recorded once) and minus the measured times of `storage`'s
  `timing` lines (they vary between runs; their counts are compared).
- **Run time (d).** Wall time of the main run of each program, interleaved R, R+OC; 5
  repetitions each, or 3 for a program whose first run takes longer than 60 s. Min, median,
  max. The printed lines of every repetition must equal those of the first.
- **Cleanup.** The mirrors' `target/` and `out/` are deleted at the end; only summaries and
  small raw files are committed under `results/round2/`.

### 10.3 Predictions and what refutes them

1. **(a) No false positive.** No program panics in R+OC on its main run. Basis: the harness
   code of each program uses `wrapping_*` for its hashes and pseudo-random generators, and the
   emitted Rust that round one read printed wrapping operations as `wrapping_*`. Refuted by any
   panic or exit status other than R's. Where a panic is most likely if it exists: a loop
   counter over all 2^32 inputs (`posterize`), index arithmetic with a large constant in the
   emitted Rust (`wave`, `storage`), u32 products (`fixed_point`, `splitmix64`).
2. **(b) No output difference.** Every compared line of every program and control is the same
   in R and R+OC. Refuted by one differing line.
3. **(c) Controls unchanged.** Each of the 20 controls gives exit 1 in R+OC as in R, and passes
   the script's condition in both. The CPU side of a control is the unmodified Rust on the same
   inputs as the main run, so no new overflow is expected on it; the only code that sees the
   changed GPU words is the comparison. Refuted by a control that panics (exit 101) in R+OC,
   or that passes in one configuration and fails in the other. A control that expects a
   mismatch and panics instead is reported as such, and the script's verdict on it recorded.
4. **(d) Run time.** The median of R+OC is within 10% of R's for every program, or the
   difference is inside the spread (min to max) of the repetitions. Refuted by a median
   difference larger than 10% and outside the spread. One machine, shared with other jobs:
   a measurement here, not a bound.
5. **The scripts.** Run in a mirror, each script passes its main run and every control in both
   configurations and fails at the record comparison, on the same keys in R and R+OC. Refuted by
   a script that fails earlier in one configuration, or on different keys.

These predictions say nothing about planted defects in the emitted Rust (round one), about
inputs that the sets do not contain, or about other hosts.
