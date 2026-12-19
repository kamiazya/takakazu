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

## 11. Second round: results

Section 10 was committed in `7eeeca9` (local commit time 2026-12-17T02:48:16Z), before any lake
or cargo run of this round, and is unchanged since. Observed on 2026-12-17 on the host of
section 6. **Every statement of this section holds for
this host only: rustc 1.97.1 (LLVM 22.1.6), Mesa lavapipe 25.2.8-0ubuntu0.24.04.5 (adapter
"llvmpipe (LLVM 20.1.2, 256 bits)"), wgpu 30.0.2, x86_64 Linux, 4 CPUs shared with other jobs.**
It is not claimed for rustc 1.97.0, another Mesa or another machine. Raw data in
`results/round2/`: `environment.txt` (versions, sha256 of every generated input, binary sizes),
`observe.json` (one main run and every control per configuration: exit status, the script's
condition, panic lines, count and sha256 of the compared lines; the harness output with the
lines themselves left out), `time.json`, and `scripts.txt`
(the verdict lines of each run script's log per configuration).

Commands. The generated files were made as in section 6 (`lake build generate`, then
`lake exe generate ...` in each experiment, with the subcommands of its `check.sh`; for
`scalar-params` also `generate mutant wesl swap` and `as_element`), copied into the mirror of
section 10.2, then, from `research/gpu-conformance-overflow/`, with `export
RUSTUP_TOOLCHAIN=1.97.1`:

```sh
# in MIRROR/tests/gpu-conformance, once per configuration (R+OC: also
# export CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=true), deleting target/ and out/ before:
for s in conversions exp fixed-point posterize prefix-xor scalar-params splitmix64 storage two-sum wave; do
  bash run-$s.sh > LOGS/$CONF/$s.log 2>&1; echo "$s exit $?"
done
# then the 11 binaries of target/release are copied to BINS/$CONF/ and out/ to OUT-$CONF/
python3 -I harness/round2.py observe MIRROR BINS OUT-R results-observe.json
python3 -I harness/round2.py time MIRROR BINS results-time.json
python3 -I harness/round2.py time MIRROR BINS extra1.json storage   # twice, extra1 and extra2
```

### 11.1 Results per program

(a) is a panic or a different exit status in R+OC on the main run; (b) a differing compared
line in any run (main or control); (c) the controls' exit status and the script's condition in
R / R+OC; (d) wall seconds of the main run, min / median / max, interleaved R, R+OC.

| Program | Main run (R and R+OC) | (a) | (b) | (c) controls | (d) R | (d) R+OC | median |
|---|---|---|---|---|---|---|---|
| `conversions` | exit 0; 3145 vectors + 4194304 random per conversion, 0 mismatched | none | none | 2 of 2: exit 1, met / exit 1, met | 0.44 / 0.45 / 0.47 | 0.41 / 0.45 / 0.47 | +0.0% |
| `exp` | exit 0; 8031 vectors, 16777216 random, 0 outside 17u | none | none | 1 of 1: exit 1, met / same | 0.72 / 0.73 / 0.74 | 0.70 / 0.76 / 0.77 | +4.1% |
| `fixed_point` | exit 0; 27776 + 4194304 inputs, 0 mismatched words | none | none | 2 of 2: exit 1, met / same | 0.46 / 0.49 / 0.50 | 0.45 / 0.47 / 0.51 | -4.1% |
| `posterize` | exit 0; 20027 vectors, 2^32 patterns, 0 mismatched | none | none | 1 of 1: exit 1, met / same | 59.46 / 60.71 / 61.66 (n=3) | 62.47 / 62.70 / 63.72 (n=3) | +3.3% |
| `prefix_xor` | exit 0; 2176 + 4194304 inputs, 0 mismatched | none | none | 2 of 2: exit 1, met / same | 0.93 / 0.95 / 1.02 | 0.94 / 0.95 / 1.00 | +0.0% |
| `scalar_params` | exit 0; 6 sets of 8224 pairs, 0 mismatched | none | none | 2 of 2: exit 1, met / same | 0.25 / 0.25 / 0.25 | 0.24 / 0.25 / 0.29 | +0.0% |
| `splitmix64` | exit 0; 1017 + 4194304 states, 0 mismatched | none | none | 2 of 2: exit 1, met / same | 0.48 / 0.51 / 0.51 | 0.49 / 0.50 / 0.51 | -2.0% |
| `storage` | exit 0; n8 and n64 grids, 0 mismatched | none | none (times excluded, 10.2) | 1 of 1: exit 1, met / same | 4.90 / 5.33 / 6.37 | 5.34 / 5.98 / 6.42 | +12.2% |
| `storage_uniform` | exit 0; 6 wave sets + gather, 0 mismatched | none | none | 4 of 4: exit 1, met / same | 0.24 / 0.27 / 0.28 | 0.26 / 0.28 / 0.30 | +3.7% |
| `two_sum` | exit 1 (relations fail, which the script accepts), same counts | none | none | 1 of 1: exit 1, met / same | 0.62 / 0.65 / 0.67 | 0.61 / 0.64 / 0.66 | -1.5% |
| `wave` | exit 0; 208 + 262144 + 262144 pairs, 0 mismatched | none | none | 2 of 2: exit 1, met / same | 2.51 / 2.63 / 2.73 | 2.54 / 2.58 / 2.67 | -1.9% |

Every repetition printed the same
compared lines as the first. No line of stderr in the observation runs or in the script logs of
either configuration contained `panicked` or `attempt to`; the timing runs did not record stderr,
and for them only the exit status was checked. That the setting reached the build is shown by the binaries: each
R+OC binary contains the message `attempt to add with overflow` and no R binary does, and each
is 3.6-3.7% larger unstripped (`environment.txt`); round one showed that the setting makes the
emitted module of a bin check its arithmetic (planted `+`).

Predictions (section 10.3): 1 (a) held, 2 (b) held, 3 (c) held, 4 (d) held: every median except
`storage`'s within 10%, and `storage` by the spread rule of section 10.3. Two programs are worth a closer look. `posterize`: the three R+OC runs are all slower than
the three R runs (+3.3% median, outside the spread), which is consistent with a small cost, though
within the 10%; with three runs each, a complete separation arises by chance with probability
1/20, and R always ran first. `storage`: +12.2% median, inside R's spread (4.90 to 6.37), so the prediction
holds by its own rule; 10 further interleaved repetitions (not pre-registered, section 11.3)
give, over all 15, R 4.90 / 5.76 / 6.37 and R+OC 4.85 / 5.98 / 6.85, +3.8%, with the spreads
overlapping. The difference is not resolved from run to run noise on this shared machine.

Prediction 5 (the scripts) held for R versus R+OC and was wrong in its premise: every script
gave the same exit status, the same verdict lines and, where it failed, the same differing record
keys in both configurations (`scripts.txt`), but 8 of the 10 scripts did not fail at all. Their
committed records were made on Mesa 25.2.8 with rustc 1.97.1, the versions of this host, and the
runs equalled them (the date apart). Only `run-posterize.sh` and `run-storage.sh` failed, at the
record comparison, because their records name Mesa 26.2.4: `storage` on the adapter, driver and
package keys only; `posterize` also on its agreement counts (recorded under 26.2.4: 8388607
exhaustive results mismatched under the equality of `scripts/f32_results.rs`; observed here: 0,
in both configurations). That is a difference between drivers, not between R and R+OC.

### 11.2 The negative controls under R+OC

All 20 controls change the WGSL or WESL that the GPU runs; the CPU side runs the unmodified Rust
on the same inputs as the main run. In R+OC each gave exit 1 (not 101), the same printed lines as
in R, and met its script's condition, and the run script printed its verdict line (`negative
control ...: found` / `caught` / `was found`):

| Script | Control | R+OC |
|---|---|---|
| `run-conversions.sh` | `conversions_zero_extend`, `conversions_or1` | exit 1, mismatched words in both sets |
| `run-exp.sh` | coefficient 1/7! times ten | exit 1 |
| `run-fixed-point.sh` | `fixed_point_shift12`, `fixed_point_noparity` | exit 1, mismatches in both sets |
| `run-posterize.sh` | clamp bound compared as 2 | exit 1 |
| `run-prefix-xor.sh` | `prefix_xor_shift`, `prefix_xor_carry` | exit 1, GPU mismatches, 0 native mismatches |
| `run-scalar-params.sh` | `swap`, `as_element` | exit 1, mismatches in every compared set |
| `run-splitmix64.sh` | `splitmix64_carry`, `splitmix64_const` | exit 1, GPU mismatches, 0 native mismatches |
| `run-storage.sh` | coefficient 0.21 (`storage`) | exit 1, kernel mismatches in every 8 x 8 set |
| `run-storage.sh` | `swap-fields`, `same-field`, `as-element`, `gather-swap-fields` (`storage_uniform`) | exit 1, a differing compared vector in each set |
| `run-two-sum.sh` | Dekker term `al * bh` | exit 1, Dekker failures in both sets |
| `run-wave.sh` | `wave_coef_mutant`, `wave_index_mutant` | exit 1, mismatches in every set |

No control panicked, so no control that expects a mismatch was turned into a panic on these
inputs. From reading the scripts (not run with a panicking binary): every control condition
requires the exit status to be exactly 1, so a panic (101) would fail the control, with the
script's message "exit code 101, expected 1", and would not count as a success; the message does
not say that it was a panic. A panic in a main run would stop the script at that line (`set -e`
and `pipefail` with `tee`) without a message of its own, except in `run-two-sum.sh`, whose main
run accepts 0 and 1 and reports any other status as "usage or setup error".

### 11.3 Deviations from the pre-registration (section 10)

- Toolchain: cargo 1.97.0, the default toolchain, refuses the crate (minimal reproduction: in
  `tests/gpu-conformance`, `cargo +1.97.0 build --release --locked --features conversions --bin
  conversions` prints `error: rustc 1.97.0 is not supported by the following packages`, naming
  `gpu-conformance`, `generation-reference`, `wesl`, `wesl-core`, `wesl-macros`, `wgsl-parse` and
  `wgsl-types`, each `requires rustc 1.97.1`, and exits 101 before creating `target/`). As section 10.2 provided, all builds
  used 1.97.1, and the results are stated for 1.97.1. The committed records also name 1.97.1.
- `wave-grid` and `exp-f32`: generated from scratch copies of their tracked files with a
  `lakefile.toml` that keeps only the generator (`WaveGrid` or `ExpF32` and `generate`) and the
  path requirement on the repository root, as section 10.2 provided; lake would otherwise fetch
  mathlib. That these inputs equal what the unmodified experiments generate is assumed (their
  generators import no mathlib module), not checked byte for byte; the runs did equal the
  committed records of `wave` and `exp`, which hold counts, not hashes.
- One mirror, not one per configuration: R and then R+OC ran in the same mirror, with `target/`
  and `out/` deleted before each, and the binaries copied aside after each.
- Order: the scripts ran first and the harness after, because the harness reuses the changed
  WGSL/WESL files that the R script runs wrote (so that the controls are the scripts' own text).
- `storage`: 10 interleaved repetitions added after the first 5 (section 11.1).
- `harness/round2.py`, which section 10.2 names, was written after the section 10 commit and
  committed with the results, so it was not frozen before the runs.
  The committed copy differs from the
  one that ran in one place: the runs also set `HOME` in the child environment, to the running
  user's home directory, and that entry was removed from the copy before committing.
- `results/round2/observe.json` and `time.json` are reduced from the harness output, not its raw
  form: the field `ok` is renamed `script_condition_met`, each run's stdout is replaced by the
  sha256 of its lines (`lines_sha256`), and the two extra `storage` batches are gathered under
  `storage_extra`. The raw output was not kept.
- Prediction 5's premise (every script fails at its record) was wrong, as section 11.1 says.

### 11.4 Anomalies

None between R and R+OC: no false positive, no differing line, no control changed. Three
observations did not match what was expected, none of them caused by overflow checks:

1. The default rustc of the host cannot build the crate (section 11.3, with the reproduction).
   Cause: `rust-version = "1.97.1"` in `tests/gpu-conformance/Cargo.toml`, in the path
   dependency `generation-reference` and in the locked `wesl` crates (`wesl`, `wesl-core`,
   `wesl-macros`, `wgsl-parse`, `wgsl-types`).
2. Eight run scripts passed their record comparison. Cause: their records were made on this
   driver (Mesa 25.2.8) and rustc 1.97.1; of the records these ten scripts read, only
   `posterize.json` and `storage.json` name Mesa 26.2.4 (of the other three that do, `lavapipe.json`
   and `scalar-params-u32.json` belong to `run.sh`, not run in this round, and
   `lavapipe-2026-12-06-evident-kernels.json` is compared by no run).
3. The `storage` main run varies from 4.9 to 6.9 s between repetitions in both configurations;
   the R versus R+OC difference is within it. Looked at: the 15 values per configuration in
   `time.json` (`storage` and `storage_extra`, in run order) show no trend with run order and no
   difference between the first and the later batches. Not established: the cause. The likely
   one is load from other jobs on this 4-CPU machine, since the driver runs the shaders on CPU
   threads, but that was not tested; the binaries were not kept. To test it: rebuild both
   configurations as in section 10.2 and repeat `storage` on an idle machine, or with the driver's
   thread count fixed, and compare the spread.

### 11.5 Limitations

- One host, one toolchain, one driver; the inputs are the scripts' default sets. A program that
  overflows only on inputs outside these sets is not excluded.
- No defect was planted in this round: it shows the absence of false positives and of changes,
  not detection power, which round one measured on two programs.
- The run times are wall times on a machine shared with other jobs, 5 repetitions (3 for
  `posterize`). Build times were not measured in this round.
- The harness restates each script's control condition; the scripts' own verdicts, run once
  per configuration, agree with it on all 20 controls.
- The behaviour of a script facing a panicking binary is read from the scripts, not observed.

### 11.6 Observation for common verification-build conditions

On this host, what decided whether a verification run could be made and compared at all was not
the overflow setting but the conditions around it: the exact toolchain (the crate, its path dependency
and the locked `wesl` crates refuse rustc 1.97.0, and the records pin rustc 1.97.1), the GPU driver (two records
from Mesa 26.2.4 differ from this host's 25.2.8, one of them in its agreement counts), and the
path the run scripts read the binaries from (`target/release/<bin>`, which R and R+OC share when
the setting is passed through the environment, so each switch rebuilds the dependencies; round one measured a cold
build at about 92 s, section 6.3). The overflow setting itself changed no output and no verdict here and cost a few
percent of run time at most, but it applied to every crate of the build, dependencies included,
and the observable difference between "the comparison found a mismatch" and "the program
panicked" exists only in the exit status (1 against 101), which the scripts do not name. A
shared description of a verification build for Evidentc consumers would, from these
observations, have to state at least: the toolchain version and how it is selected; each profile
setting that differs from the product build (`overflow-checks`, `debug-assertions`,
`opt-level`) and whether it reaches dependencies; where the verification binaries are written;
the platform and driver identity that a record is valid for; and the outcome classes a run can
end in (agreement, mismatch, panic, setup error) with how each is reported.
