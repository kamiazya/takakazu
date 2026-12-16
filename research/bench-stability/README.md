# Which measure is stable enough to compare generated kernels with a baseline?

A research record for issue #148 ("Generated kernels have never been timed against a
baseline"). Its open question here: wall-clock time varies by several percent to tens of percent
on shared runners, so which measure can compare generated code with a baseline? This directory
compares two measures on committed generated Rust, with std only and no dependency:

- **Ir**: the instruction count of the kernel function, from valgrind's cachegrind
  (`--cache-sim=no`), summed over the kernel function in cachegrind's per-function output;
- **wall**: `std::time::Instant` around the same kernel function.

Status: pre-registration (this section was committed before any measurement, and amended once
before any measurement, after a smoke run of the harness: `--toggle-collect` is a callgrind
option that cachegrind 3.22 rejects, so the kernel Ir is taken from the per-function output
instead; and the doc comment of the stripped `pub mod host;` is stripped with it). Results are added
below it in a later commit; the pre-registration is not edited after that commit.

## Pre-registration

### Kernels (copied, not modified)

| Copy in `kernels/` | Source in this repository | Baseline (hand-written, std only) |
|---|---|---|
| `xorshift32.rs` | `tests/generation/expected/src/random/xorshift32.rs`, whole file (the generator's committed expected output) | the same algorithm written directly on `u32` |
| `splitmix64.rs` | `experiments/splitmix64/README.md` lines 41-62, the emitted Rust as the README prints it | the same algorithm on native `u64` |
| `prefix_xor.rs` | `experiments/prefix-xor/README.md` lines 24-32, the emitted Rust as the README prints it | the same shift-xor scan on native `u64` (6 steps per 64 bits) |

`run.sh` checks before measuring that each copy is byte-identical to its source range (and that a
mutated copy is rejected). The two README excerpts are documentation of the generator's output,
not the output file itself; that they match the current generator is assumed, not checked here
(checking it needs a Lean build, which is out of scope).

The harness strips the line `pub mod host;` and the doc comment above it from the xorshift32 copy when it assembles a bench
program (the host module is not used); nothing else in a kernel is changed.

### Workloads (the two input shapes of #147)

- **chain** (dependent chain): `N_chain = 2^24` steps, each step's input is the previous step's
  output. xorshift32: `x = next(x)`. splitmix64: the 64-bit output is fed back as the next state.
  prefix XOR: 64-bit words; the generated version is two `prefix_xor` calls (low word, then high
  word with the low word's outgoing state), the baseline one native `u64` scan; the next mask input
  is the mask plus the constant `0x9e3779b97f4a7c15`, and the state is carried. The steps run in
  blocks of `B = 128`, with a plant site after each block (empty except in the plant and control
  variants).
- **buffer** (large buffer): `N_buffer = 2^21` elements (u32 for xorshift32, u64 for the others),
  read from one buffer and written to another; prefix XOR carries its state across the buffer.

Each workload is one `#[inline(never)]` function (`kernel_chain`, `kernel_buffer`); Ir and wall
both measure only that function. Its result is checksummed outside it, and a generated kernel and
its baseline must give the same checksum.

Compiler: `rustc -O -C codegen-units=1 -C panic=abort --edition 2021`, default target CPU.

### Variants

For each kernel: `gen` (generated), `gencopy` (the same source compiled by a second rustc
invocation: an A/A pair), `base` (hand-written baseline) on both shapes; on the chain shape also:

- `plant1`, `plant5`, `plant20`: `K_f` extra dependent instructions (`add r32, 0` in one inline
  `asm!` block, on the chain state, so they are on the critical path and leave the result
  unchanged) at the plant site of `gen`, with `K_f = round(f * I_block)` for
  `f = 0.01, 0.05, 0.20`, where `I_block` is the kernel Ir of `gen` on the chain divided by the
  number of blocks `N_chain / B`. The planted size is therefore known in Ir: `K_f * N_chain / B`
  instructions.
- negative controls that do not change the work: `ctrl_empty` (an `asm!` block with no
  instruction at the plant site) for all three kernels, and `ctrl_reorder` for splitmix64 (the
  line `let cse_7 = ...` moved before `let cse_2 = ...`; neither reads the other).

### Protocol

- **Ir**: each binary runs once per repetition under
  `valgrind --tool=cachegrind --cache-sim=no`, 3 repetitions, one call of the kernel function,
  output files under `build/` (ignored by git). The kernel Ir is the sum of the Ir that the output
  file attributes to the functions `bench::kernel_*`; the harness fails if any other function of
  the program apart from `main` and `fill` has Ir (so every kernel is inlined into the measured
  function). The whole-process Ir is the file's total.
- **wall**: binaries of one (kernel, shape) group run in `P = 15` rounds; each round runs every
  binary of the group once, the order rotated by one each round (interleaved A/B). Each process
  pins to CPU 3 (`taskset -c 3`), calls the kernel once as a warmup, then times 5 calls; the
  process statistic is the median of the 5, in ns. A binary's statistic is the median of its 15
  process statistics.
- **wall noise band** `T(kernel, shape)` = the largest of `|r - 1|` over: `gen` vs `gencopy`;
  `gen` odd rounds vs `gen` even rounds; `gencopy` odd vs even rounds (ratios of medians).
- **Ir noise band** = the largest `|ΔIr|` between any two A/A measurements (repetitions of one
  binary, and `gen` vs `gencopy`).
- **Detection** of a variant V against `gen`: Ir detects if `Ir(V) - Ir(gen)` exceeds the Ir
  noise band; wall detects if `wall(V) / wall(gen) - 1 > T` (slower beyond the band).
- **Environment**: the `gen` chain binary of each kernel also runs under cachegrind with
  `env -i`, with an extra 1 MiB environment variable, and with ASLR off (`setarch -R`); both the
  kernel Ir and the whole-process Ir are recorded.

### Hypotheses and refutation conditions

- **H1a (Ir is exactly reproducible).** For every binary the 3 kernel Ir values are equal, and
  `gen` equals `gencopy`. *Refuted* if any A/A pair differs by even one instruction.
- **H1b (wall is not).** The spread `(max - min) / median` of the 15 process statistics exceeds
  1% for at least half of the binaries measured for wall. *Refuted* if fewer than half do.
- **H1c (Ir of the kernel does not depend on the environment).** The kernel Ir is equal under the
  default environment, `env -i`, a 1 MiB environment, and ASLR off. *Refuted* if any differs.
  (The whole-process Ir is expected to differ; that is recorded, not hypothesised.)
- **H2a (Ir detects every planted size).** For every kernel and every `f`, Ir detects the plant,
  and the observed `ΔIr` is within 10% of `K_f * N_chain / B`. *Refuted* if a plant is missed or
  the observed size is off by more than 10%.
- **H2b (wall detects only larger plants).** Wall detects `plant20` for every kernel and misses
  `plant1` for at least one kernel. *Refuted* if `plant20` is missed for some kernel, or if
  `plant1` is detected for all three (then wall would be good enough here).

Descriptive, no hypothesis: the ratios `gen / base` for both measures and both shapes. Expected
by reading the code (a prediction, not a test of the method): about 1 for xorshift32 (same
operations), above 1 for splitmix64 (pairs of u32) and prefix XOR (two 32-bit scans per word).

### Checks with negative controls

- **NC1 (work-preserving changes).** For `ctrl_empty` and `ctrl_reorder`, wall must not detect.
  For Ir, the kernel function's machine code is compared with `gen`'s (`objdump`, addresses
  removed): if identical, Ir must not detect; if it differs, an Ir difference is reported as a real
  code change, not a false positive, and the size is recorded.
- **NC2 (copy integrity).** The copies match their sources; a copy with one character changed
  must be rejected.
- **NC3 (equivalence).** `gen`, `gencopy`, every plant and control, and `base` give the same
  checksum per (kernel, shape); a mutant of the xorshift32 copy (shift 13 changed to 12) must give
  a different checksum.

### What would not follow

A tested result here is about this machine, this compiler and these workloads. An exact Ir
does not show that Ir predicts time; H2 measures only how each measure responds to added
dependent ALU instructions, which is one kind of slowdown (cache misses, branch mispredictions and
port pressure change time without a proportional Ir change).

## Results

Everything below was added after the measurement; the pre-registration above is unchanged
except for the one amendment it records.

Environment: Intel Xeon @ 2.10GHz (virtual machine), 4 CPUs, Linux 6.18.44, rustc 1.97.0
(2d8144b78 2026-07-07), valgrind 3.22.0, ASLR on (`randomize_va_space = 2`), no `perf`. The
machine was otherwise idle as far as `pgrep` showed (no build running), but it is a shared
virtual machine, as a CI runner is. Two complete runs: `results/raw.json` (the pre-registered
run) and `results/raw_rep.json` (a replicate, not pre-registered, run afterwards because the
wall outcome of H2b was close to its band). Both ran with the repository at `c9f9f53` plus the
working-tree harness that was committed with these results in the next commit (see Deviations:
three harness edits made after `c9f9f53`, all before run 1 started). Summaries: `results/summary.json`,
`results/summary_rep.json`; tables: `results/tables.md`, `results/tables_rep.md`.

Rerun: `./run.sh` (about 8 minutes), `./run.sh raw_rep.json` for a replicate.

### Verdicts

| Hypothesis | Run 1 | Replicate | Classification |
|---|---|---|---|
| H1a Ir A/A exact | holds: 33 binary-shapes x 3 repetitions, spread 0; `gen` = `gencopy` | holds; every kernel Ir and every whole-process Ir equal to run 1 | tested (this machine, this toolchain) |
| H1b wall A/A spread > 1% for at least half | holds: 31 of 31 over 1%; spread min 2.6%, median 25%, max 77% | holds: 31 of 31; min 3.3%, median 24%, max 52% | tested |
| H1c kernel Ir independent of environment | holds for all 3 kernels | not rerun differently (same values) | tested for the 4 conditions tried |
| H2a Ir detects every plant, size within 10% | detection: 9 of 9; size: exact for xorshift32 and splitmix64, **off for prefix XOR** (see below) | same values | **refuted** (size part, prefix XOR); detection part tested |
| H2b wall detects plant20 always, misses plant1 somewhere | holds: plant1 missed for splitmix64 (+0.78% < band 1.65%) | **refuted**: plant1 detected for all three | holds by the pre-registered rule (run 1); judged inconclusive post hoc, from the replicate |

By the pre-registered rule, which names one run, H2b holds: `analyze.py` on `results/raw.json`
prints `H2b True`. Calling it inconclusive is a judgement made after the fact, on the strength of
the replicate, which was not pre-registered.

### Generated kernel versus baseline (run 1; the replicate is within a few percent)

| kernel / shape | Ir gen/base | wall gen/base (medians) | wall gen/base, range over single process pairs | machine code gen = base |
|---|---|---|---|---|
| xorshift32 / chain | 1.000 | 1.005 | 0.76-1.40 | yes |
| xorshift32 / buffer | 1.000 | 1.016 | 0.80-1.24 | yes |
| splitmix64 / chain | 5.218 | 3.363 | 2.52-4.43 | no |
| splitmix64 / buffer | 4.545 | 5.108 | 2.80-9.89 | no |
| prefix XOR / chain | 1.771 | 1.236 | 1.05-1.63 | no |
| prefix XOR / buffer | 1.667 | 1.600 | 0.80-2.41 | no |

- xorshift32: the generated function and the hand-written one compile to identical machine code
  for both workloads, so this row is an A/A comparison in disguise: Ir says exactly 1, the wall
  medians say 1.005 and 1.016, and a single pair of processes says anything from 0.76 to 1.40.
- splitmix64 over pairs of `u32` executes 5.2 (chain) and 4.5 (buffer) times the instructions of
  native `u64`, and takes 3.4 and 5.1 times the time.
- prefix XOR as two 32-bit scans executes 1.7-1.8 times the instructions of one 64-bit scan.
- The Ir ratio is not the time ratio: they differ by up to a factor 1.55 (splitmix64 chain) and in
  either direction. Ir counts executed instructions, not time.

### Planted slowdowns (chain shape)

| kernel / plant | ΔIr / Ir(gen) | ΔIr = expected? | wall Δ run 1 (band) | wall Δ replicate (band) |
|---|---|---|---|---|
| xorshift32 / 1% | +1.01% | exact | +0.98% (0.29%) detected | +2.20% (0.25%) detected |
| xorshift32 / 5% | +4.98% | exact | +7.91% detected | +9.41% detected |
| xorshift32 / 20% | +20.00% | exact | +33.4% detected | +35.0% detected |
| splitmix64 / 1% | +1.00% | exact | +0.78% (1.65%) **missed** | +1.87% (1.26%) detected |
| splitmix64 / 5% | +4.99% | exact | +6.61% detected | +7.77% detected |
| splitmix64 / 20% | +20.00% | exact | +30.5% detected | +31.6% detected |
| prefix XOR / 1% | +8.69% | no: 8.7x | +4.29% (0.94%) detected | +4.35% (1.01%) detected |
| prefix XOR / 5% | +12.69% | no: 2.5x | +13.8% detected | +12.8% detected |
| prefix XOR / 20% | +27.68% | no: 1.4x | +47.6% detected | +46.6% detected |

- For xorshift32 and splitmix64 the observed ΔIr equals `K_f * N_chain / B` to the instruction.
- For prefix XOR every plant, and the empty control, adds 50,331,648 instructions beyond the
  planted ones (3 per step): the planted `asm!` block takes the state word `s` as an opaque
  register, so the compiler can no longer use what it knew of `s` (0 or 1, from `m >> 31`), which
  in `gen` lets it write the `select` as a negate-and-xor. Subtracting the control's ΔIr leaves
  exactly the planted count. The planting method itself changed the kernel, and Ir showed it; the
  pre-registered size check (H2a) is refuted for this kernel because the plant was not a pure
  addition.
- For xorshift32 and splitmix64, the wall increase of the 5% and 20% plants is 1.3-1.9 times the
  Ir increase: the planted instructions are one dependent chain of 1-cycle adds, while the kernels
  around them retire more than one instruction per cycle. At 1% the ratio ranged from 0.8 to 2.2
  between the two runs, which is noise as much as signal.
- The wall band `T` came from three median ratios and was small (0.25-7%) even though single
  processes spread by about 25%: one or two outlier processes per binary run about 20% faster
  than the rest (e.g. 24.5 ms against about 31.5 ms for xorshift32 `gen`, one of 15), and the median of 15 hides
  that. Whether the 1% plant counts as detected changed between two identical runs, so a 1%
  wall difference is at the edge of what this protocol resolves here, and the three-ratio band is
  probably optimistic.

### Environment and A/A details (H1a, H1c)

| kernel | kernel Ir: default / `env -i` / +1 MiB env / ASLR off | whole-process Ir: same order |
|---|---|---|
| xorshift32 | 168,427,527 (all four) | 168,856,902 / 168,722,838 / 168,866,084 / 168,856,902 |
| splitmix64 | 1,141,506,062 (all four) | 1,141,934,301 / 1,141,800,237 / 1,141,943,483 / 1,141,934,301 |
| prefix XOR | 654,966,794 (all four) | 655,395,027 / 655,260,963 / 655,404,209 / 655,395,027 |

- The kernel Ir did not move; the whole-process Ir moves with the size of the environment
  (-134,064 with `env -i`, +9,182 with 1 MiB, presumably start-up code walking it) and did not move
  with ASLR. A measure over the whole process would carry that noise; one over the kernel function
  did not.
- The 1 MiB environment was 16 variables of 64 KiB, because Linux limits one string of the
  environment to 128 KiB (a single 1 MiB variable fails with E2BIG); a deviation from the wording
  of the pre-registration, not from its intent.
- `gen` and `gencopy` are not byte-identical binaries (the source file name is embedded), but
  their kernel functions are identical machine code; rebuilding produced byte-identical binaries
  (every SHA-256 equal between the two runs).

### Negative controls

| control | machine code = gen | ΔIr | Ir detects | wall Δ run 1 / replicate | wall detects |
|---|---|---|---|---|---|
| xorshift32 empty `asm!` | yes | 0 | no | -0.29% / -0.43% | no / no |
| splitmix64 empty `asm!` | yes | 0 | no | -1.06% / -0.52% | no / no |
| splitmix64 reordered lines | no (different instruction order) | 0 | no | -0.59% / +0.51% | no / no |
| prefix XOR empty `asm!` | **no** | +50,331,648 (+7.7%) | yes | +2.42% / +2.83% | yes / yes |

- NC1: three controls that do not change the work are not detected by either measure. The prefix
  XOR "no-op" was not one: it changed the machine code (54 to 61 instructions in `kernel_chain`,
  counted by a manual `objdump` after the runs on rebuilt binaries whose SHA-256 equals the one
  recorded in `results/raw.json`; the counts are not stored in the results),
  Ir reports the change and wall reports a slowdown too. By the pre-registered rule this is a
  real code change, not a false positive; it is also a warning that a "work-preserving" edit can
  change codegen, and that only the machine code settles which it was.
- Reordering two independent lines of splitmix64 changed the instruction order but not the count
  (ΔIr 0): Ir is blind to a schedule change. Wall did not see a difference either.
- NC2: each copy matched its source range; each copy with one character changed was rejected.
- NC3: per kernel and shape every variant gave one checksum across all runs (generated, copy,
  baseline, plants, controls); the xorshift32 mutant (13 changed to 12) gave a different checksum
  on both shapes. So each baseline computes the same values as its generated kernel on these
  inputs (tested on these inputs, not proven).

### Deviations from the pre-registration

1. **The empty control's `asm!` form.** The pre-registration says "an `asm!` block with no
   instruction". The first form, `asm!("", inout(reg) v, ...)`, does not compile (rustc: "argument
   never used"); the harness uses `asm!("/* {0:e} */", inout(reg) v, ...)`, an assembler comment
   that names the operand and emits no instruction. The first run attempt stopped at this
   compile error, before any measurement; no data exists from the old form.
2. **`env -i`.** The harness first passed an empty environment to the subprocess as well as
   prefixing `env -i`; it now inherits the environment and lets `env -i` clear it, so that the
   `env` and `valgrind` executables are looked up normally. Changed before run 1.
3. **The 1 MiB environment** is 16 variables of 64 KiB, not one variable: one string of the
   environment is limited to 128 KiB on Linux, and a run attempt with a single 1 MiB variable
   failed with E2BIG. That attempt had already taken Ir measurements, which were discarded (no
   file was written); run 1 then repeated everything from the start.
4. **The inlining check** fails if any other function *whose name starts with `bench::`* apart
   from `main` and `fill` has Ir, not any function at all as the pre-registration says: the
   standard library's start-up and allocation functions always have Ir outside the kernel.
5. **Output file option.** `--out` was added to `bench.py` for the replicate. A variable-shadowing
   bug wrote the replicate to `results/prefix_xor`, renamed by hand to `results/raw_rep.json`;
   the bug was fixed afterwards. The replicate itself was not pre-registered.

Edits 1-3 were made after `c9f9f53` and before run 1; the harness committed with the results is
the one both runs used, apart from edit 5.

### Limitations

- One machine (a virtual x86-64 machine), one compiler version, default target CPU, two runs. A
  shared CI runner was not measured; "Ir is stable there too" is an assumption.
- Ir is a property of the binary on a given instruction set: it changes with the compiler
  version, flags and target features, and it would differ on Arm. It is reproducible, not
  machine-independent in general.
- Ir is not time: ratios differed by up to 1.55x, an instruction reorder left Ir unchanged, and
  cache misses, branch mispredictions and port pressure change time without changing Ir. The
  buffer workloads (16-32 MiB) are memory-heavy, and there Ir says nothing about memory traffic.
- The kernels in `splitmix64.rs` and `prefix_xor.rs` are taken from the experiments' READMEs, not
  from generator output (no Lean build); the generated `prefix_xor_u64` was not available and
  was replaced by two chained `prefix_xor` calls, as `prefix_xor_u64` is described.
- The wall band from three median ratios is a weak estimate of noise; no confidence interval or
  rank test was pre-registered, and none is claimed.
- A run under valgrind is much slower than a native run (not measured here; the whole Ir part of
  one run, 33 binary-shapes x 3 repetitions plus 12 environment runs, fit in a few minutes), so a
  CI lane over many kernels may need smaller workloads.

### What this suggests for #148 (proposals only)

1. **Two measures with two jobs.** Kernel Ir from cachegrind, which needs no Rust dependency and
   was exact here across repetitions, rebuilds, environment size and ASLR, could be the signal
   that compares base and head of a pull request: any change is a real codegen change (a
   different instruction stream), though not necessarily different algorithmic work: the prefix
   XOR control changed Ir by +7.7% for the same work, so it could be reported without false alarms. Wall-clock, as medians of interleaved
   processes, stays the measure that answers "is it faster", reported on `main` and never
   gating, as #148 already says.
2. **Do not read Ir as speed.** The gen/base Ir ratio and the time ratio differed by up to 1.55x
   here, so a manifest or a claim should not state a speed from Ir; "executes N times the
   instructions of the baseline on rustc X, x86-64" is what Ir supports.
3. **Committed records.** Because Ir was identical to the instruction across runs here, an Ir
   ratio pinned to a toolchain and target is the kind of statement that a committed record could
   hold as a `tested` claim with its environment, as the GPU records do; wall times could stay
   outside the manifests (they moved by several percent between identical runs).
4. **Wall protocol.** Single process pairs ranged from 0.74 to 1.40 over both runs for identical machine code,
   so a comparison needs many interleaved processes per side, and even 15 did not reproducibly
   resolve 1% here. A band computed from more A/A pairs, or a rank test, would need its own
   pre-registered check.
5. **splitmix64 and native `u64`.** The pair representation costs 4.5-5.2x the instructions
   and 3.4-5.1x the time of native `u64` here: material for whether the generator should emit a
   native-`u64` realization.
6. **valgrind on the runner** is an installed tool, not a Cargo dependency; whether that is
   acceptable for a workflow is a maintainer decision, not tested here.
