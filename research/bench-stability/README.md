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
