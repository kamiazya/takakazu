# u64-native

Can a program over 64-bit words, written as pairs of `u32` words with `Evidentc.Ir.U64`, be printed for Rust with native `u64` arithmetic, as a second lowering of the same program, with a theorem that its value equals the value of the pair program, while WGSL keeps the pairs? And is the printed native function then as fast as the same function written by hand with `u64`?

## Pre-registration

Written before the lowering, the kernels and the measurements of this experiment exist (see Deviations).

**Hypothesis.** The slowdown of the generated Rust for 64-bit kernels comes from how the program is printed (pairs of `u32` words, as WGSL needs), not from the arithmetic or a proof obligation. A second Rust printing of the same pair program, with each pair as one `u64` value (`^`, `>>`, `<<`, `wrapping_add`, `wrapping_mul` on `u64`), returns the same bits and runs as fast as hand-written `u64` code.

**Design.** The pair program (`Evidentc.Ir.ArrayProgram`, built with `Evidentc.Ir.U64.Pair`) stays the single source. The native printing is another lowering of it: it reads the pairs back from the program, prints one `u64` value for each, and is accepted only where the pair program built back from the `u64` function is the given program. The choice between the two printings is a lowering option of the Rust target (`pairs` or `native`); WGSL keeps the pairs. Nothing in `Evidentc/` changes: the lowering, its target AST and its theorem are definitions of this experiment, next to the library's.

**Kernels.** Only kernels whose definition follows from a public experiment of this repository:

| Kernel | Definition | Where it is defined |
|---|---|---|
| SplitMix64 mix (`mix64`) | `z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9; z = (z ^ (z >> 27)) * 0x94d049bb133111eb; z ^ (z >> 31)` | `Splitmix64.mix` in `experiments/splitmix64/Splitmix64/Model.lean` |
| xoshiro128++ seeding (two SplitMix64 outputs) | the first two outputs of SplitMix64 from a state `s`, each `mix` of the state after one more increment by `0x9e3779b97f4a7c15` | `Splitmix64.next` and `Splitmix64.outputs` in `experiments/splitmix64/Splitmix64/Model.lean` |

The packing of the two outputs into the four `u32` words of a xoshiro128++ state is not defined by a public experiment; the kernel returns the two 64-bit outputs.

The row "xorshift64 step" of the issue's table is not reproduced: no public experiment of this repository defines a 64-bit xorshift step. The row "`unit_of`" is not reproduced: this table row has no public definition. The 32-bit rows (xorshift32, mix32) are not reproduced either, as the native printing does not apply to them.

**Prediction.** For each kernel, the median time per call of the generated native Rust function is at most 1.2 times the median time per call of the same function written by hand with `u64`. The prediction is refuted for a kernel where the ratio is above 1.2, and is then recorded as refuted.

**How the time is measured.** One Rust program (`bench_cpu.rs`) holds, as modules of one crate, the generated native function, the generated pair function, and the hand-written `u64` function of each kernel, so all of them are compiled under the same inlining conditions; it is compiled by rustc 1.97.1 with `-C opt-level=3` (the optimization level of Cargo's release profile) and run by hand on one x86_64 Linux machine. For each kernel and each implementation, one run calls the function on 2^22 inputs, cycling through 4096 64-bit states of a fixed SplitMix64 sequence, each input read through `std::hint::black_box` and each result passed to it; `std::time::Instant` measures the run, and the time per call is the elapsed time divided by 2^22. Each implementation has one untimed run first, then 31 timed runs, interleaved across the implementations of the kernel. The reported value is the median of the 31 runs; the ratio is native generated over hand-written. A run of an empty function (the identity on the input) is measured in the same way and reported as the cost of the loop and of `black_box`, which every row includes. The times and the ratios are a measurement on one machine, recorded with the tools and the host, not a guarantee.

**Values.** On the states of the vectors of `experiments/splitmix64` (`generate vectors`: 17 known values and edge cases, among them states around the carry of the increment, and 1000 xorshift32-spread states), the native Rust function (compiled), the pair Rust function (compiled), and the WGSL function (its AST evaluated in Lean) return the same bits, equal to the reference.

**Negative controls.** Each must be caught:

1. A native printing with the carry dropped: each `u64` addition printed as two independent `u32` additions of the halves, without the carry from the lower half. On the vectors, the compiled function must differ from the reference (the seeding kernel; `mix64` has no addition).
2. A native printing with the upper and lower words of each 64-bit literal exchanged. On the vectors, the compiled function must differ from the reference, for each kernel.
3. The native lowering must refuse a program that is not the pair program of a `u64` function: for instance, a declaration whose two halves are exchanged.

## Deviations

An earlier, unpublished draft had one more kernel whose definition cannot be reproduced from public material; it was removed. Results for the remaining kernels had been seen once at the draft stage, and this pre-registration was written after that. All measurements here are from after the removal.
