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

## The lowering

```rust
pub fn splitmix64_mix(z: u64) -> [u64; 1]
pub fn splitmix64_seed(s: u64) -> [u64; 2]
```

```rust
pub fn splitmix64_mix(z_hi: u32, z_lo: u32) -> [u32; 2]
pub fn splitmix64_seed(s_hi: u32, s_lo: u32) -> [u32; 4]
```

```wgsl
fn splitmix64_mix(z_hi: u32, z_lo: u32) -> array<u32, 2>
fn splitmix64_seed(s_hi: u32, s_lo: u32) -> array<u32, 4>
```

Each kernel is one pair program (`U64Native/Kernels.lean`: `mixProgram`, `seedProgram`), written with the pair expressions of `Evidentc.Ir.U64` as `experiments/splitmix64` writes its step. The Rust target prints it with the representation that `U64Native.U64Repr` chooses (`U64Native.rustText`): `pairs`, the library's lowering after its rewrites, as before; or `native`, the new lowering `U64Native.toNative?` (`U64Native/Lower.lean`). WGSL keeps the pairs (the library's lowering). Nothing in `Evidentc/` changes; the native target (`U64Native/Target.lean`: a Rust AST of a `u64` subset, its semantics and its printer) and the lowering are siblings of the library's definitions.

The two lowerings start from different programs. The pair lowering takes the program after the library's rewrites (`ArrayProgram.rewrite`, as `mixRewritten` and `seedRewritten`); the native lowering takes the program before them (`mixProgram`, `seedProgram`), and `toNative?` refuses the rewritten programs, since the rewrites change the shape of the pair expressions that it reads back. So the native output is not covered by the rewrite log or by `rewrites-check.py`: what covers it is `toNative?_eval`, against the pair program before the rewrites.

`toNative?` reads the pair program back as a `u64` function: each two halves `n_hi`, `n_lo` (of a parameter, a declaration or a result) as one `u64` value `n`, each pair expression by its shape (`Pair.xor`, `Pair.add`, `Pair.mul`, `Pair.shr` and `Pair.shl` by 1 to 31, `Pair.var`, `Pair.lit`). It does not trust that reading: it accepts the function `f` only where the pair program built back from `f` (`Rust.FnDef.toPairProgram`, each `u64` operation as its pair expression) is the given program, as a decidable equality of ASTs, and `f` passes its check (`Rust.FnDef.checked`: distinct names of halves, shifts below 64, every name read bound before). Every other program is refused. The native functions print as:

```rust
pub fn splitmix64_mix(z: u64) -> [u64; 1] {
    let a = z ^ (z >> 30u32);
    let b = a.wrapping_mul(13787848793156543929u64);
    let c = b ^ (b >> 27u32);
    let d = c.wrapping_mul(10723151780598845931u64);
    [d ^ (d >> 31u32)]
}
```

and `splitmix64_seed` the same twice, after `let x = s.wrapping_add(11400714819323198485u64);` and `let y = x.wrapping_add(11400714819323198485u64);`.

## Results

**Theorems** (no `bv_decide`, no `native_decide`; the axioms of each are `propext`, `Classical.choice` and `Quot.sound` at most, `Axioms.lean`):

| Theorem | Statement |
|---|---|
| `Rust.FnDef.toPairProgram_eval` | for every checked `u64` function `f` and every list of `u64` arguments, `(f.eval args).map halves = f.toPairProgram.eval (halves args)`: the halves (upper first) of what `f` returns are the words its pair program returns on the halves of the arguments, both `none` included |
| `toNative?_eval` | the same for the output of the lowering, with the given program in place of `f.toPairProgram`: the form of `Evidentc.Ir.ArrayProgram.toRust?_eval`, with each `u64` value as its halves; `toNative?_eval_of` turns a value of the program into a value of the native function |
| `mix_toNative?`, `seed_toNative?` | the native lowering of `mixProgram` and `seedProgram` gives the two ASTs above (by evaluation in the kernel) |
| `mixNative_eval`, `seedNative_eval` | the native ASTs return `[mix z]` on every `z` and the first two outputs from `s` on every `s` |
| `mixProgram_eval`, `seedProgram_eval` | the pair programs return the halves of the same values, derived from the two theorems above and `toNative?_eval` |
| `mixPairRust_eval`, `seedPairRust_eval`, `mixWgsl_eval`, `seedWgsl_eval` | the pair Rust and the WGSL ASTs return the same halves (the library's `rewrite_toRust?_eval` and `rewrite_toWgsl?_eval`) |
| `mixSwapped_checked`, `mixSwapped_refused` | `mixProgram` with the two halves of its first declaration exchanged passes the IR's check, and the native lowering refuses it (negative control 3) |
| `reference_vectors` | the reference gives the known values of `Splitmix64.reference_vectors` |

The proof of `toPairProgram_eval` composes the theorems of `Evidentc.Ir.U64` (`Pair.eval_add`, `Pair.eval_mul`, `Pair.eval_shr`, ..., `execStmts_pairDecl`) over environments in which each `u64` binding `n` has its halves bound to `n_hi` and `n_lo`, and shows that a checked function has a value on every list of arguments of the right length, so that the two sides have a value on the same arguments. Lean: 1063 lines in the four files (`U64Native/Target.lean`, `U64Native/Lower.lean`, `U64Native/Kernels.lean`, `Main.lean`).

**Bit equality** (`check.sh`, rustc 1.97.1, naga-cli 30.0.2, x86_64 Linux). On the 1017 states of the vectors of `experiments/splitmix64` (17 known values and edge cases, 1000 xorshift32-spread states), for each kernel: the native Rust AST, the pair Rust AST and the WGSL AST, evaluated by compiled Lean, return the reference on 1017 of 1017 states; the compiled native and pair Rust functions (rustc `-C opt-level=3`) return its bits on 1017 of 1017 states, 0 mismatched. The WGSL functions are validated by naga and evaluated in Lean, not run on a GPU here.

**Time** (`bench.sh`, by hand, `records/timing.json`, one run on 2026-12-06: rustc 1.97.1 with `-C opt-level=3`, x86_64 Linux, 4 logical CPUs; median of 31 runs of 2^22 calls, as pre-registered):

| Kernel | Native generated (ns) | Pairs generated (ns) | Hand-written `u64` (ns) | Native / hand | Pairs / hand |
|---|---:|---:|---:|---:|---:|
| SplitMix64 mix (`mix64`) | 0.696 | 6.316 | 0.716 | 0.97 | 8.82 |
| xoshiro128++ seeding (two SplitMix64 outputs) | 2.275 | 11.724 | 2.274 | 1.00 | 5.16 |

The loop with the identity takes 0.371 ns per call, which every row includes. The pair times include the split of the input into halves and the join of the result, as a caller with `u64` values would pay them.

**Prediction: supported in this run.** The native function is within 1.2 times the hand-written one for both kernels (0.97 and 1.00). The pair printing is 8.8 and 5.2 times slower here, the order of the issue's 10.3 and 6.1. This is one run on one machine; it says nothing about other machines, compilers, optimization levels or callers that do not inline. The prediction was written after a draft result had been seen once (see Deviations), so it is not a blind test.

**Negative controls.** All caught: with the carry of every addition dropped, the compiled native seeding function differs from the reference on 1009 of 1017 states (`mix64` has no addition and is unchanged, 0 of 1017, as expected); with the two 32-bit words of every literal exchanged, the native `mix64` differs on 1016 and the seeding function on 1017 of 1017 states (`mix64` of `0` is `0` whatever its constants); the lowering refuses the program with exchanged halves (`mixSwapped_refused`). `check.sh` also requires a manifest with a wrong count and one with a wrong ratio to fail the verification of the tested claims.

## Claims

The manifest (`lake exe generate manifest`) lists each claim with its status and evidence: proven `reference_vectors`, `native_lowering_exact`, `native_refuses_non_pair`, `native_ast_denotes_model`, `program_matches_reference`, `pair_asts_denote_model`; assumed `native_semantics_faithful` (the semantics of the `u64` subset against rustc, written in `U64Native/Target.lean`), `native_printer_faithful`, `pair_semantics_faithful`; tested `rust_output_parses`, `wesl_output_validates`, `lean_asts_agree`, `cpu_matches_reference`, `native_negative_controls`, `native_time`; unknown `gpu_values`. `tested-claims.txt` ties the tested ones to what `check.sh` observes and to `records/timing.json`.

## What is not proven or not checked

- That the semantics of the `u64` subset agrees with rustc, and that the printer prints the AST (assumed; the negative controls show only that the vectors catch two printer faults).
- The lowering reads back only the shapes listed above. A program with a shift by 32 or more, a rotation, a `select` of its own, or halves computed outside `Evidentc.Ir.U64.Pair` is refused, not lowered; such programs keep the pair printing.
- The WGSL functions are not run on a GPU in this experiment (`gpu_values` is unknown); `experiments/gpu-conformance` runs the WGSL step of `experiments/splitmix64`, not these functions.
- The times are one run on one shared machine, not a tested property of other machines; `check.sh` measures no time.
- The xorshift64 and `unit_of` rows of the issue are not reproduced (see Kernels above).

## Placement

The unit `u64-native/lowering` (`governance/units/u64-native/lowering.json`: `U64Native.Target`, `U64Native.Lower` and the theorems of the lowering) is proposed for `evidentc-core` (not placed), as a lowering option of the Rust target; the kernels stay in this experiment. This is a proposal, not an assessment.

## Running

```sh
bash experiments/u64-native/check.sh
bash experiments/u64-native/bench.sh   # by hand: the times, records/timing-phase2.json (phase 1: records/timing.json)
```

## Phase 2

Pre-registered in `PREREGISTRATION.md` (phase 2), which this section is read against.

### Line count log

Counted as section 8 of the pre-registration fixes: the physical lines of each new file, and the
added lines of `git diff --numstat f17a826` for a file that exists at f17a826. H1 to H5 are
the running totals of each hypothesis (its own modules and the root module `U64Native.lean`);
the package total counts each Lean file once, `Main.lean` included.

| Time (UTC) | File | Lines | H1 | H2 | H3 | H5 | `Main.lean` | Package |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| 03:58 | `U64Native/Xorshift64.lean` (first written) | 108 | 108 | 0 | 0 | 0 | 0 | 108 |
| 03:58 | `U64Native/Xorshift64Values.lean` (first written) | 34 | 108 | 34 | 0 | 0 | 0 | 142 |
| 03:58 | `U64Native/Faults.lean` (first written) | 53 | 108 | 34 | 53 | 0 | 0 | 195 |
| 03:58 | `U64Native/Wgsl.lean` (first written) | 34 | 108 | 34 | 53 | 34 | 0 | 229 |
| 04:01 | `U64Native.lean` (4 imports added) | 4 | 112 | 38 | 57 | 38 | 0 | 233 |
| 04:02 | `Main.lean` (first written: generator, examples, proven claims) | 52 | 112 | 38 | 57 | 38 | 52 | 285 |
| 04:02 | `Main.lean` (recount after a fix: `U64Native.Rust.FnDef` named in full) | 52 | 112 | 38 | 57 | 38 | 52 | 285 |
| 04:02 | `vectors_cpu.rs` (first written; Rust total 21 of 220, not a Lean count) | 21 | 112 | 38 | 57 | 38 | 52 | 285 |
| 04:03 | `bench_cpu.rs` (first written; the hand-written xorshift64 step first; Rust total 43 of 220) | 22 | 112 | 38 | 57 | 38 | 52 | 285 |
| 04:03 | `bench.sh` (first written; shell total 9 of 90) | 9 | 112 | 38 | 57 | 38 | 52 | 285 |
| 04:03 | `check.sh` (first written; shell total 29 of 90) | 20 | 112 | 38 | 57 | 38 | 52 | 285 |
| 04:05 | `Main.lean` (recount: the tested claims with the observed values, `native_time_phase2`) | 57 | 112 | 38 | 57 | 38 | 57 | 290 |
| 04:05 | `check.sh` (recount: teeth for `native_time_phase2`; shell total 30 of 90) | 21 | 112 | 38 | 57 | 38 | 57 | 290 |

Readings of the convention that give other counts (none reaches a cap): if the root module
counts toward a hypothesis only with its own import line (1 line, not 4), H1 is 109, H2 35, H3
54 and H5 35. The Rust and shell files at the end: `vectors_cpu.rs` 21 of 120 and `check.sh` 21
of 60 (H3), `bench_cpu.rs` 22 of 100 and `bench.sh` 9 of 30 (H4); Rust 43 of 220, shell 30 of
90. Final Lean counts against the caps: H1 112 of 200, H2 38 of 80, H3 57 of 120, H5 38 of 60,
`Main.lean` 57 of 150, package 290 of 450. Every Lean process of this phase ran under
`ulimit -v 4194304` (lake build, `lake env lean Axioms.lean`, the generator).

### Stopping rule

No cap was reached; no hypothesis was stopped. No line of `U64Native/Lower.lean` or
`U64Native/Target.lean` changed (`git diff --numstat f17a826` lists neither).

### Results

**H1, a third kernel lowers with no new lowering code: proven** (`xorshift64_native_lowering`,
`xorshift64_refuses_swapped`). `U64Native/Xorshift64.lean`: `stepProgram_checked`,
`step_toNative?` (by `rfl`: the lowering gives the AST of section 4), `stepNative_eval`
(`[step x]` on every `x`), `stepProgram_eval` (from `toNative?_eval`), `stepPairRust_eval`
and `stepWgsl_eval` (from `rewrite_toRust?_eval`, `rewrite_toWgsl?_eval`). The printed native
function is the text of section 4 of the pre-registration, byte for byte:

```rust
pub fn xorshift64_step(x: u64) -> [u64; 1] {
    let a = x ^ (x << 13u32);
    let b = a ^ (a >> 7u32);
    [b ^ (b << 17u32)]
}
```

The Rust files of `generate rust native` and `generate rust pairs` begin with the whole output
of f17a826, byte-identical (compared with `cmp` against that output, generated before any
change of this phase); the xorshift64 step follows, after a comment line. The negative
controls, each a checked program (`stepSwapped_checked`, `stepHiRead_checked`): the halves of
`a` exchanged are refused at the read-back (`stepSwapped_lift`: `liftProgram` gives `none`;
`stepSwapped_refused`); the lower word of the first read of `x` read from `x_hi` is read back
as `xorshift64_step` itself (`stepHiRead_lift`) and refused at the comparison
(`stepHiRead_refused`), as predicted.

**H2, predicted values: proven, every row confirmed** (`xorshift64_predicted`:
`step_predicted`, `stepNative_predicted`, `stepProgram_predicted`, each by `decide`). All five
rows of the table, for `step`, for the native AST and for `stepProgram` on the halves.

**H3, bits on the CPU and printer faults: tested** (`cpu_matches_reference`,
`native_negative_controls`; `check.sh`, rustc 1.97.1, x86_64 Linux, the 1017 states). The
compiled native and pair functions of the three kernels: 0 mismatched words. The controls,
states that differ from the reference out of 1017 (native functions; the pair functions are not
changed by a fault and stay at 0):

| Fault | `mix64` | seeding | xorshift64 step | Prediction |
|---|---:|---:|---:|---|
| 1. carry dropped | 0 | 1009 | 0 | seeding at least 1000; 0 for the other two |
| 2. words of each literal exchanged | 1016 | 1017 | 0 | at least 1000 for `mix64` and the seeding; not applicable to the step |
| 3. words of each parameter exchanged on entry (`rotparams`) | 1015 | 1015 | 1015 | at least 1000 each |
| 4. bits that a shift moves between the words dropped (`splitshift`) | 1016 | 1017 | 1015 | at least 1000 each |

Every control is caught where it was predicted to be, and every count meets its prediction.
The two new faults are printed by `U64Native/Faults.lean` (`Rust.FnDef.printFault`), a
printer of its own. Assumed, not tested beyond these vectors: `native_semantics_faithful`,
`native_printer_faithful`.

**H4, time: tested, supported for the three kernels in this run** (`native_time_phase2`;
`bench.sh` run once by hand, the first complete run, `records/timing-phase2.json`, 2026-12-07:
rustc 1.97.1 with `-C opt-level=3`, x86_64 Linux, 4 logical CPUs; median of 31 runs of 2^22
calls). The xorshift64 row is blind: the hand-written function was written into
`bench_cpu.rs` before the generated one was printed, and this run was the first compile of any
xorshift64 function of the experiment.

| Kernel | Native (ns) | Pairs (ns) | Hand-written (ns) | Native / hand | Pairs / hand |
|---|---:|---:|---:|---:|---:|
| SplitMix64 mix (`mix64`) | 0.804 | 7.422 | 0.819 | 0.98 | 9.06 |
| seeding (two SplitMix64 outputs) | 3.037 | 15.531 | 2.966 | 1.02 | 5.24 |
| xorshift64 step | 1.385 | 2.472 | 1.400 | 0.99 | 1.77 |

The identity takes 0.414 ns per call. Every native ratio is at most 1.2, and every pair ratio is
above the detectability bound of 1.5 (1.77 for the step, below the 2.5 of #424 for its
xorshift64 row, whose shift triple is not known). One run on one machine; for `mix64` and the
seeding it is a replication of phase 1, not a blind test.

**H5, native Rust value equals the WGSL value: proven** (`native_matches_wgsl_ast`:
`native_eq_wgsl` from `toNative?_eval` and `rewrite_toWgsl?_eval`; `mixNative_wgsl`,
`seedNative_wgsl`, `stepNative_wgsl`, in `U64Native/Wgsl.lean`), relative to the two target
semantics. `gpu_values` stays unknown: no GPU or lavapipe run.

The axioms of the 41 theorems of `Axioms.lean` are `propext`, `Classical.choice` and
`Quot.sound` at most (`check.sh`, `scripts/check-axioms.py`); no `native_decide`, no
`bv_decide`. The `unit_of` row of #424 is not claimed.

### Departures from the pre-registration

- The tested claim of the phase-2 times is `native_time_phase2`, with its record
  `records/timing-phase2.json`; section 9 names it `native_time` with `records/timing.json`, but
  section 6 keeps that claim and record of phase 1 as they are, so the two could not both hold.
  `bench.sh` now writes `records/timing-phase2.json`, and runs its Lean processes under the
  memory bound; it no longer rewrites the record of phase 1.
- The xorshift64 step is appended to the existing Rust files rather than printed alone, so that
  `vectors_cpu.rs` and `bench_cpu.rs` link it from the same crates; the byte identity of H1 is
  therefore of the whole phase-1 output as a prefix.
- Not extended to the step (not required by the pre-registration): the WESL file (so naga does
  not validate the step's WGSL; its WGSL AST is covered by `stepWgsl_eval` and H5 only) and the
  Lean evaluation of the ASTs on the vectors (`check-asts`, `lean_asts_agree`).
- Added beyond the plan: `stepSwapped_lift` and `stepHiRead_lift`, which show where each
  refusal of H1 happens, and a negative control of `tested-claims.py` for `native_time_phase2`
  in `check.sh`. The definitions are in the namespace `U64Native.Xorshift64`.
- The texts of the phase-1 claims are kept as they are (section 9, "as phase 1"), so two of them now read
  narrower or wider than phase 2: `native_printer_faithful` says that the vectors catch two
  faults of the printer, and they now catch the four of section 5; `lean_asts_agree` says "each
  kernel", and it counts mix and the seeding only, as its numbers say, not the xorshift64 step.
- `bench.sh` stops if `records/timing-phase2.json` exists, so a later run cannot replace the
  first complete run (section 6).
