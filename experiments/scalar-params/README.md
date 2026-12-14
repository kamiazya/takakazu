# scalar-params

Can an `f32` indexed program of the IR (`Evidentc.Ir.F32IndexedProgram`) take `f32` and `u32` scalar parameters, read like loaded values and bound once per run, and can its Rust and WGSL lowerings print them as function parameters with the lowering theorems carried over? This experiment answers yes, as a sibling of the library's definitions that did not change `Evidentc/` (its programs, target forms and lowerings have since moved to `Evidentc/Ir/Params.lean` and `Evidentc/Ir/Params/`; see [After the move to the library](#after-the-move-to-the-library)), and generates one stencil that reads three run-time coefficients, and a small gather whose `u32` parameter is an index through a clamp and a value. Its sibling for the `u32` indexed programs of the IR (`Evidentc.Ir.IndexedProgram`), with `u32` parameters, is below ([u32 indexed programs](#u32-indexed-programs-with-u32-parameters)); it was pre-registered in [PREREGISTRATION.md](PREREGISTRATION.md).

```rust
pub fn wave_step(cur: &[f32; 64], prev: &mut [f32; 64], a: f32, b: f32, d: f32)
```

```wgsl
fn wave_step(cur: ptr<function, array<f32, 64>>, prev: ptr<function, array<f32, 64>>, a: f32, b: f32, d: f32)
```

## Model

`ScalarParams.ParamProgram` (`ScalarParams/Ir.lean`, now `Evidentc.Ir.ParamProgram` in `Evidentc/Ir/Params.lean`; see [After the move to the library](#after-the-move-to-the-library)) is a list of parameters, each a name and a type `u32` or `f32` (`Evidentc.Ir.Ty`), and a core `F32IndexedProgram`, whose body is unchanged: it reads an `f32` parameter as `FExpr.var`, like a loaded value, and a `u32` parameter as `Expr.var`, like a loop counter (in a value through `FExpr.ofU32`). The semantics `ParamProgram.runWith` binds the parameters once with the library's `Evidentc.Ir.bindParams`, then runs the core body (`Evidentc.Ir.execFIStmts`) from those environments instead of empty ones; no statement writes a parameter, so each has one value for the whole run.

`ParamProgram.checked` is the core check with the parameters added: all names (parameters, arrays, declarations) distinct and `Target.validName`, the parameters in scope at the start of the body (`Evidentc.Ir.fInScope`), and every parameter read (rustc's `unused_variables` under `-D warnings`). A `u32` parameter has no interval, so an index that needs one is refused, except through the clamp that `Expr.bound` knows.

`ScalarParams/Target.lean` (now `Evidentc/Ir/Params/Target.lean`) defines `Rust.PFnDef` and `Wgsl.PFnDef`: the library's `FIndexedFnDef` with scalar parameters after the arrays, bound by the library's `bindParams`, printed through the library's templates. `ScalarParams/Lower.lean` (now `Evidentc/Ir/Params/Lower.lean`) lowers the core with the library's lowering and each parameter with `Ir.Ty.toRust` / `Ir.Ty.toWgsl`.

The stencil (`ScalarParams/Wave.lean`) is the damped 2-D wave step of `experiments/wave-grid` on an `8 × 8` grid, with the coefficients as parameters: at each interior cell, `prev[k] = ((a * ((w + e) + (n + s))) + (b * c)) - (d * prev[k])`, each operation rounded once. The caller computes `a = C²/(1+β)`, `b = (2-4C²)/(1+β)`, `d = (1-β)/(1+β)`.

`ScalarParams/Gather.lean` is the `u32` example: `dst[i] = (src[min(k, 7) + i] * s) + f32(k)` for `i < 8` on 16 cells, with `s: f32` and `k: u32`. The clamp `min(k, 7)` is `select .lt k 8 k 7`, which the check bounds; the same read at `k + i` is refused.

```rust
pub fn gather(src: &[f32; 16], dst: &mut [f32; 16], s: f32, k: u32)
```

## `u32` indexed programs with `u32` parameters

`ScalarParams.U32ParamProgram` (`ScalarParams/U32Ir.lean`, now `Evidentc.Ir.U32ParamProgram` in `Evidentc/Ir/Params/U32.lean`) is a list of names of `u32` parameters and a core `Evidentc.Ir.IndexedProgram` (one array of `u32` words updated in place), with the names and statements of `ParamProgram`: `runWith` binds the parameters once with `Evidentc.Ir.bindParams` and runs the core body (`Evidentc.Ir.execIStmts`) from that environment; `checked` is `IndexedProgram.checked` with the parameters in scope and not mutable, their names distinct from the declared ones and valid, and each read (`paramsRead`); `stateChecked` adds the name of the array. `ScalarParams/U32Target.lean` (now `Evidentc/Ir/Params/U32Target.lean`) defines `Rust.U32PFnDef` and `Wgsl.U32PFnDef`, the library's indexed functions with the parameters after the array, and `ScalarParams/U32Lower.lean` (now `Evidentc/Ir/Params/U32Lower.lean`) lowers the body with the library's checked lowering of indexed programs. Without parameters, `runWith_nil`, `checked_nil` and `run_nil` give back the library's program, check and function, and `toRust_nil` and `toWgsl_nil` derive the library's `Ir.IndexedProgram.toRust_run` and `toWgsl_run` from the theorems with parameters.

The instance (`ScalarParams/U32Heat.lean`) is `heat_advance` of `experiments/heat-grid` on 16 cells, with the weights and the shift as parameters: `u'[i] = ((p * u[i-1] + q * u[i]) + p * u[i+1]) >> (s & 31)` for `0 < i < 15`, modulo `2^32`, the end cells held. The shift is masked because the check of the IR requires a shift by an expression to be below 32; the same program with `>> s` is refused.

```rust
pub fn heat_advance(state: &mut [u32; 16], p: u32, q: u32, s: u32)
```

```wgsl
fn heat_advance(state: ptr<function, array<u32, 16>>, p: u32, q: u32, s: u32)
```

The mutants of `ScalarParams/U32Mutant.lean` are the two of the wave step: `swap` (`p` and `q` exchanged in the signature) and `as_element` (`p` renamed `_p`, and `let p = state[<the stored index>];` before the store). The check of the IR passes the program of `swap` (`U32Heat.swap_checked`) and refuses that of `as_element`, whose `_p` is read by no statement; both are lowerings, which the check does not see, and both compile with `-Dwarnings` and validate with naga.

### Against the pre-registration

| Hypothesis | Result |
|---|---|
| H1, Rust lowering | holds: `U32ParamProgram.toRust_runWith` (axioms `propext`, `Classical.choice`, `Quot.sound`) |
| H2, WGSL lowering | holds: `U32ParamProgram.toWgsl_runWith`, `toWgsl_noConstArith` (the same axioms or fewer) |
| H3, conservative extension | holds: `runWith_nil`, `checked_nil`, `stateChecked_nil`, `print_nil`, `run_nil`, and the corollaries `toRust_nil`, `toWgsl_nil`. The printer prints the library's function when there is no parameter, by definition; that its form with a parameter list prints the same text is checked on an example (`#guard`), not proven, since `Evidentc.Template.fill` is `partial` |
| H4, instance | holds on the vectors: see `heat_*` in the claims below |
| H5, no change elsewhere | holds for this experiment: of the 84 files that `check.sh` wrote to `out/` before the addition (on the commit before it, with rustc 1.97.1 and naga-cli 30.0.2 on x86_64 Linux), 82 are byte-identical after it; `out/manifest.json` and `out/tested-claims.json` differ by the new claims and their observed values only, the existing claims, the model and the existing observed values unchanged. No other experiment was regenerated or compared; the experiments that require mathlib were not built |
| H6, GPU | holds on lavapipe: see `heat_gpu_values` below; the counts are in the manifest, verified against `records/scalar-params-u32.json` by `tested-claims.txt` |

The controls: both mutants caught in every parameter set, in Rust compiled and run and in the Lean semantics of the WGSL AST; `swap` passes the check of the IR, and the program of `as_element` is refused by it, as pre-registered.

### The GPU run

`experiments/gpu-conformance/run.sh` (the `GPU conformance on lavapipe` job) generates the heat step, its vectors and its mutated lowerings with `lake exe generate`, and runs the binary `scalar_params_u32` (cargo feature `scalar-params-u32`): a hand-written compute entry that reads `p`, `q` and `s` from a `var<uniform>` struct and calls the emitted `heat_advance`, compared word for word with the emitted Rust. The step ends by comparing the record of the run with `experiments/gpu-conformance/records/scalar-params-u32.json`, which the claim `heat_gpu_values` cites and `check.sh` verifies it against (`tested-claims.txt`). When a run differs from the record (a driver update, for example), copy `out/scalar-params-u32-record.json` of that run over the record, update the date and the values in the claim, and regenerate, as for the other records of `experiments/gpu-conformance`.

## Claims

| Claim | Status | Evidence |
|---|---|---|
| `param_semantics`: each parameter bound once per run; without parameters, a program and its check are the core program's; a checked program does not depend on the behavior out of range | proven | `ParamProgram.runWith_nil`, `ParamProgram.checked_nil`, `ParamProgram.runWith_eq_run` |
| `rust_lowering`: for every checked program, every binary32 interface, all parameter values and arrays, the Rust AST leaves the arrays of the IR program | proven | `ParamProgram.toRust_runWith`, `toRust?_runWith`, `Wave.waveRust_runWith` (reusing `Evidentc.Ir.execFIStmts_toRust`, `Evidentc.Ir.bindParams_toRust`) |
| `wgsl_lowering`: the same for WGSL, for every behavior out of range; no const-expression arithmetic | proven | `ParamProgram.toWgsl_runWith`, `toWgsl?_runWith`, `toWgsl_noConstArith`, `Wave.waveWgsl_runWith`, `Wave.waveWgsl_noConstArith` |
| `conservative_extension`: with no scalar parameters, the functions print and run as the library's | proven | `Rust.PFnDef.print_nil`, `Rust.PFnDef.run_nil`, `Wgsl.PFnDef.print_nil`, `Wgsl.PFnDef.run_nil` |
| `program_checked`: the stencil passes the check | proven | `Wave.program_checked` (`decide`) |
| `swap_passes_check`: a lowering that swaps `a` and `b` passes the check, so only tests catch it | proven | `swap_checked` (`decide`) |
| `program_computes_stencil`: the program computes the formula at every cell | unknown | tested only (`reference_matches_python`) |
| `target_semantics_faithful`: the Rust and WGSL AST semantics (parameters included) and printers match rustc and WGSL implementations | assumed | the assumptions written in `Evidentc.Rust`, `Evidentc.Wgsl` and `ScalarParams.Target` |
| `rust_output_parses`, `wesl_output_validates` | tested | rustc 1.97.1 `-Dwarnings`, naga-cli 30.0.2 |
| `reference_matches_python`: the Lean vectors equal a Python implementation of the formula | tested | 192 vectors: 6 parameter sets × 32 pairs; 3 sets with a non-finite coefficient (`a = +∞`, `b = NaN`, `d = -∞`) |
| `cpu_matches_reference`: the compiled Rust equals the Lean vectors | tested | 192 of 192, rustc 1.97.1 on x86_64 Linux, under bit equality up to NaN (`scripts/f32_results.rs`): of 12288 values, 1366 NaN on both sides, 101 of them with different bits, so plain bit equality does not hold |
| `negative_controls`: mutated lowerings are rejected | tested | `swap` (a and b exchanged in the signature): 123 of 192 vectors differ in Rust (compiled and run) and in the Lean semantics of the WGSL AST; `as_element` (`a` read as `cur[k]`): 126 and 126 |
| `gpu_values`: on lavapipe, the WGSL function with the coefficients in a uniform binding equals the Rust function | tested | `experiments/gpu-conformance/run-scalar-params.sh`, record of 2026-12-05: 0 mismatched values on 24669 compared pairs; 24675 pairs with a non-finite or subnormal value run, not compared, all equal under bit equality up to NaN (`scripts/f32_results.rs`; 296278 values NaN on both sides, 0 with different bits, so plain bit equality held); the mutants differ on 884702 (`swap`) and 882840 (`as_element`) values |
| `u32_parameter_compiled`: a `u32` parameter, as a clamped index and as `f32(k)`: the emitted Rust compiles and runs, the emitted WGSL validates | tested | `Gather.gatherRust_runWith`, `gatherWgsl_runWith` (proven); rustc 1.97.1 `-Dwarnings` and naga on `generate gather-rust`/`gather-wesl`; 35 vectors (7 values of `k` from 0 to 2^32 - 1, with `k = 2^24 + 1` and `2^32 - 1` rounded in `f32`): Lean equals Python, compiled Rust 35 of 35 under bit equality up to NaN (no NaN result, so plain bit equality); a changed `k` rejected by both. The WGSL gather is not run on a GPU |
| `uniform_binding`: a storage-buffer lowering that turns the parameters into a uniform binding | unknown | not part of the lowerings; the GPU entry point that does it is written by hand |
| `gpu_values_other_platforms` | unknown | none |
| `u32_indexed_param_semantics`: a `u32` indexed program with `u32` parameters binds each once; without parameters, it and its check are the core program's; a checked program does not depend on the behavior out of range | proven | `U32ParamProgram.runWith_nil`, `checked_nil`, `stateChecked_nil`, `runWith_eq_run` |
| `u32_indexed_rust_lowering`, `u32_indexed_wgsl_lowering`: for every program that passes the check with the array named `state`, all parameter values and arrays, the Rust and WGSL ASTs leave the words of the IR program (WGSL for every behavior out of range); without parameters these are the library's theorems | proven | `U32ParamProgram.toRust_runWith`, `toRust?_runWith`, `toRust_nil`, `toWgsl_runWith`, `toWgsl?_runWith`, `toWgsl_nil`, `toWgsl_noConstArith`, `U32Heat.heatRust_runWith`, `heatWgsl_runWith` |
| `u32_indexed_conservative_extension`: with no parameters, the functions print and run as the library's indexed functions | proven | `Rust.U32PFnDef.print_nil`, `run_nil`, `Wgsl.U32PFnDef.print_nil`, `run_nil` |
| `heat_program_checked`, `heat_swap_passes_check` | proven | `U32Heat.program_checked`, `U32Heat.swap_checked` (`decide`) |
| `heat_program_computes_step` | unknown | tested only (`heat_reference_matches_python`) |
| `heat_reference_matches_python`, `heat_cpu_matches_reference`, `heat_wgsl_ast_matches`, `heat_negative_controls` | tested | `check.sh`; the counts are in the manifest (`lake exe generate manifest`), verified against what `check.sh` observes by `tested-claims.txt` |
| `heat_gpu_values`: on lavapipe, the WGSL `heat_advance` called with `p`, `q` and `s` from a uniform binding gives the words of the Rust function; the mutated lowerings are rejected | tested | `experiments/gpu-conformance/run.sh`, record `records/scalar-params-u32.json`; the counts and versions are in the manifest |

The vectors include sets with a non-finite coefficient. On the CPU these are compared like the others, under bit equality up to NaN (`scripts/f32_results.rs`: the same bits, the sign of zero included, where neither result is a NaN, and a NaN for a NaN whatever its bits), because neither Rust nor WGSL fixes the bits of a NaN result (`Evidentc/Target/Binary32.lean`, section NaN results); `vectors_cpu.rs` and `gather_cpu.rs` print how many results were NaN on both sides and how many of those had different bits. The number with different bits (101 with rustc 1.97.1 on x86_64) depends on code generation, not on the source: another rustc, target or profile may give another number, and `tested-claims.txt` then fails until the claim is regenerated; the number of values compared, the number NaN on both sides and the absence of a mismatch do not depend on it. `check.sh` checks the equality on changed copies of the vectors: an expected NaN changed to another NaN passes, an expected NaN changed to +0 and an expected value changed to a NaN each fail with exactly one mismatch. The gather vectors have no expected NaN, so only the last control is made on them; the self-test of `scripts/f32_results.rs`, which both programs run first, checks the other two on boundary patterns. WGSL may treat a NaN or an infinity as an indeterminate value and may flush subnormals (§ 15.7.2), so the GPU run compares only pairs whose coefficients, inputs and CPU result are zero or normal finite values; the others are run and their agreement is reported.

## What is not proven

- That `Wave.program` computes the formula at every interior cell and leaves the border and `cur` unchanged (tested against Python; `experiments/wave-grid` proves this for its program with literal coefficients, not for this one).
- The semantics of the Rust and WGSL ASTs against rustc and WGSL implementations, including the binding of value parameters, and the printers (assumed).
- Any rounding error bound of the `f32` step, and any stability property for given coefficients.
- A lowering to a uniform binding, which the issue asks for together with the storage-buffer lowering; only the hand-written GPU entry point uses one.
- For the `u32` parameter of the gather (an `f32` program): no GPU run, no mutated lowering, a loop bound is a literal of the IR, so a parameter cannot be one, and an index from a `u32` parameter without the clamp is refused by the check.
- The negative controls are tests: the check of the IR passes a swap of two parameters of one type (`swap_checked`, `U32Heat.swap_checked`), and a test catches it only when the two values differ.
- For `u32` indexed programs: that `U32Heat.program` computes the formula (tested against Python), any run on a GPU other than lavapipe, a storage-buffer lowering with one cell per invocation and the parameters in a uniform binding (only the hand-written GPU entry has one), `f32` parameters of a `u32` program, and a parameter as a loop count. (Parameters in the shared IR, `Evidentc/`, were not part of this experiment; they have since moved there, see [After the move to the library](#after-the-move-to-the-library).)

## Running

```sh
bash experiments/scalar-params/check.sh
bash experiments/gpu-conformance/run-scalar-params.sh   # by hand, needs lavapipe; after check.sh
```

## After the move to the library

2026-12-14. The general part of this experiment moved to the evidentc library at the repository
root, otherwise unchanged (only namespaces, imports and docstrings changed):

- `ScalarParams/Ir.lean` to `Evidentc/Ir/Params.lean` (namespace `Evidentc.Ir`, it was
  `ScalarParams`): `ParamProgram`, its semantics (`runWith`, `run`), its check (`checked`) and
  the theorems `runWith_nil`, `checked_nil` and `runWith_eq_run`;
- `ScalarParams/Target.lean` to `Evidentc/Ir/Params/Target.lean` (namespaces `Evidentc.Rust` and
  `Evidentc.Wgsl`, they were `ScalarParams.Rust` and `ScalarParams.Wgsl`): `PFnDef`, its
  semantics and printer, `print_nil` and `run_nil`;
- `ScalarParams/Lower.lean` to `Evidentc/Ir/Params/Lower.lean` (namespace `Evidentc.Ir`): the
  lowerings `toRust`, `toWgsl`, `toRust?`, `toWgsl?` and their theorems;
- `ScalarParams/U32Ir.lean`, `U32Target.lean` and `U32Lower.lean` to `Evidentc/Ir/Params/U32.lean`,
  `U32Target.lean` and `U32Lower.lean`, the same for `U32ParamProgram` and `U32PFnDef`.

This experiment keeps the wave step (`ScalarParams/Wave.lean`), the gather
(`ScalarParams/Gather.lean`), the heat step (`ScalarParams/U32Heat.lean`), the mutated lowerings
(`ScalarParams/Mutant.lean`, `ScalarParams/U32Mutant.lean`), the claims, the generator and
`check.sh`; they import the library's modules and open `Evidentc.Ir`. The mutated lowerings
are called as `ParamProgram.mutate m p` and `ParamProgram.toRustMutant m name p` (and the `u32`
ones) rather than with dot notation, since they stay in namespace `ScalarParams` and the programs'
type is now the library's. The statements of the hypotheses, the claims (status, evidence and
scope) and the generated files are unchanged. The claims still name the theorems and definitions by their names before the move (the
governance units of scalar-params name the library's modules and theorems since #601). The
modules `ScalarParams/Ir.lean`, `Target.lean`, `Lower.lean`, `U32Ir.lean`, `U32Target.lean` and
`U32Lower.lean` stay: it imports its library module
and declares the names it held, each old theorem name as a theorem with the moved theorem's
statement, proven by it, and the definitions the claims name (`ParamProgram`,
`ParamProgram.checked`, `ParamProgram.runWith`, `Rust.PFnDef`, `Wgsl.PFnDef` and the `u32`
ones) as the moved definitions. `ScalarParams/Names.lean` imports the six. `Axioms.lean` prints
the axioms of both names of each moved theorem (80 lines). The modules of this experiment that open `Evidentc.Ir`
import none of these six modules, so they see one name for each theorem.

The uniform binding of experiments/storage-lowering (`StorageLowering/Uniform.lean`,
`StorageLowering/UniformTheorem.lean`) did not move: it lowers to that experiment's per-cell
`Kernel` and its proof uses the kernel's theorems (`StorageLowering/Kernel.lean`, `Lower.lean`,
`Theorem.lean`), which would have to move with it.
