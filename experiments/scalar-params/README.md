# scalar-params

Can an `f32` indexed program of the IR (`Evidentc.Ir.F32IndexedProgram`) take `f32` and `u32` scalar parameters, read like loaded values and bound once per run, and can its Rust and WGSL lowerings print them as function parameters with the lowering theorems carried over? This experiment answers yes, as a sibling of the library's definitions that does not change `Evidentc/`, and generates one stencil that reads three run-time coefficients, and a small gather whose `u32` parameter is an index through a clamp and a value.

```rust
pub fn wave_step(cur: &[f32; 64], prev: &mut [f32; 64], a: f32, b: f32, d: f32)
```

```wgsl
fn wave_step(cur: ptr<function, array<f32, 64>>, prev: ptr<function, array<f32, 64>>, a: f32, b: f32, d: f32)
```

## Model

`ScalarParams.ParamProgram` (`ScalarParams/Ir.lean`) is a list of parameters, each a name and a type `u32` or `f32` (`Evidentc.Ir.Ty`), and a core `F32IndexedProgram`, whose body is unchanged: it reads an `f32` parameter as `FExpr.var`, like a loaded value, and a `u32` parameter as `Expr.var`, like a loop counter (in a value through `FExpr.ofU32`). The semantics `ParamProgram.runWith` binds the parameters once with the library's `Evidentc.Ir.bindParams`, then runs the core body (`Evidentc.Ir.execFIStmts`) from those environments instead of empty ones; no statement writes a parameter, so each has one value for the whole run.

`ParamProgram.checked` is the core check with the parameters added: all names (parameters, arrays, declarations) distinct and `Target.validName`, the parameters in scope at the start of the body (`Evidentc.Ir.fInScope`), and every parameter read (rustc's `unused_variables` under `-D warnings`). A `u32` parameter has no interval, so an index that needs one is refused, except through the clamp that `Expr.bound` knows.

`ScalarParams/Target.lean` defines `Rust.PFnDef` and `Wgsl.PFnDef`: the library's `FIndexedFnDef` with scalar parameters after the arrays, bound by the library's `bindParams`, printed through the library's templates. `ScalarParams/Lower.lean` lowers the core with the library's lowering and each parameter with `Ir.Ty.toRust` / `Ir.Ty.toWgsl`.

The stencil (`ScalarParams/Wave.lean`) is the damped 2-D wave step of `experiments/wave-grid` on an `8 × 8` grid, with the coefficients as parameters: at each interior cell, `prev[k] = ((a * ((w + e) + (n + s))) + (b * c)) - (d * prev[k])`, each operation rounded once. The caller computes `a = C²/(1+β)`, `b = (2-4C²)/(1+β)`, `d = (1-β)/(1+β)`.

`ScalarParams/Gather.lean` is the `u32` example: `dst[i] = (src[min(k, 7) + i] * s) + f32(k)` for `i < 8` on 16 cells, with `s: f32` and `k: u32`. The clamp `min(k, 7)` is `select .lt k 8 k 7`, which the check bounds; the same read at `k + i` is refused.

```rust
pub fn gather(src: &[f32; 16], dst: &mut [f32; 16], s: f32, k: u32)
```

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

The vectors include sets with a non-finite coefficient. On the CPU these are compared like the others, under bit equality up to NaN (`scripts/f32_results.rs`: the same bits, the sign of zero included, where neither result is a NaN, and a NaN for a NaN whatever its bits), because neither Rust nor WGSL fixes the bits of a NaN result (`Evidentc/Target/Binary32.lean`, section NaN results); `vectors_cpu.rs` and `gather_cpu.rs` print how many results were NaN on both sides and how many of those had different bits. The number with different bits (101 with rustc 1.97.1 on x86_64) depends on code generation, not on the source: another rustc, target or profile may give another number, and `tested-claims.txt` then fails until the claim is regenerated; the number of values compared, the number NaN on both sides and the absence of a mismatch do not depend on it. `check.sh` checks the equality on changed copies of the vectors: an expected NaN changed to another NaN passes, an expected NaN changed to +0 and an expected value changed to a NaN each fail with exactly one mismatch. The gather vectors have no expected NaN, so only the last control is made on them; the self-test of `scripts/f32_results.rs`, which both programs run first, checks the other two on boundary patterns. WGSL may treat a NaN or an infinity as an indeterminate value and may flush subnormals (§ 15.7.2), so the GPU run compares only pairs whose coefficients, inputs and CPU result are zero or normal finite values; the others are run and their agreement is reported.

## What is not proven

- That `Wave.program` computes the formula at every interior cell and leaves the border and `cur` unchanged (tested against Python; `experiments/wave-grid` proves this for its program with literal coefficients, not for this one).
- The semantics of the Rust and WGSL ASTs against rustc and WGSL implementations, including the binding of value parameters, and the printers (assumed).
- Any rounding error bound of the `f32` step, and any stability property for given coefficients.
- A lowering to a uniform binding, which the issue asks for together with the storage-buffer lowering; only the hand-written GPU entry point uses one.
- For `u32` parameters: no GPU run, no mutated lowering, a loop bound is a literal of the IR, so a parameter cannot be one, and an index from a `u32` parameter without the clamp is refused by the check.
- The negative controls are tests: the check of the IR passes a swap of two parameters of one type (`swap_checked`), and a test catches it only when the two values differ.

## Running

```sh
bash experiments/scalar-params/check.sh
bash experiments/gpu-conformance/run-scalar-params.sh   # by hand, needs lavapipe; after check.sh
```
