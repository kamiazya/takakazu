# storage-lowering

Lower the loop nest of an `f32` indexed program of the IR (`Evidentc.Ir.F32IndexedProgram`) to a WGSL compute entry point over storage buffers, one cell per invocation, with the loop counters read from `global_invocation_id` and a bounds check for ids past the grid; prove that running the entry point once for every id, in any order, leaves the arrays of the loop program, under a check that the generator decides; and apply it to the 2-D wave step of [wave-grid](../wave-grid/README.md), so that the same stencil exists in the loop form and in the per-cell form.

The loop form that the evidentc library prints (`F32IndexedProgram.toWgsl?`) is a function over `ptr<function, array<f32, N>>` parameters whose body loops over every cell: one invocation computes the whole grid, from function-scope copies of the arrays. The per-cell form is the usual GPU form of a stencil. For the shipped 8 × 8 grid, `lake exe generate kernel` prints (comments left out):

```wgsl
@group(0) @binding(0) var<storage, read> cur: array<f32, 64>;
@group(0) @binding(1) var<storage, read_write> prev: array<f32, 64>;

@compute @workgroup_size(8, 8, 1)
fn wave_step(@builtin(global_invocation_id) gid: vec3<u32>) {
    if (gid.x >= 6u) || (gid.y >= 6u) || (gid.z >= 1u) {
        return;
    }
    let j = gid.y;
    let i = gid.x;
    let centre = cur[((j + 1u) * 8u) + (i + 1u)];
    let west = cur[(((j + 1u) * 8u) + (i + 1u)) + 4294967295u];
    let east = cur[(((j + 1u) * 8u) + (i + 1u)) + 1u];
    let north = cur[(((j + 1u) * 8u) + (i + 1u)) + 4294967288u];
    let south = cur[(((j + 1u) * 8u) + (i + 1u)) + 8u];
    let old = prev[((j + 1u) * 8u) + (i + 1u)];
    prev[((j + 1u) * 8u) + (i + 1u)] = (((0.2) * (((west) + (east)) + ((north) + (south)))) + ((0.8) * (centre))) - ((0.6) * (old));
}
```

The statements are those of the loop body, lowered by the evidentc lowering of the loop form (`Ir.FIStmt.toWgsl`) and printed with its expression printer; only the bindings, the entry point, the counters and the bounds check are new. The lowering was written as a sibling definition in this experiment, changing nothing in `Evidentc/`; it has since moved to `Evidentc.Ir.Storage`.

## Model

- `Evidentc.Ir.Storage.Kernel` (`Evidentc/Ir/Storage/Kernel.lean`): the AST of the entry point (bindings with their access mode, the length, the counters outer first, whether there is a bounds check, a straight-line body of `Wgsl.FIStmt`), its printer, and its semantics. `Kernel.invoke` runs one invocation on the contents of the buffers: with the bounds check, an id with a counter component at or above its count, or an unused component other than `0`, returns at once; otherwise the counters are bound to the components of the id (the innermost counter to `x`) and the body runs as a WGSL function body of the evidentc library does, over a binary32 interface, with an outcome for an access out of range. `Kernel.dispatch` runs the invocations of a list of ids one after the other, each to its end.
- `Evidentc.Ir.Storage.toKernel?` (`Evidentc/Ir/Storage/Lower.lean`): the checked lowering. It accepts a program whose body is a nest of one to three loops, each the only statement of the body around it, around a straight-line body with at least one store, that passes `F32IndexedProgram.checked` and the per-cell check `perCellChecked`:
  - **writes only at the own cell**: every store has the index expression `e₀` of the first store (syntactically);
  - **reads of written arrays only at the own cell**: every load from an array that the body stores to has the index `e₀`; arrays that are not stored may be read anywhere;
  - **distinct own cells**: the values of `e₀` at the ids of the grid, in the order of the loops, are below the length and strictly increasing (evaluated at every id: a sufficient condition, which refuses layouts whose cells are distinct but not increasing in that order);
  - every stored array is writable, `gid` is not a name of the program, and the name of the entry point is a valid identifier that is not the name of an array.

  The first three are the hypotheses of the issue: no two invocations write the same cell, and no invocation reads a cell that another writes. The workgroup size is fixed (64, 8 × 8 or 4 × 4 × 4 for one, two or three counters).
- `StorageLowering.Wave.program P` (`StorageLowering/Stencil.lean`): the loop program of one step of the damped 2-D wave equation on an `n × n` grid (two nested loops over the interior cells; each reads `cur` at the cell and its four neighbours and `prev` at the cell, and writes `prev` at the cell with the coefficients `0.2`, `0.8` and `0.6`). It is a copy, statement for statement, of the program of [wave-grid](../wave-grid/README.md) for that experiment's shipped coefficients. That experiment requires mathlib, so this package does not import it; `check.sh` compares the loop forms that the copy prints for the 8 × 8 grid with the code that the README of wave-grid shows (`same_as_wave_grid.py`, claim `same_loop_as_wave_grid`). What the step computes, the five-point formula, is proven there (`WaveGrid.program_runWith`), not here.
- `StorageLowering.Wave` (`StorageLowering/Wave.lean`): the kernel of `program P` and the negative controls.

## Theorems

| Theorem | Statement |
|---|---|
| `toKernel?_dispatch` (`Evidentc/Ir/Storage/Theorem.lean`) | whenever `toKernel? name p = .ok k`: for every binary32 interface `ops`, every outcome `o` of an access out of range, all arrays of the program's shape and every list `ids` whose ids in the grid are a permutation of the grid (`(ids.filter k.inGrid).Perm (gridIds k.counters)`: each id of the grid once, in any order, and any number of ids past it), `k.dispatch ops o arrs ids = p.runWith ops OobOf.trap arrs` (both `none` included) |
| `frame_stmts` (`Evidentc/Ir/Storage/Frame.lean`) | a straight-line body that stores only at `e₀` and loads a stored array only at `e₀`, run with the same environments from two array states that agree at the cell `e₀` of the stored arrays and on every other array, fails on both or succeeds on both; the results agree at that cell and keep their own starting values everywhere else |
| `fold_frames`, `fold_eq` (`Evidentc/Ir/Storage/Fold.lean`) | for invocations that frame at distinct own cells, a run of a list of distinct invocations leaves, at the own cell of each, what that invocation leaves when it runs alone on the initial arrays, and the initial arrays elsewhere; so two lists with the same members leave the same arrays |
| `foldlM_filter` (`Evidentc/Ir/Storage/Fold.lean`) | invocations that leave the arrays unchanged can be dropped: if every element that fails a predicate maps the arrays to themselves, a run of a list equals the run of its filter by that predicate |
| `execFIStmts_nestBody` | a nest of loops is the run of its innermost body once per id of the grid, in the order of the loops |
| `checkFacts`, `toKernel_valid` (`Evidentc/Ir/Storage/Theorem.lean`) | a program that passes `perCellChecked` has an own-cell index `e₀` with the facts that the proof uses (`CheckFacts`: `checked`, one to three counters each below `2^32`, stores and loads of stored arrays only at `e₀`, distinct own cells, stored arrays writable, no name `gid`); and with those facts its kernel is `Kernel.valid` (positive length, one to three counters, distinct names, stores only to `read_write` bindings) |
| `Wave.kernel_runWith` | for every `P` whose lowering succeeds, every binary32 interface, every outcome out of range, all fields `cur` and `prev` of `n²` values and every such list of ids, the kernel's dispatch equals `(program P).runWith ops OobOf.trap [cur, prev]`; `toKernel?_dispatch` applied to the wave program |
| `Wave.default_perCell`, `default_entryNameOk`, `default_lowers`, `default_dispatchIds`, `default_kernel_runWith` | the shipped 8 × 8 program passes the check, its lowering succeeds, and the dispatch of one workgroup of 8 × 8 (36 ids in the grid, 28 past it) satisfies the hypothesis of the theorem, all by `decide`; so `kernel_runWith` applies to the shipped kernel without trusting the compiled generator |
| `Wave.writesNeighbour_refused`, `readsShifted_refused`, `sharedCell_refused` | negative controls, by `decide`: three programs that pass `F32IndexedProgram.checked` (so the loop form is lowered) are refused by the per-cell check, each for the stated reason only (`failsOwnCellOnly` for the first two, `failsCellsOnly` for the third): a body that also writes the neighbouring cell `k + 1`, one that reads `prev`, which it writes, at the shifted cell `k + n`, and one whose own cell `n + 1 + i` is the same for every `j` |
| `Wave.noBounds_caught` | negative control: the kernel without the bounds check, on the order that starts with the id `(7, 7, 0)` past the grid and then holds every id of the grid (an order the theorem covers), leaves no arrays for every input and every binary32 interface when an access out of range has no value (it reads `cur[72]`), while the kernel with the check leaves the arrays of the loop program |

`Axioms.lean`, which `check.sh` runs, lists 19 theorems; each depends on `propext`, `Classical.choice` and `Quot.sound` only, and none on `Lean.ofReduceBool`. No mathlib.

What is not proven:

- **That a GPU runs a dispatch as `Kernel.dispatch` says** (claim `invocations_modelled_sequential`, assumed). WGSL runs the invocations concurrently. The model is that the result is that of running them one after the other, each to its end, in some order; the theorem holds for every order. For the accepted programs the check rules out a data race (every invocation writes only its own cell of the stored arrays and reads them only there, and the own cells differ), so the assumption is the WGSL memory model's promise for race-free accesses, which is not formalised here. `fold_frames` also gives the form that a concurrent run would have (each own cell gets the value that its invocation computes from the initial arrays), but it is stated about sequential runs. The host is assumed to bind each array to its own buffer of exactly `len` values (WebGPU rejects a dispatch whose writable storage bindings alias) and to dispatch workgroups that cover the grid (the hypothesis `hids` of the theorem; ids past the grid are allowed).
- That both forms, and every invocation, compute with the same binary32 interface `ops`. A compiler that contracts a product and a sum into a fused multiply-add in one shader and not in another computes with a different interface, which the model cannot express.
- That `Kernel.invoke` is WGSL's semantics of the printed subset and that `Kernel.print` prints the kernel (claims `wgsl_semantics_faithful`, `wgsl_printer_faithful`, assumed). WGSL fixes no bit pattern of a NaN result, so the assumption takes a NaN result as any NaN, with sign and payload unspecified (`Evidentc/Target/Binary32.lean`, section NaN results). `check.sh` validates the printed text with naga and checks that it holds the bounds check.
- Which binary32 interface a WGSL implementation provides (WGSL's `f32` `+`, `-`, `*` may round up or down and flush subnormals); the claim `gpu_values` records what lavapipe computed.

## Claims

| Claim | Status | Evidence |
|---|---|---|
| `per_cell_matches_loop` | proven | `toKernel?_dispatch`, with `frame_stmts`, `fold_eq`, `execFIStmts_nestBody` |
| `wave_kernel_matches_loop` | proven | `Wave.kernel_runWith`, `Wave.default_kernel_runWith` |
| `per_cell_check_decided` | proven | `Wave.default_perCell`, `default_entryNameOk`, `default_dispatchIds` (`decide`) |
| `negative_controls_refused` | proven | `Wave.writesNeighbour_refused`, `readsShifted_refused`, `sharedCell_refused` (`decide`) |
| `bounds_check_needed` | proven | `Wave.noBounds_caught`; with out-of-range reads giving `0` and writes dropped, a `#guard` on one input and the vectors (tested) |
| `invocations_modelled_sequential` | assumed | see above |
| `wgsl_semantics_faithful`, `wgsl_printer_faithful` | assumed | see above |
| `kernel_validates` | tested | naga-cli 30.0.2 validates the kernel, the kernel without the bounds check (naga does not catch it) and the loop form of the 8 × 8 grid, and the kernel and the loop form for sides 3, 4, 5, 13 and 64 |
| `lean_kernel_matches_loop` | tested | `generate compare`: the kernel evaluated in Lean over the 64 ids of one workgroup of 8 × 8 equals the loop program bit for bit on 208 pairs of fields; the kernel without the bounds check (out-of-range reads `0`, writes dropped) differs on 204 of them; also for sides 3, 4, 5, 13 (28 pairs each) and 64 (10 pairs) |
| `same_loop_as_wave_grid` | tested | `same_as_wave_grid.py`: for the 8 × 8 grid, the 13 lines of `generate rust` and of `generate loop-wesl` equal the code blocks that the README of wave-grid shows for its `generate rust` and `generate wesl`, and copies with `0.2` changed to `0.21` differ. Printed text for one side, not a proof that the two Lean programs are equal; that README is assumed to show what wave-grid prints |
| `gpu_values` | tested | `tests/gpu-conformance/run-storage.sh`, which `run.sh` runs, so the `gpu-conformance` workflow runs it on lavapipe and fails unless the run observes what the record holds (its date and the keys `measured.`, times and machine, apart); record `records/storage.json` of 2026-12-06: on Mesa lavapipe 26.2.4 through wgpu 30.0.2, the per-cell kernel and the loop form of 8 × 8 and 64 × 64 grids both equal the Rust loop form on 4380 pairs of fields (0 mismatched values) and the Lean vectors; the kernel without the bounds check differs on 204 of 208 vector pairs; a changed coefficient is caught |
| `gpu_values_other_platforms` | unknown | other drivers and GPU hardware are not tested |

Claims of status `tested` hold for the shipped parameters; `generate --n N manifest` gives `unknown` for them otherwise. `check.sh` verifies the tested claims of the manifest against what it observes and against the committed GPU record (`scripts/tested-claims.py`, rules in `tested-claims.txt`).

## Time of the two forms

`run-storage.sh` prints the time of one step of each form (`STEPS` dispatches in one submission, after a warm-up, wall time divided by `STEPS`) and records it in `records/storage.json` under keys `measured.`, with the CPU and the runner it was measured on (the adapter and driver are compared keys of the same record). The times are information and are not compared: since they vary between runs, `run-storage.sh` drops these keys from both records before it compares them (as the comparison ignores the date), so no run checks them. The recorded times come from a run by hand (2026-12-06, lavapipe of Ubuntu 24.04, Mesa 25.2.8-0ubuntu0.24.04.5, not in CI, while the compared keys of the record name the driver of the CI image, Ubuntu 26.04), on an "Intel(R) Xeon(R) Processor @ 2.10GHz" with 4 logical CPUs, 20 steps): 8 × 8, 0.095 ms per step for the per-cell kernel and 0.088 ms for the loop form; 64 × 64, 0.118 ms and 0.504 ms. An earlier recorded run of the same day on the same machine, replaced when the GPU run of the uniform entry points was added: 8 × 8, 0.071 ms and 0.067 ms; 64 × 64, 0.405 ms and 0.546 ms. Three earlier runs on 2026-12-05 on lavapipe (llvmpipe, x86_64 host), with 20, 50 and 20 steps: 8 × 8, 0.09 to 0.13 ms per step for either form; 64 × 64, 0.10 to 0.29 ms per step for the per-cell kernel and 0.42 to 0.45 ms for the loop form. These are a few observations on a CPU driver, with a spread between runs as large as the difference at 8 × 8; they say nothing about GPU hardware.

## Scalar parameters in a uniform binding

Pre-registered in [PREREGISTRATION.md](PREREGISTRATION.md) before any definition, proof or code of it. The per-cell lowering above takes programs without parameters. `Evidentc/Ir/Storage/Uniform.lean` adds `f32` and `u32` scalar parameters, read by the entry point from one `var<uniform>` binding. `toUKernel?` prints the struct and the binding, then one `let` per parameter after the counters; the body is printed as before. For the wave step with its coefficients `a`, `b`, `d` as parameters (`lake exe generate uniform-kernel`, comments left out, body as in the kernel above):

```wgsl
struct Params {
    a: f32,
    b: f32,
    d: f32,
}

@group(0) @binding(0) var<storage, read> cur: array<f32, 64>;
@group(0) @binding(1) var<storage, read_write> prev: array<f32, 64>;
@group(0) @binding(2) var<uniform> params: Params;

@compute @workgroup_size(8, 8, 1)
fn wave_step(@builtin(global_invocation_id) gid: vec3<u32>) {
    if (gid.x >= 6u) || (gid.y >= 6u) || (gid.z >= 1u) {
        return;
    }
    let j = gid.y;
    let i = gid.x;
    let a = params.a;
    let b = params.b;
    let d = params.d;
    ...
    prev[((j + 1u) * 8u) + (i + 1u)] = (((a) * (((west) + (east)) + ((north) + (south)))) + ((b) * (centre))) - ((d) * (old));
}
```

**Model.** `UProgram` is a program with parameters: a list of names with type `u32` or `f32`, and an `F32IndexedProgram`. Its body reads a parameter like a loaded value or a counter. `UProgram.runWith` binds the parameters once with `Evidentc.Ir.bindParams` and runs the body. This is the definition of `ScalarParams.ParamProgram.runWith` in [scalar-params](../scalar-params/README.md), now `Evidentc.Ir.ParamProgram`, written again because an experiment that requires another one leaves the dependency closure of `evidentc-core`; both have since moved to `Evidentc`, and the repetition stays. That the two are the same is stated (claim `uniform_same_as_scalar_params`, assumed), not proven. What supports it, read from the two sources: both definitions call the same functions of the evidentc library at the repository root, which both `lakefile.toml` files require. They bind the parameters with `Evidentc.Ir.bindParams` and run the body with `Evidentc.Ir.execFIStmts` (the statement semantics that `F32IndexedProgram.runWith` runs) from those environments, under the same condition (distinct parameter names, one array of `len` values per array). `UKernel.dispatch` binds the struct's members to the arguments once, with `Evidentc.Wgsl.bindParams`, before any invocation. It then runs the invocations as `Kernel.dispatch` does, each with its counters bound above the members.

**Check.** `uPerCellChecked` is `perCellChecked` with `F32IndexedProgram.checked` replaced by the check of a program with parameters. That check is scalar-params' `ParamProgram.checked` without its rule that every parameter is read: an unread `let` is not an error in WGSL. It also requires at least one parameter (WGSL has no empty struct) and refuses the names `params` and `Params`. The own cells of the grid are computed without parameter values, so an own index that reads a parameter is refused. An index of an array that the body does not store may read a `u32` parameter through the clamp of the IR's check, as the gather's `src[min(k, 7) + i]` does.

**Theorems.** `toUKernel?_dispatch` (`Evidentc/Ir/Storage/UniformTheorem.lean`) says the following. Whenever `toUKernel? name p = .ok k`, for every binary32 interface, every behavior of an access out of range, all parameter values `args`, all arrays of the program's shape and every list of ids whose ids in the grid are a permutation of the grid, `k.dispatch ops o args arrs ids = p.runWith ops OobOf.trap args arrs`. The proof is the one of `toKernel?_dispatch`, from the environments that bind the parameters instead of empty ones. The lemmas it uses hold from every environment. `eval_append` shows that the own cell, computed by the check without the parameters, has the same value with them bound below the counters. The applications are `Wave.uWave_runWith` with `Wave.default_uWave_runWith` (the wave step) and `Wave.Gather.kernel_runWith` (the gather of scalar-params, `dst[i] = (src[min(k, 7) + i] * s) + f32(k)` with `s: f32` and `k: u32`, one invocation per `i`, on one workgroup of 64). `Axioms.lean` now lists 35 theorems. The 16 new ones depend on `propext`, `Classical.choice` and `Quot.sound` at most, and none on `Lean.ofReduceBool`.

**Units.** In `governance/units/`, the unit `storage-lowering/uniform` holds the modules `Evidentc.Ir.Storage.Uniform` and `Evidentc.Ir.Storage.UniformTheorem`, and the unit `storage-lowering/lowering` holds `Evidentc.Ir.Storage.Kernel`, `Evidentc.Ir.Storage.Lower`, `Evidentc.Ir.Storage.Frame`, `Evidentc.Ir.Storage.Fold` and `Evidentc.Ir.Storage.Theorem`. The first depends on the second: `Evidentc.Ir.Storage.Uniform` imports `Evidentc.Ir.Storage.Lower`, and `Evidentc.Ir.Storage.UniformTheorem` imports `Evidentc.Ir.Storage.Theorem`. The graph of `scripts/placement-collect.py` does not show a dependency between units of the same experiment, so it is stated here.

**Layout (assumed, claim `uniform_layout_faithful`).** The host writes parameter `i`, the bits of its value, as a 32-bit little-endian word at byte offset `4 i`. This is the offset of the `i`-th member of a struct whose members are all `f32` or `u32`, under these rules of the WGSL specification:
- § 14.4.1 Alignment and Size: `f32` and `u32` have alignment 4 and size 4.
- § 14.4.2 Structure Member Layout: the members are placed in order, each at the lowest offset that meets its alignment.
- § 14.4.5 Address Space Layout Constraints: in the uniform address space a structure is aligned to 16. This constrains a structure used as a member or as an array element, not scalar members.

The section numbers were checked against the table of contents of the Candidate Recommendation Draft of 28 November 2026. The text was read in the editors' source and is summarized here, not quoted verbatim. A NaN or an infinity read from the buffer is under the Finite Math Assumption of § 15.7.2, so an implementation may give an indeterminate value for it. naga validates the printed modules (claim `uniform_kernel_validates`), which does not check the offsets the host uses. Whether the buffer must be padded to a multiple of 16 bytes is not established. The hand-written entry of `tests/gpu-conformance/src/bin/scalar_params.rs` pads three members to 16 bytes.

| Claim | Status | Evidence |
|---|---|---|
| `uniform_per_cell_matches_program` | proven | `toUKernel?_dispatch`, with `toUKernel_valid`, `eval_append` |
| `uniform_wave_and_gather` | proven | `Wave.uWave_runWith`, `Wave.default_uWave_runWith`, `Wave.default_uWave_lowers`, `Wave.Gather.kernel_runWith`, `Wave.Gather.lowers` (`decide`) |
| `uniform_check_refuses` | proven | `Wave.ownReadsParam_refused`: the gather with its own cell at `i + min(k, 7)`, refused for the cells of the grid only. `Wave.paramNamedUniform_refused`: a parameter named `params`. Both by `decide`. `Wave.u32AsF32_none`: the gather kernel with `k: f32` has no value in the model |
| `uniform_same_as_scalar_params`, `uniform_layout_faithful` | assumed | see above (for the first, both definitions call `Evidentc.Ir.bindParams` and `Evidentc.Ir.execFIStmts`, read from the sources) |
| `uniform_kernel_validates` | tested | naga-cli 30.0.2 validates the wave kernel for sides 8, 3, 4, 5, 13 and 64, the gather kernel, and the mutants `swap-fields` (the struct lists `b` before `a`), `same-field` (`let b = params.a;`) and `as-element` (below), which naga does not catch. It rejects `u32-as-f32` (the gather with `k: f32`: an `f32` operand of the `select` of the index) |
| `uniform_lean_kernel_matches_program` | tested | `generate uniform-compare`: the kernels in Lean equal the programs bit for bit on 1248 wave vectors (6 sets of coefficients, 3 with a non-finite coefficient, `a = +∞`, `b` a quiet NaN, `d = -∞`, each on the 208 pairs of `generate vectors`) and 35 gather vectors (7 values of `k` from 0 to 2^32 - 1, 5 sources each) |
| `uniform_reference_matches_python` | tested | `uniform_reference.py`, written from PREREGISTRATION.md: the results of the programs equal it on all 1283 vectors, NaN compared as NaN. A copy with one result changed fails |
| `uniform_negative_controls` | tested | in the model, `swap-fields` differs on 822 of 1248 wave vectors, `same-field` on 1030. Both differ on at least 206 of the 208 of every set whose coefficients are all finite. `u32-as-f32` has no value on 35 of 35 gather vectors |
| `uniform_as_element_control` | tested | added after the pre-registration (below): in the model, `as-element` differs on 826 of 1248 wave vectors; per set 206, 206, 206 and 208 of 208 on the three sets with finite coefficients and `a = +∞`, 0 with `b` a NaN and 0 with `d = -∞` |
| `uniform_gpu_values` | tested | `run-storage.sh` on lavapipe (below), pre-registered in [PREREGISTRATION-uniform-gpu.md](PREREGISTRATION-uniform-gpu.md), record `records/storage.json` of 2026-12-06. Compared vectors (every `f32` value zero or normal): 208 of 208 in each of the three sets with finite coefficients and 35 of 35 gather vectors, 0 mismatched values. The 624 vectors with a non-finite coefficient are not compared; all were equal up to NaN, with NaN bits that differ from Lean's on 136 and 214 results of `a_inf` and `d_neg_inf`. The four GPU controls are caught |

**A control added after the pre-registration.** `as-element` (`Wave.asElement`) is the lowering that reads a parameter as an array element instead of from the uniform binding: the member `a` is renamed `_a`, and `let a = cur[<the stored index>];` comes before the store, so `a` is the centre cell. It is the mutant `as_element` of scalar-params, which the condition of the issue on scalar parameters (kamiazya/takakazu#357) asks to be caught. The check accepts it (a `#guard`), and naga validates its text, so only a comparison of values catches it. `generate uniform-compare` requires a difference on every set whose coefficients are all finite. It is not in PREREGISTRATION.md, which is left unchanged; it was added after the results above.

**Pre-registration.**
- H1: held (`toUKernel?_dispatch`).
- H3: held.
- H4: held.
- H5: held.
- H2 (no change elsewhere): held for this experiment.
  - Of the 67 files that `check.sh` wrote before the addition, 65 are byte-identical after it when both runs use the same directory (compiled Rust libraries record their path, so a run in another directory differs in those too).
  - The two that differ are the manifest and the record. The manifest keeps its first 13 claims unchanged and gains the 10 above other than `uniform_as_element_control`, which was added later. The record gains new keys only.
  - The other experiments read no changed file, so their outputs were not regenerated. Only this directory and `governance/units.json` change. `tests/gpu-conformance` reads the unchanged `out/default` files of this experiment.
  - The experiments that require mathlib were neither built nor compared.
- H6 (GPU): unknown in this pre-registration. Run later under the addendum [PREREGISTRATION-uniform-gpu.md](PREREGISTRATION-uniform-gpu.md): see "The run on lavapipe" below.
- Acceptance (section 5 of the pre-registration) is **not met as written**: it requires every control to be caught as written, and the value controls are not caught on every set (below). Counted over all sets, every mutant is caught; on some sets, the value controls `swap-fields` and `same-field` are not.
- The prediction that `swap-fields` and `same-field` differ "on at least one wave vector of every set" is **refuted** for some sets:
  - `swap-fields` differs on 0 of 208 vectors with `b` a NaN, and on 0 with `d = -∞`.
  - `same-field` differs on 0 with `d = -∞`.
  - With `d = -∞` every interior result is an infinity or a NaN whatever `a` and `b` are.
  - With `b` a NaN, exchanging `a` and `b` gives a NaN either way.
  - The sets were kept as registered. `generate uniform-compare` requires a difference on every set whose coefficients are all finite and prints the count of each set. That rule was chosen after the pre-registration: it is a regression check, not the acceptance criterion.

**Not done.**
- The run on lavapipe was added later (below). With it, the condition of the issue on scalar parameters (kamiazya/takakazu#357), "checked on a CPU and on lavapipe for several parameter values, including one where a coefficient is a non-finite `f32`", is run for the uniform binding on lavapipe too. Results with a non-finite coefficient are not compared bit for bit there (§ 15.7.2) and are reported as observed.
- No Rust: the Rust side of parameters is function parameters, in scalar-params.
- No loop form with a uniform binding.
- No parameter as a loop count.
- Nothing moved into `Evidentc/`.

**The run on lavapipe.** Pre-registered in [PREREGISTRATION-uniform-gpu.md](PREREGISTRATION-uniform-gpu.md), written and committed before the host and the script changes. `tests/gpu-conformance/run-storage.sh` generates `uniform-kernel`, `uniform-gather`, the mutants `swap-fields`, `same-field` and `as-element`, `uniform-vectors` and `uniform-gather-vectors` with `lake exe generate` into `out/uniform`, and runs them with `src/bin/storage_uniform.rs`. The host binds `cur`/`src` and `prev`/`dst` at bindings 0 and 1 and the uniform buffer at binding 2. It writes parameter `i` at byte offset `4 i` and pads the buffer with zero words to 16 bytes, which is a choice. It dispatches one workgroup per vector (8 × 8 for the wave step, 64 for the gather) and compares every cell of the written array with the Lean program's result. A vector is compared when every `f32` value it involves is zero or normal. The other vectors are run and counted under bit equality up to NaN. `run.sh` runs `run-storage.sh`, so the `gpu-conformance` workflow runs this too; the extra steps take a few seconds. Results (record `tests/gpu-conformance/records/storage.json`, 2026-12-06, Mesa lavapipe 26.2.4-1ubuntu1~26.04.1, llvmpipe (LLVM 22.1.2, 256 bits), wgpu 30.0.2, rustc 1.97.1):

| Set | Compared | Mismatched values | Other vectors equal up to NaN | NaN results (other bits than Lean's) |
|---|---|---|---|---|
| `default` | 208 of 208 | 0 | — | — |
| `undamped` | 208 of 208 | 0 | — | — |
| `negative_b` | 208 of 208 | 0 | — | — |
| `a_inf` | 0 of 208 | — | 208 of 208 | 136 (136) |
| `b_nan` | 0 of 208 | — | 208 of 208 | 7488 (0) |
| `d_neg_inf` | 0 of 208 | — | 208 of 208 | 214 (214) |
| gather | 35 of 35 | 0 | — | — |

Negative controls on the GPU: each made the host exit with 1. Differing compared vectors per set (`default`, `undamped`, `negative_b`):

| Control | Differing compared vectors | Lean model (`generate uniform-compare`) |
|---|---|---|
| `swap-fields` | 206, 206, 206 | 206, 206, 206 |
| `same-field` | 206, 206, 206 | 206, 206, 206 |
| `as-element` | 206, 206, **208** | 206, 206, 206 |
| gather with its members exchanged (`sed` in the script, not a Lean mutant) | 35 of 35 | — |

Against the addendum:
- G1 (0 mismatched values on the compared vectors): held.
- G2 (every vector of the finite sets and of the gather compared): held, 624 and 35.
- G3: no criterion. The three non-finite sets were all equal up to NaN, but not bit for bit: on `a_inf` and `d_neg_inf`, every NaN result (136 and 214) had other bits than the NaN of the Lean model. This is an observation, which WGSL does not require (§ 15.7.2).
- Controls: every control was caught on every set, as required.
- Refuted prediction: the counts of `as-element` were predicted to equal the Lean model's per set. On `negative_b` the GPU differs on 208 vectors and the model on 206. On the two extra vectors `cur` is all zero. There the GPU left `-0` (`0x80000000`) in the interior cells, where the program and the model of the mutant leave `+0`. With `a` read from `cur`, the mutant computes `(c * sum) + (b * c) - (d * old)` with `c = 0` and `b = -0.2`: `(+0) + (-0) - (+0)` is `+0`. A compiler that factors this into `c * (sum + b)` would give `-0`. That this is what lavapipe does is a guess, not checked. The generated kernel does not read a parameter from `cur`, and its compared vectors kept the sign of zero.
- Departures from the addendum: none in what runs, the inputs or the criteria. The keys `uniform.agree.total.*` sum the counts of compared and other values, as `grab-all` sums every integer group.
- Measured times: copying the new run's record replaced the times of the earlier recorded run (section "Time of the two forms").

## Running

```sh
bash experiments/storage-lowering/check.sh
bash tests/gpu-conformance/run-storage.sh   # needs lavapipe; generates its inputs with lake; run.sh runs it
```

`check.sh` builds evident-std, the shared library and this package (every Lean process under a bound of 3 GiB of resident memory, `scripts/lean-mem.py`), searches for `native_decide`, checks the axioms of 35 theorems, generates the kernel, the kernel without the bounds check, the loop form in WGSL and Rust, the vectors and the manifest for the 8 × 8 grid, compares the loop forms with the code shown in the README of wave-grid (and a changed copy must differ), checks that the kernel has the bounds check and that the mutant differs from it only there, validates the three WGSL modules with naga and compiles the Rust with rustc (`scripts/check-generated.sh`), runs `generate compare` and `generate controls`, generates the entry points with a uniform binding, their mutants and vectors and checks them (naga, `uniform_reference.py` with a changed copy that must fail, `generate uniform-compare`), repeats naga (also on the entry point with a uniform binding) and the comparison for sides 3, 4, 5, 13 and 64 (13 has ids past the grid in both directions), and verifies the tested claims, with five copies of a wrong count that must fail (two of them for the GPU run of the uniform entry points, read from the committed record).

## Open questions

- The check of distinct own cells is by evaluation at every id (linear in the grid); a symbolic check (an affine index with a stride at least the count of the inner counter) would accept the same programs without enumerating them, and would also cover layouts that are not increasing in loop order.
- Scalar parameters in a uniform binding are added (section above), run on lavapipe only. A uniform buffer without the padding to 16 bytes is not run. WGSL lets an implementation ignore the sign of a zero (§ 15.7.2, recorded in `Evidentc/Target/Wgsl.lean`), so the compared vectors do not have one allowed result where a result is zero: the comparison requires the sign of zero that the program gives, which is stricter than WGSL. On this driver the generated kernels kept it on every compared vector; the `-0` of the as-element control above shows that lavapipe can change it, so a driver update could fail this run without a violation of WGSL. Section 4 of the addendum says that these vectors have one allowed result; that holds except for the sign of a zero, which the addendum overlooked (it is left unchanged). The compared filter looks at the inputs and the results, not at intermediate values; in the compared vectors none is subnormal. Workgroup sizes other than the fixed default, shared memory and tiling are outside the scope, as in the request.
- The GPU run is on lavapipe only, a CPU driver; other drivers and GPU hardware are not run (`gpu_values_other_platforms`).
