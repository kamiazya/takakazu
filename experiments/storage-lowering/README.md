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

The statements are those of the loop body, lowered by the evidentc lowering of the loop form (`Ir.FIStmt.toWgsl`) and printed with its expression printer; only the bindings, the entry point, the counters and the bounds check are new. The lowering is a sibling definition in this experiment; nothing in `Evidentc/` changes.

## Model

- `StorageLowering.Kernel` (`StorageLowering/Kernel.lean`): the AST of the entry point (bindings with their access mode, the length, the counters outer first, whether there is a bounds check, a straight-line body of `Wgsl.FIStmt`), its printer, and its semantics. `Kernel.invoke` runs one invocation on the contents of the buffers: with the bounds check, an id with a counter component at or above its count, or an unused component other than `0`, returns at once; otherwise the counters are bound to the components of the id (the innermost counter to `x`) and the body runs as a WGSL function body of the evidentc library does, over a binary32 interface, with an outcome for an access out of range. `Kernel.dispatch` runs the invocations of a list of ids one after the other, each to its end.
- `StorageLowering.toKernel?` (`StorageLowering/Lower.lean`): the checked lowering. It accepts a program whose body is a nest of one to three loops, each the only statement of the body around it, around a straight-line body with at least one store, that passes `F32IndexedProgram.checked` and the per-cell check `perCellChecked`:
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
| `toKernel?_dispatch` (`StorageLowering/Theorem.lean`) | whenever `toKernel? name p = .ok k`: for every binary32 interface `ops`, every outcome `o` of an access out of range, all arrays of the program's shape and every list `ids` whose ids in the grid are a permutation of the grid (`(ids.filter k.inGrid).Perm (gridIds k.counters)`: each id of the grid once, in any order, and any number of ids past it), `k.dispatch ops o arrs ids = p.runWith ops OobOf.trap arrs` (both `none` included) |
| `frame_stmts` (`StorageLowering/Frame.lean`) | a straight-line body that stores only at `e₀` and loads a stored array only at `e₀`, run with the same environments from two array states that agree at the cell `e₀` of the stored arrays and on every other array, fails on both or succeeds on both; the results agree at that cell and keep their own starting values everywhere else |
| `fold_frames`, `fold_eq` (`StorageLowering/Fold.lean`) | for invocations that frame at distinct own cells, a run of a list of distinct invocations leaves, at the own cell of each, what that invocation leaves when it runs alone on the initial arrays, and the initial arrays elsewhere; so two lists with the same members leave the same arrays |
| `foldlM_filter` (`StorageLowering/Fold.lean`) | invocations that leave the arrays unchanged can be dropped: if every element that fails a predicate maps the arrays to themselves, a run of a list equals the run of its filter by that predicate |
| `execFIStmts_nestBody` | a nest of loops is the run of its innermost body once per id of the grid, in the order of the loops |
| `checkFacts`, `toKernel_valid` (`StorageLowering/Theorem.lean`) | a program that passes `perCellChecked` has an own-cell index `e₀` with the facts that the proof uses (`CheckFacts`: `checked`, one to three counters each below `2^32`, stores and loads of stored arrays only at `e₀`, distinct own cells, stored arrays writable, no name `gid`); and with those facts its kernel is `Kernel.valid` (positive length, one to three counters, distinct names, stores only to `read_write` bindings) |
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
| `gpu_values` | tested | `experiments/gpu-conformance/run-storage.sh` (by hand, not in CI), record `records/storage.json` of 2026-12-05: on Mesa lavapipe 25.2.8 through wgpu 30.0.2, the per-cell kernel and the loop form of 8 × 8 and 64 × 64 grids both equal the Rust loop form on 4380 pairs of fields (0 mismatched values) and the Lean vectors; the kernel without the bounds check differs on 204 of 208 vector pairs; a changed coefficient is caught |
| `gpu_values_other_platforms` | unknown | other drivers and GPU hardware are not tested |

Claims of status `tested` hold for the shipped parameters; `generate --n N manifest` gives `unknown` for them otherwise. `check.sh` verifies the tested claims of the manifest against what it observes and against the committed GPU record (`scripts/tested-claims.py`, rules in `tested-claims.txt`).

## Time of the two forms

`run-storage.sh` prints the time of one step of each form (`STEPS` dispatches in one submission, after a warm-up, wall time divided by `STEPS`). It does not record it, since it varies between runs. Three runs on 2026-12-05 on lavapipe (llvmpipe, x86_64 host), with 20, 50 and 20 steps: 8 × 8, 0.09 to 0.13 ms per step for either form; 64 × 64, 0.10 to 0.29 ms per step for the per-cell kernel and 0.42 to 0.45 ms for the loop form. These are a few observations on a CPU driver, with a spread between runs as large as the difference at 8 × 8; they say nothing about GPU hardware.

## Running

```sh
bash experiments/storage-lowering/check.sh
bash experiments/gpu-conformance/run-storage.sh   # opt-in, needs lavapipe; after check.sh
```

`check.sh` builds evident-std, the shared library and this package (every Lean process under 4 GiB of virtual memory), searches for `native_decide`, checks the axioms of 19 theorems, generates the kernel, the kernel without the bounds check, the loop form in WGSL and Rust, the vectors and the manifest for the 8 × 8 grid, compares the loop forms with the code shown in the README of wave-grid (and a changed copy must differ), checks that the kernel has the bounds check and that the mutant differs from it only there, validates the three WGSL modules with naga and compiles the Rust with rustc (`scripts/check-generated.sh`), runs `generate compare` and `generate controls`, repeats naga and the comparison for sides 3, 4, 5, 13 and 64 (13 has ids past the grid in both directions; 64 also gives the inputs of `run-storage.sh`), and verifies the tested claims, with a copy of a wrong count that must fail.

## Open questions

- The check of distinct own cells is by evaluation at every id (linear in the grid); a symbolic check (an affine index with a stride at least the count of the inner counter) would accept the same programs without enumerating them, and would also cover layouts that are not increasing in loop order.
- Scalar parameters (a uniform binding), workgroup sizes other than the fixed default, shared memory and tiling are outside the scope, as in the request.
- The GPU run is by hand; wiring it into the `gpu-conformance` workflow is a change of the workflow, not made here.
