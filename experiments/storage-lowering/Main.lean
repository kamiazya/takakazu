import StorageLowering
import Evidentc

/-!
Generator. The wave step (`StorageLowering.Wave.program P`, a copy of the loop program of
`experiments/wave-grid`) in two forms, from
the same program: the loop form, printed from the ASTs of the checked lowerings of the
evidentc library (`Evidentc.Ir.F32IndexedProgram.toRust?`, `toWgsl?`), and the per-cell form,
a WGSL compute entry point over storage buffers printed from the kernel of the checked
lowering of `Evidentc.Ir.Storage` (`Evidentc.Ir.Storage.toKernel?`). `P` is `defaultParams`
(8 × 8 cells) unless `--n` changes the side.

Usage:

```
generate [--n N] [--count C]
  (kernel | kernel-no-bounds | loop-wesl | rust | vectors | compare | controls | manifest |
   uniform-kernel | uniform-gather | uniform-mutant NAME | uniform-vectors | uniform-gather-vectors |
   uniform-compare)
```

* `kernel`: the per-cell entry point; `kernel-no-bounds`: the same without the bounds check
  (a negative control);
* `loop-wesl`, `rust`: the loop form, as WGSL and as Rust;
* `vectors`: a line `params n`, then one line per pair of fields: the `n²` cells of `cur`, of
  `prev` and of `prev` after the loop program in the IR's semantics
  (`F32IndexedProgram.run`), as decimal `f32` bit patterns; 8 edge cases and `C` pairs of
  values in `[-1, 1)` (default 200);
* `compare`: the per-cell kernel evaluated in Lean (`Kernel.dispatch`, binary32 with
  round-to-nearest-even, over the ids of whole workgroups of `8 × 8`) against the loop
  program, on the pairs of `vectors`; and the kernel without the bounds check, with an access
  out of range reading `0` and dropping a write;
* `controls`: the three programs that write a neighbouring cell, read the written array at a
  shifted cell, or write one cell from several invocations; each must pass the check of the
  loop form and be refused by the per-cell lowering;
* `manifest`: the claims.

With scalar parameters in a uniform binding (`Evidentc.Ir.Storage.Uniform`, pre-registered in
`PREREGISTRATION.md`):

* `uniform-kernel`: the per-cell entry point of the wave step with the coefficients `a`, `b`,
  `d` as `f32` parameters (`StorageLowering.Wave.uWave`), read from a uniform binding;
  `uniform-gather`: the same for the gather with `s: f32` and `k: u32` (`Wave.Gather.program`);
* `uniform-mutant NAME`: a negative control, `swap-fields` (the struct lists `b` before `a`),
  `same-field` (`let b = params.a;`), `u32-as-f32` (the gather's `k` declared `f32`) or
  `as-element` (`a` read as `cur` at the stored index, added after the pre-registration);
* `uniform-vectors`: a header line, then one line per vector: the name of the set of
  coefficients, `a`, `b`, `d`, the cells of `cur`, of `prev` and of `prev` after the program
  (`UProgram.run`), as decimal bit patterns; 6 sets, each with the pairs of `vectors`;
  `uniform-gather-vectors`: a header line, then `s`, `k`, the 16 cells of `src`, of `dst` and of
  `dst` after the program;
* `uniform-compare`: the two kernels evaluated in Lean (`UKernel.dispatch`) against the
  programs on those vectors, and the mutants.

Exit code 2 on a usage error or parameters outside the model (`3 ≤ n ≤ 64`), 1 when a check
of `compare` or `controls` fails or a lowering refuses the program.
-/

open StorageLowering StorageLowering.Wave Evidentc Evidentc.Ir.Storage

-- Evidence names below must exist; the build fails if a theorem is renamed or removed.
example := @toKernel?_dispatch
example := @fold_eq
example := @frame_stmts
example := @execFIStmts_nestBody
example := @kernel_runWith
example := @default_kernel_runWith
example := @default_perCell
example := @default_dispatchIds
example := @writesNeighbour_refused
example := @readsShifted_refused
example := @sharedCell_refused
example := @noBounds_caught
example := @toUKernel?_dispatch
example := @toUKernel_valid
example := @eval_append
example := @uWave_runWith
example := @default_uWave_lowers
example := @default_uWave_runWith
example := @Gather.lowers
example := @Gather.kernel_runWith
example := @ownReadsParam_refused
example := @paramNamedUniform_refused
example := @u32AsF32_none

/-- The parameters for which check.sh runs the tests. -/
def testedParams : List Params := [defaultParams]

/-- The bits of the `f32` value `(m - 2^23) / 2^23`, in `[-1, 1)`, for `m < 2^24`: exact. -/
def unitValue (m : Nat) : BitVec 32 :=
  if m < 2 ^ 23 then Binary32.ofRat true ((2 ^ 23 - m) * 2 ^ 126) 1
  else Binary32.ofRat false ((m - 2 ^ 23) * 2 ^ 126) 1

def one : BitVec 32 := 0x3F800000
def minusOne : BitVec 32 := 0xBF800000

/-- The pairs `(cur, prev)` of the vectors: edge cases, then `count` pairs of fields of
values in `[-1, 1)` from a xorshift32 sequence (the inputs of `experiments/wave-grid`). -/
def vectorStates (P : Params) (count : Nat) : List (List (BitVec 32) × List (BitVec 32)) :=
  let N := P.n * P.n
  let zero := List.replicate N (0 : BitVec 32)
  let spike := (List.range N).map fun k => if k = (P.n / 2) * P.n + P.n / 2 then one else 0
  let checker := (List.range N).map fun k => if (k / P.n + k % P.n) % 2 = 0 then one else minusOne
  let ones := List.replicate N one
  let edges := [(zero, zero), (spike, zero), (spike, spike), (zero, spike), (checker, checker),
    (checker, zero), (ones, ones), (ones, zero)]
  let next32 (x : BitVec 32) : BitVec 32 :=
    let x := x ^^^ (x <<< 13); let x := x ^^^ (x >>> 17); x ^^^ (x <<< 5)
  let rec words : Nat → BitVec 32 → List (BitVec 32) × BitVec 32
    | 0, x => ([], x)
    | k + 1, x => let y := next32 x; let (ws, z) := words k y; (unitValue (y.toNat / 2 ^ 8) :: ws, z)
  let rec go : Nat → BitVec 32 → List (List (BitVec 32) × List (BitVec 32))
    | 0, _ => []
    | k + 1, x =>
      let (u, y) := words N x
      let (v, z) := words N y
      (u, v) :: go k z
  edges ++ go count 0x2545F491

/-! ## Scalar parameters in a uniform binding -/

def dec (m e : Nat) : BitVec 32 := Binary32.rne.ofDecimal m e

/-- `-x`: the sign bit flipped. -/
def neg (x : BitVec 32) : BitVec 32 := x ^^^ 0x80000000

/-- The coefficients `(name, a, b, d)` of the vectors, the sets of `experiments/scalar-params`:
the coefficients of the program without parameters (`0.2`, `0.8`, `0.6`), an undamped step, a
negative `b`, and three sets with a non-finite coefficient: `a = +∞`, `b` a quiet NaN,
`d = -∞`. -/
def uniformSets : List (String × BitVec 32 × BitVec 32 × BitVec 32) :=
  [("default", dec 2 1, dec 8 1, dec 6 1),
   ("undamped", dec 1 1, dec 16 1, dec 1 0),
   ("negative_b", dec 45 2, neg (dec 2 1), dec 3 1),
   ("a_inf", 0x7F800000, dec 8 1, dec 6 1),
   ("b_nan", dec 2 1, 0x7FC00000, dec 6 1),
   ("d_neg_inf", dec 2 1, dec 8 1, 0xFF800000)]

/-- The number of sets with a non-finite coefficient (the last ones of `uniformSets`). -/
def uniformNonFinite : Nat := 3

#guard (uniformSets.drop (uniformSets.length - uniformNonFinite)).all fun (_, a, b, d) =>
  !(Binary32.isFinite a && Binary32.isFinite b && Binary32.isFinite d)
#guard (uniformSets.take (uniformSets.length - uniformNonFinite)).all fun (_, a, b, d) =>
  Binary32.isFinite a && Binary32.isFinite b && Binary32.isFinite d
-- The two coefficients that `swap-fields` exchanges differ in every set.
#guard uniformSets.all fun (_, a, b, _) => a != b

/-- The wave vectors: per set, its arguments and the pairs of `vectorStates`. -/
def uniformVectors (P : Params) (count : Nat) :
    List (String × List (BitVec 32 ⊕ BitVec 32) × List (BitVec 32) × List (BitVec 32)) :=
  uniformSets.flatMap fun (name, a, b, d) =>
    (vectorStates P count).map fun (u, v) => (name, [.inr a, .inr b, .inr d], u, v)

/-- The values `(s, k)` of the gather vectors, those of `experiments/scalar-params`: offsets
below, at and above the clamp; for `2^24 + 1` and `2^32 - 1`, `f32(k)` is rounded. -/
def gatherSets : List (BitVec 32 × BitVec 32) :=
  [(dec 15 1, 0), (dec 15 1, 3), (neg (dec 25 2), 7), (dec 2 0, 8), (dec 5 1, 1000),
   (dec 1 0, 16777217), (dec 3 0, 0xFFFFFFFF)]

/-- The sources of the gather: `0, 1, …, 15`, and four fields of 16 values in `[-1, 1)`. -/
def gatherSources : List (List (BitVec 32)) :=
  ((List.range Gather.len).map fun n => dec n 0) ::
    ((vectorStates ⟨4⟩ 2).drop 8).flatMap fun (u, v) => [u, v]

/-- The destination before the run: `-1` in every cell, so the cells that the program does not
write are seen. -/
def gatherDst : List (BitVec 32) := List.replicate Gather.len minusOne

def gatherVectors : List (BitVec 32 × BitVec 32 × List (BitVec 32)) :=
  gatherSets.flatMap fun (s, k) => gatherSources.map fun src => (s, k, src)

/-- Same bits, or both NaN. -/
def sameValue (x y : BitVec 32) : Bool := x == y || (Binary32.isNaN x && Binary32.isNaN y)

def sameArrays : Option (List (List (BitVec 32))) → Option (List (List (BitVec 32))) → Bool
  | some a, some b => a.length == b.length && (a.zip b).all fun (u, v) =>
      u.length == v.length && (u.zip v).all fun (x, y) => sameValue x y
  | none, none => true
  | _, _ => false

/-- Per set of coefficients: its name, and the numbers of its wave vectors on which the mutants
swap-fields and same-field (in the model) leave other arrays than the program, NaN compared as
NaN. -/
def uniformMutantCounts (P : Params) (count : Nat) : List (String × Nat × Nat) :=
  let k := uWaveKernel P
  let ids := dispatchIds P
  uniformSets.map fun (name, a, b, d) =>
    let args : List (BitVec 32 ⊕ BitVec 32) := [.inr a, .inr b, .inr d]
    let rows := (vectorStates P count).map fun (u, v) =>
      let prog := (uWave P).run args [u, v]
      (!sameArrays ((swapFields P).dispatch Binary32.rne OobOf.trap args [u, v] ids) prog,
       !sameArrays (k.dispatch Binary32.rne OobOf.trap (sameFieldArgs args) [u, v] ids) prog)
    (name, (rows.filter (·.1)).length, (rows.filter (·.2)).length)

/-- Per set of coefficients: its name, and the number of its wave vectors on which the mutant
as-element (`a` read as the element of `cur` at the stored index) leaves other arrays than the
program, NaN compared as NaN. -/
def asElementCounts (P : Params) (count : Nat) : List (String × Nat) :=
  let ids := dispatchIds P
  uniformSets.map fun (name, a, b, d) =>
    let args : List (BitVec 32 ⊕ BitVec 32) := [.inr a, .inr b, .inr d]
    (name, ((vectorStates P count).filter fun (u, v) =>
      !sameArrays ((asElementKernel P).dispatch Binary32.rne OobOf.trap args [u, v] ids)
        ((uWave P).run args [u, v])).length)

/-- The text `name count, …` of the counts of one mutant. -/
def perSetText (l : List (String × Nat × Nat)) (pick : Nat × Nat → Nat) : String :=
  ", ".intercalate (l.map fun (n, c) => s!"{n} {pick c}")

def uniformClaims (P : Params) (count : Nat) : List Claim :=
  let tested := testedParams.contains P
  let testedOr (c : Claim) : Claim :=
    if tested then c else
      ⟨c.id, .unknown, "none: check.sh tests other parameters (defaultParams)", "not tested for these parameters"⟩
  let waveCount := (uniformVectors P count).length
  let mc := uniformMutantCounts P count
  let ac := asElementCounts P count
  [
  ⟨"uniform_per_cell_matches_program", .proven, "Evidentc.Ir.Storage.toUKernel?_dispatch (with Evidentc.Ir.Storage.toUKernel_valid, Evidentc.Ir.Storage.eval_append and the lemmas of per_cell_matches_loop)",
    "for every f32 indexed program with f32 and u32 scalar parameters (Evidentc.Ir.Storage.UProgram) that the checked lowering toUKernel? accepts, every binary32 interface, every behavior of an access out of range, all parameter values and all arrays of the program's shape: the per-cell entry point with the parameter values in its uniform binding (UKernel.dispatch: the members of the struct bound once, then the invocations, the ids in the grid a permutation of the grid, in any order, together with any number of ids past it) leaves the arrays that the program leaves with those values (UProgram.runWith with OobOf.trap), both none included. The check is the per-cell check of per_cell_matches_loop with the check of a program with parameters in place of F32IndexedProgram.checked; it also refuses a program without parameters, a name params, Params or gid, and an own cell that reads a parameter (the cells of the grid are computed without parameter values)"⟩,
  ⟨"uniform_wave_and_gather", .proven, "StorageLowering.Wave.uWave_runWith, StorageLowering.Wave.default_uWave_runWith, StorageLowering.Wave.default_uWave_lowers, StorageLowering.Wave.Gather.kernel_runWith, StorageLowering.Wave.Gather.lowers (decide)",
    "the wave step with the coefficients a, b, d as f32 parameters and the gather dst[i] = (src[min(k, 7) + i] * s) + f32(k) with s: f32 and k: u32 pass the check (decided), and their kernels, with the parameter values in the uniform binding, leave the arrays of the programs with those values, for every binary32 interface, every behavior out of range and all values; for the shipped wave grid on the dispatch of one workgroup of 8 × 8, for the gather on one workgroup of 64 (8 ids in the grid). What the two programs compute is tested (uniform_reference_matches_python), not proven"⟩,
  ⟨"uniform_check_refuses", .proven, "StorageLowering.Wave.ownReadsParam_refused, StorageLowering.Wave.paramNamedUniform_refused (decide); StorageLowering.Wave.u32AsF32_none",
    "the check refuses a gather whose own cell i + min(k, 7) reads the parameter k (the program passes the check of programs with parameters and its stores and loads stay at the own cell, so it is refused for the cells of the grid only), and a wave step whose parameter a is named params, the name of the uniform variable; a kernel whose struct declares the u32 parameter k as f32 has no value in the model for every pair of arguments of the program's types"⟩,
  ⟨"uniform_same_as_scalar_params", .assumed, "none: Evidentc.Ir.Storage.UProgram.runWith is written to be the definition of Evidentc.Ir.ParamProgram.runWith (moved from experiments/scalar-params); it repeats it because both were written as experiments, which cannot require one another. Read from the two sources, not proven: both definitions call the same functions of the evidentc library, Evidentc.Ir.bindParams to bind the parameters and Evidentc.Ir.execFIStmts (the statement semantics that F32IndexedProgram.runWith runs) from those environments, under the same condition (distinct parameter names, one array of len values per array)",
    "a program with parameters here means what it means in experiments/scalar-params, whose Rust and WGSL lowerings print the parameters as function parameters; the two definitions are not proven equal, and the check here omits scalar-params' rule that every parameter is read"⟩,
  ⟨"uniform_layout_faithful", .assumed, "WGSL specification (as for wgsl_semantics_faithful): the memory layout of structures (§ 14.4.1 Alignment and Size: f32 and u32 have alignment and size 4; § 14.4.2 Structure Member Layout: members in order at the lowest offset that meets their alignment) and § 14.4.5 Address Space Layout Constraints (in the uniform address space a structure is aligned to 16, which constrains a structure used as a member or an array element, not scalar members); section numbers from the table of contents of the CRD of 28 November 2026, text from the editors' source, summarized, not quoted verbatim; WebGPU buffer bindings (minBindingSize)",
    "the host writes parameter i, the bits of its f32 or u32 value, as a 32-bit little-endian word at byte offset 4 i of the uniform buffer, which is the offset of the i-th member of a struct whose members are all f32 or u32 (alignment and size 4 each); the buffer does not change during the dispatch; let p = params.p; binds the member's value, immutably (UKernel.dispatch binds the members with Evidentc.Wgsl.bindParams, as function parameters). Whether the buffer must be padded to a multiple of 16 bytes is not established: the sources read state no rule that rounds the size of such a struct to 16. A NaN or an infinity read from the buffer is under the finite math assumption of § 15.7.2, which lets an implementation give an indeterminate value"⟩,
  testedOr ⟨"uniform_kernel_validates", .tested, "check.sh, through scripts/check-generated.sh wgsl: naga --input-kind wgsl (naga-cli 30.0.2) on `generate uniform-kernel` for sides 8, 3, 4, 5, 13 and 64, `generate uniform-gather` and the mutants swap-fields, same-field and as-element; naga directly on the mutant u32-as-f32",
    "the entry points with the uniform binding, and the mutants that exchange two members of the struct, read one member twice or read a parameter from cur, parse and validate as WGSL modules with the naga version used (naga does not catch those three mutants); naga rejects the gather whose k is declared f32"⟩,
  testedOr ⟨"uniform_lean_kernel_matches_program", .tested, "`generate uniform-compare` (compiled Lean) in check.sh",
    s!"the two kernels evaluated in Lean (UKernel.dispatch, binary32 with round-to-nearest-even) equal the programs (UProgram.run) bit for bit on all {waveCount} wave vectors (6 sets of coefficients, 3 of them with a non-finite coefficient, each on the pairs of `generate vectors`) and all {gatherVectors.length} gather vectors (7 values of k from 0 to 2^32 - 1); a check of the compiled generator, which the theorems already cover"⟩,
  testedOr ⟨"uniform_reference_matches_python", .tested, "uniform_reference.py in check.sh, on `generate uniform-vectors` and `generate uniform-gather-vectors`",
    s!"the results of the programs equal a Python implementation of the two formulas, written from PREREGISTRATION.md, each operation rounded once to binary32 with round-to-nearest-even, NaN compared as NaN, on all {waveCount + gatherVectors.length} vectors of `generate uniform-vectors` and `generate uniform-gather-vectors`; a copy with one result changed fails"⟩,
  testedOr ⟨"uniform_negative_controls", .tested, "`generate uniform-compare` in check.sh",
    s!"in the model, NaN compared as NaN: the kernel whose struct lists b before a (swap-fields) differs from the program on {(mc.map (·.2.1)).sum} of the {waveCount} wave vectors, per set {perSetText mc (·.1)}; the kernel run with the value of a for b (same-field, the meaning of the text mutant let b = params.a;) on {(mc.map (·.2.2)).sum}, per set {perSetText mc (·.2)}. Both are caught on every set whose coefficients are all finite. They are not caught where a non-finite coefficient makes every interior result a NaN or an infinity whatever a and b are: swap-fields with b a NaN (the swapped a is then a NaN) and with d = -∞, same-field with d = -∞; PREREGISTRATION.md predicted a difference on every set, which this refutes for those sets. The gather kernel with k declared f32 has no value on {gatherVectors.length} of {gatherVectors.length} gather vectors"⟩,
  testedOr ⟨"uniform_as_element_control", .tested, "`generate uniform-compare` in check.sh; added after PREREGISTRATION.md, not pre-registered",
    s!"in the model, NaN compared as NaN: the wave kernel whose parameter a is read as the element of cur at the stored index (as-element: the member renamed _a and let a = cur[...]; before the store, the mutant as_element of experiments/scalar-params; the check accepts it, a #guard) differs from the program on {(ac.map (·.2)).sum} of the {waveCount} wave vectors, per set {", ".intercalate (ac.map fun (n, c) => s!"{n} {c}")}. It is caught on every set whose coefficients are all finite. It is not caught where b is a NaN or d = -∞, which make every interior result a NaN or an infinity whatever a is. naga validates its text and does not catch it"⟩,
  testedOr ⟨"uniform_gpu_values", .tested, "tests/gpu-conformance/run-storage.sh (src/bin/storage_uniform.rs), pre-registered in PREREGISTRATION-uniform-gpu.md; tests/gpu-conformance/run.sh runs it, so the gpu-conformance workflow runs it (lavapipe on ubuntu-26.04) and fails unless the run observes what the record holds, its date and the keys measured. apart; recorded in tests/gpu-conformance/records/storage.json (run of 2026-12-06): the entry points of `generate uniform-kernel` (8 × 8 cells) and `generate uniform-gather`, unedited, on Mesa lavapipe (mesa-vulkan-drivers 26.2.4-1ubuntu1~26.04.1, adapter \"llvmpipe (LLVM 22.1.2, 256 bits)\", a CPU Vulkan driver) through wgpu 30.0.2, host compiled by rustc 1.97.1 (release profile) on x86_64 Linux; parameter i written as a 32-bit little-endian word at byte offset 4 i of a uniform buffer padded with zero words to 16 bytes, one workgroup per vector (8 × 8 for the wave step, 64 for the gather), every cell of the written array compared with the result of the program in `generate uniform-vectors` and `generate uniform-gather-vectors`",
    "bitwise on the compared vectors, those whose f32 values (the coefficients or s, the input cells and the cells of the program's result) are all zero or normal: the wave sets default, undamped and negative_b had 208, 208 and 208 of 208 vectors compared, with 0, 0 and 0 mismatched values, and the gather 35 of 35, with 0 mismatched values. The vectors of the sets with a non-finite coefficient (a_inf, b_nan, d_neg_inf), under the finite math assumption of WGSL § 15.7.2, are not compared: 208, 208 and 208 of 208 left arrays equal to the program's under bit equality up to NaN (scripts/f32_results.rs), with 136, 7488 and 214 NaN results, of which 136, 0 and 214 had other bits than the program's, so plain bit equality did not hold on a_inf and d_neg_inf; an observation that nothing in WGSL requires. Negative controls on the same driver, each making the host exit with 1: swap-fields differed on 206, 206 and 206 compared vectors of the sets default, undamped and negative_b, same-field on 206, 206 and 206, as-element on 206, 206 and 208, and the gather with its two members exchanged on 35 of 35. WGSL § 15.7.2 also lets an implementation ignore the sign of a zero, so the sign of the zero results of the compared vectors is observed on this driver, not required by WGSL. Says nothing about other inputs, drivers or GPU hardware (gpu_values_other_platforms); a buffer without padding was not run, and the layout stays assumed (uniform_layout_faithful)"⟩
  ]

def claims (P : Params) (count : Nat) : List Claim :=
  let tested := testedParams.contains P
  let testedOr (c : Claim) : Claim :=
    if tested then c else
      ⟨c.id, .unknown, "none: check.sh tests other parameters (defaultParams)", "not tested for these parameters"⟩
  let w := (P.n - 2 + 7) / 8 * 8
  let states := vectorStates P count
  let mutant := (states.filter fun (u, v) =>
    (noBounds P).dispatch Binary32.rne zeroSkip [u, v] (dispatchIds P) != (program P).run [u, v]).length
  [
  ⟨"per_cell_matches_loop", .proven, "Evidentc.Ir.Storage.toKernel?_dispatch (with Evidentc.Ir.Storage.frame_stmts, Evidentc.Ir.Storage.fold_eq, Evidentc.Ir.Storage.execFIStmts_nestBody)",
    "for every f32 indexed program that the checked lowering toKernel? accepts, every binary32 interface, every behavior of an access out of range and all arrays of the program's shape: running the entry point once for every id of the grid, in any order, together with any number of ids past the grid (Kernel.dispatch over a list whose ids in the grid are a permutation of the grid), leaves the arrays that the loop program leaves (F32IndexedProgram.runWith with OobOf.trap), both none included. The hypotheses that no two invocations write the same cell and that no invocation reads a cell another one writes are decided by the generator (perCellChecked: every store at the index e0 of the first store, every load from a stored array at e0, and the cells of e0 over the grid strictly increasing in the order of the loops), which refuses a program that fails them"⟩,
  ⟨"wave_kernel_matches_loop", .proven, "StorageLowering.Wave.kernel_runWith, StorageLowering.Wave.default_kernel_runWith",
    s!"for every parameters whose lowering succeeds, every binary32 interface, every behavior out of range and all fields cur and prev of n² values, running the per-cell kernel of the wave step once for every id leaves the arrays that the loop program of the wave step leaves (F32IndexedProgram.runWith with OobOf.trap); for the shipped parameters also on the dispatch of one workgroup of 8 × 8 ids, 36 in the grid and 28 past it. That the loop program computes the five-point step is not proven in this experiment: the program is a copy of the one of experiments/wave-grid, where it is proven (claim same_loop_as_wave_grid for the copy)"⟩,
  ⟨"per_cell_check_decided", .proven, "StorageLowering.Wave.default_perCell, StorageLowering.Wave.default_entryNameOk, StorageLowering.Wave.default_dispatchIds (decide)",
    "the wave program of the shipped parameters passes the per-cell check, and the dispatch of one workgroup of 8 × 8 holds each id of the grid once: decided by the kernel, so the theorems apply to the shipped kernel without trusting the compiled generator"⟩,
  ⟨"negative_controls_refused", .proven, "StorageLowering.Wave.writesNeighbour_refused, StorageLowering.Wave.readsShifted_refused, StorageLowering.Wave.sharedCell_refused (decide)",
    "three programs that pass the check of the loop form are refused by the per-cell check: one whose body also writes the neighbouring cell k + 1, one that reads prev, which it writes, at the shifted cell k + n, and one whose own cell n + 1 + i is the same for every j"⟩,
  ⟨"bounds_check_needed", .proven, "StorageLowering.Wave.noBounds_caught",
    "the kernel without the bounds check is caught: on a dispatch that starts with the id (7, 7, 0) past the grid and then holds every id of the grid once, it leaves no arrays for every input and every binary32 interface when an access out of range has no value (it reads cur[72]), while the kernel with the check leaves the arrays of the loop program (that the loop program leaves arrays at all, rather than none, is tested by generate compare on the vectors, not proven). With out-of-range reads giving 0 and writes dropped (another outcome that WGSL allows) the mutant leaves other arrays than the loop program on one evaluated input (a #guard, not a theorem) and on the vectors (claim lean_kernel_matches_loop)"⟩,
  ⟨"invocations_modelled_sequential", .assumed, "WGSL specification (W3C Candidate Recommendation Draft, 28 November 2026, https://www.w3.org/TR/2026/CRD-WGSL-20261128/): the memory model and the built-in global_invocation_id (section numbers not checked here), § 6.5.7 Out-of-Bounds Access",
    "the result of a dispatch is that of running the invocations one after the other, each to its end, in some order (Kernel.dispatch). The accepted programs have no data race: every invocation writes only its own cell of the stored arrays and reads a stored array only there, and the own cells of distinct ids differ (proven from the check, Evidentc.Ir.Storage.frame_stmts); that a WGSL implementation then behaves as some such order is assumed. The theorem holds for every order. The host is assumed to bind each array to its own buffer of exactly len values (WebGPU rejects aliasing writable storage bindings) and to dispatch workgroups that cover the grid (hypothesis hids; ids past the grid are allowed); every invocation and the loop form are assumed to compute with the same binary32 interface (no per-shader contraction into fused multiply-add)"⟩,
  ⟨"wgsl_semantics_faithful", .assumed, "WGSL specification (as above): var declarations in the storage address space with their access modes, the resource interface of an entry point, the if and return statements (section numbers not checked here), § 8.5.3 Array Access Expression, § 7.2.3 let Declarations, § 9.2.1 Simple Assignment, § 15.7.4 Floating Point Accuracy",
    "Kernel.invoke agrees with WGSL on the emitted subset, over some binary32 interface: storage bindings var<storage, read> and var<storage, read_write> of array<f32, N>, the counters as let declarations of components of global_invocation_id, the bounds check if (...) { return; }, let declarations of elements read as a[e], assignments a[e] = v, u32 + and * modulo 2^32 and f32 +, -, *. Which binary32 interface an implementation provides is not fixed by WGSL (rounding up or down, subnormals flushed), and the interface is taken up to the bits of NaN results: a NaN result is any NaN, its sign and payload unspecified (Evidentc.Binary32, section NaN results), and under the Finite Math Assumption (§ 15.7.2) an overflow, an infinity or a NaN at run time may give an indeterminate value instead; see the claim gpu_values"⟩,
  ⟨"wgsl_printer_faithful", .assumed, "none: Evidentc.Ir.Storage.Kernel.print is not proven to print text that parses back to the same AST",
    "the printed entry point is the kernel that the proofs are about; check.sh only checks that naga parses and validates it and that it contains the bounds check"⟩,
  testedOr ⟨"kernel_validates", .tested, "check.sh, through scripts/check-generated.sh wgsl: naga --input-kind wgsl (naga-cli 30.0.2) on `generate kernel`, `generate kernel-no-bounds` and `generate loop-wesl`",
    "the emitted entry point, the mutant without the bounds check and the loop form parse and validate as WGSL modules with the naga version used: naga does not catch the missing bounds check"⟩,
  testedOr ⟨"lean_kernel_matches_loop", .tested, "`generate compare` (compiled Lean) in check.sh",
    s!"the per-cell kernel evaluated in Lean (Kernel.dispatch over the {w * w} ids of whole workgroups of 8 × 8, binary32 with round-to-nearest-even) equals the loop program (F32IndexedProgram.run) bit for bit on the {states.length} pairs of fields of `generate vectors`; a check of the compiled generator, which the theorem already covers. The kernel without the bounds check, with an out-of-range read giving 0 and a write dropped, differs from the loop program on {mutant} of them"⟩,
  testedOr ⟨"same_loop_as_wave_grid", .tested, "same_as_wave_grid.py in check.sh, against the code blocks that the README of experiments/wave-grid shows for `generate rust` and `generate wesl` there",
    "the wave program here is a copy of the loop program of experiments/wave-grid (which requires mathlib, so this package does not import it): for the shipped 8 × 8 grid, the 13 lines of `generate rust` and the 13 lines of `generate loop-wesl` (without the generator's header comment) equal the code that README shows, line for line, and copies with the coefficient 0.2 changed to 0.21 differ. This compares printed text for one grid side, not the two Lean programs; that README is assumed to show what wave-grid prints, and what the step computes (the five-point formula) is proven there, not here"⟩,
  testedOr ⟨"gpu_values", .tested, "tests/gpu-conformance/run-storage.sh, which tests/gpu-conformance/run.sh runs, so the gpu-conformance workflow runs it (lavapipe on ubuntu-26.04) and fails unless the run observes what the record holds, its date and the keys measured. (times and machine) apart; recorded in tests/gpu-conformance/records/storage.json (run of 2026-12-06): the per-cell kernel and the loop form of `generate kernel` and `generate loop-wesl` for 8 × 8 and 64 × 64 cells on Mesa lavapipe (mesa-vulkan-drivers 26.2.4-1ubuntu1~26.04.1, adapter \"llvmpipe (LLVM 22.1.2, 256 bits)\", a CPU Vulkan driver) through wgpu 30.0.2, against the Rust loop form of `generate rust` compiled by rustc 1.97.1 (release profile) on x86_64 Linux",
    "bitwise: on 4380 pairs of fields (the 208 pairs of `generate vectors` and 4096 pairs of values in [-1, 1) of 8 × 8 cells, 12 and 64 such pairs of 64 × 64 cells), the per-cell kernel left 0 mismatched values and the loop form 0 against the Rust loop form, and 0 against prev after the Lean loop program on the vectors (compared under bit equality up to NaN, scripts/f32_results.rs; 0 results were NaN, so this is plain bit equality); the kernel without the bounds check differed from the CPU on 204 of the 208 vector pairs of 8 × 8 cells, and a kernel with the coefficient 0.2 changed to 0.21 was caught. Bitwise agreement is not implied by the WGSL specification (see wgsl_semantics_faithful); says nothing about other inputs, drivers or GPU hardware. The time of one step of each form is in the record as measured information (keys measured.), which the comparison of records ignores, so it is not tested"⟩,
  ⟨"gpu_values_other_platforms", .unknown, "none",
    "the values the two forms compute on other drivers or on GPU hardware are not tested"⟩
  ] ++ uniformClaims P count

def kernelText (P : Params) (k : Kernel) (note : String) : String :=
  "// One explicit step of the damped 2-D wave equation on a grid of " ++ toString P.n ++ " x " ++
  toString P.n ++ " f32 cells,\n// stored row by row, one interior cell per invocation. Generated by takakazu; do not edit.\n" ++
  note ++
  "// The step replaces the previous field in prev by the next one, from the current field in cur;\n" ++
  "// the border cells are not written. Lean theorem StorageLowering.Wave.kernel_runWith: running\n" ++
  "// this entry point once for every id of the grid, in any order, leaves the arrays of the loop form.\n" ++
  k.print ++ "\n"

def wordsText (ws : List (BitVec 32)) : String := " ".intercalate (ws.map (toString ·.toNat))

structure Options where
  n : Nat := defaultParams.n
  count : Nat := 200

partial def parseOptions (o : Options) : List String → Except String (Options × List String)
  | "--n" :: v :: rest => do parseOptions { o with n := ← nat v } rest
  | "--count" :: v :: rest => do parseOptions { o with count := ← nat v } rest
  | args => pure (o, args)
where
  nat (v : String) : Except String Nat :=
    match v.toNat? with
    | some k => pure k
    | none => throw s!"not a natural number: {v}"

def usage : String :=
  "usage: generate [--n N] [--count C] " ++
  "(kernel | kernel-no-bounds | loop-wesl | rust | vectors | compare | controls | manifest | " ++
  "uniform-kernel | uniform-gather | uniform-mutant NAME | uniform-vectors | uniform-gather-vectors | " ++
  "uniform-compare)"

/-- `controls`: each program passes the check of the loop form and is refused per cell. -/
def runControls (P : Params) : IO UInt32 := do
  let mut failed := false
  for (name, prog) in [("writes the neighbouring cell k + 1", writesNeighbour P),
      ("reads prev at the shifted cell k + n", readsShifted P),
      ("writes the cell n + 1 + i from every j", sharedCell P)] do
    let loopOk := (prog.toWgsl? entryName).toBool
    match toKernel? entryName prog with
    | .ok _ =>
      IO.println s!"control {name}: loop form lowered {loopOk}, per-cell lowering ACCEPTED"
      failed := true
    | .error e =>
      IO.println s!"control {name}: loop form lowered {loopOk}, per-cell lowering refused ({e.length} characters of reason)"
      failed := failed || !loopOk
  if failed then
    IO.println "FAILED: a control was not refused, or its loop form was not lowered"
    return 1
  IO.println "all 3 controls refused by the per-cell lowering and lowered in the loop form"
  return 0

/-- `compare`: the kernel in Lean against the loop program on the vectors. -/
def runCompare (P : Params) (count : Nat) : IO UInt32 := do
  let prog := program P
  let k := kernel P
  let ids := dispatchIds P
  let states := vectorStates P count
  let mut same := 0
  let mut mutantDiffers := 0
  for (u, v) in states do
    let loop := prog.run [u, v]
    if loop.isSome && k.dispatch Binary32.rne OobOf.trap [u, v] ids == loop then same := same + 1
    if (noBounds P).dispatch Binary32.rne zeroSkip [u, v] ids != loop then mutantDiffers := mutantDiffers + 1
  IO.println s!"kernel: the dispatch of {ids.length} ids equals the loop program on {same} of {states.length} vectors"
  IO.println s!"no-bounds mutant (out-of-range reads 0, writes dropped): differs on {mutantDiffers} of {states.length} vectors"
  if same == states.length && mutantDiffers > 0 then
    IO.println s!"all {states.length} vectors equal, bit for bit"
    return 0
  IO.println "FAILED"
  return 1

/-- The header of a kernel with a uniform binding. -/
def uniformText (what : String) (theorem_ : String) (note : String) (body : String) : String :=
  "// " ++ what ++ "\n// One cell per invocation; the scalar parameters are read from the uniform binding params,\n" ++
  "// one member per parameter, in the order of the parameters, each a 32-bit word at byte offset 4 i.\n" ++
  "// Generated by takakazu; do not edit.\n" ++ note ++
  "// Lean theorem " ++ theorem_ ++ ": running this entry point once for every id of the grid,\n" ++
  "// in any order, with the parameter values in the uniform binding, leaves the arrays of the program\n" ++
  "// with those values.\n" ++ body ++ "\n"

def waveWhat (P : Params) : String :=
  "One explicit step of the damped 2-D wave equation on " ++ toString P.n ++ " x " ++ toString P.n ++
  " f32 cells, with the coefficients a, b, d."

def gatherWhat : String :=
  "dst[i] = (src[min(k, 7) + i] * s) + f32(k) for i < 8 on 16 f32 cells, with s: f32 and k: u32."

def waveTheorem : String := "StorageLowering.Wave.uWave_runWith"
def gatherTheorem : String := "StorageLowering.Wave.Gather.kernel_runWith"

def uniformVectorsHeader (P : Params) (count : Nat) : String :=
  s!"uniform-wave side {P.n} sets {uniformSets.length} pairs {(vectorStates P count).length}"

/-- `uniform-compare`: the kernels in Lean against the programs on the vectors, and the mutants. -/
def runUniformCompare (P : Params) (count : Nat) : IO UInt32 := do
  let k ← match toUKernel? entryName (uWave P) with
    | .ok k => pure k
    | .error e => IO.eprintln s!"the uniform lowering refused the wave program: {e}"; return 1
  let ids := dispatchIds P
  let vs := uniformVectors P count
  let mut same := 0
  for (_, args, u, v) in vs do
    let prog := (uWave P).run args [u, v]
    if prog.isSome && k.dispatch Binary32.rne OobOf.trap args [u, v] ids == prog then same := same + 1
  let mc := uniformMutantCounts P count
  let swapTotal := (mc.map (·.2.1)).sum
  let sameFieldTotal := (mc.map (·.2.2)).sum
  let finite := mc.take (mc.length - uniformNonFinite)
  let swapLeast := (finite.map (·.2.1)).foldl min (vs.length + 1)
  let sameFieldLeast := (finite.map (·.2.2)).foldl min (vs.length + 1)
  let ac := asElementCounts P count
  let asElementTotal := (ac.map (·.2)).sum
  let asElementLeast := ((ac.take (ac.length - uniformNonFinite)).map (·.2)).foldl min (vs.length + 1)
  let mut gsame := 0
  let mut gnone := 0
  for (s, kv, src) in gatherVectors do
    let args : List (BitVec 32 ⊕ BitVec 32) := [.inr s, .inl kv]
    let prog := Gather.program.run args [src, gatherDst]
    if prog.isSome && Gather.kernel.dispatch Binary32.rne OobOf.trap args [src, gatherDst] Gather.dispatchIds == prog then
      gsame := gsame + 1
    if (u32AsF32.dispatch Binary32.rne OobOf.trap args [src, gatherDst] Gather.dispatchIds).isNone then
      gnone := gnone + 1
  IO.println s!"uniform wave kernel: the dispatch of {ids.length} ids equals the program on {same} of {vs.length} vectors"
  IO.println s!"uniform gather kernel: the dispatch of {Gather.dispatchIds.length} ids equals the program on {gsame} of {gatherVectors.length} vectors"
  IO.println s!"swap-fields mutant: differs on {swapTotal} of {vs.length} wave vectors, on at least {swapLeast} of every set with finite coefficients"
  IO.println s!"same-field mutant: differs on {sameFieldTotal} of {vs.length} wave vectors, on at least {sameFieldLeast} of every set with finite coefficients"
  IO.println s!"u32-as-f32 mutant: no value on {gnone} of {gatherVectors.length} gather vectors"
  IO.println s!"as-element mutant: differs on {asElementTotal} of {vs.length} wave vectors, on at least {asElementLeast} of every set with finite coefficients"
  for (n, sw, sf) in mc do
    IO.println s!"set {n}: swap-fields differs on {sw}, same-field on {sf} of {(vectorStates P count).length} vectors"
  for (n, c) in ac do
    IO.println s!"set {n}: as-element differs on {c} of {(vectorStates P count).length} vectors"
  if same == vs.length && gsame == gatherVectors.length && swapLeast > 0 &&
      sameFieldLeast > 0 && gnone == gatherVectors.length && asElementLeast > 0 then
    IO.println s!"all {vs.length + gatherVectors.length} uniform vectors equal, bit for bit"
    return 0
  IO.println "FAILED"
  return 1

def main (args : List String) : IO UInt32 := do
  let (o, cmd) ← match parseOptions {} args with
    | .ok r => pure r
    | .error e => IO.eprintln e; IO.eprintln usage; return 2
  let P : Params := { defaultParams with n := o.n }
  unless P.valid do
    IO.eprintln s!"parameters outside the model: need 3 ≤ n ≤ {maxSide}"
    return 2
  let prog := program P
  let lowered : Except String _ := do
    pure (← toKernel? entryName prog, ← prog.toWgsl? entryName, ← prog.toRust? entryName)
  let (k, wFn, rFn) ← match lowered with
    | .ok r => pure r
    | .error e => IO.eprintln s!"a lowering refused the program: {e}"; return 1
  match cmd with
  | ["kernel"] => IO.print (kernelText P k ""); pure 0
  | ["kernel-no-bounds"] =>
    IO.print (kernelText P { k with boundsCheck := false }
      "// NEGATIVE CONTROL: the bounds check is left out; ids past the grid write border cells.\n")
    pure 0
  | ["loop-wesl"] =>
    IO.print ("// The loop form of the same step (Evidentc.Ir.F32IndexedProgram.toWgsl?). Generated by takakazu; do not edit.\n" ++
      wFn.print ++ "\n")
    pure 0
  | ["rust"] =>
    IO.print ("//! The loop form of the same step (Evidentc.Ir.F32IndexedProgram.toRust?). Generated by takakazu; do not edit.\n\n" ++
      rFn.print ++ "\n")
    pure 0
  | ["vectors"] =>
    IO.println s!"params {P.n}"
    for (u, v) in vectorStates P o.count do
      match prog.run [u, v] with
      | some [_, w] => IO.println (wordsText u ++ " " ++ wordsText v ++ " " ++ wordsText w)
      | _ => IO.eprintln "the program gave no value on a vector"; return 1
    pure 0
  | ["compare"] => runCompare P o.count
  | ["controls"] => runControls P
  | ["manifest"] =>
    IO.println (Json.objectLines 0 [
      ("model", Json.str "one explicit step of the damped 2-D wave equation (experiments/wave-grid), as a WGSL compute entry point over storage buffers, one interior cell per invocation"),
      ("parameters", Json.inlineObject [("side", toString P.n)]),
      ("claims", claimsJson 1 (claims P o.count))])
    pure 0
  | ["uniform-kernel"] =>
    match toUKernel? entryName (uWave P) with
    | .ok k => IO.print (uniformText (waveWhat P) waveTheorem "" k.print); pure 0
    | .error e => IO.eprintln s!"the uniform lowering refused the wave program: {e}"; pure 1
  | ["uniform-gather"] =>
    match toUKernel? Gather.entryName Gather.program with
    | .ok k => IO.print (uniformText gatherWhat gatherTheorem "" k.print); pure 0
    | .error e => IO.eprintln s!"the uniform lowering refused the gather: {e}"; pure 1
  | ["uniform-mutant", "swap-fields"] =>
    IO.print (uniformText (waveWhat P) waveTheorem
      "// NEGATIVE CONTROL: the struct lists b before a; the host writes a, b, d in that order.\n"
      (swapFields P).print)
    pure 0
  | ["uniform-mutant", "same-field"] =>
    IO.print (uniformText (waveWhat P) waveTheorem
      "// NEGATIVE CONTROL: the parameter b reads the member a.\n" (sameFieldText P))
    pure 0
  | ["uniform-mutant", "u32-as-f32"] =>
    IO.print (uniformText gatherWhat gatherTheorem
      "// NEGATIVE CONTROL: the u32 parameter k is declared f32 in the struct.\n" u32AsF32.print)
    pure 0
  | ["uniform-mutant", "as-element"] =>
    IO.print (uniformText (waveWhat P) waveTheorem
      "// NEGATIVE CONTROL: the parameter a is read as cur at the stored index; the member is named _a.\n"
      (asElementKernel P).print)
    pure 0
  | ["uniform-vectors"] =>
    IO.println (uniformVectorsHeader P o.count)
    for (name, args, u, v) in uniformVectors P o.count do
      match (uWave P).run args [u, v], args with
      | some [_, w], [.inr a, .inr b, .inr d] =>
        IO.println (name ++ " " ++ wordsText [a, b, d] ++ " " ++ wordsText u ++ " " ++ wordsText v ++ " " ++ wordsText w)
      | _, _ => IO.eprintln "the program gave no value on a vector"; return 1
    pure 0
  | ["uniform-gather-vectors"] =>
    IO.println s!"uniform-gather len {Gather.len} lines {gatherVectors.length}"
    for (s, kv, src) in gatherVectors do
      match Gather.program.run [.inr s, .inl kv] [src, gatherDst] with
      | some [_, w] =>
        IO.println (wordsText [s, kv] ++ " " ++ wordsText src ++ " " ++ wordsText gatherDst ++ " " ++ wordsText w)
      | _ => IO.eprintln "the program gave no value on a vector"; return 1
    pure 0
  | ["uniform-compare"] => runUniformCompare P o.count
  | _ => IO.eprintln usage; pure 2
