import StorageLowering
import Evidentc

/-!
Generator. The wave step (`StorageLowering.Wave.program P`, a copy of the loop program of
`experiments/wave-grid`) in two forms, from
the same program: the loop form, printed from the ASTs of the checked lowerings of the
evidentc library (`Evidentc.Ir.F32IndexedProgram.toRust?`, `toWgsl?`), and the per-cell form,
a WGSL compute entry point over storage buffers printed from the kernel of the checked
lowering of this experiment (`StorageLowering.toKernel?`). `P` is `defaultParams`
(8 × 8 cells) unless `--n` changes the side.

Usage:

```
generate [--n N] [--count C]
  (kernel | kernel-no-bounds | loop-wesl | rust | vectors | compare | controls | manifest)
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

Exit code 2 on a usage error or parameters outside the model (`3 ≤ n ≤ 64`), 1 when a check
of `compare` or `controls` fails or a lowering refuses the program.
-/

open StorageLowering StorageLowering.Wave Evidentc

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
  ⟨"per_cell_matches_loop", .proven, "StorageLowering.toKernel?_dispatch (with StorageLowering.frame_stmts, StorageLowering.fold_eq, StorageLowering.execFIStmts_nestBody)",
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
    "the result of a dispatch is that of running the invocations one after the other, each to its end, in some order (Kernel.dispatch). The accepted programs have no data race: every invocation writes only its own cell of the stored arrays and reads a stored array only there, and the own cells of distinct ids differ (proven from the check, StorageLowering.frame_stmts); that a WGSL implementation then behaves as some such order is assumed. The theorem holds for every order. The host is assumed to bind each array to its own buffer of exactly len values (WebGPU rejects aliasing writable storage bindings) and to dispatch workgroups that cover the grid (hypothesis hids; ids past the grid are allowed); every invocation and the loop form are assumed to compute with the same binary32 interface (no per-shader contraction into fused multiply-add)"⟩,
  ⟨"wgsl_semantics_faithful", .assumed, "WGSL specification (as above): var declarations in the storage address space with their access modes, the resource interface of an entry point, the if and return statements (section numbers not checked here), § 8.5.3 Array Access Expression, § 7.2.3 let Declarations, § 9.2.1 Simple Assignment, § 15.7.4 Floating Point Accuracy",
    "Kernel.invoke agrees with WGSL on the emitted subset, over some binary32 interface: storage bindings var<storage, read> and var<storage, read_write> of array<f32, N>, the counters as let declarations of components of global_invocation_id, the bounds check if (...) { return; }, let declarations of elements read as a[e], assignments a[e] = v, u32 + and * modulo 2^32 and f32 +, -, *. Which binary32 interface an implementation provides is not fixed by WGSL (rounding up or down, subnormals flushed), and the interface is taken up to the bits of NaN results: a NaN result is any NaN, its sign and payload unspecified (Evidentc.Binary32, section NaN results), and under the Finite Math Assumption (§ 15.7.2) an overflow, an infinity or a NaN at run time may give an indeterminate value instead; see the claim gpu_values"⟩,
  ⟨"wgsl_printer_faithful", .assumed, "none: StorageLowering.Kernel.print is not proven to print text that parses back to the same AST",
    "the printed entry point is the kernel that the proofs are about; check.sh only checks that naga parses and validates it and that it contains the bounds check"⟩,
  testedOr ⟨"kernel_validates", .tested, "check.sh, through scripts/check-generated.sh wgsl: naga --input-kind wgsl (naga-cli 30.0.2) on `generate kernel`, `generate kernel-no-bounds` and `generate loop-wesl`",
    "the emitted entry point, the mutant without the bounds check and the loop form parse and validate as WGSL modules with the naga version used: naga does not catch the missing bounds check"⟩,
  testedOr ⟨"lean_kernel_matches_loop", .tested, "`generate compare` (compiled Lean) in check.sh",
    s!"the per-cell kernel evaluated in Lean (Kernel.dispatch over the {w * w} ids of whole workgroups of 8 × 8, binary32 with round-to-nearest-even) equals the loop program (F32IndexedProgram.run) bit for bit on the {states.length} pairs of fields of `generate vectors`; a check of the compiled generator, which the theorem already covers. The kernel without the bounds check, with an out-of-range read giving 0 and a write dropped, differs from the loop program on {mutant} of them"⟩,
  testedOr ⟨"same_loop_as_wave_grid", .tested, "same_as_wave_grid.py in check.sh, against the code blocks that the README of experiments/wave-grid shows for `generate rust` and `generate wesl` there",
    "the wave program here is a copy of the loop program of experiments/wave-grid (which requires mathlib, so this package does not import it): for the shipped 8 × 8 grid, the 13 lines of `generate rust` and the 13 lines of `generate loop-wesl` (without the generator's header comment) equal the code that README shows, line for line, and copies with the coefficient 0.2 changed to 0.21 differ. This compares printed text for one grid side, not the two Lean programs; that README is assumed to show what wave-grid prints, and what the step computes (the five-point formula) is proven there, not here"⟩,
  testedOr ⟨"gpu_values", .tested, "experiments/gpu-conformance/run-storage.sh (run by hand, not in CI), recorded in experiments/gpu-conformance/records/storage.json (run of 2026-12-05): the per-cell kernel and the loop form of `generate kernel` and `generate loop-wesl` for 8 × 8 and 64 × 64 cells on Mesa lavapipe (mesa-vulkan-drivers 25.2.8-0ubuntu0.24.04.5, adapter \"llvmpipe (LLVM 20.1.2, 256 bits)\", a CPU Vulkan driver) through wgpu 30.0.2, against the Rust loop form of `generate rust` compiled by rustc 1.97.1 (release profile) on x86_64 Linux",
    "bitwise: on 4380 pairs of fields (the 208 pairs of `generate vectors` and 4096 pairs of values in [-1, 1) of 8 × 8 cells, 12 and 64 such pairs of 64 × 64 cells), the per-cell kernel left 0 mismatched values and the loop form 0 against the Rust loop form, and 0 against prev after the Lean loop program on the vectors (compared under bit equality up to NaN, scripts/f32_results.rs; 0 results were NaN, so this is plain bit equality); the kernel without the bounds check differed from the CPU on 204 of the 208 vector pairs of 8 × 8 cells, and a kernel with the coefficient 0.2 changed to 0.21 was caught. Bitwise agreement is not implied by the WGSL specification (see wgsl_semantics_faithful); says nothing about other inputs, drivers or GPU hardware. The time of each form is printed by the run and not recorded"⟩,
  ⟨"gpu_values_other_platforms", .unknown, "none",
    "the values the two forms compute on other drivers or on GPU hardware are not tested"⟩
  ]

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
  "(kernel | kernel-no-bounds | loop-wesl | rust | vectors | compare | controls | manifest)"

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
  | _ => IO.eprintln usage; pure 2
