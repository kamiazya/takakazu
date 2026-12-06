import WaveGrid
import Evidentc

/-!
Generator. The Rust and WESL function `wave_step` is printed from the ASTs that the checked
lowerings of the evidentc library produce from the `f32` indexed program `WaveGrid.program P`,
where `P` is `WaveGrid.defaultParams` unless options change it. Test vectors are computed
by evaluating the program in the IR's semantics (`Evidentc.Ir.F32IndexedProgram.run`,
binary32 with round-to-nearest-even). The manifest lists the claims about the generated
code for `P`, and the static cost of the emitted function (`Evidentc.Cost`), which `cost`
prints and check.sh compares with the committed `cost.json`.

Usage:

```
generate [--n N] [--c2 NUM/DEN] [--beta NUM/DEN] [--require SPEC]
  (rust | wesl | vectors | manifest | cost | check SPEC)
```

`--c2` is the Courant number squared `C² = c² Δt² / Δx²` and `--beta` the damping
`β = γ Δt / 2`, both as fractions of natural numbers. `SPEC` is `claim=level,claim=level`
(level `proven` or `tested`). With `--require`, the generator prints nothing and exits with 1
when the claims for `P` do not meet `SPEC`: for example `--require stability=proven` refuses
`C² > 1/2`, because the claim `stability` is proven only under the Courant condition.
Parameters outside the model (`n < 3`, `n > WaveGrid.maxSide`, a zero denominator) exit
with 2.
-/

open WaveGrid Evidentc

/-- The parameters for which check.sh runs the tests (rustc, naga, the Python
implementation, the compiled Rust against the vectors). Claims of status tested hold for
these only. -/
def testedParams : List Params := [defaultParams]

def ratText (q : Nat × Nat) : String := s!"{q.1}/{q.2}"

def WaveGrid.Params.describe (P : Params) : String :=
  s!"{P.n} × {P.n} cells, C² = {ratText P.c2}, β = {ratText P.beta}"

def litText (q : Coef) : String :=
  let (i, f) := decimalParts q.decimal.1 q.decimal.2
  if f.isEmpty then i ++ ".0" else i ++ "." ++ f

def formula (P : Params) : String :=
  let sgn (q : Coef) (pos : String) (neg : String) := if q.neg then neg else pos
  s!"u'[k] = (({litText (coefA P)} * ((u[k-1] + u[k+1]) + (u[k-{P.n}] + u[k+{P.n}]))) " ++
  s!"{sgn (coefB P) "+" "-"} ({litText (coefB P)} * u[k])) {sgn (coefD P) "-" "+"} ({litText (coefD P)} * v[k]) " ++
  "in f32, each operation rounded once, for every interior cell k, where u is the current field (cur) " ++
  "and v the previous one (prev), which the next field u' replaces; the border cells are not written"

-- Evidence names below must exist; the build fails if a theorem is renamed or removed. The
-- theorems of WaveEnergy (mathlib), which the generator does not import, are named in
-- Axioms.lean, which check.sh runs.
example := @default_checked
example := @defaultParams_courant
example := @stepRust_runWith
example := @stepWgsl_runWith
example := @stepRust_next
example := @stepWgsl_next
example := @program_runWith
example := @Evidentc.Ir.F32IndexedProgram.toRust?_runWith
example := @Evidentc.Ir.F32IndexedProgram.toWgsl?_runWith
example := @Evidentc.Ir.F32IndexedProgram.toWgsl?_noConstArith
example := @Evidentc.Ir.F32IndexedProgram.runWith_eq_run
example := @Evidentc.Ir.Expr.bound_sound

/-- The bits of the `f32` value `(m - 2^23) / 2^23`, in `[-1, 1)`, for `m < 2^24`: exact. -/
def unitValue (m : Nat) : BitVec 32 :=
  if m < 2 ^ 23 then Binary32.ofRat true ((2 ^ 23 - m) * 2 ^ 126) 1
  else Binary32.ofRat false ((m - 2 ^ 23) * 2 ^ 126) 1

def one : BitVec 32 := 0x3F800000
def minusOne : BitVec 32 := 0xBF800000

/-- The pairs `(cur, prev)` of the test vectors: edge cases, then pairs of fields of values in
`[-1, 1)` from a xorshift32 sequence. -/
def vectorStates (P : Params) : List (List (BitVec 32) × List (BitVec 32)) :=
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
  edges ++ go 200 0x2545F491

/-- The claims `cpu_gpu_agreement_rust` and `cpu_gpu_agreement_wesl` for `P`: one run compares the
WGSL on the GPU with the Rust on the CPU, so the claim of each target has the same text. -/
def cpuGpuAgreement (P : Params) (id : String) : Claim :=
  ⟨id, .tested, "experiments/gpu-conformance/run-wave.sh (run by hand, not in CI), recorded in experiments/gpu-conformance/records/wave.json (run of 2026-12-05): the emitted WGSL wave_step on Mesa lavapipe (mesa-vulkan-drivers 25.2.8-0ubuntu0.24.04.5, adapter \"llvmpipe (LLVM 20.1.2, 256 bits)\", a CPU Vulkan driver) through wgpu 30.0.2, against the emitted Rust compiled by rustc 1.97.1 (release profile) on x86_64 Linux; a negative control with the coefficient 0.2 of the WGSL changed to 0.21 fails, and one that reads the cell k - 7 where it reads the north neighbour k - 8 fails",
    s!"bitwise: on the {(vectorStates P).length} pairs of fields of `generate vectors`, 262144 pairs of fields of values in [-1, 1) and 262144 pairs of such values scaled by powers of two from 2^-30 to 2^30, every output value was equal to the CPU's (0 mismatched values; compared under bit equality up to NaN, scripts/f32_results.rs, and 0 results were NaN, so this is plain bit equality). Bitwise agreement is not implied by the WGSL specification (see wgsl_semantics_faithful); says nothing about other inputs, drivers or GPU hardware"⟩

def claims (P : Params) : List Claim :=
  let tested := testedParams.contains P
  let testedOr (c : Claim) : Claim :=
    if tested then c else
      ⟨c.id, .unknown, "none: check.sh tests other parameters (WaveGrid.defaultParams)", "not tested for these parameters"⟩
  [
  ⟨"indices_in_range_rust", .proven, "Evidentc.Ir.F32IndexedProgram.runWith_eq_run, Evidentc.Ir.Expr.bound_sound, Evidentc.Ir.F32IndexedProgram.toRust?_runWith; for the shipped parameters the check is also decided by the kernel (WaveGrid.default_checked)",
    s!"every index of wave_step is below the length {P.n * P.n} of the arrays: the checked lowering computes an interval for each index from the loop counts (the cell k = (j + 1) * {P.n} + (i + 1) lies in [{P.n + 1}, {P.n * P.n - P.n - 1}), so k - 1 and k - {P.n}, written as wrapping sums, and k + 1 and k + {P.n} lie in [0, {P.n * P.n})) and refuses the program otherwise. The result is the same under every behavior of an access out of range, so the Rust function never panics on an index"⟩,
  ⟨"indices_in_range_wesl", .proven, "Evidentc.Ir.F32IndexedProgram.runWith_eq_run, Evidentc.Ir.Expr.bound_sound, Evidentc.Ir.F32IndexedProgram.toWgsl?_runWith; for the shipped parameters the check is also decided by the kernel (WaveGrid.default_checked)",
    s!"every index of wave_step is below the length {P.n * P.n} of the arrays: the checked lowering computes an interval for each index from the loop counts (the cell k = (j + 1) * {P.n} + (i + 1) lies in [{P.n + 1}, {P.n * P.n - P.n - 1}), so k - 1 and k - {P.n}, written as wrapping sums, and k + 1 and k + {P.n} lie in [0, {P.n * P.n})) and refuses the program otherwise. The result is the same under every behavior of an access out of range, so the WGSL function never makes an out-of-bounds access, whatever outcome of one WGSL would allow"⟩,
  ⟨"rust_lowering_exact", .proven, "Evidentc.Ir.F32IndexedProgram.toRust?_runWith (WaveGrid.stepRust_runWith)",
    "whenever the checked lowering succeeds, the Rust AST of wave_step leaves in its two arrays what the IR program leaves, on all arrays and over every binary32 interface (each f32 +, -, * a function of its operands); the generator refuses a program that fails the check"⟩,
  ⟨"wgsl_lowering_exact", .proven, "Evidentc.Ir.F32IndexedProgram.toWgsl?_runWith (WaveGrid.stepWgsl_runWith), Evidentc.Ir.F32IndexedProgram.toWgsl?_noConstArith",
    "whenever the checked lowering succeeds, the WGSL AST of wave_step leaves in the arrays behind its two pointers what the IR program leaves, on all arrays, over every binary32 interface and for every outcome of an out-of-bounds access; every f32 and u32 +, -, * has an operand that reads a variable, so none is a const-expression"⟩,
  if P.courant then
    ⟨"stability", .proven,
      s!"WaveEnergy.energy_step, WaveEnergy.energy_lower, WaveEnergy.energy_bound (mathlib, over ℝ); the strict Courant condition C² < 1/2 (here C² = {ratText P.c2}) was checked by the generator, and C² ≥ 0, β ≥ 0 hold for every parameter",
      "for the exact real-number step (u⁺ - 2u + u⁻) + β (u⁺ - u⁻) = C² (Δ u) (five-point Laplacian) on any finite set of updated cells, with every other cell held at 0: the discrete energy E(u⁺, u) = Σ (u⁺ - u)² + C² Σ (forward differences of u⁺ times those of u, along both axes) satisfies E(u⁺, u) = E(u, u⁻) - β Σ (u⁺ - u⁻)² (energy_step), and (1 - 2C²) Σ (u⁺ - u)² ≤ E(u⁺, u) (energy_lower); so after any number of steps Σ (u⁺ - u)² is at most the initial energy divided by 1 - 2C² > 0 (energy_bound). The field u itself is not bounded: these bounds allow it to grow at most linearly in the number of steps. A field with nonzero fixed borders is reduced to this case by subtracting a second solution with the same borders (the step is affine); that reduction is not proven here. Says nothing about the f32 step: no bound on its rounding error is proven (claim f32_error)"⟩
  else
    ⟨"stability", .unknown,
      s!"none: the strict Courant condition C² < 1/2 fails (C² = {ratText P.c2}), under which WaveEnergy.energy_bound bounds the differences of the fields; at C² = 1/2 it bounds only the energy, and above it neither bound is proven or refuted here",
      "stability of the step is neither proven nor refuted for this step size"⟩,
  ⟨"exact_step_coefficients", .proven, "WaveEnergy.step_coefficients (mathlib, over ℝ)",
    "the exact step solved for u⁺ is A (u[W] + u[E] + u[N] + u[S]) + B u - D u⁻ with A = C² / (1 + β), B = (2 - 4C²) / (1 + β), D = (1 - β) / (1 + β), the form that the program evaluates in f32 with the decimal literals nearest to A, |B| and |D| (9 digits after the point; exact decimals for the shipped parameters) rounded to f32. The correspondence between this form and WaveGrid.cellValue (u[W], u[E], u[N], u[S] as the cells k - 1, k + 1, k - n, k + n) is described here, not proven"⟩,
  ⟨"f32_error", .unknown, "none",
    "no bound is proven on the difference between the f32 step (rounded literals, each operation rounded once) and the exact real-number step, for one step or for many"⟩,
  ⟨"rust_semantics_faithful", .assumed, "Rust reference (Array and slice indexing expressions, Assignment expressions, Type cast expressions, Iterator loops, Range expressions, Arithmetic and Logical Binary Operators, Literal expressions) and the documentation of the u32 methods of the Rust standard library",
    "Evidentc.Rust.FIndexedFnDef.run agrees with rustc on the emitted subset: parameters &[f32; N] and &mut [f32; N] referring to distinct arrays, let bindings of their elements read as a[e as usize] with a u32 expression e, assignments a[e as usize] = v through &mut, wrapping_add and wrapping_mul on u32, f32 +, -, * on parenthesized operands and unsuffixed decimal literals of type f32, and the loop for i in 0..Mu32 { ... }; f32 arithmetic is IEEE 754 binary32 with round-to-nearest-even, not contracted into fused multiply-adds, up to the bits of NaN results: a NaN result is any NaN, its sign and payload unspecified and not necessarily a function of the operands (Evidentc.Binary32, section NaN results), so results are compared with bit equality up to NaN (scripts/f32_results.rs); an index out of range panics"⟩,
  ⟨"rust_printer_faithful", .assumed, "none: Evidentc.Rust.FIndexedFnDef.print is not proven to print text that parses back to the same AST",
    "the printed Rust function is the AST that the proofs are about; check.sh only checks that rustc parses and type-checks the printed file"⟩,
  ⟨"wgsl_semantics_faithful", .assumed, "WGSL specification (W3C Candidate Recommendation Draft, 28 November 2026, https://www.w3.org/TR/2026/CRD-WGSL-20261128/): § 8.8 Arithmetic Expressions, § 8.1.1 const Expressions, § 6.5.3 Reference and Pointer Types and § 14.3 Address Spaces, § 8.15 Indirection Expression, § 8.5.3 Array Access Expression, § 6.5.5 Valid and Invalid Memory References, § 6.5.7 Out-of-Bounds Access, § 7.2.3 let Declarations, § 9.2.1 Simple Assignment, § 9.4.4 For Statement",
    "Evidentc.Wgsl.FIndexedFnDef.run agrees with WGSL on the emitted subset, over some binary32 interface: pointer parameters ptr<function, array<f32, N>> to distinct variables, let declarations of their elements read as (*a)[e], assignments (*a)[e] = v, u32 + and * modulo 2^32 and f32 +, -, * with an operand that reads a variable, and the loop for (var i = 0u; i < Mu; i++) { ... }; an access out of range has one of the outcomes of § 6.5.7. Which binary32 interface a WGSL implementation provides is not fixed by the specification: WGSL's f32 +, -, * are correctly rounded only in its sense (§ 15.7.4: the result is the exact value rounded up or down, not necessarily to nearest even), an implementation may flush subnormal values to zero, and the assumption also takes each operation to be rounded on its own (an implementation that contracts a product and a sum into a fused multiply-add, or reassociates, provides no binary32 interface and is outside it). The interface is taken up to the bits of NaN results: a NaN result is any NaN, its sign and payload unspecified (Evidentc.Binary32, section NaN results), and under the Finite Math Assumption (§ 15.7.2) an overflow, an infinity or a NaN at run time may give an indeterminate value instead; the claim cpu_gpu_agreement_wesl records what was observed"⟩,
  ⟨"wgsl_printer_faithful", .assumed, "none: Evidentc.Wgsl.FIndexedFnDef.print is not proven to print text that parses back to the same AST",
    "the printed WESL function is the AST that the proofs are about; check.sh only checks that naga parses and validates the printed file"⟩,
  testedOr ⟨"rust_output_parses", .tested, "check.sh, through scripts/check-generated.sh rust: rustc --edition=2021 --crate-type lib -Dwarnings (full library build) on `generate rust`",
    "the emitted Rust file parses and type-checks without warnings on the rustc used"⟩,
  testedOr ⟨"wesl_output_validates", .tested, "check.sh, through scripts/check-generated.sh wgsl: naga --input-kind wgsl (naga-cli 30.0.2) on `generate wesl`",
    "the emitted WESL uses no WESL-only syntax and parses and validates as a WGSL module with the naga version used. Says nothing about other WGSL implementations or about the values computed on a GPU"⟩,
  ⟨"program_matches_stencil", .proven, "WaveGrid.program_runWith",
    s!"for every valid parameters (3 ≤ n ≤ {maxSide}), every binary32 interface and all arrays cur and prev of n² values, the loop program WaveGrid.program P leaves cur unchanged and replaces prev by WaveGrid.next: at every interior cell k the formula of WaveGrid.cellValue on cur[k-1], cur[k+1], cur[k-n], cur[k+n], cur[k] and prev[k], each f32 operation over that interface, and at every border cell the old value of prev. With the IR's semantics (binary32 with round-to-nearest-even) this is the f32 step {formula P}"⟩,
  ⟨"rust_ast_denotes_model", .proven, "WaveGrid.stepRust_next",
    "the Rust AST of wave_step, under Evidentc.Rust.FIndexedFnDef.run over every binary32 interface, leaves cur unchanged and WaveGrid.next in prev on all arrays of n² values, and no index panics"⟩,
  ⟨"wgsl_ast_denotes_model", .proven, "WaveGrid.stepWgsl_next",
    "the WGSL AST of wave_step, under Evidentc.Wgsl.FIndexedFnDef.run over every binary32 interface and for every outcome of an out-of-bounds access, leaves cur unchanged and WaveGrid.next in prev on all arrays of n² values"⟩,
  testedOr ⟨"reference_matches_python", .tested, "check_vectors.py: a direct Python implementation of the five-point step (each f32 operation computed in binary64 and rounded to binary32, which is correctly rounded for +, -, * of binary32 operands) against `generate vectors`",
    s!"the IR program evaluated by compiled Lean in binary32 with round-to-nearest-even (Evidentc.Ir.F32IndexedProgram.run) equals the Python implementation of the formula, bit for bit, on the {(vectorStates P).length} pairs of fields of `generate vectors`: a check, independent of Lean, that WaveGrid.next is the formula as described"⟩,
  testedOr ⟨"cpu_matches_reference", .tested, "vectors_cpu.rs against `generate vectors`",
    s!"the compiled Rust wave_step equals the IR's values on the {(vectorStates P).length} pairs of fields of `generate vectors` under bit equality up to NaN (scripts/f32_results.rs, the relation that experiments/target-capabilities calls Relation.upToNaN: the same bits, the sign of zero included, on results that are not NaN, and a NaN for a NaN whatever its bits): of the {(vectorStates P).length * (P.n * P.n)} values compared, 0 were NaN on both sides, 0 of them with different bits, so this is plain bit equality on these fields. Says nothing about other inputs or platforms"⟩,
  testedOr (cpuGpuAgreement P "cpu_gpu_agreement_rust"),
  testedOr (cpuGpuAgreement P "cpu_gpu_agreement_wesl"),
  ⟨"gpu_values_other_platforms", .unknown, "none",
    "the values the WGSL function computes on other drivers or on GPU hardware are not tested"⟩
  ]

def rustText (P : Params) (f : Rust.FIndexedFnDef) : String :=
  "//! One explicit step of the damped 2-D wave equation on a grid of " ++ toString P.n ++ " x " ++
  toString P.n ++ " f32 cells,\n//! stored row by row. Generated by takakazu; do not edit.\n//!\n" ++
  "//! " ++ formula P ++ ".\n\n" ++
  "/// Replaces the previous field `prev` by the next field, from the current field `cur`; the\n" ++
  "/// border cells of `prev` are not written. Lean theorem WaveGrid.stepRust_next: the Rust AST of\n" ++
  "/// this function leaves the next field WaveGrid.next in `prev` on all arrays, over every binary32\n" ++
  "/// arithmetic, and no index is out of range.\n" ++
  f.print ++ "\n"

def weslText (P : Params) (f : Wgsl.FIndexedFnDef) : String :=
  "// One explicit step of the damped 2-D wave equation on a grid of " ++ toString P.n ++ " x " ++
  toString P.n ++ " f32 cells,\n// stored row by row. Generated by takakazu; do not edit.\n//\n" ++
  "// " ++ formula P ++ ".\n//\n" ++
  "// wave_step replaces the previous field behind prev by the next field, from the current field\n" ++
  "// behind cur; the border cells are not written. The two pointers must point to different\n" ++
  "// variables. Lean theorem WaveGrid.stepWgsl_next: the WGSL AST of this function leaves the next\n" ++
  "// field WaveGrid.next behind prev on all arrays, over every binary32 arithmetic; no index is out\n" ++
  "// of range.\n" ++
  f.print ++ "\n"

def coefJson (q : Coef) : String :=
  Json.inlineObject [("exact", Json.str s!"{q.num}/{q.den}"), ("literal", Json.str (litText q)),
    ("negative", if q.neg then "true" else "false")]

/-- The static cost of the emitted function (`Evidentc.Cost`), as the manifest member `cost` at
nesting depth `depth`. -/
def costMember (depth : Nat) (r : Rust.FIndexedFnDef) (w : Wgsl.FIndexedFnDef) : String :=
  Cost.manifestMember depth [Cost.ofRustF32Indexed r] [Cost.ofWgslF32Indexed w]

/-- The target and the layer of the claims of this manifest that `Report.place` does not
place. -/
def places : String → Option (Report.Target × Report.Layer)
  | "stability" | "exact_step_coefficients" => some (.shared, .model)
  | "f32_error" | "program_matches_stencil" => some (.shared, .lowering)
  | "indices_in_range_rust" => some (.rust, .lowering)
  | "indices_in_range_wesl" => some (.wesl, .lowering)
  | "cpu_gpu_agreement_rust" => some (.rust, .execution)
  | "cpu_gpu_agreement_wesl" => some (.wesl, .execution)
  | _ => none

#guard testedParams.all fun P => Report.allPlaced places (claims P)

def manifest (P : Params) (cost : String) : Except String String := do
  return Json.objectLines 0 [
    ("model", Json.str "one explicit step (central differences in time and space, five-point Laplacian) of the damped 2-D wave equation u_tt + gamma u_t = c^2 (u_xx + u_yy), in f32"),
    ("parameters", Json.inlineObject [
      ("side", toString P.n), ("courant_squared", Json.str (ratText P.c2)),
      ("damping_beta", Json.str (ratText P.beta))]),
    ("coefficients", Json.inlineObject [("A", coefJson (coefA P)), ("B", coefJson (coefB P)),
      ("D", coefJson (coefD P))]),
    ("step", Json.str (formula P)),
    ("boundary_rule", Json.str "fixed: the border cells (first and last row and column) are not written"),
    ("courant_condition", Json.inlineObject [
      ("condition", Json.str "C^2 < 1/2"),
      ("holds", if P.courant then "true" else "false")]),
    ("cost", cost),
    ("claims", (← Report.placedClaimsJson 1 places (claims P)))]

structure Options where
  params : Params := defaultParams
  require : Option String := none

partial def parseOptions (o : Options) : List String → Except String (Options × List String)
  | "--n" :: v :: rest => do parseOptions { o with params.n := ← nat v } rest
  | "--c2" :: v :: rest => do parseOptions { o with params.c2 := ← rat v } rest
  | "--beta" :: v :: rest => do parseOptions { o with params.beta := ← rat v } rest
  | "--require" :: spec :: rest => parseOptions { o with require := some spec } rest
  | args => pure (o, args)
where
  nat (v : String) : Except String Nat :=
    match v.toNat? with
    | some k => pure k
    | none => throw s!"not a natural number: {v}"
  rat (v : String) : Except String (Nat × Nat) :=
    match v.splitOn "/" with
    | [a, b] => do pure (← nat a, ← nat b)
    | _ => throw s!"not a fraction NUM/DEN: {v}"

def usage : String :=
  "usage: generate [--n N] [--c2 NUM/DEN] [--beta NUM/DEN] [--require SPEC] " ++
  "(rust | wesl | vectors | manifest | cost | check SPEC)"

def wordsText (ws : List (BitVec 32)) : String := " ".intercalate (ws.map (toString ·.toNat))

def main (args : List String) : IO UInt32 := do
  let (o, cmd) ← match parseOptions {} args with
    | .ok r => pure r
    | .error e => IO.eprintln e; IO.eprintln usage; return 2
  let P := o.params
  unless P.valid do
    IO.eprintln s!"parameters outside the model: need 3 ≤ n ≤ {maxSide} and positive denominators ({P.describe})"
    return 2
  let prog := program P
  let lowered : Except String _ := do pure (← prog.toRust? fnName, ← prog.toWgsl? fnName)
  let (rFn, wFn) ← match lowered with
    | .ok r => pure r
    | .error e => IO.eprintln s!"the checked lowering refused the program: {e}"; return 1
  if let some spec := o.require then
    let unmet ← IO.ofExcept (unmetRequirements (claims P) spec)
    unless unmet.isEmpty do
      IO.eprintln s!"requirements unmet for {P.describe}; nothing generated:"
      for u in unmet do IO.eprintln s!"  {u}"
      return 1
  match cmd with
  | ["rust"] => IO.print (rustText P rFn); pure 0
  | ["wesl"] => IO.print (weslText P wFn); pure 0
  | ["vectors"] =>
    let (am, ae) := (coefA P).decimal
    let (bm, be) := (coefB P).decimal
    let (dm, de) := (coefD P).decimal
    IO.println s!"params {P.n} {am} {ae} {if (coefB P).neg then 1 else 0} {bm} {be} {if (coefD P).neg then 1 else 0} {dm} {de}"
    for (u, v) in vectorStates P do
      match prog.run [u, v] with
      | some [_, w] => IO.println (wordsText u ++ " " ++ wordsText v ++ " " ++ wordsText w)
      | _ => IO.eprintln "the program gave no value on a vector"; return 1
    pure 0
  | ["manifest"] => IO.println (← IO.ofExcept (manifest P (costMember 1 rFn wFn))); pure 0
  | ["cost"] => IO.println (costMember 0 rFn wFn); pure 0
  | ["check", spec] => runCheck (claims P) spec
  | _ => IO.eprintln usage; pure 2
