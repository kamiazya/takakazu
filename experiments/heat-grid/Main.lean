import HeatGrid
import Evidentc

/-!
Generator. The Rust and WESL functions are printed from the ASTs that the checked lowerings
of the evidentc library produce from the straight-line program `HeatGrid.program P`
(`heat_step`) and from the indexed program `HeatGrid.loopProgram P`, a loop over the cells
(`heat_advance`), where `P` is `HeatGrid.defaultParams` unless options change it. Test vectors are computed from the
reference `HeatGrid.next`. `heat_step` is lowered after the rewrites of
`Evidentc.Ir.ArrayProgram.rewrite`, and `heat_advance` after those of
`Evidentc.Ir.IndexedProgram.rewrite`, which the member `rewrites` of the manifest records. The manifest lists the claims about the generated code for `P`;
it has no layer fingerprints. `cost` prints the static cost of the emitted functions
(`Evidentc.Cost`), the member `cost` of the manifest, which check.sh compares with the
committed `cost-held.json` and `cost-reflecting.json`.

Usage:

```
generate [--n N] [--p P] [--s S] [--boundary held|reflecting] [--require SPEC]
  (rust | wesl | vectors | manifest | cost | check SPEC)
```

`SPEC` is `claim=level,claim=level` (level `proven` or `tested`). With `--require`, the
generator prints nothing and exits with 1 when the claims for `P` do not meet `SPEC`: for
example `--require stability=proven` refuses a step size with `2p > 2^s`, because the claim
`stability` is proven only under that side condition. Parameters outside the model
(`n = 0`, `n > HeatGrid.maxCells`, `s ≥ 32`) exit with 2.
-/

open HeatGrid Evidentc

/-- The parameters for which check.sh runs the tests (rustc, naga, the Python
implementation, the compiled Rust against the vectors). Claims of status tested hold for
these only. -/
def testedParams : List Params := [defaultParams, { defaultParams with boundary := .reflecting }]

def HeatGrid.Params.describe (P : Params) : String :=
  s!"{P.n} cells, r = p / 2^s with p = {P.p}, s = {P.s}, boundary rule {P.boundary.text}"

def boundaryText : Boundary → String
  | .held => "held (Dirichlet): the end cells u[0] and u[n-1] keep their values; every other cell is updated with its two neighbours"
  | .reflecting => "reflecting (zero flux): every cell is updated, and the missing neighbour of an end cell is the cell itself (u[-1] = u[0], u[n] = u[n-1])"

def formula (P : Params) : String :=
  s!"u'[i] = (u[i-1] * {P.p} + u[i] * (2^{P.s} - 2 * {P.p}) + u[i+1] * {P.p}) >> {P.s} on u32 cells, with wrapping + and * (modulo 2^32) and a logical shift"

/-- A state of one cell of value 1 at cell `c` and 0 elsewhere. -/
def spike (P : Params) (c : Nat) : List (BitVec 32) :=
  (List.range P.n).map fun i => if i = c then 1 else 0

/-- For a step size that violates the side condition: the first updated cell `c` where one
step on `spike P c` leaves a cell above 1, with that state after the step. The spike lies in
`[0, 1]`, and `1 < 2^(32 - s)`. -/
def counterexample (P : Params) : Option (Nat × List (BitVec 32)) :=
  (List.range P.n).findSome? fun c =>
    let v := next P (spike P c)
    if (stencil P c).isSome && v.any (·.toNat > 1) then some (c, v) else none

-- Evidence names below must exist; the build fails if a theorem is renamed or removed.
example := @program_eval
example := @names_nodup
example := @cellNext_toNat
example := @maxPrinciple
example := @maxPrinciple_steps
example := @violating_example
example := @stepRust_eval
example := @stepWgsl_eval
example := @advanceRust_run
example := @advanceWgsl_run
example := @defaultParams_stable
example := @default_lowerings
example := @loopProgram_run
example := @loopProgram_eq_program
example := @default_rewrites_checked
example := @Evidentc.Ir.ArrayProgram.rewrite_eval
example := @Evidentc.Ir.ArrayProgram.rewrite_checked
example := @Evidentc.Ir.ArrayProgram.rewrite_toRust?_eval
example := @Evidentc.Ir.ArrayProgram.rewrite_toWgsl?_eval
example := @Evidentc.Ir.IndexedProgram.rewrite_runWith
example := @Evidentc.Ir.IndexedProgram.rewrite_stateChecked
example := @Evidentc.Ir.IndexedProgram.rewrite_toRust?_run
example := @Evidentc.Ir.IndexedProgram.rewrite_toWgsl?_run
example := @Evidentc.Ir.ArrayProgram.toRust?_eval
example := @Evidentc.Ir.ArrayProgram.toWgsl?_eval
example := @Evidentc.Ir.ArrayProgram.toWgsl?_noConstArith
example := @Evidentc.Ir.IndexedProgram.toRust?_run
example := @Evidentc.Ir.IndexedProgram.toWgsl?_run
example := @Evidentc.Ir.IndexedProgram.toWgsl?_noConstArith
example := @Evidentc.Ir.IndexedProgram.runWith_eq_run
example := @Evidentc.Ir.Expr.bound_sound

/-- The states of the test vectors: edge cases, then states spread by a xorshift32
sequence, half with every cell below `2^(32 - s)` (where the stability theorems apply) and
half with arbitrary words (where the step wraps). -/
def vectorStates (P : Params) : List (List (BitVec 32)) :=
  let top : BitVec 32 := BitVec.ofNat 32 (2 ^ (32 - P.s) - 1)
  let const (v : BitVec 32) := List.replicate P.n v
  let alt := (List.range P.n).map fun i => if i % 2 = 0 then top else 0
  let edges := [const 0, const top, const 0xffffffff, alt] ++ (List.range P.n).map (spike P)
  let next32 (x : BitVec 32) : BitVec 32 :=
    let x := x ^^^ (x <<< 13); let x := x ^^^ (x >>> 17); x ^^^ (x <<< 5)
  let rec words : Nat → BitVec 32 → List (BitVec 32) × BitVec 32
    | 0, x => ([], x)
    | k + 1, x => let y := next32 x; let (ws, z) := words k y; (y :: ws, z)
  let rec go : Nat → Bool → BitVec 32 → List (List (BitVec 32))
    | 0, _, _ => []
    | k + 1, inRange, x =>
      let (ws, z) := words P.n x
      (if inRange then ws.map (fun w : BitVec 32 => w >>> P.s) else ws) :: go k (!inRange) z
  edges ++ go 1000 true 0x2545F491

/-- The claim `stability` for `P`: proven when the generator finds `2p ≤ 2^s`, refuted by a
counterexample that the generator evaluates when it does not, and unknown when no
counterexample of that form exists (for example with held ends and fewer than 3 cells,
where no cell is updated). -/
def stabilityClaim (P : Params) : Claim :=
  if P.stable then
    ⟨"stability", .proven,
      s!"HeatGrid.maxPrinciple, HeatGrid.maxPrinciple_steps, HeatGrid.cellNext_toNat; their side condition 2p ≤ 2^s (here 2 * {P.p} ≤ 2^{P.s}) and s < 32 were checked by the generator",
      s!"for every m ≤ M < 2^(32 - s) = 2^{32 - P.s} and every state of {P.n} u32 cells that all lie in [m, M], every cell after one step, and after any number of steps, lies in [m, M] (the discrete maximum principle; the cells therefore never leave the range), and every step equals the exact step over the naturals, (p * u[i-1] + (2^s - 2p) * u[i] + p * u[i+1]) / 2^s rounded down, with no wraparound. Says nothing about states with a cell of 2^(32 - s) or more"⟩
  else
    match counterexample P with
    | some (c, v) =>
      ⟨"stability", .refuted,
        s!"the generator evaluated HeatGrid.next (compiled code, not checked by the Lean kernel) on the state with 1 at cell {c} and 0 elsewhere (all cells in [0, 1], below 2^(32 - s)); the side condition 2p ≤ 2^s fails (2 * {P.p} > 2^{P.s}); HeatGrid.violating_example proves such a failure for p = 9, s = 4",
        s!"the next state is {v.map (·.toNat)}, with a cell above 1, the largest old cell: the discrete maximum principle fails for this step size"⟩
    | none =>
      ⟨"stability", .unknown,
        s!"none: the side condition 2p ≤ 2^s of HeatGrid.maxPrinciple fails (2 * {P.p} > 2^{P.s}), and no single-cell counterexample was found",
        "the discrete maximum principle is neither proven nor refuted for this step size"⟩

/-- The claims `cpu_gpu_agreement_rust` and `cpu_gpu_agreement_wesl` for `P`: one run compares the
WGSL on the GPU with the Rust on the CPU, so the claim of each target has the same text. -/
def cpuGpuAgreement (P : Params) (id : String) : Claim :=
  ⟨id, .tested, "experiments/gpu-conformance/run-heat.sh (run by hand, not in CI), recorded in experiments/gpu-conformance/records/heat.json (run of 2026-12-03): the emitted WGSL heat_step and heat_advance on Mesa lavapipe (mesa-vulkan-drivers 25.2.8-0ubuntu0.24.04.5, adapter \"llvmpipe (LLVM 20.1.2, 256 bits)\", a CPU Vulkan driver) through wgpu 30.0.2, against the emitted Rust compiled by rustc 1.97.1 (release profile) on x86_64 Linux; a negative control with the first shift amount of the WGSL changed from 8 to 7 fails, and one with the right-neighbour index i + 2 of the loop of heat_advance changed to i + 1 fails for heat_advance only",
    s!"bitwise: on the {(vectorStates P).length} states of `generate vectors`, 1048576 states of splitmix64 words and 1048576 states of splitmix64 words shifted right by s, every output word of both functions was equal to the CPU (0 mismatched words), with held and with reflecting ends. Says nothing about other inputs, drivers or GPU hardware"⟩

def claims (P : Params) : List Claim :=
  let tested := testedParams.contains P
  let testedOr (c : Claim) : Claim :=
    if tested then c else
      ⟨c.id, .unknown, "none: check.sh tests other parameters (HeatGrid.defaultParams with held and with reflecting ends)", "not tested for these parameters"⟩
  [
  ⟨"program_matches_reference", .proven, "HeatGrid.program_eval (with HeatGrid.names_nodup)",
    s!"the straight-line program HeatGrid.program P returns the {P.n} cells of HeatGrid.next P u on every state u of {P.n} u32 cells, for every P with at most {maxCells} cells; HeatGrid.next is the step {formula P}, with the boundary rule {P.boundary.text}"⟩,
  ⟨"loop_matches_model", .proven, "HeatGrid.loopProgram_run, HeatGrid.loopProgram_eq_program",
    s!"the indexed program HeatGrid.loopProgram P, a loop over the interior cells that reads cells i + 1 and i + 2 and writes cell i + 1, with the boundary rule {P.boundary.text} written as accesses at constant indices, leaves the {P.n} cells of HeatGrid.next P u in every array u of {P.n} u32 cells, for every P with 1 ≤ n < 2^32; and for n ≤ {maxCells} it agrees with the unrolled program HeatGrid.program P on every list of words"⟩,
  ⟨"indices_in_range_rust", .proven, "Evidentc.Ir.IndexedProgram.runWith_eq_run, Evidentc.Ir.Expr.bound_sound, Evidentc.Ir.IndexedProgram.toRust?_run",
    "every index of heat_advance is below the length of the array: the checked lowering bounds each index from the loop count (the counter i is below n - 2, so i + 1 and i + 2 are below n; i + 1 is computed once into a declaration, whose bound the check records for the rest of its run of declarations, loads and stores) or as a constant below n, and refuses the program otherwise. The result is the same under every behavior of an access out of range, so the Rust function never panics on an index"⟩,
  ⟨"indices_in_range_wesl", .proven, "Evidentc.Ir.IndexedProgram.runWith_eq_run, Evidentc.Ir.Expr.bound_sound, Evidentc.Ir.IndexedProgram.toWgsl?_run",
    "every index of heat_advance is below the length of the array: the checked lowering bounds each index from the loop count (the counter i is below n - 2, so i + 1 and i + 2 are below n; i + 1 is computed once into a declaration, whose bound the check records for the rest of its run of declarations, loads and stores) or as a constant below n, and refuses the program otherwise. The result is the same under every behavior of an access out of range, so the WGSL function never makes an out-of-bounds access, whatever outcome of one WGSL would allow"⟩,
  stabilityClaim P,
  ⟨"stability_condition_needed", .proven, "HeatGrid.violating_example (decide)",
    "with 8 cells, held ends, p = 9 and s = 4 (2p = 18 > 16), the state with 1 at cell 3 and 0 elsewhere becomes 0x0FFFFFFF at cell 3 after one step: without the side condition, the maximum principle fails even for cells far below 2^(32 - s). Only this step size is proven to fail; for others the claim stability records what the generator found"⟩,
  ⟨"rewrites_keep_value", .proven, "Evidentc.Ir.ArrayProgram.rewrite_eval, Evidentc.Ir.ArrayProgram.rewrite_checked, Evidentc.Ir.IndexedProgram.rewrite_runWith, Evidentc.Ir.IndexedProgram.rewrite_stateChecked, HeatGrid.default_rewrites_checked",
    "heat_step is lowered from HeatGrid.program P after the rewrites of Evidentc.Ir.ArrayProgram.rewrite (constant folding, polynomials in one variable written in Horner's form where that lowers the static cost, and shared subexpressions computed once by a declaration), and heat_advance from HeatGrid.loopProgram P after those of Evidentc.Ir.IndexedProgram.rewrite (constant folding, and shared subexpressions within a run of declarations, loads and stores, which never merges loads), both listed in the member rewrites of this manifest; the rewritten straight-line program returns the words of HeatGrid.program P on every list of arguments in BitVec 32, and is checked whenever HeatGrid.program P is; the rewritten indexed program leaves the words of HeatGrid.loopProgram P in every array, under every behavior of an access out of range, and passes the check of the indexed lowerings whenever HeatGrid.loopProgram P does"⟩,
  ⟨"rust_lowering_exact", .proven, "Evidentc.Ir.ArrayProgram.toRust?_eval, Evidentc.Ir.IndexedProgram.toRust?_run",
    "whenever the checked lowerings succeed, the Rust function that returns [u32; N] returns the words the rewritten straight-line program returns on every list of arguments, and the Rust function that updates &mut [u32; N] leaves in the array the words the indexed program leaves, on every array; the generator refuses a program whose rewritten form fails the checks"⟩,
  ⟨"wgsl_lowering_exact", .proven, "Evidentc.Ir.ArrayProgram.toWgsl?_eval, Evidentc.Ir.IndexedProgram.toWgsl?_run, Evidentc.Ir.ArrayProgram.toWgsl?_noConstArith, Evidentc.Ir.IndexedProgram.toWgsl?_noConstArith",
    "whenever the checked lowerings succeed, the WGSL function that returns array<u32, N> returns the words the rewritten straight-line program returns on every list of arguments, and the WGSL function that updates the array behind ptr<function, array<u32, N>> leaves in it the words the indexed program leaves, on every array and for every outcome of an out-of-bounds access; every + and * has an operand that reads a variable, so none is a const-expression"⟩,
  ⟨"rust_ast_denotes_model", .proven, "HeatGrid.stepRust_eval, HeatGrid.advanceRust_run",
    s!"the Rust AST of heat_step returns the cells of HeatGrid.next P u on every state u of {P.n} cells under Evidentc.Rust.ArrayFnDef.eval, and the Rust AST of heat_advance leaves them in the array under Evidentc.Rust.IndexedFnDef.run"⟩,
  ⟨"wgsl_ast_denotes_model", .proven, "HeatGrid.stepWgsl_eval, HeatGrid.advanceWgsl_run",
    s!"the WGSL AST of heat_step returns the cells of HeatGrid.next P u on every state u of {P.n} cells under Evidentc.Wgsl.ArrayFnDef.eval, and the WGSL AST of heat_advance leaves them in the array behind its pointer under Evidentc.Wgsl.IndexedFnDef.run, for every outcome of an out-of-bounds access"⟩,
  ⟨"rust_semantics_faithful", .assumed, "Rust reference (Array expressions, Array and slice indexing expressions, Assignment expressions, Type cast expressions, Iterator loops, Range expressions, Block expressions) and the documentation of the u32 methods of the Rust standard library",
    "Evidentc.Rust.ArrayFnDef.eval and Evidentc.Rust.IndexedFnDef.run agree with rustc on the emitted subset: u32 parameters, u32 literals, the u32 methods wrapping_add and wrapping_mul (modulo 2^32) on a receiver that reads a variable, >> by a literal below 32 (logical shift), let bindings of u32 values, an array expression of u32 values as the tail expression of a function returning [u32; N], and, in place, a parameter &mut [u32; N], let bindings of its words read as state[k] with a literal k or state[e as usize] with a u32 expression e, assignments state[k] = v to single words, let mut and assignment of a u32 variable, and the loop for i in 0..Mu32 { ... }; an index out of range panics"⟩,
  ⟨"rust_printer_faithful", .assumed, "none: Evidentc.Rust.ArrayFnDef.print and Evidentc.Rust.IndexedFnDef.print are not proven to print text that parses back to the same AST",
    "the printed Rust functions are the ASTs that the proofs are about; check.sh only checks that rustc parses and type-checks the printed file"⟩,
  ⟨"wgsl_semantics_faithful", .assumed, "WGSL specification (W3C Candidate Recommendation Draft, 28 November 2026, https://www.w3.org/TR/2026/CRD-WGSL-20261128/): § 8.8 Arithmetic Expressions and § 6.2.3 Integer Types for u32 + and * (modulo 2^32), § 8.1.1 const Expressions, § 8.10 Bit Expressions for >>, § 6.2.9 Array Types and § 17.1.2.1 for array<u32, N>(...), § 9.4.10 Return Statement, § 6.5.3 Reference and Pointer Types and § 14.3 Address Spaces for ptr<function, array<u32, N>>, § 8.15 Indirection Expression, § 8.5.3 Array Access Expression, § 6.5.5 Valid and Invalid Memory References, § 6.5.7 Out-of-Bounds Access, § 7.2.3 let Declarations, § 7.3 var Declarations, § 9.2.1 Simple Assignment, § 9.4.4 For Statement",
    "Evidentc.Wgsl.ArrayFnDef.eval and Evidentc.Wgsl.IndexedFnDef.run agree with WGSL on the emitted subset: u32 parameters, u32 literals, u32 + and * modulo 2^32 with an operand that reads a variable (not a const-expression), u32 >> of a variable expression by a u32 literal below 32 (logical shift), let declarations of u32 values, return of array<u32, N>(...), and, in place, a parameter ptr<function, array<u32, N>>, let declarations of the words read as (*state)[e] with a u32 expression e, assignments (*state)[e] = v to single words, var declarations and assignments of u32 variables, and the loop for (var i = 0u; i < Mu; i++) { ... }; an access out of range has one of the outcomes of § 6.5.7, which the semantics takes as a parameter"⟩,
  ⟨"wgsl_printer_faithful", .assumed, "none: Evidentc.Wgsl.ArrayFnDef.print and Evidentc.Wgsl.IndexedFnDef.print are not proven to print text that parses back to the same AST",
    "the printed WESL functions are the ASTs that the proofs are about; check.sh only checks that naga parses and validates the printed file"⟩,
  testedOr ⟨"rust_output_parses", .tested, "check.sh, through scripts/check-generated.sh rust: rustc --edition=2021 --crate-type lib -Dwarnings (full library build) on `generate rust`",
    "the emitted Rust file parses and type-checks without warnings on the rustc used"⟩,
  testedOr ⟨"wesl_output_validates", .tested, "check.sh, through scripts/check-generated.sh wgsl: naga --input-kind wgsl (naga-cli 30.0.2) on `generate wesl`",
    "the emitted WESL uses no WESL-only syntax and parses and validates as a WGSL module with the naga version used. Says nothing about other WGSL implementations or about the values computed on a GPU"⟩,
  testedOr ⟨"reference_matches_python", .tested, "check_vectors.py: a direct Python implementation of the step and the boundary rule against `generate vectors`",
    s!"HeatGrid.next evaluated by compiled Lean equals the Python implementation on the {(vectorStates P).length} states of `generate vectors`"⟩,
  testedOr ⟨"cpu_matches_reference", .tested, "vectors_cpu.rs against `generate vectors`",
    s!"the compiled Rust heat_step and heat_advance equal the reference on the {(vectorStates P).length} states of `generate vectors`"⟩,
  testedOr (cpuGpuAgreement P "cpu_gpu_agreement_rust"),
  testedOr (cpuGpuAgreement P "cpu_gpu_agreement_wesl"),
  ⟨"gpu_values_other_platforms", .unknown, "none",
    "the values the WGSL functions compute on other drivers or on GPU hardware are not tested"⟩
  ]

def rustText (P : Params) (step : Rust.ArrayFnDef) (adv : Rust.IndexedFnDef) : String :=
  "//! One explicit step of the 1-D heat equation on a grid of " ++ toString P.n ++ " u32 cells, in fixed\n" ++
  "//! point. Generated by takakazu; do not edit.\n//!\n" ++
  "//! " ++ formula P ++ ".\n//! Boundary rule: " ++ boundaryText P.boundary ++ ".\n\n" ++
  "/// The cells after one step, from the cells `u0` to `u" ++ toString (P.n - 1) ++ "`. Lean theorem\n" ++
  "/// HeatGrid.stepRust_eval: the Rust AST of this function returns HeatGrid.next on every state.\n" ++
  step.print ++ "\n\n" ++
  "/// Replaces the cells in `state` by the cells after one step, as `heat_step` does, with a\n" ++
  "/// loop over the cells. Lean theorem HeatGrid.advanceRust_run: the Rust AST of this function\n" ++
  "/// leaves HeatGrid.next in the array, on every state, and no index is out of range.\n" ++
  adv.print ++ "\n"

def weslText (P : Params) (step : Wgsl.ArrayFnDef) (adv : Wgsl.IndexedFnDef) : String :=
  "// One explicit step of the 1-D heat equation on a grid of " ++ toString P.n ++ " u32 cells, in fixed\n" ++
  "// point. Generated by takakazu; do not edit.\n//\n" ++
  "// " ++ formula P ++ ".\n// Boundary rule: " ++ boundaryText P.boundary ++ ".\n//\n" ++
  "// heat_step returns the cells after one step, and heat_advance replaces the cells behind its\n" ++
  "// pointer by them, with a loop over the cells. Lean theorems HeatGrid.stepWgsl_eval and\n" ++
  "// HeatGrid.advanceWgsl_run: the WGSL ASTs of these functions return, and leave in the array,\n" ++
  "// HeatGrid.next on every state; no index of heat_advance is out of range.\n" ++
  step.print ++ "\n\n" ++ adv.print ++ "\n"

/-- The static cost of the emitted functions (`Evidentc.Cost`), as the manifest member `cost` at
nesting depth `depth`. -/
def costMember (depth : Nat) (rStep : Rust.ArrayFnDef) (rAdv : Rust.IndexedFnDef)
    (wStep : Wgsl.ArrayFnDef) (wAdv : Wgsl.IndexedFnDef) : String :=
  Cost.manifestMember depth [Cost.ofRustArray rStep, Cost.ofRustIndexed rAdv]
    [Cost.ofWgslArray wStep, Cost.ofWgslIndexed wAdv]

/-- The target and the layer of the claims of this manifest that `Report.place` does not
place. -/
def places : String → Option (Report.Target × Report.Layer)
  | "stability" | "stability_condition_needed" => some (.shared, .model)
  | "loop_matches_model" | "rewrites_keep_value" => some (.shared, .lowering)
  | "indices_in_range_rust" => some (.rust, .lowering)
  | "indices_in_range_wesl" => some (.wesl, .lowering)
  | "cpu_gpu_agreement_rust" => some (.rust, .execution)
  | "cpu_gpu_agreement_wesl" => some (.wesl, .execution)
  | _ => none

#guard testedParams.all fun P => Report.allPlaced places (claims P)

def manifest (P : Params) (cost rewrites : String) : Except String String := do
  return Json.objectLines 0 [
    ("model", Json.str "one explicit (forward Euler, central difference) step of the 1-D heat equation in fixed point"),
    ("parameters", Json.inlineObject [
      ("cells", toString P.n), ("p", toString P.p), ("s", toString P.s),
      ("boundary", Json.str P.boundary.text)]),
    ("step", Json.str (formula P)),
    ("boundary_rule", Json.str (boundaryText P.boundary)),
    ("side_condition", Json.inlineObject [
      ("condition", Json.str "2p <= 2^s (r = p / 2^s <= 1/2), s < 32"),
      ("holds", if P.stable then "true" else "false"),
      ("input_range", Json.str s!"every cell below 2^(32 - s) = {2 ^ (32 - P.s)}")]),
    ("cost", cost),
    ("rewrites", rewrites),
    ("claims", (← Report.placedClaimsJson 1 places (claims P)))]

structure Options where
  params : Params := defaultParams
  require : Option String := none

partial def parseOptions (o : Options) : List String → Except String (Options × List String)
  | "--n" :: v :: rest => do parseOptions { o with params.n := ← nat v } rest
  | "--p" :: v :: rest => do parseOptions { o with params.p := ← nat v } rest
  | "--s" :: v :: rest => do parseOptions { o with params.s := ← nat v } rest
  | "--boundary" :: "held" :: rest => parseOptions { o with params.boundary := .held } rest
  | "--boundary" :: "reflecting" :: rest => parseOptions { o with params.boundary := .reflecting } rest
  | "--require" :: spec :: rest => parseOptions { o with require := some spec } rest
  | args => pure (o, args)
where
  nat (v : String) : Except String Nat :=
    match v.toNat? with
    | some k => pure k
    | none => throw s!"not a natural number: {v}"

def usage : String :=
  "usage: generate [--n N] [--p P] [--s S] [--boundary held|reflecting] [--require SPEC] " ++
  "(rust | wesl | vectors | manifest | cost | check SPEC)"

def main (args : List String) : IO UInt32 := do
  let (o, cmd) ← match parseOptions {} args with
    | .ok r => pure r
    | .error e => IO.eprintln e; IO.eprintln usage; return 2
  let P := o.params
  if P.n = 0 ∨ P.n > maxCells ∨ P.s ≥ 32 then
    IO.eprintln s!"parameters outside the model: need 1 ≤ n ≤ {maxCells} and s < 32 ({P.describe})"
    return 2
  let (prog, log) := (program P).rewrite
  let (iprog, ilog) := (loopProgram P).rewrite stateName
  let rewrites := Json.objectLines 1 [
    ("note", Json.str ("for heat_step, " ++ Ir.Log.note ++
      (if log.horner = 0 then "" else Ir.Log.hornerNote) ++ "; for heat_advance, " ++
      Ir.IndexedProgram.rewriteNote)),
    (stepFnName, log.json), (advanceFnName, ilog.json)]
  let lowered : Except String _ := do
    pure (← prog.toRust? stepFnName, ← iprog.toRust? advanceFnName stateName,
      ← prog.toWgsl? stepFnName, ← iprog.toWgsl? advanceFnName stateName)
  let (rStep, rAdv, wStep, wAdv) ← match lowered with
    | .ok r => pure r
    | .error e => IO.eprintln s!"the checked lowering refused the program: {e}"; return 1
  if let some spec := o.require then
    let unmet ← IO.ofExcept (unmetRequirements (claims P) spec)
    unless unmet.isEmpty do
      IO.eprintln s!"requirements unmet for {P.describe}; nothing generated:"
      for u in unmet do IO.eprintln s!"  {u}"
      return 1
  match cmd with
  | ["rust"] => IO.print (rustText P rStep rAdv); pure 0
  | ["wesl"] => IO.print (weslText P wStep wAdv); pure 0
  | ["vectors"] =>
    IO.println s!"params {P.n} {P.p} {P.s} {P.boundary.text}"
    for u in vectorStates P do
      IO.println (" ".intercalate ((u ++ next P u).map (toString ·.toNat)))
    pure 0
  | ["manifest"] => IO.println (← IO.ofExcept (manifest P (costMember 1 rStep rAdv wStep wAdv) rewrites)); pure 0
  | ["cost"] => IO.println (costMember 0 rStep rAdv wStep wAdv); pure 0
  | ["check", spec] => runCheck (claims P) spec
  | _ => IO.eprintln usage; pure 2
