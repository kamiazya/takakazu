import EndToEndRequest
import ConformanceHarness.Verdict
import Evidentc

/-!
Report. Prints the manifest of the experiment; for a suite (the requests of one model for one
target), the test specification of `conformance-harness` whose contracts are the requests'
guarantees, and the source text of the artifacts that `compile` returns, or the reason a
request is refused (exit code 1).

Usage: `lake exe report (manifest | spec SUITE | source SUITE | lean-run SUITE VECTORS DUMP)`.

`lean-run` evaluates the target ASTs of a suite in Lean on a vectors file and decides the run
with the verdict of `conformance-harness`; it is the AST semantics, not an execution on the
target.
-/

open Evidentc EndToEndRequest ConformanceHarness

def describe {t : Target} : Unsupported t → String
  | .guarantee req prov =>
    s!"unsupported: the guarantee {req.name} is not implied by the adapter's {prov.name}"
  | .frontend d => s!"unsupported: {d}"
  | .precondition d is => s!"unsupported: {d} ({is.length} issues of the adapter)"

/-- The requests of one model for one target, with the layout of the model's vectors file: the
number of fields of a line, the input fields, and the result fields of each request. -/
structure Suite where
  model : String
  fields : Nat
  inputs : List Nat
  ops : List (CompilationRequest × List Nat)

def xoshiroRustSuite : Suite :=
  ⟨"xoshiro128-output", 4, [0, 1], [(plusPlusRust, [2]), (starStarRust, [3])]⟩

def xoshiroWgslSuite : Suite :=
  ⟨"xoshiro128-output", 4, [0, 1], [(plusPlusWgsl, [2]), (starStarWgsl, [3])]⟩

def swarRustSuite : Suite := ⟨"swar-byte-eq", 3, [0, 1], [(byteEqRust, [2])]⟩

def swarWgslSuite : Suite := ⟨"swar-byte-eq", 3, [0, 1], [(byteEqWgsl, [2])]⟩

/-- The mutant of xoshiro128++ with the unchanged xoshiro128**, against the vectors of the
model. -/
def mutantRustSuite : Suite :=
  ⟨"xoshiro128-output", 4, [0, 1], [(plusPlusMutantRust, [2]), (starStarRust, [3])]⟩

def mutantWgslSuite : Suite :=
  ⟨"xoshiro128-output", 4, [0, 1], [(plusPlusMutantWgsl, [2]), (starStarWgsl, [3])]⟩

def suites : List (String × Suite) := [
  ("xoshiro128-output.rust", xoshiroRustSuite), ("xoshiro128-output.wgsl", xoshiroWgslSuite),
  ("swar-byte-eq.rust", swarRustSuite), ("swar-byte-eq.wgsl", swarWgslSuite),
  ("mutant.rust", mutantRustSuite), ("mutant.wgsl", mutantWgslSuite)]

def nums (xs : List Nat) : String := " ".intercalate (xs.map toString)

def spec (s : Suite) : String :=
  "\n".intercalate ([s!"model {s.model}", s!"fields {s.fields}", s!"inputs {nums s.inputs}"] ++
    s.ops.map fun (r, fs) => s!"op {r.name} {r.guarantee.name} {nums fs}")

def source (s : Suite) : Except String String := do
  let texts ← s.ops.mapM fun (r, _) =>
    match compile r with
    | .ok a => pure a.text
    | .error u => throw s!"{r.name}: {describe u}"
  pure ("\n\n".intercalate texts)

/-- Evaluates each request's AST, with the AST semantics of its adapter, on the lines of a
vectors file, and decides each case with `classify` and the run with `verdict` of
`conformance-harness`, every operation required. A request reads the first inputs of a line, as
many as its model has parameters. Prints the lines of the Rust runner's report that `check.sh`
reads, and returns the dump of the observations in the runner's format. -/
def leanRun (s : Suite) (vectors : String) : Except String (List String × String) := do
  let fns ← s.ops.mapM fun (r, fs) =>
    match compile r with
    | .ok a => pure ((r.name, r.guarantee, r.model.params.length), fs,
        fun (args : List (BitVec 32)) => r.target.adapter.eval a.ast args)
    | .error u => throw s!"{r.name}: {describe u}"
  let lines := (vectors.splitOn "\n").filter (· ≠ "")
  let mut results : Array Result := #[]
  let mut dump : Array String := #[]
  let mut counts : Array (Nat × Nat) := fns.toArray.map fun _ => (0, 0)
  for (line, n) in lines.zip (List.range lines.length) do
    let ws ← (line.splitOn " ").mapM fun t =>
      match t.toNat? with
      | some v => pure v
      | none => throw s!"vectors line {n + 1}: not a number: {t}"
    if ws.length ≠ s.fields then throw s!"vectors line {n + 1}: {ws.length} fields"
    let inputs := s.inputs.map fun i => BitVec.ofNat 32 (ws.getD i 0)
    for (((name, contract, arity), fs, f), k) in fns.zip (List.range fns.length) do
      let got := obs (f (inputs.take arity))
      let want := Obs.value (fs.map fun i => UInt32.ofNat (ws.getD i 0))
      let o := classify true true true contract want (some got)
      results := results.push ⟨name, o⟩
      let (p, q) := counts[k]!
      counts := counts.set! k (if o == .passed then (p + 1, q) else (p, q + 1))
      let shown := match got with
        | .value vs => "v " ++ " ".intercalate (vs.map fun (v : UInt32) => toString v.toNat)
        | .failure => "fail"
      dump := dump.push s!"{n + 1} {name} {shown}"
  let mut out : List String := []
  let mut passed := 0
  for (((name, contract, _), _, _), (p, q)) in fns.zip counts.toList do
    passed := passed + p
    out := out ++ [s!"op {name} ({contract.name}): {p + q} cases: {p} passed, {q} failed, 0 unsupported, 0 skipped, 0 unavailable"]
  let total := results.size
  out := out ++ [s!"model {s.model}: {lines.length} vectors lines, {fns.length} operations",
    s!"cases: {total}: {passed} passed, {total - passed} failed, 0 unsupported, 0 skipped, 0 unavailable",
    s!"verdict: {(verdict (fns.map (·.1.1)) results.toList).name}"]
  pure (out, "\n".intercalate dump.toList ++ "\n")

def claims : List Claim := [
  ⟨"strict_compilation", .proven, "EndToEndRequest.compile_sound, EndToEndRequest.compile_ok_inv, EndToEndRequest.compile_ok, EndToEndRequest.compile_agree, EndToEndRequest.implies_sound, EndToEndRequest.exactBits_obs_some, TargetCapabilities.OpenAdapter.toPass_exact, citing ModelFrontend.Model.toProgram_eval, TransformComposition.Pass.Exact.comp, TransformComposition.Pass.Exact.eval_eq, TargetCapabilities.OpenAdapter.sound",
    "for every compilation request (a model of the frontend's term language, a target: an open adapter with an exact pass before it and a bridge from the pass's postcondition to the adapter's legality, a function name and a required comparator contract), what compile returns evaluates, on every list of arguments of the length of the model's parameters, to the model's denotation; the required contract accepts its observation where the model's is expected; and its text is the adapter's printer applied to it. compile returns an artifact exactly when the guarantee is implied by exact bits, the frontend translates the model and the program meets the pass's precondition. Two compiled requests of one model agree on every such input, whatever their targets. The statements are about the target AST"⟩,
  ⟨"strict_refusal", .proven, "EndToEndRequest.compile_guarantee_unsupported, EndToEndRequest.compile_illegal_unsupported, EndToEndRequest.compile_frontend_unsupported, EndToEndRequest.compile_ok_inv",
    "for every request, a required contract that exact bits do not imply (a tolerance in ulps, which rejects NaN words, or a declared failure) is refused with the required and the provided contract; a model that the frontend's translation refuses is refused with its diagnostic; a model whose program, after the pass, is not legal for the adapter is refused; compile has no other outcome than an artifact or such a reason (the type of its result), and substitutes no other target, guarantee or program: an artifact belongs to the requested target by its type, and holds the frontend's program of the requested model, the requested pass's output of it and the requested target's AST of that, under a guarantee implied by exact bits (compile_ok_inv)"⟩,
  ⟨"instances_by_composition", .proven, "EndToEndRequest.plusPlusRust_e2e, EndToEndRequest.starStarRust_e2e, EndToEndRequest.plusPlusWgsl_e2e, EndToEndRequest.starStarWgsl_e2e, EndToEndRequest.byteEqRust_e2e, EndToEndRequest.byteEqWgsl_e2e, citing EndToEndRequest.compile_ok, EndToEndRequest.compile_sound, ModelFrontendModels.plusPlus_toChecked, ModelFrontendModels.starStar_toChecked, ModelFrontendModels.byteEq_toChecked, ModelFrontendModels.plusPlusModel.denote_eq, ModelFrontendModels.starStarModel.denote_eq, ModelFrontendModels.byteEqModel.denote_eq, ModelFrontendModels.plusPlus_eq_reference, ModelFrontendModels.starStar_eq_reference",
    "the requests of the xoshiro128++ and xoshiro128** output functions and of the SWAR byte comparison, read by model-frontend-models, for the open Rust and WGSL adapters after the rewrite, with the guarantee exact bits, compile; their ASTs return the reference of xoshiro128-output, or the SWAR definition read by the frontend, on every input; by the theorems of the request and the existing theorems of the models, with no proof about the programs or ASTs. That the SWAR definition computes the byte mask of swar-byte-eq is its existing theorem ModelFrontendModels.byteEq_spec, not cited here"⟩,
  ⟨"negative_controls", .proven, "EndToEndRequest.Negative.ulps_refused, EndToEndRequest.Negative.declaredFailure_refused, EndToEndRequest.Negative.nanEqual_accepted, EndToEndRequest.Negative.shadow_refused, EndToEndRequest.Negative.shiftBy_refused, EndToEndRequest.Negative.rotlZeroModel.denote_eq, EndToEndRequest.Negative.rotlZero_refused, EndToEndRequest.Negative.rotlZero_wgsl_illegal, EndToEndRequest.Negative.idPass_no_bridge, EndToEndRequest.plusPlusMutantModel.denote_eq, EndToEndRequest.plusPlusMutant_agree, EndToEndRequest.plusPlusMutant_ne",
    "a request with the guarantee ulps:0 (Rust) or declared-failure (WGSL) is refused with the required and the provided contract exact-bits, and one with nan-equal compiles; a model whose let binds a parameter's name again is refused with the frontend's diagnostic; a shift by a BitVec 32 amount is refused for both targets with the IR check's diagnostic and the issue shiftByAmountRange; a rotation by 0 is refused for both targets with the IR check's diagnostic, with no issue of the Rust adapter and the WGSL adapter's issue wgslRotationEmulation, and for WGSL also by compile_illegal_unsupported; no bridge exists from the identity pass, which establishes True, to the WGSL adapter's legality; the xoshiro128++ definition with a rotation by 8 compiles for Rust and WGSL, whose ASTs agree on every input, and it differs from the reference on (1, 0)"⟩,
  ⟨"elaboration_controls", .tested, "lake build of EndToEndRequest.Negative (Lean 4.19.0): two #guard_msgs blocks that require the stated errors; check.sh shows that the block of the target fails once its pass and bridge are replaced by the rewrite and legalFor_of_checked",
    "the command model_frontend refuses a conditional, so no model and no request exist for it; a target with the identity pass of transform-composition before the WGSL adapter and the identity as its bridge does not elaborate, with Lean 4.19.0; an elaboration error is not a theorem, and the message text is that of this Lean version"⟩,
  ⟨"execution", .tested, "check.sh: the Rust text that compile returns, compiled by rustc and run by the conformance runner of conformance-harness (runner/harness.rs, included unchanged, with the adapters runner/rust_xoshiro128_output.rs and runner/rust_swar_byte_eq.rs), the records checked by its verify_record.py; the WGSL text validated by scripts/check-generated.sh wgsl; the WGSL ASTs evaluated in Lean by report lean-run and decided by ConformanceHarness.classify and verdict; with rustc 1.97.1 and naga-cli 30.0.2 on x86_64 Linux",
    "on the 1008 lines of the vectors of xoshiro128-output, accepted first by its check_vectors.py (1008 lines equal), xoshiro128 output in Rust: 2016 cases, 2016 passed, verdict pass; its WGSL text validated by naga; its WGSL ASTs in Lean: 2016 cases, 2016 passed, verdict pass, agreeing with the Rust run on 2016 cases. On the 4106 lines of the vectors of swar-byte-eq, accepted first by its check_vectors.py (4106 lines equal), the SWAR byte comparison in Rust: 4106 cases, 4106 passed, verdict pass; its WGSL text validated by naga; its WGSL AST in Lean: 4106 cases, 4106 passed, verdict pass, agreeing with the Rust run on 4106 cases. The contracts are those of the requests (exact-bits). The WGSL runs are the Lean semantics of the ASTs, not a GPU. One run on these inputs, not a statement about other inputs"⟩,
  ⟨"mutant_control", .tested, "check.sh: the requests of the mutant (xoshiro128++ with a rotation by 8) for Rust and WGSL, run as in the claim execution against the vectors of xoshiro128-output, with rustc 1.97.1 and naga-cli 30.0.2 on x86_64 Linux",
    "the mutant in Rust: 1004 of 1008 cases of xoshiro128pp_output failed, verdict fail; its WGSL ASTs in Lean: 1004 failed, verdict fail; the Rust run and the WGSL ASTs agree on 2016 cases. Agreement of the targets is not an input of the verdict"⟩,
  ⟨"reuse_counts", .tested, "check.sh: count.py on the declarations listed in reuse.txt, and the non-comment lines of the runner adapters",
    "xoshiro128 output: before 56 lines and 12 theorems in 18 declarations, after 54 lines and 8 theorems in 18 declarations. SWAR byte comparison: before 33 lines and 6 theorems in 9 declarations, after 22 lines and 3 theorems in 9 declarations. Each target adds 7 (Rust) and 7 (WGSL) lines and no theorem; the Rust runner adapters have 29 (xoshiro128 output) and 28 (SWAR) lines. Before is what each model's experiment writes to reach Rust and WGSL, after the definitions read by the frontend, the existing theorems cited and the requests; the counts are a proxy for the work of writing them, not a measurement of it, and the before of the SWAR comparison proves the byte mask, the after the SWAR definition"⟩,
  ⟨"rust_semantics_faithful", .assumed, "the claim of the same name in the manifests of the experiments that use the shared lowering, for example xoshiro128-output",
    "Evidentc.Rust.U32FnDef.eval agrees with rustc on the emitted subset, and the printer prints the AST; the end-to-end theorems are about the AST"⟩,
  ⟨"wgsl_semantics_faithful", .assumed, "the claim of the same name in the manifests of the experiments that use the shared lowering, for example xoshiro128-output",
    "Evidentc.Wgsl.U32FnDef.eval agrees with WGSL on the emitted subset, and the printer prints the AST; the end-to-end theorems and the Lean runs of the WGSL ASTs are about the AST"⟩,
  ⟨"not_shown", .unknown, "none",
    "not shown: execution of the WGSL artifacts on a GPU; that rustc and naga accept every artifact that compile returns; whether the request reduces the work of adding a model or a target (the counts are a proxy); requests for other families, declared failures of a model, approximate guarantees, several results or loops; a guarantee provided by an adapter weaker than exact equality: OpenAdapter.offers states the relation an open adapter offers, and the open Rust and WGSL adapters offer exact (openAdapters_offer of target-capabilities), but every open adapter keeps the obligation sound, equality of results, so an adapter whose results satisfy only a weaker relation (equality up to NaN, a tolerance) is not an OpenAdapter, and the request does not consult offers"⟩
]

-- Every claim id is used once.
#guard claimsWellFormed claims []

def manifest : String :=
  Json.objectLines 0 [
    ("model", Json.str "a strict compilation request over the model frontend, the pass contract, the open target adapters and the comparator contracts, with its end-to-end theorem composed from theirs"),
    ("claims", claimsJson 1 claims)]

def main (args : List String) : IO UInt32 := do
  match args with
  | ["manifest"] => IO.println manifest; pure 0
  | [cmd, name] =>
    match suites.lookup name, cmd with
    | some s, "spec" => IO.println (spec s); pure 0
    | some s, "source" =>
      match source s with
      | .ok t => IO.println t; pure 0
      | .error e => IO.eprintln e; pure 1
    | _, _ => IO.eprintln s!"unknown suite or command: {cmd} {name}"; pure 2
  | ["lean-run", name, vectors, dumpPath] =>
    match suites.lookup name with
    | none => IO.eprintln s!"unknown suite: {name}"; pure 2
    | some s =>
      match leanRun s (← IO.FS.readFile vectors) with
      | .ok (out, d) =>
        IO.println "target lean: the AST semantics of the adapter, evaluated in Lean (not a GPU)"
        for l in out do IO.println l
        IO.FS.writeFile dumpPath d
        pure 0
      | .error e => IO.eprintln e; pure 2
  | _ => IO.eprintln "usage: report (manifest | spec SUITE | source SUITE | lean-run SUITE VECTORS DUMP)"; pure 2
