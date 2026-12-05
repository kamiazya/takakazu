import EndToEndRequest
import Evidentc

/-!
Report. Prints the manifest of the experiment; for a suite (the requests of one model for one
target), the test specification of `conformance-harness` whose contracts are the requests'
guarantees, and the source text of the artifacts that `compile` returns, or the reason a
request is refused (exit code 1).

Usage: `lake exe report (manifest | spec SUITE | source SUITE)`.
-/

open Evidentc EndToEndRequest ConformanceHarness

/-- The names of the contracts in a specification of `conformance-harness` (as its `Main.lean`
names them, which is not a library module). -/
def contractName : Contract → String
  | .exactBits => "exact-bits"
  | .nanEqual => "nan-equal"
  | .ulps k => s!"ulps:{k}"
  | .declaredFailure => "declared-failure"

def describe {t : Target} : Unsupported t → String
  | .guarantee req prov =>
    s!"unsupported: the guarantee {contractName req} is not implied by the adapter's {contractName prov}"
  | .frontend d => s!"unsupported: {d}"
  | .precondition d is => s!"unsupported: {d} ({is.length} issues of the adapter)"

/-- The requests of one model for one target, with the layout of the model's vectors file: the
number of fields of a line, the input fields, and the result fields of each request. -/
structure Suite where
  model : String
  fields : Nat
  inputs : List Nat
  ops : List (CompilationRequest × List Nat)

def suites : List (String × Suite) := [
  ("xoshiro128-output.rust", ⟨"xoshiro128-output", 4, [0, 1],
    [(plusPlusRust, [2]), (starStarRust, [3])]⟩)
]

def nums (xs : List Nat) : String := " ".intercalate (xs.map toString)

def spec (s : Suite) : String :=
  "\n".intercalate ([s!"model {s.model}", s!"fields {s.fields}", s!"inputs {nums s.inputs}"] ++
    s.ops.map fun (r, fs) => s!"op {r.name} {contractName r.guarantee} {nums fs}")

def source (s : Suite) : Except String String := do
  let texts ← s.ops.mapM fun (r, _) =>
    match compile r with
    | .ok a => pure a.text
    | .error u => throw s!"{r.name}: {describe u}"
  pure ("\n\n".intercalate texts)

def claims : List Claim := [
  ⟨"strict_compilation", .proven, "EndToEndRequest.compile_sound, EndToEndRequest.compile_ok_inv, EndToEndRequest.compile_ok, EndToEndRequest.implies_sound, EndToEndRequest.exactBits_obs_some, TargetCapabilities.OpenAdapter.toPass_exact, citing ModelFrontend.Model.toProgram_eval, TransformComposition.Pass.Exact.comp, TransformComposition.Pass.Exact.eval_eq, TargetCapabilities.OpenAdapter.sound",
    "for every compilation request (a model of the frontend's term language, a target: an open adapter with an exact pass before it and a bridge from the pass's postcondition to the adapter's legality, a function name and a required comparator contract), what compile returns evaluates, on every list of arguments of the length of the model's parameters, to the model's denotation; the required contract accepts its observation where the model's is expected; and its text is the adapter's printer applied to it. compile returns an artifact exactly when the guarantee is implied by exact bits, the frontend translates the model and the program meets the pass's precondition. The statements are about the target AST"⟩,
  ⟨"strict_refusal", .proven, "EndToEndRequest.compile_guarantee_unsupported, EndToEndRequest.compile_illegal_unsupported",
    "for every request, a required contract that exact bits do not imply (a tolerance in ulps, which rejects NaN words, or a declared failure) is refused with the required and the provided contract; a model whose program, after the pass, is not legal for the adapter is refused; compile has no other outcome than an artifact or such a reason, and substitutes no other target, guarantee or program"⟩,
  ⟨"xoshiro128_rust", .proven, "EndToEndRequest.plusPlusRust_e2e, EndToEndRequest.starStarRust_e2e, citing EndToEndRequest.compile_ok, EndToEndRequest.compile_sound, ModelFrontendModels.plusPlus_toChecked, ModelFrontendModels.starStar_toChecked, ModelFrontendModels.plusPlusModel.denote_eq, ModelFrontendModels.starStarModel.denote_eq, ModelFrontendModels.plusPlus_eq_reference, ModelFrontendModels.starStar_eq_reference",
    "the requests of the xoshiro128++ and xoshiro128** output functions read by model-frontend-models, for the open Rust adapter after the rewrite, with the guarantee exact bits, compile, and their Rust ASTs return the reference of xoshiro128-output on every input; by the theorems of the request and the existing theorems of the models, with no proof about the programs or ASTs"⟩,
  ⟨"xoshiro128_rust_run", .tested, "check.sh: the conformance runner of conformance-harness (runner/harness.rs, included unchanged) with runner/rust_xoshiro128_output.rs on the Rust text that compile returns, with rustc 1.97.1 on x86_64 Linux",
    "on the 1008 lines of the vectors of xoshiro128-output, accepted first by its check_vectors.py (1008 lines equal), under the specification that report spec prints from the requests (exact-bits): 2016 cases, 2016 passed, 0 mismatched words, verdict pass; the record of the run is verified by verify_record.py of conformance-harness. One run on these inputs, not a statement about other inputs"⟩,
  ⟨"rust_semantics_faithful", .assumed, "the claim of the same name in the manifests of the experiments that use the shared lowering, for example xoshiro128-output",
    "Evidentc.Rust.U32FnDef.eval agrees with rustc on the emitted subset, and the printer prints the AST; the end-to-end theorems are about the AST"⟩,
  ⟨"not_shown", .unknown, "none",
    "not shown yet: the WGSL requests, the SWAR byte comparison, the negative controls and the counts of the pre-registration"⟩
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
  | _ => IO.eprintln "usage: report (manifest | spec SUITE | source SUITE)"; pure 2
