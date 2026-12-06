import TypedFailureRequest
import ConformanceHarness.Verdict
import Evidentc

/-!
Report. Prints the manifest; for a suite (the two programs of one request, or of a control, for
one target), the source text of its two functions; the outcomes that its ASTs read back in Lean
on a vectors file; and the judgement of a dump of outcomes against the expected ones of the
vectors.

Usage: `lake exe report (manifest | source SUITE | lean-run SUITE VECTORS | judge SUITE VECTORS DUMP)`.

The comparator contract of a case is this experiment's: the observed outcome is accepted when it
is the expected one, the same value or the same failure name with the same payload
(`accepts`). Each case is `passed` or `failed`, or `skipped` when no outcome was observed, and
`ConformanceHarness.verdict` decides the run, with the suite's operation required.
`lean-run` is the AST semantics of the adapter, not an execution on the target.
-/

open Evidentc Evidentc.Outcomes TypedFailureRequest TypedFailureRequest.Negative
open EndToEndRequest (Target rustTarget wgslTarget)

def describe {t : Target} : TypedFailureRequest.Unsupported t → String
  | .guarantee req prov => s!"unsupported: the guarantee {req.name} is not implied by {prov.name}"
  | .failureNotAllowed n _ w => s!"unsupported: the failure {n} is not allowed (witness {w})"
  | .unmet os => s!"unsupported: unmet obligations {os}"
  | .spaceNotCovered n k =>
    s!"unsupported: the requested space has argument lists of length {n}, the model has {k} parameters"
  | .frontend d | .fragment d => s!"unsupported: {d}"
  | .precondition p d is => s!"unsupported: the {p} program: {d} ({is.length} issues)"

structure Suite where
  op : String
  arity : Nat
  target : Target
  art : Except String (Artifact target)

def suite (op : String) (arity : Nat) (t : Target)
    (e : Except (TypedFailureRequest.Unsupported t) (Artifact t)) : Suite :=
  ⟨op, arity, t, e.mapError describe⟩

def targets : List (String × Target) := [("rust", rustTarget), ("wgsl", wgslTarget)]

def suites : List (String × Suite) := targets.flatMap fun (k, t) => [
  (s!"div.{k}", suite "checked_div" 2 t (compile (divRequest t))),
  (s!"divdiv.{k}", suite "checked_div_div" 3 t (compile (divDivRequest t))),
  (s!"hide.{k}", suite "checked_div" 2 t (assemble t "checked_div" hideStatus hideValue)),
  (s!"leanzero.{k}", suite "checked_div" 2 t (assemble t "checked_div" hideStatus leanZeroValue)),
  (s!"alwayserr.{k}",
    suite "checked_div" 2 t (assemble t "checked_div" alwaysErrStatus alwaysErrValue)),
  (s!"reversed.{k}",
    suite "checked_div_div" 3 t (assemble t "checked_div_div" reversedStatus reversedValue))]

def showOutcome : Option (Outcome W W) → String
  | some (.ok v) => s!"ok {v.toNat}"
  | some (.err n p) => s!"err {n} {p.toNat}"
  | none => "none"

/-- The inputs of a vectors line and the outcome after them. -/
def parseLine (arity : Nat) (n : Nat) (line : String) : Except String (List W × Outcome W W) := do
  let ts := line.splitOn " "
  let num (t : String) : Except String Nat :=
    match t.toNat? with
    | some v => pure v
    | none => throw s!"line {n}: not a number: {t}"
  let xs ← (ts.take arity).mapM num
  match ts.drop arity with
  | ["ok", v] => pure (xs.map (BitVec.ofNat 32), .ok (BitVec.ofNat 32 (← num v)))
  | ["err", name, p] => pure (xs.map (BitVec.ofNat 32), .err name (BitVec.ofNat 32 (← num p)))
  | _ => throw s!"line {n}: expected an outcome"

def lines (text : String) : List String := (text.splitOn "\n").filter (· ≠ "")

def leanRun (s : Suite) (vectors : String) : Except String String := do
  let a ← s.art
  let out ← (lines vectors).zipIdx.mapM fun (l, i) => do
    let (xs, _) ← parseLine s.arity (i + 1) l
    pure s!"{i + 1} {showOutcome (a.outcome xs)}"
  pure ("\n".intercalate out ++ "\n")

/-- The contract of a case: the observed outcome is the expected one. -/
def accepts (want got : Outcome W W) : Bool := want == got

def judge (s : Suite) (vectors dump : String) : Except String (List String) := do
  let vs := lines vectors
  let ds := lines dump
  if vs.length ≠ ds.length then throw s!"{vs.length} vectors lines, {ds.length} dump lines"
  let rs ← (vs.zip ds).zipIdx.mapM fun ((v, d), i) => do
    let (_, want) ← parseLine s.arity (i + 1) v
    let o : ConformanceHarness.Outcome :=
      match d.splitOn " " |>.drop 1 with
      | ["ok", w] => if accepts want (.ok (BitVec.ofNat 32 (w.toNat?.getD 0))) then .passed else .failed
      | ["err", n, p] =>
        if accepts want (.err n (BitVec.ofNat 32 (p.toNat?.getD 0))) then .passed else .failed
      | _ => .skipped
    pure (ConformanceHarness.Result.mk s.op o)
  let count (o : ConformanceHarness.Outcome) := (rs.filter (·.outcome == o)).length
  let summary := s!"{rs.length} cases: {count .passed} passed, {count .failed} failed, 0 unsupported, {count .skipped} skipped, 0 unavailable"
  pure [s!"op {s.op} (typed-outcome): {summary}",
    s!"verdict: {(ConformanceHarness.verdict [s.op] rs).name}"]

/-- The target and the layer of each claim of this manifest, as the placement table of the
manifests that place their claims (`Evidentc.Report.ManifestClaim`). -/
def places : String → Option (Report.Target × Report.Layer)
  | "typed_refusal" | "not_shown" => some (.shared, .model)
  | "admits_soundness" | "certified_division" | "select_paired" | "negative_controls" =>
    some (.shared, .lowering)
  | "no_change_without_failures" => some (.shared, .printing)
  | "rust_execution" | "rust_mutants" | "rust_semantics_faithful" => some (.rust, .execution)
  | "wgsl_ast_runs" | "wgsl_mutants" => some (.wesl, .lowering)
  | "wgsl_semantics_faithful" => some (.wesl, .execution)
  | _ => none

def claims : List Claim := [
  ⟨"typed_refusal", .proven, "TypedFailureRequest.compile_failureNotAllowed, TypedFailureRequest.compile_unmet, TypedFailureRequest.compile_spaceNotCovered, TypedFailureRequest.compile_ok_inv, TypedFailureRequest.Negative.divEmpty_refused, TypedFailureRequest.Negative.divKind_refused, TypedFailureRequest.Negative.divWide_refused",
    "for every request, a failure of the declaration derived from the model that the requirement does not allow by name and kind is refused as failureNotAllowed with its name, kind and witness, an unmet static obligation of Outcomes.unmet as unmet with their names, and a length of the requested space (the lengths that the request states and proves of allowed.space) that is not the number of the model's parameters as spaceNotCovered with that length and the number, in which case the declaration does not cover the requested space (not Decl.Covers); compile returns an artifact only when the guarantee is implied by exact bits, no failure is disallowed, no obligation is unmet, every length of the requested space is the number of parameters, both programs are generated and both meet the target pass's precondition (compile_ok_inv). a / b under a requirement with no failure, or with zeroDivisor of kind realization, is refused with zeroDivisor, mathematical and the witness [0, 0]; a / b under a requirement whose space is the argument lists of length 2 or 3 is refused with spaceNotCovered 3 2, and the declaration does not cover that space, at [0, 0, 0]"⟩,
  ⟨"admits_soundness", .proven, "TypedFailureRequest.compile_admits, TypedFailureRequest.compile_covers, TypedFailureRequest.covers_iff, TypedFailureRequest.programs_eval, TypedFailureRequest.gen_holds, TypedFailureRequest.isZero_val, TypedFailureRequest.eval_pad, TypedFailureRequest.admits_run, TypedFailureRequest.admits_eq, TypedFailureRequest.hasDiv_of_error, TypedFailureRequest.exp_run_ok, TypedFailureRequest.exp_run_noDiv, TypedFailureRequest.body_run_ok, TypedFailureRequest.body_run_noDiv, TypedFailureRequest.compileProgram_sound, citing EndToEndRequest.implies_sound, EndToEndRequest.exactBits_obs_some, TargetCapabilities.OpenAdapter.toPass_exact, TransformComposition.Pass.Exact.comp, TransformComposition.Pass.Exact.eval_eq, ModelFrontend.Model.toProgram_eval, ModelFrontend.lookup_agrees, ModelFrontend.agrees_paramEnv, Evidentc.Outcomes.staticCheck_parts, Evidentc.Outcomes.staticCheck_eq_true_iff_unmet_eq_nil",
    "for every request and every artifact that compile returns, on every list of arguments of the length of the model's parameters: the status AST and the value AST both have a value, the outcome read back from them (readback: ok for status 0, zeroDivisor with the value word otherwise) is admitted by the declaration derived from the model (Decl.Admits), every failure name it reports is allowed by the requirement, the declared failures are exactly the allowed ones (Decl.Allowed), and the required contract accepts each AST's observation where its program's is expected. The declaration covers the space that the requirement requests (Decl.Covers, decided by the lengths of the space: covers_iff), so every input of that space has the length of the parameters and the statements above hold on it: the domain is not narrowed. No proof per model. The statements are about the target ASTs; the wrapping into a Rust Result is outside them"⟩,
  ⟨"certified_division", .proven, "TypedFailureRequest.div_certified, TypedFailureRequest.div_compiles, TypedFailureRequest.divDiv_compiles, TypedFailureRequest.outcome_eq, TypedFailureRequest.divModel_run, citing FailureOutcomes.Examples.div_certified, FailureOutcomes.Examples.eval_div",
    "the requests of a / b and (a / b) / c, read by model_frontend, compile for the Rust and the WGSL target; for either target, the implementation that the artifacts of a / b read back on the pairs of failure-outcomes is Certified divReq divDecl: it is divImpl, so div_certified of failure-outcomes applies"⟩,
  ⟨"select_paired", .proven, "TypedFailureRequest.compile_paired, TypedFailureRequest.div_status_zero, TypedFailureRequest.Negative.hide_assembles, TypedFailureRequest.Negative.hide_not_admitted",
    "for every artifact that compile returns, wherever the status AST returns 0 the value AST returns the model's denotation, so the guard select(d == 0, 1, d) of each divisor d changes nothing where success is reported; for a / b, wherever the status AST returns 0, b is not 0 and the guard is b. The guarded value program with a status that always returns 0 passes the targets' check and is assembled for both, and the outcome it reads back at [1, 0], ok 1, is not admitted"⟩,
  ⟨"no_change_without_failures", .proven, "TypedFailureRequest.compile_noDiv_text, TypedFailureRequest.plusPlus_text_eq, citing EndToEndRequest.compile_ok_inv",
    "for every model with no division or remainder, the value text that compile returns is the text that EndToEndRequest.compile returns for the same model, target, name and guarantee; the xoshiro128++ output compiles under a requirement that allows no failure, with the text of EndToEndRequest.plusPlusRust and plusPlusWgsl"⟩,
  ⟨"negative_controls", .proven, "TypedFailureRequest.Negative.unguarded_refused, TypedFailureRequest.Negative.unguarded_toProgram, TypedFailureRequest.Negative.unguardedProgram_refused, TypedFailureRequest.Negative.assemble_outcome, TypedFailureRequest.Negative.leanZero_assembles, TypedFailureRequest.Negative.alwaysErr_assembles, TypedFailureRequest.Negative.reversed_assembles, TypedFailureRequest.Negative.leanZero_not_admitted, TypedFailureRequest.Negative.alwaysErr_not_admitted, TypedFailureRequest.Negative.reversed_not_admitted",
    "the frontend's program of a / b, with no guard, is refused by EndToEndRequest.compile and by compileProgram for both targets with the IR check's diagnostic and the issue divisorNotNonZero; three pairs of programs pass the targets' check and are assembled for both, and the outcome each reads back is not admitted: ok 0 for a zero divisor as BitVec.udiv gives (at [1, 0]), always zeroDivisor (at [7, 2]), and for (a / b) / c the outer divisor checked before the failure of a / b (err zeroDivisor 0 at [1, 0, 0], where zeroDivisor 1 is declared)"⟩,
  ⟨"rust_execution", .tested, "check.sh: the vectors of oracle.py (Python integers, written from the declared semantics), the Rust text that compile returns compiled by rustc 1.97.1 with -Dwarnings (scripts/check-generated.sh), run by runner/div.rs and runner/divdiv.rs, which wrap the two functions into a Result, and judged by report judge with ConformanceHarness.verdict, on x86_64 Linux",
    "a / b: 337 cases, 337 passed, verdict pass; (a / b) / c: 985 cases, 985 passed, verdict pass. One run on these inputs, not a statement about other inputs"⟩,
  ⟨"wgsl_ast_runs", .tested, "check.sh: the WGSL text that compile returns validated by naga-cli 30.0.2 (scripts/check-generated.sh), and the WGSL ASTs evaluated in Lean by report lean-run on the same vectors, judged by report judge, compared line by line with the Rust run, on x86_64 Linux",
    "a / b: 337 cases, 337 passed, verdict pass, equal to the Rust run on 337 lines; (a / b) / c: 985 cases, 985 passed, verdict pass, equal to the Rust run on 985 lines. The Lean semantics of the WGSL AST, not a GPU"⟩,
  ⟨"rust_mutants", .tested, "check.sh: the four controls of the claim negative_controls and select_paired, assembled for Rust, run and judged as in rust_execution, with rustc 1.97.1 on x86_64 Linux",
    "a select that hides the zero divisor: 73 of 337 cases failed, verdict fail; Lean's zero: 73 of 337 failed, verdict fail; always an error: 264 of 337 failed, verdict fail; reordered failures: 8 of 985 failed, verdict fail"⟩,
  ⟨"wgsl_mutants", .tested, "check.sh: the same controls assembled for WGSL, validated by naga-cli 30.0.2 and evaluated in Lean by report lean-run, judged as in wgsl_ast_runs, on x86_64 Linux",
    "a select that hides the zero divisor: 73 of 337 cases failed, verdict fail; Lean's zero: 73 of 337 failed, verdict fail; always an error: 264 of 337 failed, verdict fail; reordered failures: 8 of 985 failed, verdict fail"⟩,
  ⟨"rust_semantics_faithful", .assumed, "the claim of the same name in the manifests of the experiments that use the shared lowering, for example xoshiro128-output",
    "Evidentc.Rust.U32FnDef.eval agrees with rustc on the emitted subset, and the printer prints the AST; the theorems are about the AST"⟩,
  ⟨"wgsl_semantics_faithful", .assumed, "the claim of the same name in the manifests of the experiments that use the shared lowering, for example xoshiro128-output",
    "Evidentc.Wgsl.U32FnDef.eval agrees with WGSL on the emitted subset, and the printer prints the AST; the theorems and the Lean runs of the WGSL ASTs are about the AST"⟩,
  ⟨"not_shown", .unknown, "none",
    "not shown: a divisor that contains a division (a / (b / c)) by an instance or a test; a model with a division and a let (refused); failures other than a zero divisor (overflow, shifts, floating point); execution of the WGSL on a GPU; that rustc and naga accept every artifact that compile returns; that the Rust Result wrapper of the runner is correct; that the witnesses found among the candidates exist for every model (a model whose failure no candidate shows is refused with unmet); a request whose lengths of its space cannot be proven (the obligations space_lengths and lengths_space) cannot be stated"⟩
]

#guard claimsWellFormed claims []
#guard claims.all fun c => (places c.id).isSome

def manifest : String :=
  Json.objectLines 0 [
    ("model", Json.str "a strict compilation request with allowed typed failures: a model whose divisions may fail by a zero divisor is compiled to a status program and a value program for Rust and WGSL, or refused with a typed reason, with a theorem that the outcome read back is admitted by the declaration derived from the model"),
    ("claims", Json.arrayLines 1 (claims.filterMap fun c =>
      (places c.id).map fun (t, l) => Report.ManifestClaim.json ⟨c, t, l, []⟩))]

def main (args : List String) : IO UInt32 := do
  let withSuite (name : String) (k : Suite → IO UInt32) : IO UInt32 :=
    match suites.lookup name with
    | some s => k s
    | none => do IO.eprintln s!"unknown suite: {name}"; pure 2
  let out (e : Except String String) : IO UInt32 :=
    match e with
    | .ok t => do IO.print t; pure 0
    | .error e => do IO.eprintln e; pure 1
  match args with
  | ["manifest"] => IO.println manifest; pure 0
  | ["source", name] => withSuite name (fun s =>
      out (s.art.map fun a => a.statusText ++ "\n\n" ++ a.valueText ++ "\n"))
  | ["lean-run", name, vectors] => withSuite name (fun s => do
      out (leanRun s (← IO.FS.readFile vectors)))
  | ["judge", name, vectors, dump] => withSuite name (fun s => do
      out ((judge s (← IO.FS.readFile vectors) (← IO.FS.readFile dump)).map
        fun ls => "\n".intercalate ls ++ "\n"))
  | _ =>
    IO.eprintln "usage: report (manifest | source SUITE | lean-run SUITE VECTORS | judge SUITE VECTORS DUMP)"
    pure 2
