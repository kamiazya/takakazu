import ExpRealizationChoice.Controls
import Evidentc.Report

/-!
# The manifests: the experiment's, and the manifest of one choice

* `experimentManifest`: the table (each row with its level, bound, static cost, premises and the
  status and assumptions of its derived claim), the outcomes of the requests of H9, and the
  claims, each placed in a target and a layer (`places`, then `Evidentc.Report.place`).
* `choiceManifest`: for one request, the member `realization` (the target, the row chosen, how
  it was chosen, the request and the assumptions it grants, the static cost, and every other
  row with its diagnostics), the member `assumed_operations`, **computed from the chosen
  program** (`assumedOpsOf`, H7), and the derived claim of the chosen row's bound with its
  premises and assumptions. `dropOps` is the mutant of control 3: it lists no operation.

This module depends on Lean core, evident-std, evidentc and the core of assumed-ops only.
-/

namespace ExpRealizationChoice

open Evidentc Evidentc.Ir Evidentc.Assumed AssumedOps

/-! ## Claims -/

/-- The claims of assumed-ops that the rows' premises and the controls cite, passed through. -/
def citedIds : List String :=
  ["channel_bound_under_rust_contract", "channel_bound_under_wgsl_contract",
    "rust_lowering_relative", "wgsl_lowering_relative", "rust_exp_within_bound",
    "wgsl_exp_within_bound", "rust_f32_is_ieee_binary32", "target_semantics_faithful",
    "wgsl_channel_tolerance", "lavapipe_exp_within_wgsl_bound"]

def cited : List Claim := AssumedOps.Claims.base.filter (·.id ∈ citedIds)

/-- The derived claims of the rows' bounds, as manifest claims. -/
def rowClaimsAll : List Claim :=
  table.filterMap fun c => (c.derived claims).map fun d => ⟨d.id, d.status, d.evidence, d.scope⟩

/-- This experiment's proven claims about the selector. -/
def selectorClaims : List Claim := [
  ⟨"table_sound", .proven,
    "ExpRealizationChoice.Bound.table_sound (ExpRealizationChoice.Bound.rustNative_sound from AssumedOps.Bound.channel_error_rust and Evidentc.Assumed.AProgram.toRust_results_iff; ExpRealizationChoice.Bound.rustPoly_sound from ExpRealizationChoice.Bound.poly_channel_error, Evidentc.Assumed.permits_ofCore and Evidentc.Assumed.AProgram.toRust_results_iff)",
    "every Rust row of the table with a bound of n·u meets it: for finite paper, wash in [2^-8, 1] and finite v, k ≥ 0 with v·k ≤ 16, every result of the row's Rust AST, each call of exp returning any result that the Rust contract AssumedOps.Bound.rustExp permits, is finite and within n·u relative of paper·wash·e^(−v·k); the WGSL rows have no bound"⟩,
  ⟨"selector_sound", .proven,
    "ExpRealizationChoice.select_sound, ExpRealizationChoice.sound_select, ExpRealizationChoice.Bound.select_sound_bound",
    "what select chooses for a requirement (a bound n and a trust level) is a row of the table, of the requested target, whose bound is at most n, whose derived claim is neither refuted nor unknown and every assumption of which the trust level grants, and which is at least as good (less static cost, then a bound no larger) as every such row; on Rust every result of its Rust AST on the model domain is within n·u"⟩,
  ⟨"selector_refusal", .proven,
    "ExpRealizationChoice.select_error_iff, ExpRealizationChoice.select_error_nonempty, ExpRealizationChoice.noDowngrade_select, ExpRealizationChoice.diagnose_eq_nil_iff, ExpRealizationChoice.diagnose_reasons",
    "select refuses a requirement exactly when no row of the target meets it, and then returns every row of the target with its diagnostics (each list non-empty); a row's diagnostics name each condition it fails (the bound, the status of its derived claim, and each carried assumption not granted) and no condition it meets; it has no default request, no fallback and no second pass with a looser request"⟩,
  ⟨"selector_proven_only", .proven,
    "ExpRealizationChoice.provenOnlySafe (from ExpRealizationChoice.provenOnlySafe_select, ExpRealizationChoice.table_wellFormed, ExpRealizationChoice.table_calls_exp_only)",
    "a choice under the trust level proven-only, which grants the baseline assumptions of the target and no contract of an assumed operation, calls no assumed operation, so the assumed_operations of its manifest are empty"⟩,
  ⟨"manifest_exact", .proven,
    "ExpRealizationChoice.mem_assumedOpsOf, ExpRealizationChoice.manifestExact_assumedOpsOf",
    "the member assumed_operations of a choice's manifest is computed from the chosen program, and an operation is listed exactly when the program has a call of it"⟩,
  ⟨"selector_monotone", .proven,
    "ExpRealizationChoice.select_monotone, ExpRealizationChoice.select_feasible_mono, ExpRealizationChoice.trust_tightening_less_accurate",
    "for a fixed target and trust level, tightening the bound never chooses a row with a larger bound, and a met requirement stays met when the bound is loosened or the trust level grants more; tightening the trust level can choose a less accurate row (Rust, 30u: native 21u under assumed-allowed, polynomial 25u under proven-only)"⟩,
  ⟨"selector_outcomes", .proven,
    "ExpRealizationChoice.rust30_assumed, ExpRealizationChoice.rust30_proven, ExpRealizationChoice.rust22_assumed, ExpRealizationChoice.rust22_proven, ExpRealizationChoice.rust20_assumed, ExpRealizationChoice.rust20_proven, ExpRealizationChoice.wgsl_refused, ExpRealizationChoice.wgsl_diagnostics, ExpRealizationChoice.byName_all, ExpRealizationChoice.cost_native, ExpRealizationChoice.cost_poly (decide)",
    "on this table: Rust 30u assumed-allowed chooses native, proven-only polynomial; Rust 22u assumed-allowed native, proven-only refused (native: rust_exp_within_bound not granted; polynomial: 25u too loose); Rust 20u refused under both; every requirement on WGSL refused (no bound); each row can be named; static cost 5 (native) and 30 (polynomial) operations of the Rust AST"⟩,
  ⟨"status_cannot_express_proven_only", .proven,
    "ExpRealizationChoice.status_requirement_refuses_both (decide)",
    "the derived bound claims of both Rust rows are assumed (both carry rust_f32_is_ieee_binary32 and target_semantics_faithful), so the requirement level proven of the existing requirement check refuses both; proven-only is therefore a set of granted assumptions, not a status"⟩,
  ⟨"lean_controls", .proven,
    "ExpRealizationChoice.ignoreTrust_not_provenOnlySafe, ExpRealizationChoice.ignoreBound_not_sound, ExpRealizationChoice.drop_not_manifestExact, ExpRealizationChoice.fallback_not_noDowngrade, ExpRealizationChoice.lavapipeRow_refuted, ExpRealizationChoice.lavapipeTable_refuses, ExpRealizationChoice.Bound.native1_not_rowSound, ExpRealizationChoice.requestOrder_not_monotone",
    "each mutant violates the property the real selector has, on a stated request: ignoring the trust level chooses native under proven-only (Rust, 30u); ignoring the bound chooses native (21u) for 20u; a manifest that drops the call is not exact; a fallback returns a row where none is admissible (Rust, 20u); a WGSL row resting on the refuted claim that lavapipe meets WGSL's bound has a refuted claim and every requirement on WGSL is refused naming it; the native row stated at 1u does not meet it (paper = wash = 1, v = k = 0, exp(0) = 1 + 2^-23 permitted); choosing by request order is not monotone (polynomial 25u at 26u, native 21u at 30u)"⟩]

/-- The tested and unknown claims; the texts of the tested ones are checked by
`scripts/tested-claims.py` against what `check.sh` observes (`tested-claims.txt`). -/
def testedClaims : List Claim := [
  ⟨"rust_output_parses", .tested,
    "check.sh, through scripts/check-generated.sh rust: rustc --edition=2021 --crate-type lib -Dwarnings (full library build) on `generate rust` of both rows by name and of the met requests",
    "the emitted Rust of every Rust choice compiles without warnings"⟩,
  ⟨"wesl_output_validates", .tested,
    "check.sh, through scripts/check-generated.sh wgsl: naga --input-kind wgsl (naga-cli 30.0.2) on `generate wesl` of both rows by name",
    "the emitted WGSL of both WGSL rows parses and validates"⟩,
  ⟨"manifest_check", .tested,
    "check_manifest.py on the manifest and the emitted text of 6 choices: the operations of assumed_operations equal the calls found in the text, and no proven-only choice calls exp; it rejects the manifest of the mutant that drops the call (control 3) and the choice of the mutant that ignores the trust level (control 1)",
    "the assumed_operations of a choice's manifest against the emitted text, on these choices"⟩,
  ⟨"selection_cli", .tested,
    "check.sh: generate select exits 1 with the diagnostics of both rows for (rust, 20u, assumed-allowed), (rust, 22u, proven-only) and (wgsl, 100u, assumed-allowed); the fallback mutant exits 0 for (rust, 20u, assumed-allowed) with a bound of 21u, which the bound check of check.sh rejects (control 4)",
    "the generator refuses the requests that the theorems say it refuses"⟩,
  ⟨"cpu_matches_vectors", .tested,
    "vectors_cpu.rs, compiled with rustc 1.97.1 (-O) on x86_64 Linux against the emitted Rust of both rows: native: 216 results compared with pw * f32::exp(y) of the Lean vectors, 42 both NaN (6 of them with different bits), 0 mismatched; polynomial: 144 results compared with the Lean value, 0 both NaN (0 of them with different bits), 0 mismatched, 72 lines without a Lean value (inputs outside the domain of exp, where the IR's conversion has none)",
    "the compiled Rust of both rows computes what the IR does on these inputs, under bit equality up to NaN; for native the call of exp is Rust's f32::exp"⟩,
  ⟨"oracle_cpu", .tested,
    "oracle_cpu.rs, compiled with rustc 1.97.1 (-O) on x86_64 Linux, and check_oracle.py (Python decimal, 60 significant digits): on 1048714 inputs of the model domain (the 138 in-domain lines of the vectors and 1048576 pseudo-random ones from xorshift32 seed 0x2545F491, 16 strata of v·k by 4 of log2(paper·wash)), the f64 reference within 2^-50 of the decimal one on every input (the largest difference 1.954 units of 2^-53); native: 0 outside 21u, largest error 10.4908 u; polynomial: 0 outside 25u, largest error 10.5873 u",
    "both compiled rows within their bounds against e^x to 60 digits on this sample, binary and machine; not a guarantee for other inputs"⟩,
  ⟨"oracle_controls", .tested,
    "check.sh: check_oracle.py rejects a copy of its input with one f64 reference changed by 2^-40 relative and a copy with one polynomial result moved just past 25u; with the native row stated at 1u (control 5) it finds 754222 inputs outside",
    "the checker of oracle_cpu detects a wrong reference, a result past the bound and a row stated too tight"⟩,
  ⟨"wgsl_polynomial_tolerance", .unknown,
    "none: no tolerance is derived for WGSL's arithmetic (experiments/exp-f32 derives one for exp alone by hand, gpu_tolerance_from_wgsl, unknown)",
    "a bound of the channel with the inlined exp program on a WGSL implementation, whose +, - and * may round up or down and may be reassociated"⟩,
  ⟨"wgsl_lavapipe_errors", .unknown,
    "not run: the GPU host of experiments/assumed-ops maps one input word to one output word, and the channel takes four inputs, so it would need new host code (the entry point and the buffers); the pre-registered reuse condition is not met",
    "the errors of the emitted WGSL of both rows on lavapipe (H12)"⟩,
  ⟨"time_measurements", .unknown,
    "run-timing.sh, run by hand on a shared machine; its record records/timing.json is one run of 31 repetitions, which CI does not repeat or compare",
    "the time of the two Rust rows on the CPU (information only)"⟩]

def experimentClaims : List Claim :=
  (ownProven.filter (·.id != "wgsl_polynomial_tolerance")) ++ selectorClaims ++ rowClaimsAll ++
    testedClaims ++ cited

/-- The target and layer of the claims that `Report.place` does not place. -/
def places : String → Option (Report.Target × Report.Layer)
  | "polynomial_inlining" | "channel_bound_polynomial" | "table_sound" | "selector_sound"
  | "selector_refusal" | "selector_proven_only" | "selector_monotone" | "selector_outcomes"
  | "status_cannot_express_proven_only" | "lean_controls" | "selection_cli" =>
    some (.shared, .model)
  | "manifest_exact" | "manifest_check" => some (.shared, .printing)
  | "channel_bound_under_rust_contract" => some (.rust, .model)
  | "channel_bound_under_wgsl_contract" => some (.wesl, .model)
  | "rust_lowering_relative" => some (.rust, .lowering)
  | "wgsl_lowering_relative" => some (.wesl, .lowering)
  | "rust_exp_within_bound" | "channel_error_bound_rust_native"
  | "channel_error_bound_rust_polynomial" | "oracle_cpu" | "oracle_controls" =>
    some (.rust, .execution)
  | "wgsl_exp_within_bound" | "wgsl_channel_tolerance" | "lavapipe_exp_within_wgsl_bound"
  | "wgsl_polynomial_tolerance" | "wgsl_lavapipe_errors" | "channel_error_bound_wgsl_native"
  | "channel_error_bound_wgsl_polynomial" => some (.wesl, .execution)
  | "target_semantics_faithful" | "time_measurements" => some (.shared, .execution)
  | _ => none

#guard Report.allPlaced places experimentClaims
#guard (experimentClaims.map (·.id)).eraseDups.length == experimentClaims.length

/-! ## The manifest of a choice -/

def jsonArr (xs : List String) : String := "[" ++ ", ".intercalate xs ++ "]"

/-- The static cost as an object of counts per kind, and the total. -/
def costJson (c : Candidate) : String :=
  let keys := c.ops.eraseDups
  Json.inlineObject (keys.map (fun k => (k, toString (c.ops.count k))) ++
    [("total", toString c.cost)])

def boundJson (c : Candidate) : String :=
  match c.bound with
  | some n => toString n
  | none => "null"

def diagJson (ds : List Diagnostic) : String := jsonArr (ds.map (Json.str ∘ Diagnostic.text))

def requestJson (r : Request) : String :=
  match r.ask with
  | .requirement n tr => Json.inlineObject [("target", Json.str r.target.text),
      ("bound_u", toString n), ("trust", Json.str tr.text),
      ("granted", jsonArr ((tr.grants r.target).map Json.str))]
  | .byName nm => Json.inlineObject [("target", Json.str r.target.text), ("name", Json.str nm)]

/-- The record of `exp` on a target, as assumed-ops records it. -/
def assumedOpJson (t : Target) (op : AssumedOp) : String :=
  match AssumedOps.Claims.assumedRecords.find? (·.target == t.text) with
  | some r => AssumedOps.Claims.assumedJson r
  | none => Json.inlineObject [("operation", Json.str op.name), ("target", Json.str t.text),
      ("status", Json.str "unknown")]

/-- The list of assumed operations a manifest records: `assumedOpsOf`, or, for control 3, none. -/
def opsFor (drop : Bool) (p : AProgram) : List AssumedOp := if drop then [] else assumedOpsOf p

def derivedJson (d : SClaim) : String :=
  Json.inlineObject [("claim", Json.str d.id), ("status", Json.str (Status.text d.status)),
    ("evidence", Json.str d.evidence), ("scope", Json.str d.scope),
    ("premises", jsonArr (d.premises.map Json.str)),
    ("assumptions", jsonArr (d.assumptions.map Json.str))]

def choiceManifest (drop : Bool) (ch : Choice) : String :=
  let c := ch.cand
  let others := ch.others.filterMap fun (nm, ds) =>
    (table.find? fun d => d.target == c.target && d.name == nm).map fun d =>
      Json.inlineObject [("name", Json.str nm), ("bound_u", boundJson d),
        ("cost", toString d.cost), ("diagnostics", diagJson ds)]
  Json.objectLines 0 [
    ("model", Json.str "the Beer–Lambert channel paper * wash * exp(0 - v * k) of experiments/assumed-ops, in the realization chosen for the request"),
    ("realization", Json.objectLines 1 [
      ("target", Json.str c.target.text), ("chosen", Json.str c.name),
      ("chosen_by", Json.str ch.chosenBy), ("request", requestJson ch.request),
      ("level", Json.str c.level.text), ("bound_u", boundJson c), ("cost", costJson c),
      ("others", jsonArr others)]),
    ("assumed_operations", Json.arrayLines 1 ((opsFor drop c.program).map (assumedOpJson c.target))),
    ("claims", Json.arrayLines 1 (((c.derived claims).map derivedJson).toList))]

/-! ## The experiment's manifest -/

def rowJson (c : Candidate) : String :=
  let d := c.derived claims
  Json.inlineObject [("target", Json.str c.target.text), ("name", Json.str c.name),
    ("level", Json.str c.level.text), ("bound_u", boundJson c), ("cost", toString c.cost),
    ("claim", Json.str c.claimId),
    ("status", Json.str ((d.map fun d => Status.text d.status).getD "missing premise")),
    ("premises", jsonArr (c.premises.map Json.str)),
    ("assumptions", jsonArr (((d.map (·.assumptions)).getD []).map Json.str)),
    ("assumed_operations", jsonArr ((assumedOpsOf c.program).map (Json.str ∘ (·.name))))]

/-- The requests of H9. -/
def outcomeRequests : List Request :=
  [req .rust 30 .assumedAllowed, req .rust 30 .provenOnly, req .rust 22 .assumedAllowed,
    req .rust 22 .provenOnly, req .rust 20 .assumedAllowed, req .rust 20 .provenOnly,
    req .wgsl 100 .assumedAllowed, req .wgsl 100 .provenOnly,
    ⟨.rust, .byName "native"⟩, ⟨.rust, .byName "polynomial"⟩, ⟨.wgsl, .byName "native"⟩,
    ⟨.wgsl, .byName "polynomial"⟩]

def outcomeJson (r : Request) : String :=
  match select table claims r with
  | .ok ch => Json.inlineObject [("request", requestJson r), ("chosen", Json.str ch.cand.name),
      ("chosen_by", Json.str ch.chosenBy)]
  | .error ds => Json.inlineObject [("request", requestJson r), ("refused", jsonArr (ds.map
      fun (nm, d) => Json.inlineObject [("name", Json.str nm), ("diagnostics", diagJson d)]))]

def experimentManifest : Except String String := do
  return Json.objectLines 0 [
    ("model", Json.str "a selector between the proven exp program (inlined) and the assumed native exp for the Beer–Lambert channel paper * wash * exp(0 - v * k), per target, from a requested relative bound on the model domain and a trust level (a set of granted assumptions), or a realization named explicitly"),
    ("table", Json.arrayLines 1 (table.map rowJson)),
    ("outcomes", Json.arrayLines 1 (outcomeRequests.map outcomeJson)),
    ("claims", (← Report.placedClaimsJson 1 places experimentClaims))]

end ExpRealizationChoice
