import TargetCapabilities
import Evidentc

/-!
Report. Prints the programs of the capability difference (through the adapter that accepts
each, and through the unchecked lowering of the target that rejects it), the diagnostics of the
rejections, and the manifest. The demonstration on existing models is
experiments/target-capabilities-models. The `array-` commands do the same for the second
family, `Ir.ArrayProgram`, through its per-target checked lowerings. The `shift-far-` commands
print `x << 40`, which both adapters reject, through the unchecked lowerings.

Usage: `lake exe report (rust-difference | wgsl-difference | rust-rejected | wgsl-rejected |
diagnostics | array-rust-difference | array-wgsl-rejected | array-diagnostics | shift-far-rust |
shift-far-wgsl | manifest)`.
-/

open Evidentc Evidentc.Ir TargetCapabilities TargetCapabilities.Difference
  TargetCapabilities.ArrayDifference

def diagnosticsText (ds : List Diagnostic) : String :=
  "; ".intercalate (ds.map fun d => s!"{repr d}")

def say {α : Type} (label : String) (r : Except (List Diagnostic) α) : IO Unit :=
  match r with
  | .ok _ => IO.println s!"{label}: accepted"
  | .error ds => IO.println s!"{label}: rejected: {diagnosticsText ds}"

def sayIssues {α : Type} (label : String) (r : Except (List Issue) α) : IO Unit :=
  match r with
  | .ok _ => IO.println s!"{label}: accepted"
  | .error is => IO.println s!"{label}: rejected: {"; ".intercalate (is.map fun i => s!"{repr i}")}"

def ofEmit {α : Type} : Except (List Diagnostic) α → Except String α
  | .ok f => .ok f
  | .error ds => .error (diagnosticsText ds)

def run (r : Except String String) : IO UInt32 :=
  match r with
  | .ok s => do IO.print s; pure 0
  | .error e => do IO.eprintln e; pure 1

def claims : List Claim := [
  ⟨"split_exact", .proven, "TargetCapabilities.Expr.checked_iff_split, TargetCapabilities.Program.checked_iff_split (through TargetCapabilities.Expr.checked_iff_issues, TargetCapabilities.stmtsChecked_iff_issues, TargetCapabilities.Program.checked_iff_issues, TargetCapabilities.validName_eq)",
    "for every u32 expression and every Ir.Program, Ir.Expr.checked and Ir.Program.checked hold exactly when the IR validity (no issue of Scope.ir), the Rust legality (no issue of Scope.rust or Scope.rustAndWgsl) and the WGSL legality (no issue of Scope.wgsl or Scope.rustAndWgsl) hold; every conjunct of the existing check is one reason code"⟩,
  ⟨"rust_lowering_needs_rust_only", .proven, "TargetCapabilities.Program.toRust_eval_of, TargetCapabilities.Program.toRust_eval_of_legal, TargetCapabilities.Program.legalFor_rust",
    "for every Ir.Program with no issue whose reason applies to Rust and that Rust's AST semantics needs (Reason.semFor .rust), in particular for every program with Program.irValid and Program.rustLegal, the Rust AST lowered by the shared Ir.Program.toRust returns what the program returns on every list of arguments; no WGSL reason is assumed"⟩,
  ⟨"wgsl_lowering_needs_wgsl_only", .proven, "TargetCapabilities.Program.toWgsl_eval_of, TargetCapabilities.Program.toWgsl_eval_of_legal, TargetCapabilities.Program.toWgsl_noConstArith_of, TargetCapabilities.Program.legalFor_wgsl",
    "for every Ir.Program with no issue whose reason applies to WGSL and that WGSL's AST semantics needs (Reason.semFor .wgsl), the WGSL AST lowered by the shared Ir.Program.toWgsl returns what the program returns on every list of arguments and has no const-expression +, -, * or /; no Rust reason is assumed"⟩,
  ⟨"tool_only_reasons", .assumed, "the cited rustc and naga behaviour in the documentation of TargetCapabilities.Reason; tested only on the files that check.sh emits",
    "the reasons that no lowering theorem needs (Reason.semantic = false: rustUselessComparison, rustKeyword, rustUnusedValue, wgslConstShift, wgslReservedName, wgslRedeclaration, nameNotLowerSnake, nameOutOfScope) are what rustc 1.97.1 with -Dwarnings and naga 30.0.2 require of the printed text; that a program meeting them is accepted by the tools is not proven"⟩,
  ⟨"legalize_sound", .proven, "TargetCapabilities.legalize_ok, TargetCapabilities.legalize_isOk_iff, TargetCapabilities.legalize_error_ne_nil",
    "for every backend, environment, list of requests and program, legalize accepts exactly the programs that are legal for the backend's target (IR validity and the target's legality) and raise no diagnostic, returns the program itself, and rejects with at least one diagnostic"⟩,
  ⟨"legalize_rejects_requests", .proven, "TargetCapabilities.legalize_rejects_assurance, TargetCapabilities.legalize_rejects_relation, TargetCapabilities.legalize_rejects_missing_assumption",
    "a request that requires more assurance or a stronger relation than the backend declares for its operation is rejected with a diagnostic naming the required and the available level; an operation of the program whose capability relies on an assumption the environment does not grant is rejected with a diagnostic naming the assumption"⟩,
  ⟨"relation_inclusion", .proven, "TargetCapabilities.Relation.satisfies_iff_accepts, TargetCapabilities.Relation.exact_nan_not_boundedUlps, TargetCapabilities.Relation.upToNaN_nan_bits, TargetCapabilities.Relation.boundedUlps_signed_zeros",
    "a relation satisfies another exactly when every pair of binary32 results it accepts, the other accepts (exact: equal bits; upToNaN: equal bits or two NaNs; boundedUlps n: no NaN and at most n units in the last place apart); exact does not satisfy boundedUlps, since two equal NaNs are accepted by exact and rejected by every boundedUlps"⟩,
  ⟨"partial_backend", .proven, "TargetCapabilities.legalize_without_rejects, TargetCapabilities.legalize_without_eq, TargetCapabilities.legalize_without_ok",
    "a backend without one operation rejects every program that uses it with the diagnostic unsupported, and, when the full backend passes the declaration check, decides every program that does not use it, under requests that do not name it, exactly as the full backend"⟩,
  ⟨"adapters_emit_shared_lowering", .proven, "TargetCapabilities.rustAdapter_emit_checked, TargetCapabilities.wgslAdapter_emit_checked, TargetCapabilities.Adapter.emit_eq_lower, TargetCapabilities.Adapter.emit_eval",
    "for every checked program, the Rust and WGSL adapters, in an environment that grants their assumptions, emit the AST of the shared lowering Ir.Program.toRust or Ir.Program.toWgsl; whatever an adapter emits is the shared lowering of a legal program and returns what the program returns"⟩,
  ⟨"declarations_complete", .proven, "TargetCapabilities.consistent_prerequisites, TargetCapabilities.Program.issues_table, TargetCapabilities.rustBackend_consistent, TargetCapabilities.wgslBackend_consistent",
    "when a backend passes the declaration check, every issue of every program that applies to its target is a declared prerequisite of the issue's operation, unless the operation is declared unsupported; the Rust and WGSL backends pass it. The declared level (native, emulated, library-backed, conditional) is not checked except unsupported"⟩,
  ⟨"capability_difference", .proven, "TargetCapabilities.Difference.rotlZero_rust, TargetCapabilities.Difference.rotlZero_wgsl, TargetCapabilities.Difference.uselessComparison_wgsl, TargetCapabilities.Difference.uselessComparison_rust, TargetCapabilities.Difference.difference_not_checked",
    "x rotated left by 0 is emitted by the Rust adapter and rejected by the WGSL adapter with the single diagnostic illegal wgsl (rotl, wgslRotationEmulation); x < 0 ? x : 1 is emitted by the WGSL adapter and rejected by the Rust adapter with the single diagnostic illegal rust (select, rustUselessComparison); the existing check rejects both for both targets"⟩,
  ⟨"negative_controls", .proven, "TargetCapabilities.Negative.wgslNativeRotation_flagged, TargetCapabilities.Negative.wgslNativeRotation_rejects, TargetCapabilities.Negative.wgsl_rotation_zero_refuted, TargetCapabilities.Negative.wgslShiftByUnbounded_flagged, TargetCapabilities.Negative.wgslShiftByUnbounded_rejects, TargetCapabilities.Negative.wgslShiftBy_unconditional_refuted, TargetCapabilities.Negative.wgslShiftBy_below32_exact, TargetCapabilities.Negative.upToNaN_rejected_for_exact, TargetCapabilities.Negative.missing_assumption_rejected, TargetCapabilities.Negative.tested_rotation_rejected_for_proven, TargetCapabilities.Negative.tested_rotation_accepted_for_tested",
    "a WGSL backend that declares rotation native is flagged and rejects every program, and the claim behind it is refuted on x rotated by 0; a WGSL backend that declares the shift by an expression without its amount bound is flagged with falseDeclaration shlBy shiftByAmountRange and rejects every program; separately, a hand-written numeric semantics of WGSL's run-time shift (amount modulo 32) declared exact without the amount bound is refuted and holds with it; a relation upToNaN is rejected for a request of exact; the Rust backend in an environment without its assumptions rejects rotl(x, 7) + x naming rust_semantics_faithful; a tested library-backed rotation is rejected for a request of proven and accepted for tested"⟩,
  ⟨"invalid_source_rejected", .tested, "check.sh, through scripts/check-generated.sh: `report wgsl-rejected` (x rotated by 0 through the unchecked Ir.Program.toWgsl) must fail naga, and `report rust-rejected` (x < 0 ? x : 1 through the unchecked Ir.Program.toRust) must fail rustc -Dwarnings",
    "naga 30.0.2 rejects the WGSL of the program that the WGSL adapter rejects, and rustc 1.97.1 rejects the Rust of the program that the Rust adapter rejects"⟩,
  ⟨"amount_bound_source_rejected", .tested, "check.sh, through scripts/check-generated.sh: `report shift-far-rust` (x << 40 through the unchecked Ir.Program.toRust) must fail rustc -Dwarnings with: attempt to shift left by `40_u32`, which would overflow; `report shift-far-wgsl` (the same through the unchecked Ir.Program.toWgsl) must fail naga with: Shift amount exceeds the bit width",
    "rustc 1.97.1 rejects x << 40u32 (the lint arithmetic_overflow, deny by default) and naga 30.0.2 rejects x << 40u, the program that is valid for the IR and that both adapters reject for its amount bound: on this program, both targets need the bound that Scope.rustAndWgsl files as theirs. That every program with an amount issue is rejected by both tools is not shown"⟩,
  ⟨"rust_output_parses", .tested, "check.sh, through scripts/check-generated.sh rust: rustc --edition=2021 --crate-type lib -Dwarnings (full library build) on `report rust-difference`",
    "the Rust file that the adapter emits for x rotated by 0 parses and type-checks without warnings on the rustc used"⟩,
  ⟨"wesl_output_validates", .tested, "check.sh, through scripts/check-generated.sh wgsl: naga --input-kind wgsl (naga-cli 30.0.2) on `report wgsl-difference`",
    "the WGSL file that the adapter emits for x < 0 ? x : 1 parses and validates with the naga version used"⟩,
  ⟨"rust_semantics_faithful", .assumed, "the claim of the same name in the manifests of the experiments that use the shared lowering, for example tile-pattern",
    "Evidentc.Rust.U32FnDef.eval agrees with rustc on the emitted subset; named as an assumption of every Rust capability"⟩,
  ⟨"rust_printer_faithful", .assumed, "none: Evidentc.Rust.U32FnDef.print is not proven",
    "the printed Rust function is the AST that the proofs are about"⟩,
  ⟨"wgsl_semantics_faithful", .assumed, "the claim of the same name in the manifests of the experiments that use the shared lowering, for example tile-pattern",
    "Evidentc.Wgsl.U32FnDef.eval agrees with WGSL on the emitted subset; named as an assumption of every WGSL capability"⟩,
  ⟨"wgsl_printer_faithful", .assumed, "none: Evidentc.Wgsl.U32FnDef.print is not proven",
    "the printed WGSL function is the AST that the proofs are about"⟩,
  ⟨"target_wide_acceptance", .unknown, "none",
    "that rustc or naga accepts every program the adapters accept, on any toolchain version or other target, is not shown: adapter conformance on the difference programs here and on two models in experiments/target-capabilities-models is not a target-wide guarantee"⟩,
  ⟨"array_split_exact", .proven, "TargetCapabilities.ArrayProgram.checked_iff_split, TargetCapabilities.ArrayProgram.inPlaceChecked_iff_split (through TargetCapabilities.ArrayProgram.checked_iff_issues, TargetCapabilities.ArrayProgram.inPlaceChecked_iff_issues, TargetCapabilities.all_checked_iff)",
    "for every Ir.ArrayProgram and state name, Ir.ArrayProgram.checked and Ir.ArrayProgram.inPlaceChecked hold exactly when the IR validity, the Rust legality and the WGSL legality of the program (and of its state array) hold; the issues of the body and results are those of the u32 family, and the family adds wgslEmptyArray (WGSL), stateArity and stateNameCaptured (every target, Scope.ir)"⟩,
  ⟨"array_lowerings_need_own_target_only", .proven, "TargetCapabilities.ArrayProgram.toRust_eval_of, TargetCapabilities.ArrayProgram.toRustInPlace_run_of, TargetCapabilities.ArrayProgram.toWgsl_eval_of, TargetCapabilities.ArrayProgram.toWgslInPlace_run_of, TargetCapabilities.ArrayProgram.toWgsl_noConstArith_of, TargetCapabilities.ArrayProgram.toRust_eval_of_legal, TargetCapabilities.ArrayProgram.toRustInPlace_run_of_legal, TargetCapabilities.ArrayProgram.toWgsl_eval_of_legal, TargetCapabilities.ArrayProgram.toWgslInPlace_run_of_legal, TargetCapabilities.ArrayProgram.legalFor_rust, TargetCapabilities.ArrayProgram.legalFor_wgsl",
    "for every Ir.ArrayProgram with no issue that the lowering theorems of the family need for a target (Reason.arraySemFor), in particular for every program with the IR validity and that target's legality, the shared returned-array and in-place lowerings of that target return the words the program returns on every input, and the WGSL ones have no const-expression +, -, * or /; no reason of the other target is assumed"⟩,
  ⟨"reason_need_depends_on_family", .proven, "TargetCapabilities.ArrayDifference.wgslRedeclaration_needed, TargetCapabilities.ArrayDifference.shadowParamU32_wgsl_value, TargetCapabilities.ArrayDifference.wgslEmptyArray_needed",
    "the WGSL lowering of the array family is not value-preserving without wgslRedeclaration (a program whose only issue is a declaration of a parameter's name gets no value from the WGSL AST) nor without wgslEmptyArray (the program of no result word), while the u32 family's WGSL AST gives the same one-word program the IR's value: whether a lowering theorem needs a reason depends on the family"⟩,
  ⟨"array_capability_difference", .proven, "TargetCapabilities.ArrayDifference.emptyResults_rust, TargetCapabilities.ArrayDifference.emptyResults_wgsl, TargetCapabilities.ArrayDifference.emptyResults_issues, TargetCapabilities.ArrayDifference.emptyResults_not_checked",
    "the ArrayProgram of no result word is accepted by the Rust lowering of the family, whose AST returns the empty list of words as the IR does, and rejected by the WGSL lowering of the family with the single issue (results, wgslEmptyArray); the existing check rejects it for both targets"⟩,
  ⟨"array_lowerings_checked", .proven, "TargetCapabilities.ArrayProgram.rustLower?_eval, TargetCapabilities.ArrayProgram.wgslLower?_eval, TargetCapabilities.ArrayProgram.issuesFor_ne_nil, TargetCapabilities.ArrayProgram.issuesFor_appliesTo, TargetCapabilities.ArrayProgram.lower?_of_checked, TargetCapabilities.ArrayProgram.inPlaceIssues_table",
    "what the per-target checked returned-array lowerings of the array family (ArrayProgram.rustLower?, ArrayProgram.wgslLower?) emit returns the words the program returns; a rejection names at least one issue, and every issue it names applies to the target; there is no checked in-place lowering; both accept every checked program as the shared lowering; every issue of the family is in the table opReasons, so the declaration check covers it. legalize and the adapters stay typed on Ir.Program"⟩,
  ⟨"declarations_exact", .proven, "TargetCapabilities.prerequisites_exact, TargetCapabilities.rustBackend_noExtra, TargetCapabilities.wgslBackend_noExtra, TargetCapabilities.Negative.wgslRustReason_flagged",
    "for a backend that passes the declaration check and Backend.extraDiagnostics, the prerequisites of every realized operation are exactly the reasons of opReasons that apply to its target; the Rust and WGSL backends pass both; a WGSL backend that lists rustUselessComparison passes the first check and is flagged by the second. legalize does not call the second check"⟩,
  ⟨"array_rust_output_parses", .tested, "check.sh, through scripts/check-generated.sh rust: rustc --edition=2021 --crate-type lib -Dwarnings (full library build) on `report array-rust-difference`",
    "the Rust file that the Rust lowering of the array family emits for the program of no result word parses and type-checks without warnings on rustc 1.97.1"⟩,
  ⟨"array_invalid_source_rejected", .tested, "check.sh, through scripts/check-generated.sh wgsl: `report array-wgsl-rejected` (the program of no result word through the unchecked Ir.ArrayProgram.toWgsl) must fail naga with: array element count must be positive",
    "naga 30.0.2 rejects the WGSL of the array program that the WGSL lowering of the family rejects"⟩,
  ⟨"array_target_wide_acceptance", .unknown, "none",
    "that rustc or naga accepts every array program that the per-target lowerings accept is not shown; the programs of the array difference are two programs"⟩,
  ⟨"ir_validity_without_amount_bounds", .proven, "TargetCapabilities.Difference.shiftFar_irValid, TargetCapabilities.Difference.shiftFar_rejected",
    "the amount bounds of shifts and rotations (shiftAmountRange, rotationAmountRange, shiftByAmountRange) are not in the IR validity but in the legality of Rust and of WGSL (Scope.rustAndWgsl): x << 40 is IR-valid, its single issue is (shl, shiftAmountRange), and the Rust and WGSL adapters reject it with the single diagnostic illegal rust or illegal wgsl of that issue. That no target needs the other reasons of Scope.ir is not claimed"⟩,
  ⟨"open_adapter", .proven, "TargetCapabilities.OpenAdapter.emit_eq_lower, TargetCapabilities.OpenAdapter.emit_eval, TargetCapabilities.OpenAdapter.emit_error_ne_nil, TargetCapabilities.OpenAdapter.emit_of_legal, TargetCapabilities.Program.legalFor_iff_issuesFor, TargetCapabilities.Program.issuesFor_appliesTo, TargetCapabilities.Adapter.toOpen_emit, TargetCapabilities.openAdapters_legal, TargetCapabilities.rustOpenAdapter_emit_checked, TargetCapabilities.wgslOpenAdapter_emit_checked, TargetCapabilities.wgslOpenAdapter_noConstArith, TargetCapabilities.Difference.toOpen_accepts_more",
    "an OpenAdapter takes its issue type, the issues of a program, its legality (legal exactly when there is no issue) and its proof obligation over that legality as fields, and its definition names neither Target nor Reason; for every open adapter, what it emits is the lowering of a legal program and returns what the program returns, and a rejection carries at least one issue. Every Adapter is an open adapter whose sound field is the adapter's own proof (Adapter.toOpen), which emits every AST the adapter emits; the converse does not hold, since the open form checks only the target's legality and not the declarations, unsupported operations, assumptions or requests that legalize checks: the WGSL adapter over the backend without rotation rejects rotl(x, 7) + x as unsupported, and its open form emits it; the open Rust and WGSL adapters, whose obligations are Program.toRust_eval_of_legal and Program.toWgsl_eval_of_legal, have the legality Program.legalFor and the issues that apply to their target, emit the shared lowering of every checked program, and the WGSL one no const-expression +, -, * or /. The capability interface (Backend, legalize, Diagnostic) stays on the closed types Target and Reason"⟩,
  ⟨"open_adapter_difference", .proven, "TargetCapabilities.Difference.rotlZero_open, TargetCapabilities.Difference.uselessComparison_open, TargetCapabilities.Difference.shiftFar_open_rejected",
    "x rotated left by 0 is emitted by the open Rust adapter and rejected by the open WGSL adapter with the single issue (rotl, wgslRotationEmulation); x < 0 ? x : 1 is emitted by the open WGSL adapter and rejected by the open Rust adapter with the single issue (select, rustUselessComparison); x << 40 is rejected by both with the single issue (shl, shiftAmountRange)"⟩,
  ⟨"open_adapter_offers", .proven, "TargetCapabilities.Relation.relates_exact_iff, TargetCapabilities.Relation.relates_of_satisfies, TargetCapabilities.Relation.relates_self, TargetCapabilities.OpenAdapter.emitFor_of_not_satisfies, TargetCapabilities.OpenAdapter.emitFor_of_satisfies, TargetCapabilities.OpenAdapter.emitFor_ok, TargetCapabilities.OpenAdapter.emitFor_relates, TargetCapabilities.OpenAdapter.emitFor_error, TargetCapabilities.Adapter.toOpen_offers, TargetCapabilities.openAdapters_offer, TargetCapabilities.openAdapters_emitFor_checked, TargetCapabilities.openAdapters_reject_boundedUlps",
    "an OpenAdapter has a field offers, a Relation, and the proof obligation offers_sound: on every legal program, name and list of arguments, the program's result and the AST's are related by offers (Relation.relates: both have no value, or both have one and Relation.accepts holds of their bit patterns); the field sound, equality of results, is kept, so an open adapter can offer only a relation that exact satisfies (exact or upToNaN). exact relates two results exactly when they are equal, and a relation satisfied by another relates every pair the other relates. OpenAdapter.emitFor rejects every program with relationTooWeak, naming the required and the offered relation, when the offered relation does not satisfy the required one, and otherwise decides as emit does; what it emits is what emit emits, and its result and the program's are related by the required relation on every list of arguments; a rejection is the relation's or carries at least one issue. Every Adapter as an open adapter, and so the open Rust and WGSL adapters, offers exact, derived from its own sound; under a required exact or upToNaN they emit the shared lowering of every checked program, and under every required boundedUlps n they reject every program with relationTooWeak (boundedUlps n) exact, as the table of Relation.satisfies says"⟩,
  ⟨"open_adapter_offers_controls", .proven, "TargetCapabilities.Offered.weak_offer_rejected, TargetCapabilities.Offered.boundedUlps_offer_refuted, TargetCapabilities.Offered.wgsl_exact_under_rust_refuted",
    "the open Rust adapter changed to offer upToNaN rejects rotl(x, 7) + x under a required exact with relationTooWeak exact upToNaN, which the open Rust adapter emits; with the legality, lowering and semantics of the open Rust adapter, the obligation of boundedUlps n is false for every n (the identity program on the NaN pattern 0x7fc00000); with the WGSL lowering and semantics and Rust's legality, the obligation of exact is false (x rotated by 0, on 1)"⟩
]

def manifest : String :=
  Json.objectLines 0 [
    ("model", Json.str "the u32 Program check of the shared IR split into IR validity and per-target legality with reason codes, a capability interface with diagnostics, and Rust and WGSL adapters"),
    ("claims", claimsJson 1 claims)]

def main (args : List String) : IO UInt32 := do
  match args with
  | ["rust-difference"] =>
    run ((ofEmit (rustAdapter.emit rustAssumptions [] "rotl_zero" rotlZero)).map
      fun f => rustAdapter.print f ++ "\n")
  | ["wgsl-difference"] =>
    run ((ofEmit (wgslAdapter.emit wgslAssumptions [] "useless_comparison" uselessComparison)).map
      fun f => wgslAdapter.print f ++ "\n")
  | ["rust-rejected"] => IO.println (uselessComparison.toRust "useless_comparison").print; pure 0
  | ["wgsl-rejected"] => IO.println (rotlZero.toWgsl "rotl_zero").print; pure 0
  | ["shift-far-rust"] => IO.println (shiftFar.toRust "shift_far").print; pure 0
  | ["shift-far-wgsl"] => IO.println (shiftFar.toWgsl "shift_far").print; pure 0
  | ["diagnostics"] =>
    say "rotl_zero, Rust" (rustAdapter.emit rustAssumptions [] "rotl_zero" rotlZero)
    say "rotl_zero, WGSL" (wgslAdapter.emit wgslAssumptions [] "rotl_zero" rotlZero)
    say "useless_comparison, Rust"
      (rustAdapter.emit rustAssumptions [] "useless_comparison" uselessComparison)
    say "useless_comparison, WGSL"
      (wgslAdapter.emit wgslAssumptions [] "useless_comparison" uselessComparison)
    pure 0
  | ["array-rust-difference"] =>
    match ArrayProgram.rustLower? "empty_results" emptyResults with
    | .ok f => IO.println f.print; pure 0
    | .error _ => IO.eprintln "empty_results rejected for Rust"; pure 1
  | ["array-wgsl-rejected"] => IO.println (emptyResults.toWgsl "empty_results").print; pure 0
  | ["array-diagnostics"] =>
    sayIssues "empty_results, Rust" (ArrayProgram.rustLower? "empty_results" emptyResults)
    sayIssues "empty_results, WGSL" (ArrayProgram.wgslLower? "empty_results" emptyResults)
    sayIssues "shadow_param, Rust" (ArrayProgram.rustLower? "shadow_param" shadowParam)
    sayIssues "shadow_param, WGSL" (ArrayProgram.wgslLower? "shadow_param" shadowParam)
    pure 0
  | ["manifest"] => IO.println manifest; pure 0
  | _ =>
    IO.eprintln ("usage: report (rust-difference | wgsl-difference | rust-rejected | " ++
      "wgsl-rejected | diagnostics | array-rust-difference | array-wgsl-rejected | " ++
      "array-diagnostics | shift-far-rust | shift-far-wgsl | manifest)")
    pure 2
