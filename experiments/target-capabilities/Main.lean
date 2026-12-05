import TargetCapabilities
import Evidentc

/-!
Report. Prints the programs of the capability difference (through the adapter that accepts
each, and through the unchecked lowering of the target that rejects it), the diagnostics of the
rejections, and the manifest. The demonstration on existing models is
experiments/target-capabilities-models.

Usage: `lake exe report (rust-difference | wgsl-difference | rust-rejected | wgsl-rejected |
diagnostics | manifest)`.
-/

open Evidentc Evidentc.Ir TargetCapabilities TargetCapabilities.Difference

def diagnosticsText (ds : List Diagnostic) : String :=
  "; ".intercalate (ds.map fun d => s!"{repr d}")

def say {α : Type} (label : String) (r : Except (List Diagnostic) α) : IO Unit :=
  match r with
  | .ok _ => IO.println s!"{label}: accepted"
  | .error ds => IO.println s!"{label}: rejected: {diagnosticsText ds}"

def ofEmit {α : Type} : Except (List Diagnostic) α → Except String α
  | .ok f => .ok f
  | .error ds => .error (diagnosticsText ds)

def run (r : Except String String) : IO UInt32 :=
  match r with
  | .ok s => do IO.print s; pure 0
  | .error e => do IO.eprintln e; pure 1

def claims : List Claim := [
  ⟨"split_exact", .proven, "TargetCapabilities.Expr.checked_iff_split, TargetCapabilities.Program.checked_iff_split (through TargetCapabilities.Expr.checked_iff_issues, TargetCapabilities.stmtsChecked_iff_issues, TargetCapabilities.Program.checked_iff_issues, TargetCapabilities.validName_eq)",
    "for every u32 expression and every Ir.Program, Ir.Expr.checked and Ir.Program.checked hold exactly when the IR validity (no issue of Scope.ir), the Rust legality (no issue of Scope.rust) and the WGSL legality (no issue of Scope.wgsl) hold; every conjunct of the existing check is one reason code"⟩,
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
    "that rustc or naga accepts every program the adapters accept, on any toolchain version or other target, is not shown: adapter conformance on the difference programs here and on two models in experiments/target-capabilities-models is not a target-wide guarantee"⟩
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
  | ["diagnostics"] =>
    say "rotl_zero, Rust" (rustAdapter.emit rustAssumptions [] "rotl_zero" rotlZero)
    say "rotl_zero, WGSL" (wgslAdapter.emit wgslAssumptions [] "rotl_zero" rotlZero)
    say "useless_comparison, Rust"
      (rustAdapter.emit rustAssumptions [] "useless_comparison" uselessComparison)
    say "useless_comparison, WGSL"
      (wgslAdapter.emit wgslAssumptions [] "useless_comparison" uselessComparison)
    pure 0
  | ["manifest"] => IO.println manifest; pure 0
  | _ =>
    IO.eprintln ("usage: report (rust-difference | wgsl-difference | rust-rejected | " ++
      "wgsl-rejected | diagnostics | manifest)")
    pure 2
