import FailureExecutionKernels
import Evidentc

/-!
Report. Prints the manifest of the experiment: the claims with their status, the theorems
that support the proven ones, and the run that supports the tested one.

Usage: `lake exe report manifest`.
-/

open Evidentc

def claims : List Claim := [
  ⟨"h3_separation", .proven, "FailureExecutionKernels.Controls.spin_safe, FailureExecutionKernels.Controls.spin_diverges, FailureExecutionKernels.Controls.spin_not_terminates, FailureExecutionKernels.Controls.spin_no_bound, FailureExecutionKernels.Controls.divNoGuard_bound, FailureExecutionKernels.Controls.divNoGuard_not_safe, FailureExecutionKernels.Controls.clampNoGuard_accepts, FailureExecutionKernels.Controls.clampNoGuard_not_realizes",
    "safety, termination and the fuel bound are separate properties: `while 0 == 0 {}` is Safe and diverges for every input, so it neither terminates nor has a fuel bound; the division without a guard stays within its fuel bound on every input and is not Safe; clamp without the invalid-bounds guard is accepted by both analyses and does not realize the phase-1 declaration clampDecl"⟩,
  ⟨"h5_certified", .proven, "FailureExecutionKernels.Kernels.div_realizes, FailureExecutionKernels.Kernels.clamp_realizes, FailureExecutionKernels.Kernels.add_realizes",
    "checked division, clamp with invalid bounds and checked addition (guard a + b < a, wrapping) are accepted and Realizes the phase-1 declarations FailureOutcomes.Examples.divDecl, clampDecl and addDecl, imported from failure-outcomes, whose declared space is every u32 input: every policy and every fuel at least the static bound returns one outcome, which the declaration admits"⟩,
  ⟨"h5_indexed", .proven, "FailureExecutionKernels.Kernels.get_realizes",
    "an indexed read with a bounds check Realizes the declaration Kernels.getDecl of this package, whose space is the arrays with a u32 length and whose one failure is outOfBounds; not phase 1's getDecl, which also declares longer lists and an empty failure"⟩,
  ⟨"h5_accepted", .proven, "FailureExecutionKernels.Kernels.sum_accepts, FailureExecutionKernels.Kernels.sum_returns, FailureExecutionKernels.Kernels.halve_accepts, FailureExecutionKernels.Kernels.halve_spent, FailureExecutionKernels.Kernels.halve_done, FailureExecutionKernels.Kernels.lazy_accepts, FailureExecutionKernels.Kernels.subst_accepts, FailureExecutionKernels.Kernels.subst_zero",
    "a counted loop over an array of at least four words is accepted and returns one outcome under every policy and fuel at least the bound; a budget loop is accepted and returns the declared budgetSpent at x = 100 and 0 at x = 8; the lazy guarded division and the eager select with a substituted divisor are accepted; these are not certified against a declaration"⟩,
  ⟨"h6_targets", .proven, "FailureExecutionKernels.Targets.targets_agree, FailureExecutionKernels.Targets.toIr_eval, FailureExecutionKernels.Targets.subst_checked, FailureExecutionKernels.Targets.subst_targets, FailureExecutionKernels.Targets.eager_not_checked, FailureExecutionKernels.Targets.eager_wgsl_none, FailureExecutionKernels.Targets.eager_rust_none, citing Evidentc.Ir.Expr.toRust_eval, Evidentc.Ir.Expr.toWgsl_eval",
    "an expression of the language with an IR form (variables, literals, wrapping + and -, /, eager select), accepted by the safety analysis from a state that meets its facts and whose IR form passes Ir.Expr.checked, has one value under every policy, in the IR, in the Rust AST and in the WGSL AST; the select with a substituted divisor is such an expression at every pair of arguments; the select that hides a division by zero is refused by the IR check and has no value in either AST at b = 0. The statements are about the ASTs, not about emitted or executed code"⟩,
  ⟨"h6_lazy_if_not_reached", .proven, "FailureExecutionKernels.Targets.lazy_rust_ast_none",
    "the Rust AST of evidentc evaluates both branches of if, so the lazy guarded division, accepted here and valid Rust, has no value in it at b = 0: H6 does not reach the lazy conditional, nor the checked +, array reads and stores, len, statements, fail and loops, which have no IR form"⟩,
  ⟨"controls", .proven, "FailureExecutionKernels.Controls.divNoGuard_rejected, FailureExecutionKernels.Controls.divNoGuard_abn, FailureExecutionKernels.Controls.divNoGuard_wgsl, FailureExecutionKernels.Controls.divNoGuard_phase1, FailureExecutionKernels.Controls.divRefined_accepts, FailureExecutionKernels.Controls.divRefined_safe, FailureExecutionKernels.Controls.divRefined_violated, FailureExecutionKernels.Controls.eager_rejected, FailureExecutionKernels.Controls.eager_abn, FailureExecutionKernels.Controls.eager_wgsl, FailureExecutionKernels.Controls.lazy_zero, FailureExecutionKernels.Controls.getNoCheck_rejected, FailureExecutionKernels.Controls.getNoCheck_abn, FailureExecutionKernels.Controls.getNoCheck_zero, FailureExecutionKernels.Controls.getNoCheck_phase1, FailureExecutionKernels.Controls.getNoCheck_phase1Decl, FailureExecutionKernels.Controls.storeNoCheck_rejected, FailureExecutionKernels.Controls.storeNoCheck_abn, FailureExecutionKernels.Controls.sumShort_rejected, FailureExecutionKernels.Controls.sumShort_abn, FailureExecutionKernels.Controls.addNoGuard_rejected, FailureExecutionKernels.Controls.addNoGuard_abn, FailureExecutionKernels.Controls.addNoGuard_release, FailureExecutionKernels.Controls.uninit_rejected, FailureExecutionKernels.Controls.uninit_abn, FailureExecutionKernels.Controls.uninit_wgsl, FailureExecutionKernels.Controls.abort_rejected, FailureExecutionKernels.Controls.abort_abn, FailureExecutionKernels.Controls.sum_fuel, FailureExecutionKernels.Controls.spin_safeUnder, FailureExecutionKernels.Controls.spin_rejected, FailureExecutionKernels.Controls.halveWhile_safeUnder, FailureExecutionKernels.Controls.halveWhile_rejected, FailureExecutionKernels.Controls.halveWhile_runs, FailureExecutionKernels.Controls.wrap_rejected, FailureExecutionKernels.Controls.counterAssigned_rejected, FailureExecutionKernels.Controls.clampNoGuard_phase1",
    "each falsification control of the pre-registration (section 5) is rejected by the analyses, by kernel decision, and where it has an abnormal execution, the strict semantics reaches it at a stated input; the bounded counted loop run with fuel below its bound exhausts the fuel; where a target policy defines a value (WGSL, Rust without overflow checks) that value is shown and the phase-1 check rejects it. Five controls differ from that form, see the README: the division with a violated refinement is accepted under its precondition; the counter wrap is a rejection only; the clamp without its guard is accepted and fails only the phase-1 check; the bounded loop's program is accepted and only its short run is the control; the endless loop is safe and is rejected only by the bound analysis"⟩,
  ⟨"axiom_reports", .tested, "lake env lean Axioms.lean (Lean 4.19.0) and scripts/check-axioms.py: 84 reports accepted",
    "every theorem listed in Axioms.lean depends on propext, Classical.choice and Quot.sound only, as Lean 4.19.0 reports them in this run; check.sh also checks that every theorem a proven claim names is listed there"⟩,
  ⟨"target_policies", .assumed, "none",
    "Policy.strict, Policy.rustRelease and Policy.wgsl stand for Rust with and without overflow checks and for WGSL, as the table of failure-execution's README states; they are not proven against Rust or WGSL"⟩,
  ⟨"host", .assumed, "none",
    "the host encoding and decoding of each kernel (enc2, enc3, encGet, dec1, dec2) and its host precondition are trusted host code; the theorems assume the precondition, and divRefined_violated shows that a host that does not establish it gets no guarantee"⟩,
  ⟨"emitted_code", .unknown, "none",
    "that emitted Rust or WGSL code behaves as the semantics says: nothing is emitted, compiled or executed"⟩,
  ⟨"analysis_complete", .unknown, "none",
    "completeness of the analyses: halveWhile terminates and is rejected by the bound analysis; nothing is claimed about which safe programs the safety analysis accepts"⟩
]

-- Every claim id is used once.
#guard claimsWellFormed claims []

def manifest : String :=
  Json.objectLines 0 [
    ("model", Json.str "kernels of a small u32 language certified end to end against phase-1 outcome declarations, its falsification controls, and the relation of its expressions to the u32 IR and the Rust and WGSL ASTs"),
    ("claims", claimsJson 1 claims)]

def main (args : List String) : IO UInt32 := do
  match args with
  | ["manifest"] => IO.println manifest; pure 0
  | _ => IO.eprintln "usage: report manifest"; pure 2
