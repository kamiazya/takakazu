import LifecycleCompose
import Evidentc

/-!
Report. Prints the manifest of the experiment: the claims with their status, the theorems that
support the proven and refuted ones, and the run that supports the tested one.

Usage: `lake exe report manifest`.
-/

open Evidentc

def claims : List Claim := [
  ⟨"h1_core", .proven, "LifecycleCompose.Lifecycle.apply_error, LifecycleCompose.Lifecycle.prefix_inv, LifecycleCompose.Lifecycle.final_append, LifecycleCompose.Lifecycle.results_getElem?, LifecycleCompose.Refinement.results_refine, LifecycleCompose.no_refinement",
    "for every lifecycle (a table step with an invariant preserved by every successful step) and every reference with a refinement: a failure changes nothing, the invariant holds after every prefix of every sequence from empty, final over a concatenation is the composition of the finals, and the k-th results of the lifecycle and the reference are the same failure or related observations"⟩,
  ⟨"facets", .proven, "LifecycleCompose.Steps.history, LifecycleCompose.Steps.commit_after_completion, LifecycleCompose.Reuse.hit_at",
    "the points facet: a lifecycle with a certificate (Can, Dead) of its steps satisfies obligation (ii), a step of phase committed t is preceded by a step of phase completed t and by none of phase faulted t, unless declared partial; the reuse facet: a hit at position k of a history is permitted by the first k operations"⟩,
  ⟨"h2_stateful_lifecycle", .proven, "LifecycleCompose.heat, LifecycleCompose.heat_apply, LifecycleCompose.heat_final, LifecycleCompose.heatId, LifecycleCompose.heatRefines, LifecycleCompose.rstep_abs, LifecycleCompose.heatPoints",
    "for every heat-grid Params P, StatefulLifecycle.transition P with Comp.Inv P is a lifecycle whose generic apply and final are StatefulLifecycle.apply P and final P; it has the identity facet, the points facet (obligations (i) and (ii), declaredPartial false) and refines the reference heatRef P with equal observations; the reference holds per instance only the initial cells, the version and the phase of the pending step, and its query observes HeatGrid.steps P v of the initial cells. No file of stateful-lifecycle was changed"⟩,
  ⟨"h3_derived_reuse", .proven, "LifecycleCompose.pattern, LifecycleCompose.pattern_apply, LifecycleCompose.pattern_final, LifecycleCompose.patId, LifecycleCompose.patRefines, LifecycleCompose.patPoints, LifecycleCompose.patReuse",
    "DerivedReuse.transition with Comp.Inv is a lifecycle whose generic apply and final are DerivedReuse.apply and final; it has the identity facet, the points facet (publish is committed, declaredPartial false) and the reuse facet with a non-vacuous Permits read by a monitor from the operations and the results of the reference, and refines the reference patRef (the same table on Comp.dropCache, every query recomputing) with the hit flag erased. No file of derived-reuse was changed"⟩,
  ⟨"h4_product", .proven, "LifecycleCompose.final_prod, LifecycleCompose.prod_apply_inl, LifecycleCompose.prod_apply_inr, LifecycleCompose.Refinement.prod, LifecycleCompose.Identity.prod, LifecycleCompose.Points.prod, LifecycleCompose.Reuse.prod",
    "for every two lifecycles, the independent product (pair state, operations routed by constructor) is a lifecycle; after any interleaving each side is the final of its own operations; the refinements, identity, points and reuse facets of the two sides give those of the product, from the components' obligations only"⟩,
  ⟨"h5_layer", .proven, "LifecycleCompose.Layer.toLifecycle, LifecycleCompose.Layer.base_reachable, LifecycleCompose.Layer.base_inv, LifecycleCompose.Layer.base_refine, LifecycleCompose.Layer.base_hits, LifecycleCompose.Layer.fail_keeps, LifecycleCompose.Layer.checked_step, LifecycleCompose.Layer.layer_inv, LifecycleCompose.Layer.Order.steps",
    "for every forwarding layer over a base lifecycle: the base part after a composite history is the base final of the flattened forwarded operations, so the base invariant, every refinement of the base and the reuse facet of the base hold for the forwarded history; a composite failure changes nothing; in mode checked a composite step that does not fail applies all its forwarded operations; the layer's own invariant holds after every prefix; a layer that proves Layer.Order gives the composite obligation (ii)"⟩,
  ⟨"h6_composite", .proven, "LifecycleCompose.composite, LifecycleCompose.composite_checked, LifecycleCompose.compositeRefines, LifecycleCompose.compositeOrder, LifecycleCompose.composite_commit_order, LifecycleCompose.forward_checked, LifecycleCompose.forwardRefines, LifecycleCompose.forwardOrder",
    "the layer over heat P and pattern that forwards each composite operation to one side, and resetBoth a b to both, is in mode checked, refines the same layer over the product of the two references, and satisfies obligation (ii) of the points facet; identity and obligation (i) are not claimed for the composite"⟩,
  ⟨"h7_instance", .proven, "LifecycleCompose.FT.layer, LifecycleCompose.FT.apply_eq, LifecycleCompose.FT.final_eq, LifecycleCompose.FT.results_eq, LifecycleCompose.FT.re_sl_final_append, LifecycleCompose.FT.re_dr_final_append, LifecycleCompose.FT.re_apply_error, LifecycleCompose.FT.re_apply_of_error, LifecycleCompose.FT.re_apply_of_ok, LifecycleCompose.FT.re_apply_heat, LifecycleCompose.FT.re_apply_pat, LifecycleCompose.FT.re_final_cons, LifecycleCompose.FT.re_final_heat, LifecycleCompose.FT.re_final_pat, LifecycleCompose.FT.re_heat_reachable, LifecycleCompose.FT.re_pat_reachable, LifecycleCompose.FT.re_heat_inv, LifecycleCompose.FT.re_pat_inv, LifecycleCompose.FT.re_fwdHeat_ok, LifecycleCompose.FT.re_fwdPat_ok, LifecycleCompose.FT.re_heatLive_ok, LifecycleCompose.FT.re_heatAny_ok, LifecycleCompose.FT.re_patLive_ok, LifecycleCompose.FT.re_patAny_ok, LifecycleCompose.FT.re_endLost_ok, LifecycleCompose.FT.re_phaseObs_heat, LifecycleCompose.FT.re_phaseObs_pattern, LifecycleCompose.FT.re_state_of_queryState, LifecycleCompose.FT.re_results_getElem?, LifecycleCompose.FT.re_observed_state_sound, LifecycleCompose.FT.re_value_of_queryValue, LifecycleCompose.FT.re_observed_value_sound",
    "the component of failure-transitions (merged as pull request 444) is a forwarding layer over the product of the two adapters in mode unchecked, whose generic apply, final and results are FailureTransitions.apply, final and results; the 28 theorems of FailureTransitions/Compose.lean are re-proven under new names with statements that LifecycleCompose.FTCheck checks to be those of the originals in both directions; the plumbing goes through the generic theorems, the readings of the layer's own table are the original proofs. This claim is the instance and the re-proofs only: H7's prediction (at most 60% of the baseline) was not shown, and H7 is not shown under the stopping rule (claim h7_saving)"⟩,
  ⟨"h7_saving", .refuted, "count_lines.py, run by check.sh: 425 code lines (FTLayer.lean 79, FTCompose.lean 346) against a baseline of 353 for FailureTransitions/Compose.lean",
    "the prediction that the re-expression needs at most 60% of the baseline: it needs 120%, past the 400-line line of the stopping rule, so H7 is reported as not shown, and (b) is refuted under section 9 of the pre-registration (no saving in H7); the readings re_state_of_queryState and re_value_of_queryValue take 185 lines and are not shortened by the generic operator"⟩,
  ⟨"ft_commit_order", .refuted, "LifecycleCompose.Controls.ftPfx_not_ordered",
    "obligation (ii) of the generic contract with declaredPartial false and the phase function Controls.ftPhase, for the layer of failure-transitions over all histories: one history with a submit in mode pfx is a counterexample. Its commit is the declared partial commit of failure-transitions (mode chosen at submitStep, proven by its commit_prefix), not a defect of that experiment; it shows a limit of the generic contract, whose declaredPartial sees only the phase, read from the operation and its observation, which do not carry the mode. That no phase function of this form can declare that commit is an argument, not a Lean theorem. On histories without a pfx submit the obligation holds (Controls.ftOrder_noPfx, claim controls)"⟩,
  ⟨"controls", .proven, "LifecycleCompose.Controls.invBreak_refuted, LifecycleCompose.Controls.resetKeeps_refuted, LifecycleCompose.Controls.wrongRoute_refuted, LifecycleCompose.Controls.servesAfterInvalidate_refuted, LifecycleCompose.Controls.ignoresDependency_refuted, LifecycleCompose.Controls.commitOnFailure_refuted, LifecycleCompose.Controls.submissionAsCompletion_refuted, LifecycleCompose.Controls.ftCommitOnFailure_refuted, LifecycleCompose.Controls.ftOrder_noPfx, LifecycleCompose.Controls.servesAfterInvalidate_results",
    "each negative control of section 6 of the pre-registration is refuted by a concrete history decided by the kernel: inv-break (step_inv), reset-keeps (refinement of the heat reference with equal observations), wrong-route (any refinement of the composite reference), serves-after-invalidate (hits_permitted), ignores-dependency (refinement of the pattern reference), commit-on-failure in the composite, submission-as-completion (obligation (ii)), commit-on-failure in failure-transitions (obligation (ii) on histories without a submit in mode pfx, which the unmutated layer satisfies on every such history, ftOrder_noPfx, so this control separates the mutant from the original; over all histories it would not, see ft_commit_order); reset-keeps is detected as no refinement with equal observations rather than as a refuted R (README deviation 15); on the history of serves-after-invalidate the results of the mutant are related to those of the reference; inv-break and commit-on-failure are also rejected: check.sh requires negative/InvBreak.lean and negative/CommitOnFailure.lean to fail to elaborate at the marked line"⟩,
  ⟨"axiom_reports", .tested, "lake env lean Axioms.lean (Lean 4.19.0) and scripts/check-axioms.py: 137 reports accepted",
    "every theorem listed in Axioms.lean depends on propext, Classical.choice and Quot.sound only, as Lean 4.19.0 reports them in this run; check.sh also checks that every theorem a proven claim names is listed there"⟩,
  ⟨"reference_conditions", .assumed, "none",
    "that heatRef holds no committed cells or computed results and that patRef holds no cache that a query reads: reviewed by reading the definitions (README), not checked by Lean"⟩,
  ⟨"h8_limits", .assumed, "none",
    "each limit of composition in the README (shared mutable state, resource contention, asynchronous completion) is the negation of a named hypothesis of a generic theorem: a written claim, not a theorem"⟩,
  ⟨"serves_after_invalidate_escapes_refinement", .unknown, "none",
    "that results_refine never detects the serves-after-invalidate mutant: the results are related on one history (servesAfterInvalidate_results), not on every history"⟩,
  ⟨"composite_identity", .unknown, "none",
    "the identity facet and obligation (i) of the points facet for the composite of H6 and for the layer of failure-transitions: not stated"⟩,
  ⟨"placement", .unknown, "none",
    "whether the generic contract belongs in evidentc-core: not assessed (docs/placement-policy.md)"⟩
]

-- Every claim id is used once.
#guard claimsWellFormed claims []

def manifest : String :=
  Json.objectLines 0 [
    ("model", Json.str "a generic lifecycle contract (table, invariant, refinement over histories, identity, points and reuse facets), the independent product and the forwarding layer, stateful-lifecycle, derived-reuse and failure-transitions as instances, and its negative controls"),
    ("claims", claimsJson 1 claims)]

def main (args : List String) : IO UInt32 := do
  match args with
  | ["manifest"] => IO.println manifest; pure 0
  | _ => IO.eprintln "usage: report manifest"; pure 2
