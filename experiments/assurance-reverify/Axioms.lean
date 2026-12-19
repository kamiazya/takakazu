import AssuranceReverify

/-! The axioms of every theorem declared in the modules of this experiment (generated from the
environment: the theorems whose declaring module is under `AssuranceReverify`, without the
equations and injectivity lemmas that Lean derives). `check.sh` accepts `propext`,
`Classical.choice` and `Quot.sound` only. -/

-- AssuranceReverify.Cases
#print axioms AssuranceReverify.Cases.formA_differs

-- AssuranceReverify.Computation.Realization
#print axioms AssuranceReverify.Computation.Fit.covers
#print axioms AssuranceReverify.Computation.Fit.guarantee
#print axioms AssuranceReverify.Computation.Fit.site
#print axioms AssuranceReverify.Computation.Guarantee.implies_sound
#print axioms AssuranceReverify.Computation.Plan.fit
#print axioms AssuranceReverify.Computation.Plan.meets
#print axioms AssuranceReverify.Computation.Plan.serves
#print axioms AssuranceReverify.Computation.Realization.realizes

-- AssuranceReverify.Path.AssuranceAdapter
#print axioms AssuranceReverify.Path.AssuranceAdapter.Asked.not_le_refuted
#print axioms AssuranceReverify.Path.AssuranceAdapter.Asked.not_le_unknown
#print axioms AssuranceReverify.Path.AssuranceAdapter.Asked.status_ne_refuted
#print axioms AssuranceReverify.Path.AssuranceAdapter.Satisfied.no_refutation
#print axioms AssuranceReverify.Path.AssuranceAdapter.Satisfied.serving
#print axioms AssuranceReverify.Path.AssuranceAdapter.Satisfied.wellRanged
#print axioms AssuranceReverify.Path.AssuranceAdapter.Satisfied.witness
#print axioms AssuranceReverify.Path.AssuranceAdapter.complete_of_unmet_nil
#print axioms AssuranceReverify.Path.AssuranceAdapter.incomplete_mem_unmet
#print axioms AssuranceReverify.Path.AssuranceAdapter.mem_unmet
#print axioms AssuranceReverify.Path.AssuranceAdapter.satisfied_of_unmet_nil
#print axioms AssuranceReverify.Path.AssuranceAdapter.unmet_eq_nil_iff
#print axioms AssuranceReverify.Path.AssuranceAdapter.unmet_of_missing

-- AssuranceReverify.Path.Assured
#print axioms AssuranceReverify.Path.Assured.Candidate.run_value
#print axioms AssuranceReverify.Path.Assured.Generator.assumptions_cover
#print axioms AssuranceReverify.Path.Assured.Generator.consistent
#print axioms AssuranceReverify.Path.Assured.Request.adapter_target
#print axioms AssuranceReverify.Path.Assured.Request.inBounds
#print axioms AssuranceReverify.Path.Assured.RunCost.key?_some
#print axioms AssuranceReverify.Path.Assured.ambiguous_false
#print axioms AssuranceReverify.Path.Assured.assignment_holds
#print axioms AssuranceReverify.Path.Assured.assurance_reason
#print axioms AssuranceReverify.Path.Assured.checked_params
#print axioms AssuranceReverify.Path.Assured.emit_some
#print axioms AssuranceReverify.Path.Assured.entry_generated
#print axioms AssuranceReverify.Path.Assured.generated_error_ne_nil
#print axioms AssuranceReverify.Path.Assured.generated_ok
#print axioms AssuranceReverify.Path.Assured.mem_runObjectives
#print axioms AssuranceReverify.Path.Assured.mem_sortByName
#print axioms AssuranceReverify.Path.Assured.missing_inventory_mem_reasons
#print axioms AssuranceReverify.Path.Assured.reasons_nil
#print axioms AssuranceReverify.Path.Assured.runSorted_planned
#print axioms AssuranceReverify.Path.Assured.run_admissible
#print axioms AssuranceReverify.Path.Assured.run_ambiguous
#print axioms AssuranceReverify.Path.Assured.run_chosen_of_no_tie_rule
#print axioms AssuranceReverify.Path.Assured.run_code
#print axioms AssuranceReverify.Path.Assured.run_entries
#print axioms AssuranceReverify.Path.Assured.run_evidence
#print axioms AssuranceReverify.Path.Assured.run_function_valid
#print axioms AssuranceReverify.Path.Assured.run_further_no_refutation
#print axioms AssuranceReverify.Path.Assured.run_invalid_function
#print axioms AssuranceReverify.Path.Assured.run_inventory
#print axioms AssuranceReverify.Path.Assured.run_level
#print axioms AssuranceReverify.Path.Assured.run_missing_inventory
#print axioms AssuranceReverify.Path.Assured.run_no_admissible
#print axioms AssuranceReverify.Path.Assured.run_no_refutation
#print axioms AssuranceReverify.Path.Assured.run_operations
#print axioms AssuranceReverify.Path.Assured.run_perm
#print axioms AssuranceReverify.Path.Assured.run_planned
#print axioms AssuranceReverify.Path.Assured.run_planned_candidate
#print axioms AssuranceReverify.Path.Assured.run_satisfied
#print axioms AssuranceReverify.Path.Assured.run_serving
#print axioms AssuranceReverify.Path.Assured.run_tie_refused
#print axioms AssuranceReverify.Path.Assured.run_values_same_key
#print axioms AssuranceReverify.Path.Assured.run_wellRanged
#print axioms AssuranceReverify.Path.Assured.sortByName_perm
#print axioms AssuranceReverify.Path.Assured.unsupported_mem_reasons

-- AssuranceReverify.Path.AssuredScenarios
#print axioms AssuranceReverify.Path.AssuredScenarios.Setting.inBounds
#print axioms AssuranceReverify.Path.AssuredScenarios.fit_iff
#print axioms AssuranceReverify.Path.AssuredScenarios.full_inBounds
#print axioms AssuranceReverify.Path.AssuredScenarios.request_target
#print axioms AssuranceReverify.Path.AssuredScenarios.small_inBounds

-- AssuranceReverify.Path.Examples
#print axioms AssuranceReverify.Path.Examples.directModel.denote_eq
#print axioms AssuranceReverify.Path.Examples.direct_realizes
#print axioms AssuranceReverify.Path.Examples.fixedModel.denote_eq
#print axioms AssuranceReverify.Path.Examples.fixed_realizes
#print axioms AssuranceReverify.Path.Examples.planApprox_check
#print axioms AssuranceReverify.Path.Examples.planApprox_wgsl_meets
#print axioms AssuranceReverify.Path.Examples.planFull_check
#print axioms AssuranceReverify.Path.Examples.planFull_rust_meets
#print axioms AssuranceReverify.Path.Examples.planSmall_check
#print axioms AssuranceReverify.Path.Examples.planSmall_rust_meets
#print axioms AssuranceReverify.Path.Examples.representable
#print axioms AssuranceReverify.Path.Examples.scale_plan_nonvacuous
#print axioms AssuranceReverify.Path.Examples.splitModel.denote_eq
#print axioms AssuranceReverify.Path.Examples.split_realizes

-- AssuranceReverify.Path.Negative
#print axioms AssuranceReverify.Path.Negative.direct_not_fit_full
#print axioms AssuranceReverify.Path.Negative.direct_not_fit_wgsl
#print axioms AssuranceReverify.Path.Negative.fixed_not_fit_exact
#print axioms AssuranceReverify.Path.Negative.half_realizes
#print axioms AssuranceReverify.Path.Negative.idModel.denote_eq
#print axioms AssuranceReverify.Path.Negative.identity_not_lowering_of_split
#print axioms AssuranceReverify.Path.Negative.impostor_named_split
#print axioms AssuranceReverify.Path.Negative.impostor_not_fit_full
#print axioms AssuranceReverify.Path.Negative.planApprox_rust_refused
#print axioms AssuranceReverify.Path.Negative.planImpostor_check
#print axioms AssuranceReverify.Path.Negative.planSmallSplit_check
#print axioms AssuranceReverify.Path.Negative.planSmall_both_refused
#print axioms AssuranceReverify.Path.Negative.planSmall_other_claim_refused
#print axioms AssuranceReverify.Path.Negative.planSmall_site_refused
#print axioms AssuranceReverify.Path.Negative.planSmall_tested_refused
#print axioms AssuranceReverify.Path.Negative.planSmall_unchecked_no_code
#print axioms AssuranceReverify.Path.Negative.planSmall_unclaimed_refused
#print axioms AssuranceReverify.Path.Negative.siteMismatch_kind
#print axioms AssuranceReverify.Path.Negative.siteUnavailable_kind
#print axioms AssuranceReverify.Path.Negative.unmetAssurance_kind

-- AssuranceReverify.Path.Pipeline
#print axioms AssuranceReverify.Path.Pipeline.check_error_ne_nil
#print axioms AssuranceReverify.Path.Pipeline.emit_ok
#print axioms AssuranceReverify.Path.Pipeline.eq_of_map_nodup
#print axioms AssuranceReverify.Path.Pipeline.mem_sortByName
#print axioms AssuranceReverify.Path.Pipeline.missingCapability_mem_reasons
#print axioms AssuranceReverify.Path.Pipeline.reasons_nil
#print axioms AssuranceReverify.Path.Pipeline.runSorted_planned
#print axioms AssuranceReverify.Path.Pipeline.run_admissible
#print axioms AssuranceReverify.Path.Pipeline.run_chosen_no_reason
#print axioms AssuranceReverify.Path.Pipeline.run_chosen_of_no_tie_rule
#print axioms AssuranceReverify.Path.Pipeline.run_code
#print axioms AssuranceReverify.Path.Pipeline.run_entries
#print axioms AssuranceReverify.Path.Pipeline.run_perm
#print axioms AssuranceReverify.Path.Pipeline.run_planned
#print axioms AssuranceReverify.Path.Pipeline.run_planned_of_rust
#print axioms AssuranceReverify.Path.Pipeline.run_tie_refused
#print axioms AssuranceReverify.Path.Pipeline.site_of_toRust?
#print axioms AssuranceReverify.Path.Pipeline.sortByName_perm
#print axioms AssuranceReverify.Path.Pipeline.sortNames_perm

-- AssuranceReverify.Path.Plan
#print axioms AssuranceReverify.Path.Lowering.agrees
#print axioms AssuranceReverify.Path.Lowering.arity
#print axioms AssuranceReverify.Path.Lowering.meets
#print axioms AssuranceReverify.Path.Plan.check_ok_iff
#print axioms AssuranceReverify.Path.Plan.toRust?_checked
#print axioms AssuranceReverify.Path.Plan.toRust?_meets
#print axioms AssuranceReverify.Path.Plan.toRust?_wgsl
#print axioms AssuranceReverify.Path.Plan.toWgsl?_checked
#print axioms AssuranceReverify.Path.Plan.toWgsl?_meets
#print axioms AssuranceReverify.Path.Plan.toWgsl?_rust

-- AssuranceReverify.Path.Scenarios
#print axioms AssuranceReverify.Path.Scenarios.direct_not_full
#print axioms AssuranceReverify.Path.Scenarios.direct_small
#print axioms AssuranceReverify.Path.Scenarios.fixed_not_exact
#print axioms AssuranceReverify.Path.Scenarios.fixed_small_within
#print axioms AssuranceReverify.Path.Scenarios.impostor_not_full
#print axioms AssuranceReverify.Path.Scenarios.impostor_small
#print axioms AssuranceReverify.Path.Scenarios.split_full
#print axioms AssuranceReverify.Path.Scenarios.split_small

-- AssuranceReverify.Path.Select
#print axioms AssuranceReverify.Path.best_spec
#print axioms AssuranceReverify.Path.compareByObjectives_chosen_best_first
#print axioms AssuranceReverify.Path.compareByObjectives_chosen_mem
#print axioms AssuranceReverify.Path.compareByObjectives_ne_duplicateNames
#print axioms AssuranceReverify.Path.compareByObjectives_ne_refused
#print axioms AssuranceReverify.Path.decideSurvivors_chosen_mem
#print axioms AssuranceReverify.Path.decideSurvivors_ne_duplicateNames
#print axioms AssuranceReverify.Path.decideSurvivors_refused_iff
#print axioms AssuranceReverify.Path.guaranteeExclusions_perm
#print axioms AssuranceReverify.Path.meets_of_exclusions_nil
#print axioms AssuranceReverify.Path.select_chosen_best_first
#print axioms AssuranceReverify.Path.select_chosen_meets
#print axioms AssuranceReverify.Path.select_chosen_mem
#print axioms AssuranceReverify.Path.select_considered
#print axioms AssuranceReverify.Path.select_duplicateNames_iff
#print axioms AssuranceReverify.Path.select_excluded
#print axioms AssuranceReverify.Path.select_refused_iff
