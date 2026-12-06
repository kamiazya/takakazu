import ExpRealizationChoice

/-! The axioms of the theorems that the claims name (check.sh: scripts/check-axioms.py accepts
`propext`, `Classical.choice` and `Quot.sound` only). -/

-- H1: inlining.
#print axioms ExpRealizationChoice.polyProgram_eq
#print axioms ExpRealizationChoice.polyProgram_evalWith
#print axioms ExpRealizationChoice.poly_iff_permits
-- H2, H3: the bounds of the rows.
#print axioms ExpRealizationChoice.Bound.expProgram_sub
#print axioms ExpRealizationChoice.Bound.poly_channel_error
#print axioms ExpRealizationChoice.Bound.rustNative_sound
#print axioms ExpRealizationChoice.Bound.rustPoly_sound
#print axioms ExpRealizationChoice.Bound.table_sound
-- H4: soundness.
#print axioms ExpRealizationChoice.diagnose_eq_nil_iff
#print axioms ExpRealizationChoice.diagnose_reasons
#print axioms ExpRealizationChoice.select_sound
#print axioms ExpRealizationChoice.sound_select
#print axioms ExpRealizationChoice.Bound.select_sound_bound
-- H5: refusal, no silent downgrade.
#print axioms ExpRealizationChoice.select_error_iff
#print axioms ExpRealizationChoice.select_error_nonempty
#print axioms ExpRealizationChoice.noDowngrade_select
-- H6: proven only.
#print axioms ExpRealizationChoice.provenOnlySafe_select
#print axioms ExpRealizationChoice.table_wellFormed
#print axioms ExpRealizationChoice.table_calls_exp_only
#print axioms ExpRealizationChoice.provenOnlySafe
-- H7: the manifest.
#print axioms ExpRealizationChoice.mem_assumedOpsOf
#print axioms ExpRealizationChoice.manifestExact_assumedOpsOf
-- H8: monotonicity.
#print axioms ExpRealizationChoice.select_monotone
#print axioms ExpRealizationChoice.select_feasible_mono
#print axioms ExpRealizationChoice.trust_tightening_less_accurate
-- H9: the outcomes.
#print axioms ExpRealizationChoice.cost_native
#print axioms ExpRealizationChoice.cost_poly
#print axioms ExpRealizationChoice.rustNative_assumptions
#print axioms ExpRealizationChoice.rustPoly_assumptions
#print axioms ExpRealizationChoice.rust30_assumed
#print axioms ExpRealizationChoice.rust30_proven
#print axioms ExpRealizationChoice.rust22_assumed
#print axioms ExpRealizationChoice.rust22_proven
#print axioms ExpRealizationChoice.rust20_assumed
#print axioms ExpRealizationChoice.rust20_proven
#print axioms ExpRealizationChoice.wgsl_refused
#print axioms ExpRealizationChoice.wgsl_diagnostics
#print axioms ExpRealizationChoice.byName_all
#print axioms ExpRealizationChoice.status_requirement_refuses_both
-- The negative controls (Lean halves).
#print axioms ExpRealizationChoice.ignoreTrust_not_provenOnlySafe
#print axioms ExpRealizationChoice.ignoreBound_not_sound
#print axioms ExpRealizationChoice.drop_not_manifestExact
#print axioms ExpRealizationChoice.fallback_not_noDowngrade
#print axioms ExpRealizationChoice.lavapipeRow_refuted
#print axioms ExpRealizationChoice.lavapipeTable_refuses
#print axioms ExpRealizationChoice.Bound.native1_not_rowSound
#print axioms ExpRealizationChoice.requestOrder_not_monotone
