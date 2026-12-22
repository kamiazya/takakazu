import Compose2

-- One line for every theorem of `Compose2`: the 81 registered names (PREREG-COMPOSE2.md §9 with
-- the review response's two `RexhAsSmp` theorems), then the helper lemmas the proofs use (12), then
-- the post-hoc theorems (1): 94 in all. Checked by `scripts/check-axioms.py check --count 94`: each
-- may depend on `propext`, `Classical.choice` and `Quot.sound` only. `check.sh` compares the
-- registered section with the registered names, and the whole list with the theorems declared in
-- `Compose2/*.lean`.
-- Registered
#print axioms EvidenceContracts.Compose2.issue2_eq
#print axioms EvidenceContracts.Compose2.issue2_agrees_bound
#print axioms EvidenceContracts.Compose2.issue2_reading_table
#print axioms EvidenceContracts.Compose2.issue2_sound_by_kind
#print axioms EvidenceContracts.Compose2.cell2_P_P
#print axioms EvidenceContracts.Compose2.cell2_P_O
#print axioms EvidenceContracts.Compose2.cell2_P_S
#print axioms EvidenceContracts.Compose2.cell2_P_E
#print axioms EvidenceContracts.Compose2.cell2_O_P
#print axioms EvidenceContracts.Compose2.cell2_O_O
#print axioms EvidenceContracts.Compose2.cell2_O_S
#print axioms EvidenceContracts.Compose2.cell2_O_E
#print axioms EvidenceContracts.Compose2.cell2_S_P
#print axioms EvidenceContracts.Compose2.cell2_S_O
#print axioms EvidenceContracts.Compose2.cell2_S_S
#print axioms EvidenceContracts.Compose2.cell2_S_E
#print axioms EvidenceContracts.Compose2.cell2_E_P
#print axioms EvidenceContracts.Compose2.cell2_E_O
#print axioms EvidenceContracts.Compose2.cell2_E_S
#print axioms EvidenceContracts.Compose2.cell2_E_E
#print axioms EvidenceContracts.Compose2.fix2_COMPOK
#print axioms EvidenceContracts.Compose2.fix2_STEP
#print axioms EvidenceContracts.Compose2.fix2_RANGE
#print axioms EvidenceContracts.Compose2.fix2_LIPRANGE
#print axioms EvidenceContracts.Compose2.fix2_SCOPEX
#print axioms EvidenceContracts.Compose2.fix2_NONMONO
#print axioms EvidenceContracts.Compose2.fix2_MONO
#print axioms EvidenceContracts.Compose2.fix2_SCOPECOND
#print axioms EvidenceContracts.Compose2.sens2_proven
#print axioms EvidenceContracts.Compose2.sens2_declared
#print axioms EvidenceContracts.Compose2.sens2_measured
#print axioms EvidenceContracts.Compose2.sens2_absent
#print axioms EvidenceContracts.Compose2.fix2_STAGECOND
#print axioms EvidenceContracts.Compose2.fix2_FUSE
#print axioms EvidenceContracts.Compose2.fix2_RUNCOVER
#print axioms EvidenceContracts.Compose2.fix2_CANCEL
#print axioms EvidenceContracts.Compose2.fix2_SAMPF
#print axioms EvidenceContracts.Compose2.fix2_CANCELS
#print axioms EvidenceContracts.Compose2.truth_CANCELS
#print axioms EvidenceContracts.Compose2.msmp2_differs
#print axioms EvidenceContracts.Compose2.msmp2_agrees_off_sampled
#print axioms EvidenceContracts.Compose2.msmpAsObs_equiv_issue
#print axioms EvidenceContracts.Compose2.issuePP2_sound
#print axioms EvidenceContracts.Compose2.measComp2_sound_under
#print axioms EvidenceContracts.Compose2.observed_never_derived2
#print axioms EvidenceContracts.Compose2.kind_no_promotion2
#print axioms EvidenceContracts.Compose2.scope_inter_sound2
#print axioms EvidenceContracts.Compose2.whole_ref_some_premise2
#print axioms EvidenceContracts.Compose2.admitQ2_eq_on_bound
#print axioms EvidenceContracts.Compose2.admit_nothing_refused
#print axioms EvidenceContracts.Compose2.cell4_carry
#print axioms EvidenceContracts.Compose2.kill2_Mnaive
#print axioms EvidenceContracts.Compose2.kill2_MLdecl
#print axioms EvidenceContracts.Compose2.kill2_Mimage
#print axioms EvidenceContracts.Compose2.kill2_MlipImage
#print axioms EvidenceContracts.Compose2.kill2_MnaiveRange
#print axioms EvidenceContracts.Compose2.kill2_Mendpoint
#print axioms EvidenceContracts.Compose2.kill2_Mwide
#print axioms EvidenceContracts.Compose2.kill2_MsepDrop
#print axioms EvidenceContracts.Compose2.kill2_Mcond
#print axioms EvidenceContracts.Compose2.kill2_MrunImage
#print axioms EvidenceContracts.Compose2.kill2_Mobs
#print axioms EvidenceContracts.Compose2.kill2_MobsKeep
#print axioms EvidenceContracts.Compose2.kill2_MkindMax
#print axioms EvidenceContracts.Compose2.kill2_MsmpAsExh
#print axioms EvidenceContracts.Compose2.kill2_MexhAsSmp
#print axioms EvidenceContracts.Compose2.kill2_MestAsExh
#print axioms EvidenceContracts.Compose2.kill2_MsensAny
#print axioms EvidenceContracts.Compose2.kill2_MadmitAny
#print axioms EvidenceContracts.Compose2.rival_lower_table
#print axioms EvidenceContracts.Compose2.rival_lower_CANCELS
#print axioms EvidenceContracts.Compose2.rival_refused_table
#print axioms EvidenceContracts.Compose2.rival_refused_fixtures
#print axioms EvidenceContracts.Compose2.rival_untag_table
#print axioms EvidenceContracts.Compose2.rival_untag_sens
#print axioms EvidenceContracts.Compose2.rivals_tier23
#print axioms EvidenceContracts.Compose2.tier4_table
#print axioms EvidenceContracts.Compose2.rexhAsSmp_tier1
#print axioms EvidenceContracts.Compose2.rexhAsSmp_loses_tier4
#print axioms EvidenceContracts.Compose2.inst_sep_attained
#print axioms EvidenceContracts.Compose2.inst_fuse_conditional
-- Helpers
#print axioms EvidenceContracts.Compose2.issue2_issue
#print axioms EvidenceContracts.Compose2.issue2_some
#print axioms EvidenceContracts.Compose2.reading2_eq_readingOf
#print axioms EvidenceContracts.Compose2.dMetric_eq_metricK
#print axioms EvidenceContracts.Compose2.dAssm2_eq_assmK
#print axioms EvidenceContracts.Compose2.partTrue_bound
#print axioms EvidenceContracts.Compose2.relabelK_of_ne
#print axioms EvidenceContracts.Compose2.assemble_some
#print axioms EvidenceContracts.Compose2.tier23_of
#print axioms EvidenceContracts.Compose2.tier23_issue2
#print axioms EvidenceContracts.Compose2.relabelK_kind
#print axioms EvidenceContracts.Compose2.dMetric_exhAsSmp
-- Post hoc
#print axioms EvidenceContracts.Compose2.mutant_cells
