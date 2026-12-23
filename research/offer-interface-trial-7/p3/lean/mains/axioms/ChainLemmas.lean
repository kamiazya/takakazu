/-
Trial 7: the axioms of `OfferTrial.T7ChainLemmas` (PREREGISTRATION.md, section 6.1, condition 3; section 6.2, B2).
Usage (from the trial package at F, in run 1): lake env lean mains/axioms/ChainLemmas.lean
`run.sh` checks its output with `tools/shards.py count <output> 11` (the number of
`#print axioms` lines below). One file per module, so that a module that does not build stops
only its own line. Not elaborated when written.
-/
import OfferTrial.T7ChainLemmas

#print axioms Evidentc.Realization.Trial7.feasibleVia_ok
#print axioms Evidentc.Realization.Trial7.feasibleVia_of_mem
#print axioms Evidentc.Realization.Trial7.findFeasibleVia_some
#print axioms Evidentc.Realization.Trial7.selectAmongVia_mem
#print axioms Evidentc.Realization.Trial7.selectFeasibleVia_mem
#print axioms Evidentc.Realization.Trial7.feasibleOffersVia_single
#print axioms Evidentc.Realization.Trial7.selectFeasibleVia_single
#print axioms Evidentc.Realization.Trial7.check_of_selectedVia
#print axioms Evidentc.Realization.Trial7.check_of_selectedF
#print axioms Evidentc.Realization.Trial7.generateVia_of_profile_nil
#print axioms Evidentc.Realization.Trial7.generateVia_eq_ok
