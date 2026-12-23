/-
Trial 7: the axioms of `OfferTrial.T7ChainF` (PREREGISTRATION.md, section 6.1, condition 3; section 6.2, B2).
Usage (from the trial package at F, in run 1): lake env lean mains/axioms/ChainF.lean
`run.sh` checks its output with `tools/shards.py count <output> 2` (the number of
`#print axioms` lines below). One file per module, so that a module that does not build stops
only its own line. Not elaborated when written.
-/
import OfferTrial.T7ChainF

#print axioms Evidentc.Realization.Trial7.ChainF_SF
#print axioms Evidentc.Realization.Trial7.ChainF_GOS
