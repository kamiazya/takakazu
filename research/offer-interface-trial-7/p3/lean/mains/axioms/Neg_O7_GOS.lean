/-
Trial 7: the axioms of `OfferTrial.Neg.O7_GOS` (PREREGISTRATION.md, section 6.1, condition 3; section 6.2, B2).
Usage (from the trial package at F, in run 1): lake env lean mains/axioms/Neg_O7_GOS.lean
`run.sh` checks its output with `tools/shards.py count <output> 1` (the number of
`#print axioms` lines below). One file per module, so that a module that does not build stops
only its own line. Not elaborated when written.
-/
import OfferTrial.Neg.O7_GOS

#print axioms Evidentc.Realization.Trial7.N_O7_GOS
