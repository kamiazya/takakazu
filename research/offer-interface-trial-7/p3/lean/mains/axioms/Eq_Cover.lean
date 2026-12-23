/-
Trial 7: the axioms of `OfferTrial.Eq.Cover` (PREREGISTRATION.md, section 6.1, condition 3; section 6.2, B2).
Usage (from the trial package at F, in run 1): lake env lean mains/axioms/Eq_Cover.lean
`run.sh` checks its output with `tools/shards.py count <output> 2` (the number of
`#print axioms` lines below). One file per module, so that a module that does not build stops
only its own line. Not elaborated when written.
-/
import OfferTrial.Eq.Cover

#print axioms Evidentc.Realization.Trial7.Sel_CC_differs
#print axioms Evidentc.Realization.Trial7.NStmtEq_Cover
