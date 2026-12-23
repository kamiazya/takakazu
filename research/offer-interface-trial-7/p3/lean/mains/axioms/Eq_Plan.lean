/-
Trial 7: the axioms of `OfferTrial.Eq.Plan` (PREREGISTRATION.md, section 6.1, condition 3; section 6.2, B2).
Usage (from the trial package at F, in run 1): lake env lean mains/axioms/Eq_Plan.lean
`run.sh` checks its output with `tools/shards.py count <output> 2` (the number of
`#print axioms` lines below). One file per module, so that a module that does not build stops
only its own line. Not elaborated when written.
-/
import OfferTrial.Eq.Plan

#print axioms Evidentc.Realization.Trial7.Sel_PS_differs
#print axioms Evidentc.Realization.Trial7.NStmtEq_Plan
