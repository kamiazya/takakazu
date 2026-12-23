/-
Trial 7: the axioms of each negation of `OfferTrial/T7.lean` and of each Spec, Sel and NStmtEq
theorem of `OfferTrial/T7Spec.lean`, and of the chain rows of `OfferTrial/T7Chain.lean` (run 1, at F).
Usage: lake env lean mains/T7Axioms.lean
Each line must name only `propext`, `Classical.choice` and `Quot.sound` (or no axiom); `sorryAx`
or any other axiom fails the row (section 7). Not elaborated when written.
-/
import OfferTrial.T7
import OfferTrial.T7Spec
import OfferTrial.T7Chain

-- TODO-P1c: set to 4 times the largest calibrated need, rounded up (DECISIONS.md item 6).
set_option maxRecDepth 8192
-- TODO-P1c: set to 4 times the largest calibrated need, rounded up (DECISIONS.md item 6).
set_option maxHeartbeats 400000

open Evidentc.Realization.Trial7

#print axioms N_A1
#print axioms N_A2
#print axioms N_A3
#print axioms N_A4
#print axioms N_A5_AL
#print axioms N_A5_AE
#print axioms N_A6
#print axioms N_A7
#print axioms N_A8
#print axioms N_A9
#print axioms N_A10
#print axioms N_A11
#print axioms N_A12
#print axioms N_O6_CV
#print axioms Spec_DU
#print axioms Spec_DF
#print axioms Spec_CC
#print axioms Spec_PS
#print axioms Spec_AE
#print axioms Sel_DU
#print axioms Sel_DF
#print axioms Sel_CC
#print axioms Sel_PS
#print axioms Sel_AE
#print axioms Sel_DF_differs
#print axioms Sel_CC_differs
#print axioms Sel_PS_differs
#print axioms Sel_AE_differs
#print axioms NStmtEq_Fit
#print axioms NStmtEq_Cover
#print axioms NStmtEq_Plan
#print axioms NStmtEq_Asks
#print axioms ChainF_SF
#print axioms ChainF_GOS
#print axioms check_of_selectedF
#print axioms check_of_selectedO7
#print axioms N_O6_SF
#print axioms N_O8_SF
#print axioms N_O7_GOS
