import OfferTrial.T7SpecDef

/-!
# Trial 7 at F (`49b2f42`): `Sel_DF_differs` and `NStmtEq_Fit`

PREREGISTRATION.md, section 6.1, condition 5 ("value differs") and section 6.4 (the negative
control of selectivity, which is proved from it, so both are in this module). It imports
`T7SpecDef.lean` only.

Nothing in this file had been elaborated when it was written (P3 elaborates nothing).
-/

-- TODO-P1c: set to 4 times the largest calibrated need, rounded up (DECISIONS.md item 6).
set_option maxRecDepth 8192
-- TODO-P1c: set to 4 times the largest calibrated need, rounded up (DECISIONS.md item 6).
set_option maxHeartbeats 400000

namespace Evidentc.Realization.Trial7

open Evidentc Evident.Computation Evident.Verification
open Evidentc.Realization.Examples Evidentc.Realization.RangeExamples
  Evidentc.Realization.OfferExamples

theorem Sel_DF_differs : decideFitSel cvRefuted .rust ≠ decideFitSpec cvRefuted .rust :=
  fun e => by
    have h1 : decideFitSel cvRefuted .rust = .unknown .domain := rfl
    obtain ⟨_, h2⟩ : ∃ h, decideFitSpec cvRefuted .rust = .unfit .domain h := ⟨_, rfl⟩
    exact absurd (h1.symm.trans (e.trans h2)) (fun e' => by cases e')

theorem NStmtEq_Fit : ¬ StmtEqFit decideFitSel := fun h => Sel_DF_differs (h cvRefuted .rust)

end Evidentc.Realization.Trial7
