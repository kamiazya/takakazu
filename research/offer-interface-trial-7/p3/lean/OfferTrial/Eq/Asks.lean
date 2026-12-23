import OfferTrial.T7SpecDef

/-!
# Trial 7 at F (`49b2f42`): `Sel_AE_differs` and `NStmtEq_Asks`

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

theorem Sel_AE_differs :
    asksSel Offer.linkRequirement (directAt .wgsl) (directMember .wgsl) askProven boundsSmall
        codeW ≠
      asksSpec Offer.linkRequirement (directAt .wgsl) (directMember .wgsl) askProven boundsSmall
        codeW := by
  have hn : ¬ (Fit needSmall (directMember .wgsl).1.contract (directAt .wgsl).site ∧
      (directMember .wgsl).1.contract.Holds (directAt .wgsl).impl.impl) :=
    fun hp => absurd hp.1.site (by decide)
  unfold asksSel asksSpec
  simp only [dif_neg hn]
  intro e
  exact absurd (congrArg List.length e) (by decide)

theorem NStmtEq_Asks : ¬ StmtEqAsks Offer.linkRequirement (asksSel Offer.linkRequirement) :=
  fun h => Sel_AE_differs (h (directAt .wgsl) (directMember .wgsl) askProven boundsSmall codeW)

end Evidentc.Realization.Trial7
