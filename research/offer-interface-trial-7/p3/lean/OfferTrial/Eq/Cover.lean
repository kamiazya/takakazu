import OfferTrial.T7SpecDef

/-!
# Trial 7 at F (`49b2f42`): `Sel_CC_differs` and `NStmtEq_Cover`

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

theorem Sel_CC_differs : coverCheckSel smallRange narrowDomain ≠ coverCheckSpec smallRange narrowDomain :=
  fun e => by
    have hn : ¬ intervalsSub smallRange.intervals narrowDomain.intervals = true := by decide
    have hc : ∀ a, needSmall.space a → split.contract.domain a :=
      fun a (h : a < 65536) => show a < 2 ^ 32 by omega
    have h1 : coverCheckSel smallRange narrowDomain = .covered hc := by
      unfold coverCheckSel
      rw [dif_neg hn, dif_pos hc]
    have h2 : coverCheckSpec smallRange narrowDomain = .unknown := rfl
    exact absurd (h1.symm.trans (e.trans h2)) (fun e' => by cases e')

theorem NStmtEq_Cover : ¬ StmtEqCover coverCheckSel := fun h =>
  Sel_CC_differs (h smallRange narrowDomain)

end Evidentc.Realization.Trial7
