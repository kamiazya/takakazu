import OfferTrial.ChecksGrid

/-!
# I, P30: #834 calls the assurance item not applicable (C4-min)

Guards and twins as in `OfferTrial.S`.
-/

namespace OfferTrial

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization
open Evidentc.Realization.Selection (Candidate Record)

/-- The impostor's derived candidate with only `K2`. -/
def impostorK2 : List Candidate := derive R0 [K2] [oI]

-- guard P30.excluded
#guard (selectWith p0 QA impostorK2).excluded ==
  [("impostor", [.unmetAssurance [ownReq "scale.split.realizes" (about "rust" L_direct)]])]
-- twin: L_direct)]])] ==> L_split)]])]
-- guard P30.notApplicable
#guard impostorK2.map (fun k => assuranceOf (k.checks p0 QA)) == ["notApplicable"]
-- twin: ["notApplicable"] ==> ["undecidable"]

end OfferTrial
