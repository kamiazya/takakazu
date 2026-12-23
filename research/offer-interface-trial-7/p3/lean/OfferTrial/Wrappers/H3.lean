import Evidentc.Realization.FeasibleExamples

/-!
# Trial 7 at F (`49b2f42`): the wrapper of H3

PREREGISTRATION.md, sections 5.1 to 5.3. The wrapper copy of row H3 alone, so that a
wrapper that does not elaborate stops only its own row (p3/README.md, "Modules"). The line
`-- wrapper <row> <file> <declaration of F>` precedes it; `tools/identity.py` checks that it
is F's declaration with the row's replacement applied once and the declared name changed,
byte for byte. Phase M elaborates this module (section 5.3, step 1).

Nothing in this file had been elaborated when it was written (P3 elaborates nothing).
-/

-- TODO-P1c: set to 4 times the largest calibrated need, rounded up (DECISIONS.md item 6).
set_option maxRecDepth 8192
-- TODO-P1c: set to 4 times the largest calibrated need, rounded up (DECISIONS.md item 6).
set_option maxHeartbeats 400000

namespace Evidentc.Realization.Trial7

open Evidentc Evident.Computation Evident.Verification
open Evident.Computation.Quality (Metric TieRule)
open Evidentc.Realization.Selection (KeyOrder Facts Candidate Record Decision)
open Evidentc.Realization.Examples Evidentc.Realization.RangeExamples
  Evidentc.Realization.OfferExamples
open private selectSorted from Evidentc.Realization.Select

section
variable {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}

-- wrapper H3 Evidentc/Realization/Offer.lean Offer.entryRequirement
def entryH3 (o : Offer m need conv) (e : o.Member) (req : Request)
    (b : Bounds need conv) (code : Code) : Assurance.Requirement where
  claim := codeLinkClaim
  required := req.evidence.toStatus
  subject := some (subject o.site code.print)
  domain := some (o.lowering.range b.intervals)

end

end Evidentc.Realization.Trial7
