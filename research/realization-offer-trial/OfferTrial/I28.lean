import OfferTrial.Fixture

/-!
# I, P28: the ported #829 restores it (C3-fix)

Guards and twins as in `OfferTrial.S`.
-/

namespace OfferTrial

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization

-- guard P28.allowing
#guard (selectWithAllowing [] QA (derive R0 [K2] [oI])).record.decision == .refused
-- twin: .refused ==> .chosen "impostor" none

end OfferTrial
