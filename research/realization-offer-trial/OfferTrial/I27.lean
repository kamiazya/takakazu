import OfferTrial.Fixture

/-!
# I, P27: #829's allowing path ignores `own` (C3-min)

Guards and twins as in `OfferTrial.S`.
-/

namespace OfferTrial

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization

-- guard P27.allowing
#guard (selectWithAllowing [] QA (derive R0 [K2] [oI])).record.decision == .chosen "impostor" none
-- twin: .chosen "impostor" none ==> .refused
-- guard P27.plain
#guard (selectWith p0 QA (derive R0 [K2] [oI])).decision == .refused
-- twin: .refused ==> .chosen "impostor" none

end OfferTrial
