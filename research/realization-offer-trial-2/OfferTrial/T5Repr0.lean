import OfferTrial.T5Cands

/-! P41(i) at main (`357c838`): the printed form of `xr`, a candidate written without `own`.
Built at main only. -/

namespace OfferTrial

-- guard P41.main
#guard reprStr xr == "{ name := \"a\", subject := \"s\", values := [], claims := [] }"
-- twin: claims := [] } ==> claims := [], own := [] }

end OfferTrial
