import OfferTrial.T5Cands

/-! P41(i) at E (`eb2b02f`): the printed form of `xr`, a candidate written without `own`.
Built at E only. -/

namespace OfferTrial

-- guard P41.E
#guard reprStr xr == "{ name := \"a\", subject := \"s\", values := [], claims := [], own := [] }"
-- twin: , own := [] } ==>  }

end OfferTrial
