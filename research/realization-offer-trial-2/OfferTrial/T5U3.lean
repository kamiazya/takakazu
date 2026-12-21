import Evidentc.Realization.Offer

/-! U3(c): the values of `Metrics.maxError` and `Metrics.divisions`, by `rfl`. Built at E
(declared in `Offer`) and at M51 (declared in `Metrics`, which `Offer` imports). Tool E does not
print these values. -/

namespace OfferTrial

theorem U3_maxError :
    Evidentc.Realization.Metrics.maxError = { name := "maxError", lowerIsBetter := true } := rfl

theorem U3_divisions :
    Evidentc.Realization.Metrics.divisions = { name := "divisions", lowerIsBetter := true } := rfl

end OfferTrial
