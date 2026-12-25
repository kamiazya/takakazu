import Harness.Cases

/-!
# The single cases on the product (section 5)

One `#guard` per single case, each with its expected values of section 4 (E1 to E13) or of
section 5 (L2 to L6). Each has a twin in `Twins/`, with one expected value changed, that must
fail to elaborate. By prediction: P2c E3, E4, E6; P3c E11, E12; P4c E3, E6, E11; P5c E7, E9;
P6c E8, E10, E12, E13; the oracle's own cases E1, E2, E5; the limits L2 to L6.
-/

namespace AssurancePolicyTrial.Guards

open AssurancePolicyTrial.Harness

#guard e1 product
#guard e2 product
#guard e3 product
#guard e4 product
#guard e5 product
#guard e6 product
#guard e7 product
#guard e8 product
#guard e9 product
#guard e10 product
#guard e11 product
#guard e12 product
#guard e13 product
#guard l2 product
#guard l3
#guard l4 product
#guard l5 product
#guard l6 product

end AssurancePolicyTrial.Guards
