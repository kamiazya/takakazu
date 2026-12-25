import Harness.Cases

/-! Twin of the guard of E1 in `Guards.lean`, with one expected value changed. It must fail to
elaborate. -/

open AssurancePolicyTrial.Harness in
#guard e1 product (adopted := [["h"]])
