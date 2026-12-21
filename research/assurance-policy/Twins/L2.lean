import Harness.Cases

/-! Twin of the guard of L2 in `Guards.lean`, with one expected value changed. It must fail to
elaborate. -/

open AssurancePolicyTrial.Harness in
#guard l2 product (adopted := [["h"]])
