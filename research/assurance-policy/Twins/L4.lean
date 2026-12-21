import Harness.Cases

/-! Twin of the guard of L4 in `Guards.lean`, with one expected value changed. It must fail to
elaborate. -/

open AssurancePolicyTrial.Harness in
#guard l4 product (plainMet := false)
