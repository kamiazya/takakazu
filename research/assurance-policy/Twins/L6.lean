import Harness.Cases

/-! Twin of the guard of L6 in `Guards.lean`, with one expected value changed. It must fail to
elaborate. -/

open AssurancePolicyTrial.Harness in
#guard l6 product (withRefuted := "refused")
