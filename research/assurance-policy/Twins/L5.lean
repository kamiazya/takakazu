import Harness.Cases

/-! Twin of the guard of L5 in `Guards.lean`, with one expected value changed. It must fail to
elaborate. -/

open AssurancePolicyTrial.Harness in
#guard l5 product (impostor := "refused")
