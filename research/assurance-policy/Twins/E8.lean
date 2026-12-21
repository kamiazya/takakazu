import Harness.Cases

/-! Twin of the guard of E8 in `Guards.lean`, with one expected value changed. It must fail to
elaborate. -/

open AssurancePolicyTrial.Harness in
#guard e8 product (decision := "chosen direct divisions")
