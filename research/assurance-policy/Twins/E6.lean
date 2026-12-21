import Harness.Cases

/-! Twin of the guard of E6 in `Guards.lean`, with one expected value changed. It must fail to
elaborate. -/

open AssurancePolicyTrial.Harness in
#guard e6 product (adopted := [[], []])
