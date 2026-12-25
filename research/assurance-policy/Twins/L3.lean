import Harness.Cases

/-! Twin of the guard of L3 in `Guards.lean`, with one expected value changed. It must fail to
elaborate. -/

open AssurancePolicyTrial.Harness in
#guard l3 (refused := false)
