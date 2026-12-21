import Harness.Grid
import Mutants.M7

/-! The grid harness on the mutant M7. -/

/-- The path of `Mutants.M7`. -/
def path : AssurancePolicyTrial.Harness.PathOps where
  request := AssurancePolicyTrial.Copy.Policy.request
  check := AssurancePolicyTrial.Copy.check
  checkUnder := AssurancePolicyTrial.Copy.Plan.checkUnder
  selectUnder := AssurancePolicyTrial.Copy.Offer.selectUnder
  generateUnder := AssurancePolicyTrial.Copy.Offer.generateUnder

def main (args : List String) : IO UInt32 :=
  AssurancePolicyTrial.Harness.run path args
