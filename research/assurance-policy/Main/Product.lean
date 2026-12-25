import Harness.Grid

/-! The grid harness on the product: the library at T. -/

def main (args : List String) : IO UInt32 :=
  AssurancePolicyTrial.Harness.run AssurancePolicyTrial.Harness.product args
