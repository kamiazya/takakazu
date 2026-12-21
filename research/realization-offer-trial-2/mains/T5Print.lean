import OfferTrial.T5Cands

/-! P41: the printed form (`reprStr`) of `xr` and of trial 2's `cD`, `cS`, `cF`, each after a
line `== <name>`. Run with `lake env lean --run` at main and at E. -/

def main : IO Unit := do
  for (n, c) in [("xr", OfferTrial.xr), ("cD", OfferTrial.T5.cD), ("cS", OfferTrial.T5.cS),
      ("cF", OfferTrial.T5.cF)] do
    IO.println s!"== {n}"
    IO.println (reprStr c)
