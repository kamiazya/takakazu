import OfferTrial.ChecksGrid

/-! P30, P31: the diagnostics of every derived candidate on the plain grid. -/

def main : IO Unit := do
  for l in OfferTrial.allChecksLines do
    IO.println l
