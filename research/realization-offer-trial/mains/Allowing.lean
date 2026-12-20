import OfferTrial.AllowingGrid

/-! P27, P28: the allowing path against `selectWith` on the plain grid. -/

def main : IO Unit := do
  for l in OfferTrial.allowingLines do
    IO.println l
