import OfferTrial.Twins

/-! P2(c): the records of the hand-written twins on the plain grid (lists L1, L2, L5). -/

def main : IO Unit := do
  for l in OfferTrial.twinLines do
    IO.println l
