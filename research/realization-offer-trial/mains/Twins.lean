import OfferTrial.Twins

-- The grid is computed when the executable runs, not when it starts: a compiled program
-- evaluates closed terms at start-up (deviation D7).
set_option compiler.extract_closed false

/-! P2(c): the records of the hand-written twins on the plain grid (lists L1, L2, L5). -/

def main : IO Unit := do
  for l in OfferTrial.twinLines () do
    IO.println l
