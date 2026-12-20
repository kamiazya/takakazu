import OfferTrial.ChecksGrid

-- The grid is computed when the executable runs, not when it starts: a compiled program
-- evaluates closed terms at start-up (deviation D7).
set_option compiler.extract_closed false

/-! P30, P31: the diagnostics of every derived candidate on the plain grid. -/

def main : IO Unit := do
  for l in OfferTrial.allChecksLines () do
    IO.println l
