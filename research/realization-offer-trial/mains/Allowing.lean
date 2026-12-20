import OfferTrial.AllowingGrid

-- The grid is computed when the executable runs, not when it starts: a compiled program
-- evaluates closed terms at start-up (deviation D7).
set_option compiler.extract_closed false

/-! P27, P28: the allowing path against `selectWith` on the plain grid. -/

def main : IO Unit := do
  for l in OfferTrial.allowingLines () do
    IO.println l
