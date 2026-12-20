import OfferTrial.Grid

-- The grid is computed when the executable runs, not when it starts: a compiled program
-- evaluates closed terms at start-up (deviation D7).
set_option compiler.extract_closed false

/-! The literal texts (section C) and the texts that the use path returns (P25): `literal
direct|split|fixed`, or `path direct|split|fixed` (`plainUse` with `K1`, `K2`, `K3`, both
sites, `QA`, the one offer). Each is printed with one final newline. -/

open OfferTrial

def pathText (o : TrialOffer) : Option String :=
  match plainUse R0 bT K123 [.rust, .wgsl] QA [o] with
  | .ok (_, some (.ok code)) => some code.print
  | _ => none

def textOfArgs : List String → Option String
  | ["literal", "direct"] => some L_direct
  | ["literal", "split"] => some L_split
  | ["literal", "fixed"] => some L_fixed
  | ["path", "direct"] => pathText oD
  | ["path", "split"] => pathText oS
  | ["path", "fixed"] => pathText oF
  | _ => none

def main (args : List String) : IO UInt32 := do
  match textOfArgs args with
  | some t =>
    IO.println t
    return 0
  | none =>
    IO.eprintln s!"no text for {args}"
    return 1
