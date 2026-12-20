import OfferTrial.Grid

/-! The grid in oracle A's schema (`plain`, `feasible`) and the auxiliary lines
(`aux-plain`, `aux-feasible`). The feasible modes exist only where `Feasible` does. -/

def linesOf : List String → Option (List String)
  | ["plain"] => some OfferTrial.plainLines
  | ["aux-plain"] => some OfferTrial.auxPlainLines
  -- BEGIN feasible
  | ["feasible"] => some OfferTrial.feasibleLines
  | ["aux-feasible"] => some OfferTrial.auxFeasibleLines
  -- END feasible
  | _ => none

def main (args : List String) : IO UInt32 := do
  match linesOf args with
  | some ls =>
    for l in ls do
      IO.println l
    return 0
  | none =>
    IO.eprintln "usage: Grid.lean plain|aux-plain|feasible|aux-feasible"
    return 2
