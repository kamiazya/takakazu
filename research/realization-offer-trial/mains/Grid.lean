import OfferTrial.Grid

-- The grid is computed when the executable runs, not when it starts: a compiled program
-- evaluates closed terms at start-up (deviation D7).
set_option compiler.extract_closed false

/-! The grid in oracle A's schema (`plain`, `feasible`) and the auxiliary lines
(`aux-plain`, `aux-feasible`). The feasible modes exist only where `Feasible` does.

`Grid MODE [K N]`: with K and N, only the K-th of N contiguous chunks of the cells, in order
(deviation D9: the chunks run in parallel, and their outputs joined in order are the output
without K and N). Each line is printed as soon as its cell is computed. -/

open OfferTrial

def lineOf : String → Option (Cell → Option String)
  | "plain" => some fun c => some (plainLine c)
  | "aux-plain" => some auxPlainLine
  -- BEGIN feasible
  | "feasible" => some fun c => some (feasibleLine c)
  | "aux-feasible" => some auxFeasibleLine
  -- END feasible
  | _ => none

def chunk (k n : Nat) (cs : List Cell) : List Cell :=
  let size := (cs.length + n - 1) / n
  (cs.drop (k * size)).take size

def main (args : List String) : IO UInt32 := do
  let (mode, part) := match args with
    | [m] => (m, none)
    | [m, k, n] => (m, some (k.toNat!, n.toNat!))
    | _ => ("", none)
  match lineOf mode, part with
  | some f, part =>
    let cs := match part with
      | some (k, n) => chunk k n cells
      | none => cells
    let out ← IO.getStdout
    for c in cs do
      if let some l := f c then
        out.putStrLn l
        out.flush
    return 0
  | none, _ =>
    IO.eprintln "usage: Grid MODE [K N], MODE plain|aux-plain|feasible|aux-feasible"
    return 2
