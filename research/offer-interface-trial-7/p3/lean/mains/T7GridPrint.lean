/-
Trial 7: the grid printer at F (PREREGISTRATION.md, section 4.3; p3/GRID.md).
Usage (from the root of the trial package, at F, in run 1 only):
  lake env lean --run mains/T7GridPrint.lean CELLS.tsv OUT.tsv
Reads each line of CELLS.tsv (written by `tools/grid.py`) and writes the line, a tab, and the
outputs of `Evidentc.Realization.Trial7.Grid.cell`, in the same order. Not elaborated or run when
written: section 7.2 forbids running the grid at F before registration.
-/
import OfferTrial.T7Grid

-- TODO-P1c: set to 4 times the largest calibrated need, rounded up (DECISIONS.md item 6).
set_option maxRecDepth 8192
-- TODO-P1c: set to 4 times the largest calibrated need, rounded up (DECISIONS.md item 6).
set_option maxHeartbeats 400000

def main (args : List String) : IO UInt32 := do
  match args with
  | [cells, out] =>
    let lines := (← IO.FS.lines cells).filter (· ≠ "")
    IO.FS.withFile out .write fun h => do
      for l in lines do
        h.putStrLn (l ++ "\t" ++ Evidentc.Realization.Trial7.Grid.cell l)
    IO.println s!"T7GridPrint: {lines.size} cells"
    return 0
  | _ =>
    IO.eprintln "usage: lake env lean --run mains/T7GridPrint.lean CELLS.tsv OUT.tsv"
    return 2
