/-
Trial 7: the outputs of one output mutant (B4; p3/OUTPUT-MUTANTS.md).
Usage (from the root of the trial package, at F, in run 1 only):
  lake env lean --run mains/T7OutPrint.lean ROW CELLS.tsv OUT.jsonl
ROW is a row of section 5.1 with an output mutant (A1 to A12, H1 to H3, O6, O7, O8′) or `F` (the
identity control: F's functions with the proof-free generation). Writes one JSON line per cell
of CELLS.tsv, as `mains/T7GridPrint.lean` does, with that row's functions
(`Evidentc.Realization.Trial7.Grid.paramsOf`). A group the row does not produce is still printed;
`tools/project.py` keeps only the groups of OUTPUT-MUTANTS.md. Exit codes: 0 printed, 2 usage
error or unknown row. Not elaborated or run when written.
-/
import OfferTrial.T7Out

-- TODO-P1c: set to 4 times the largest calibrated need, rounded up (DECISIONS.md item 6).
set_option maxRecDepth 8192
-- TODO-P1c: set to 4 times the largest calibrated need, rounded up (DECISIONS.md item 6).
set_option maxHeartbeats 400000

open Evidentc.Realization.Trial7.Grid in
def main (args : List String) : IO UInt32 := do
  match args with
  | [row, cells, out] =>
    match paramsOf row with
    | none =>
      IO.eprintln s!"T7OutPrint: unknown row {row}"
      return 2
    | some P =>
      let lines := (← IO.FS.lines cells).filter (· ≠ "")
      IO.FS.withFile out .write fun h => do
        for l in lines do
          h.putStrLn (cell P l)
      IO.println s!"T7OutPrint {row}: {lines.size} cells"
      return 0
  | _ =>
    IO.eprintln "usage: lake env lean --run mains/T7OutPrint.lean ROW CELLS.tsv OUT.jsonl"
    return 2
