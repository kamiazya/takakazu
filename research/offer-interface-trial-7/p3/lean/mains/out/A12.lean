/-
Trial 7: the outputs of the output mutant A12 (B4; p3/OUTPUT-MUTANTS.md).
Usage (from the root of the trial package, at F, in run 1 only):
  lake env lean --run mains/out/A12.lean CELLS.tsv OUT.jsonl
Writes one JSON line per cell of CELLS.tsv, as `mains/T7GridPrint.lean` does, with that row's functions (`Grid.paramsA12`). A group
the row does not produce is still printed; `tools/project.py` keeps only the groups of
OUTPUT-MUTANTS.md. Exit codes: 0 printed, 2 usage error. One file per row, so that a row whose
functions do not elaborate stops only its own output. Not elaborated or run when written.
-/
import OfferTrial.Out.A12

-- TODO-P1c: set to 4 times the largest calibrated need, rounded up (DECISIONS.md item 6).
set_option maxRecDepth 8192
-- TODO-P1c: set to 4 times the largest calibrated need, rounded up (DECISIONS.md item 6).
set_option maxHeartbeats 400000

open Evidentc.Realization.Trial7.Grid in
def main (args : List String) : IO UInt32 := printCells "A12" paramsA12 args
