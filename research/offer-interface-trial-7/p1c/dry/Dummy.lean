/-! The dummy printer of the P1c dry run (PROBLEMS.md 5.2). It imports only `Init` and reads no
declaration of F or of `Evidentc`. Usage: `lean --run Dummy.lean N`: N lines, one JSON object
per cell in the six-key schema of trial 4's compare.py, plus `out`. -/

def cellLine (i : Nat) : String :=
  "{\"claims\":[],\"list\":[" ++ toString i ++ "],\"mode\":\"dummy\",\"out\":" ++
    toString ((i * 7919) % 1000003) ++ ",\"quality\":\"q\",\"request\":\"r\",\"sites\":[]}"

def main (args : List String) : IO Unit := do
  let n := (args.headD "0").toNat!
  let out ← IO.getStdout
  for i in [0:n] do
    out.putStrLn (cellLine i)
  out.flush
