import AssuranceReverify.Path.AssuredScenarios

/-!
# Writing the code and the record of every scenario

Copied from `experiments/assured-selection/Emit.lean` at `d2e097d`, with the namespace renamed.
`lean --run Emit.lean DIR` writes, for each scenario of
`AssuranceReverify.Path.AssuredScenarios.outputs`, the text of its record to `DIR/<label>.txt`
and, when the run printed code, the Rust function to `DIR/<label>.rs`. A scenario without code
gets no `.rs` file.
-/

open AssuranceReverify.Path.AssuredScenarios in
def main (args : List String) : IO UInt32 := do
  let [dir] := args | do IO.eprintln "usage: Emit.lean DIR"; return 2
  for (label, code, text) in outputs do
    IO.FS.writeFile s!"{dir}/{label}.txt" (text ++ "\n")
    if code != "no code" then
      IO.FS.writeFile s!"{dir}/{label}.rs" (code ++ "\n")
  return 0
