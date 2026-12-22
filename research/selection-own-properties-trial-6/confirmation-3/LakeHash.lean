/-
The hashes Lake itself computes (CONFIRMATION-3.md, PR4): for each argument `text:<file>` the hash
Lake gives a module's source text (`Lake.Hash.ofText`, as `Module.recFetchInput` reads it), and for
`bin:<file>` the hash Lake gives an artifact's bytes (`Lake.computeFileHash`, binary). Prints
`<16 hex digits>  <mode>  <file>` per argument. It imports `Lake` from the toolchain only, builds
nothing and elaborates no project module.

  lean --run confirmation-3/LakeHash.lean text:<file> bin:<file> ...
-/
import Lake
open Lake

def main (args : List String) : IO UInt32 := do
  let mut rc : UInt32 := 0
  for a in args do
    match a.splitOn ":" with
    | "text" :: rest =>
      let f := ":".intercalate rest
      let h := Hash.ofText (← IO.FS.readFile f)
      IO.println s!"{h}  text  {f}"
    | "bin" :: rest =>
      let f := ":".intercalate rest
      let h ← computeFileHash f
      IO.println s!"{h}  bin  {f}"
    | _ =>
      IO.eprintln s!"bad argument: {a}"
      rc := 2
  return rc
