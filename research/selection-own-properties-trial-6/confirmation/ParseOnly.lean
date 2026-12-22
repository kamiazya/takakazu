import Lean

/-!
# The parse-only gate of the confirmation (PR2)

`lean --run confirmation/ParseOnly.lean FILE...` parses every command of each FILE with the
syntax of core `Lean` only, in place of FILE's own imports, and elaborates nothing of FILE. It
prints each parse error and a count per file, and exits 1 if any file has a parse error (2 on a
usage error). It builds no project module, so it reveals no outcome of any registered row.

Sound only when the imports it replaces declare no syntax used by FILE. `confirmation/prerun.sh`
checks this with `grep` before running the gate. Adapted from the analysis's gate
(`confirmation/lean/ParseOnly.lean`), with the imports fixed to `Lean`.
-/
open Lean Parser

unsafe def main (files : List String) : IO UInt32 := do
  if files.isEmpty then
    IO.eprintln "usage: lean --run ParseOnly.lean FILE..."
    return 2
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `Lean }] {} (loadExts := true)
  let mut bad := 0
  for file in files do
    let input ← IO.FS.readFile file
    let ictx := mkInputContext input file
    let (_, st, msgs) ← parseHeader ictx
    let mut pst := st
    let mut msgs := msgs
    let mut n := 0
    repeat
      let (cmd, st', msgs') := parseCommand ictx { env, options := {} } pst msgs
      pst := st'
      msgs := msgs'
      if isTerminalCommand cmd then break
      n := n + 1
    let errs := msgs.toList.filter (·.severity == .error)
    for m in errs do IO.println (← m.toString)
    IO.println s!"{file}: {n} commands parsed, {errs.length} parse errors"
    unless errs.isEmpty do bad := bad + 1
  return if bad == 0 then 0 else 1
