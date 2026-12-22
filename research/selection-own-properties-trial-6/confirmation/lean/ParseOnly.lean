import Lean

/-!
# A parse-only gate (no elaboration, so no outcome)

`lake env lean --run ParseOnly.lean FILE IMPORT...` parses every command of FILE with the
syntax of the modules IMPORT (in place of FILE's own header, so that a trial module whose
`.olean` would reveal outcomes need not be built), and elaborates nothing. It prints each
parse error and exits 1 if there is one. Sound only when the replaced imports declare no
syntax of their own (checked separately by `grep` for `syntax`, `notation`, `macro`, `infix`).
-/
open Lean Parser

unsafe def main (args : List String) : IO UInt32 := do
  let file :: imports := args | IO.eprintln "usage: ParseOnly FILE IMPORT..."; return 2
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (imports.toArray.map fun m => { module := m.toName }) {}
    (loadExts := true)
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
  return if errs.isEmpty then 0 else 1
