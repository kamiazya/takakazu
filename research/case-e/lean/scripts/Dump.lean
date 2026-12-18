import X1.Print
open Lean

/-- `lake env lean --run scripts/Dump.lean <Module> [--only=<n1,n2,...>] [--import-only]`
prints one JSON object per constant of the module (X1.dump). `--only=` with an empty list prints no
templates (fingerprints and graph only). `--import-only` stops after the import (timing baseline). -/
unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  match args with
  | mod :: opts =>
    let m := mod.toName
    let env ← importModules #[{ module := m }] {} (trustLevel := 1024) (loadExts := true)
    if opts.contains "--import-only" then
      IO.println s!"{env.header.moduleNames.size} modules"; return 0
    let only := opts.findSome? fun o =>
      if o.startsWith "--only=" then
        let rest := (o.drop 7).toString
        some (if rest.isEmpty then [] else (rest.splitOn ",").map String.toName)
      else none
    let ctx : Core.Context := { fileName := "<x1>", fileMap := default }
    let (lines, _) ← (X1.dump m only).run' {} {} |>.toIO ctx { env }
    for l in lines do IO.println l.compress
    return 0
  | _ => IO.eprintln "usage: Dump <Module> [--only=a,b] [--import-only]"; return 1
