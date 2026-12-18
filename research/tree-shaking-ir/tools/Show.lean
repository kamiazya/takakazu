import Lean
open Lean IR
/-- Print the IR of the given decls (for hand classification). -/
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{module := `Lean}, {module := `Std}] {} (trustLevel := 1024) (loadExts := true)
  for a in args do
    match findEnvDecl env a.toName with
    | some d => IO.println s!"{d}"
    | none => IO.println s!"{a}: none"
