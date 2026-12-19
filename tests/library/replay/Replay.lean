import Lean.Replay
import Lean.Util.Path

/-!
# Replay one built module with the kernel

`lake env lean --run tests/library/replay/Replay.lean MODULE` sends every constant that the
`.olean` of exactly MODULE declares to the kernel again, in the environment of its imports, and
exits with code 1 when the kernel rejects one. A declaration that entered the environment
without a kernel check (meta code that turned the check off) is rejected here.

These are the steps of `replayFromImports` of `leanchecker` (Lean v4.36.0,
`src/lean/LeanChecker.lean`, Apache-2.0, by Kim Morrison and Sebastian Ullrich), for one module.
`leanchecker` itself takes a module name as a prefix of the modules to check, and with more than
one module in one process it crashed (signal 11, in `findOLean` of the second module) on the
modules of evidentc with Lean v4.36.0; replay.sh therefore runs this once per module.

What it does not check: unsafe and partial constants (`Kernel.Environment.replay` skips them),
the imported modules (each is replayed by its own run), and the entries of environment
extensions (what meta code wrote to a registry is not a declaration).
-/

open Lean

unsafe def main (args : List String) : IO UInt32 := do
  let [arg] := args | throw <| IO.userError s!"usage: Replay.lean MODULE, got {args}"
  let module := arg.toName
  if module.isAnonymous then throw <| IO.userError s!"not a module name: {arg}"
  initSearchPath (← findSysroot)
  let mFile ← findOLean module
  unless (← mFile.pathExists) do
    throw <| IO.userError s!"object file '{mFile}' of module {module} does not exist"
  -- All the data parts of the module (exported, server, private), as leanchecker reads them.
  let mut fnames := #[mFile]
  let sFile := OLeanLevel.server.adjustFileName mFile
  if (← sFile.pathExists) then
    fnames := fnames.push sFile
    let pFile := OLeanLevel.private.adjustFileName mFile
    if (← pFile.pathExists) then
      fnames := fnames.push pFile
  let parts ← readModuleDataParts fnames
  if h : parts.size = 0 then throw <| IO.userError "failed to read module data" else
  let (mod, _) := parts[0]
  let (_, s) ← importModulesCore mod.imports |>.run
  let env ← finalizeImport s mod.imports {} 0 false false (isModule := true)
  -- The last ("most private") part holds every constant of the module.
  let mut newConstants : Std.HashMap Name ConstantInfo := {}
  for name in parts[parts.size-1].1.constNames, ci in parts[parts.size-1].1.constants do
    newConstants := newConstants.insert name ci
  try
    discard <| env.toKernelEnv.replay newConstants
  catch e =>
    IO.eprintln s!"replay: the kernel rejects a declaration of {module}: {e}"
    return 1
  IO.println s!"replay: {module}: {newConstants.size} constants read, none rejected"
  return 0
