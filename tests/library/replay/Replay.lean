-- SPDX-License-Identifier: Apache-2.0
/-
Copyright (c) 2023 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison, Sebastian Ullrich

Derived from `replayFromImports` in `src/lean/LeanChecker.lean` of Lean v4.36.0
(https://github.com/leanprover/lean4). Changed for this repository: it replays exactly one
module named on the command line, reports a rejection with exit code 1 instead of an uncaught
exception, prints the number of constants it read, and does not call `env.freeRegions`.
-/
import Lean.Replay
import Lean.Util.Path

/-!
# Replay one built module with the kernel

`lake env lean --run tests/library/replay/Replay.lean MODULE` sends every constant that the
`.olean` of exactly MODULE declares to the kernel again, in the environment of its imports, and
exits with code 1 when the kernel rejects one. A declaration that entered the environment
without a kernel check (meta code that turned the check off) is rejected here.

It uses `Kernel.Environment.replay` (`Lean.Replay`) and internal functions of Lean's import
(`findOLean`, `readModuleDataParts`, `importModulesCore`, `finalizeImport`), as `leanchecker`
does; a new Lean version can change them.

Why not `leanchecker`: it reads a module name as a prefix of the modules to check, so it cannot
select one module that has submodules. With Lean v4.36.0 it crashed (signal 11, in `findOLean`
of the second module) when one run held two modules of evidentc, for example
`Evidentc.Assumed.Lower` and `Evidentc.Assumed.Target`; each of them alone passed, and `Evident`
with `EvidentStd` (9 modules) passed in one run. replay.sh runs this file once per module.

What it does not check:
- unsafe and partial constants, which `Kernel.Environment.replay` skips;
- a theorem whose name, type, universe parameters and mutual block equal those of a theorem
  already in the environment (imported or replayed before): `Kernel.Environment.replay` skips
  it without checking its value;
- the imported modules (each is replayed by its own run);
- the entries of environment extensions (what meta code wrote to a registry is not a
  declaration).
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
