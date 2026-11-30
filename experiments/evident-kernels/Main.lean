import EvidentKernels

/-!
Checks of the WESL package of the evident-kernels crate against the package model.

Usage:

* `lake exe generate modules`: the module paths of `EvidentKernels.kernelsPackage`, one
  `<domain>/<model>` per line.
* `lake exe generate entry <domain>/<model>`: the link entry of that module
  (`EvidentKernels.entry`).
* `lake exe generate layout DIR`: read every file under DIR (the package root,
  `src/shaders` of the crate) into the package model, and fail unless `checkLayout` holds,
  the package equals `kernelsPackage` up to the function bodies, and every module file
  contains the printed text of each of its WGSL ASTs.
-/

open Evidentc.Wesl EvidentKernels

def readPackage (root : System.FilePath) : IO (List (List String × String)) := do
  let paths ← root.walkDir
  let mut out := #[]
  for p in paths do
    if ← p.isDir then continue
    let rel := (p.toString.drop (root.toString.length + 1)).splitOn "/"
    out := out.push (rel, ← IO.FS.readFile p)
  pure out.toList

def layout (root : System.FilePath) : IO UInt32 := do
  let files ← readPackage root
  let pkg ← match Scan.scanPackage files with
    | .ok pkg => pure pkg
    | .error e => IO.eprintln s!"scan: {e}"; return 1
  IO.println s!"scanned {pkg.modules.length} modules: {", ".intercalate (pkg.modules.map (·.path.text))}"
  unless checkLayout pkg do
    IO.eprintln "checkLayout: false (the package breaks the layout rule)"
    return 1
  IO.println "checkLayout: true"
  let expected := kernelsPackage.modules.map Module.eraseBodies
  unless pkg.modules.length == expected.length && expected.all (pkg.modules.contains ·) do
    IO.eprintln "the scanned package differs from kernelsPackage (up to bodies)"
    IO.eprintln s!"scanned:  {reprStr pkg.modules}"
    IO.eprintln s!"expected: {reprStr expected}"
    return 1
  IO.println "scanned package equals kernelsPackage up to the function bodies"
  for (p, fns) in printedFns do
    let some (_, text) := files.find? (·.1 == [p.domain, p.model ++ ".wesl"])
      | IO.eprintln s!"missing module file {p.text}.wesl"; return 1
    for f in fns do
      unless (text.splitOn f).length > 1 do
        IO.eprintln s!"{p.text}.wesl does not contain the printed AST:\n{f}"
        return 1
    IO.println s!"{p.text}.wesl contains the printed ASTs of its {fns.length} functions"
  pure 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["modules"] =>
    for m in kernelsPackage.modules do IO.println m.path.text
    pure 0
  | ["entry", path] =>
    let some m := kernelsPackage.modules.find? (·.path.text == path)
      | IO.eprintln s!"no module {path}"; pure 2
    IO.print (entry kernelsPackage m)
    pure 0
  | ["layout", dir] => layout dir
  | _ =>
    IO.eprintln "usage: generate (modules | entry DOMAIN/MODEL | layout DIR)"
    pure 2
