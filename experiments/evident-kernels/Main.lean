import EvidentKernels
import Evidentc.Claim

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
* `lake exe generate manifest <domain>/<model> FILE`: the per-model manifest FILE with
  the claim `wesl_output_validates` replaced by the claims about the WESL module as the
  crate ships it (`weslClaims`).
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

/-- The claims about the WESL module at `p` as this crate ships it, which replace the claim
`wesl_output_validates` of the per-model manifest: that claim is about the per-model
generator's output, which has no `public`. -/
def weslClaims (p : ModPath) : List Evidentc.Claim := [
  ⟨"wesl_output_validates", .tested,
    s!"experiments/evident-kernels/check.sh, through scripts/check-generated.sh wgsl: naga --input-kind wgsl (naga-cli 30.0.2) on src/shaders/{p.text}.wesl with `public ` removed before `fn` at the start of each line; compare-legacy.sh checks that this text equals the per-model generator's `generate wesl` output",
    s!"src/shaders/{p.text}.wesl uses the WESL-only keyword `public` and is not itself a WGSL module; with `public ` removed it parses and validates as a WGSL module with the naga version used. Says nothing about other WGSL implementations or about the values computed on a GPU"⟩,
  ⟨"wesl_package_links", .tested,
    s!"experiments/evident-kernels/check.sh: link-check links the entry `generate entry {p.text}`, which imports every public function of this module from evident_kernels::shaders::PACKAGE, with the wesl crate 0.6.0 (default CompileOptions), and requires as many package functions in the result as Evidentc.Wesl.Package.link keeps; naga --input-kind wgsl (naga-cli 30.0.2) validates the linked WGSL",
    "importing all public functions of this module into one entry links with wesl 0.6.0 and the linked WGSL validates with the naga version used. Says nothing about other entries, other WESL linkers or versions, or the values computed on a GPU"⟩]

/-- The per-model manifest at `src` with its line for the claim `wesl_output_validates`
replaced by `weslClaims p`, one claim per line. -/
def manifest (p : ModPath) (src : System.FilePath) : IO UInt32 := do
  let lines := (← IO.FS.readFile src).splitOn "\n"
  let isOld (l : String) := l.startsWith "    {\"claim\": \"wesl_output_validates\""
  unless (lines.filter isOld).length == 1 do
    IO.eprintln s!"{src}: expected one line for the claim wesl_output_validates"
    return 1
  let repl := (weslClaims p).map fun c => s!"    {c.json},"
  IO.print ("\n".intercalate (lines.flatMap fun l => if isOld l then repl else [l]))
  pure 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["manifest", path, src] =>
    let some m := kernelsPackage.modules.find? (·.path.text == path)
      | IO.eprintln s!"no module {path}"; pure 2
    manifest m.path src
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
    IO.eprintln "usage: generate (modules | entry DOMAIN/MODEL | layout DIR | manifest DOMAIN/MODEL FILE)"
    pure 2
