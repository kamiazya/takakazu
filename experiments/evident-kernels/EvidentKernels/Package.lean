import Evidentc.Wesl.Package
import IntegerPrng.WgslLower
import ChipWord.Kernel
import Xoshiro128Output.Kernel
import Crc16.Kernel

/-!
# The WESL package `evident_kernels`

`kernelsPackage` is `Evidentc.Wesl.emittedPackage` on the WGSL ASTs that the generators
print: `IntegerPrng.xorshift32Wgsl` in `random/xorshift32`, `ChipWord.chipWordWgsl` and
`ChipWord.state32Wgsl` in `random/chip_word`, `Xoshiro128Output.plusPlusWgsl` and
`Xoshiro128Output.starStarWgsl` in `random/xoshiro128_output`, and `Crc16.crcWgsl` in
`checksum/crc16_ccitt_false`. `kernelsPackage_layout` is the instance of
`Evidentc.Wesl.emittedPackage_layout`: the package satisfies the layout rule.

`kernelsPackage` is what the files of the crate are compared with: `check.sh` reads the
emitted `src/shaders` into the package model (`EvidentKernels.Scan.scanPackage`), runs
`checkLayout` on it, and requires that it equals `kernelsPackage` up to the function
bodies, which the scanner does not read, and that each module file contains the printed
text of each of its ASTs (`printedFns`).

`entry` is a WESL module that imports every exported name of one module and calls each
exported function from a compute entry point; `check.sh` links it with the `wesl`
compiler and validates the result with naga. `entry` also records how many declarations
the linking model of `Evidentc.Wesl` keeps for it (`Package.link`).
-/

namespace EvidentKernels

open Evidentc Evidentc.Wesl

/-- The name of the WESL package, as a consumer writes it in an import. -/
def packageName : String := "evident_kernels"

-- The ASTs carry the names that `emittedPackage` gives their declarations, so the printed
-- functions have the declared names.
example : IntegerPrng.xorshift32Wgsl.name = "xorshift32_step" := rfl
example : ChipWord.chipWordWgsl.name = "xorshift32_chip_word" := rfl
example : ChipWord.state32Wgsl.name = "xorshift32_state32" := rfl
example : Xoshiro128Output.plusPlusWgsl.name = "xoshiro128pp_output" := rfl
example : Xoshiro128Output.starStarWgsl.name = "xoshiro128ss_output" := rfl
example : Crc16.crcWgsl.name = "crc16_ccitt_false_magic_id" := rfl

def kernelsPackage : Package :=
  emittedPackage IntegerPrng.xorshift32Wgsl ChipWord.chipWordWgsl ChipWord.state32Wgsl
    Xoshiro128Output.plusPlusWgsl Xoshiro128Output.starStarWgsl Crc16.crcWgsl

theorem kernelsPackage_layout : Layout kernelsPackage := emittedPackage_layout _ _ _ _ _ _

/-- The printed functions of each module, in the order of its declarations. -/
def printedFns : List (ModPath × List String) := [
  (⟨"random", "xorshift32"⟩, [IntegerPrng.xorshift32Wgsl.print]),
  (⟨"random", "chip_word"⟩, [ChipWord.chipWordWgsl.print, ChipWord.state32Wgsl.print]),
  (⟨"random", "xoshiro128_output"⟩,
    [Xoshiro128Output.plusPlusWgsl.print, Xoshiro128Output.starStarWgsl.print]),
  (⟨"checksum", "crc16_ccitt_false"⟩, [Crc16.crcWgsl.print])]

#guard printedFns.map (·.1) = kernelsPackage.modules.map (·.path)

/-- A module without the function bodies, which the scanner does not read. -/
def Module.eraseBodies (m : Module) : Module :=
  { m with decls := m.decls.map fun d => { d with body := none } }

def _root_.Evidentc.Wesl.ModPath.text (p : ModPath) : String := s!"{p.domain}/{p.model}"

/-- The entry for module `m`: an import of each exported name, and a compute entry point
that calls each exported function on words of a storage buffer. The first line records
the number of declarations that `Package.link` keeps for these imports. -/
def entry (pkg : Package) (m : Module) : String :=
  let qs := m.exports.map (QName.mk m.path)
  let kept := match pkg.link qs with
    | some ds => toString ds.length
    | none => "none"
  let calls := (m.exports.zip (List.range m.exports.length)).filterMap fun (n, i) => do
    let d ← m.decls.find? (·.name == n)
    let f ← d.body
    let args := ", ".intercalate ((List.range f.params.length).map fun j => s!"io[{j}]")
    pure s!"    io[{i}] = {n}({args});\n"
  s!"// lean-link-keeps: {kept}\n" ++
  String.join (m.exports.map fun n =>
    s!"import {packageName}::{m.path.domain}::{m.path.model}::{n};\n") ++
  "\n@group(0) @binding(0) var<storage, read_write> io: array<u32>;\n\n" ++
  "@compute @workgroup_size(1)\nfn main() {\n" ++ String.join calls ++ "}\n"

#guard (kernelsPackage.modules.find? (·.path == ⟨"checksum", "crc16_ccitt_false"⟩)).map
    (entry kernelsPackage) = some
  ("// lean-link-keeps: 1\n" ++
   "import evident_kernels::checksum::crc16_ccitt_false::crc16_ccitt_false_magic_id;\n\n" ++
   "@group(0) @binding(0) var<storage, read_write> io: array<u32>;\n\n" ++
   "@compute @workgroup_size(1)\nfn main() {\n" ++
   "    io[0] = crc16_ccitt_false_magic_id(io[0], io[1]);\n}\n")

end EvidentKernels
