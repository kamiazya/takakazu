import Evidentc.Wesl.Package
import IntegerPrng.WgslLower
import ChipWord.Kernel
import Xoshiro128Output.Kernel
import Xoshiro128State.Kernel
import BoundedU32.Kernel
import TilePattern.Kernel
import TilePattern.MaskedKernel
import TilePattern.PixelKernel
import Crc16.Kernel

/-!
# The WESL package `evident_kernels`

`kernelsPackage` is `Evidentc.Wesl.emittedPackage` on the WGSL ASTs that the generators
print: `IntegerPrng.xorshift32Wgsl` in `random/xorshift32`, `ChipWord.chipWordWgsl` and
`ChipWord.state32Wgsl` in `random/chip_word`, `Xoshiro128Output.plusPlusWgsl` and
`Xoshiro128Output.starStarWgsl` in `random/xoshiro128_output`, `Xoshiro128State.nextWgsl` and
`Xoshiro128State.advanceWgsl` in `random/xoshiro128_state` (a function that returns an array
and one that updates an array in place), `BoundedU32.tryWgsl` in `random/bounded_u32` (a
function that returns an array), `TilePattern.tileWgsl`, `TilePattern.maskedWgsl` and
`TilePattern.pixelWgsl` in `image/tile_pattern`, and `Crc16.crcWgsl` in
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
example : Xoshiro128State.nextWgsl.name = "xoshiro128_next" := rfl
example : Xoshiro128State.advanceWgsl.name = "xoshiro128_advance" := rfl
example : BoundedU32.tryWgsl.name = "bounded_u32_try" := rfl
example : TilePattern.tileWgsl.name = "tile_pattern_word" := rfl
example : TilePattern.maskedWgsl.name = "tile_pattern_masked_word" := rfl
example : TilePattern.pixelWgsl.name = "tile_pattern_masked_pixel" := rfl

def kernelsPackage : Package :=
  emittedPackage IntegerPrng.xorshift32Wgsl ChipWord.chipWordWgsl ChipWord.state32Wgsl
    Xoshiro128Output.plusPlusWgsl Xoshiro128Output.starStarWgsl Xoshiro128State.nextWgsl
    Xoshiro128State.advanceWgsl BoundedU32.tryWgsl TilePattern.tileWgsl TilePattern.maskedWgsl
    TilePattern.pixelWgsl Crc16.crcWgsl

theorem kernelsPackage_layout : Layout kernelsPackage :=
  emittedPackage_layout _ _ _ _ _ _ _ _ _ _ _ _

/-- The printed functions of each module, in the order of its declarations. -/
def printedFns : List (ModPath × List String) := [
  (⟨"random", "xorshift32"⟩, [IntegerPrng.xorshift32Wgsl.print]),
  (⟨"random", "chip_word"⟩, [ChipWord.chipWordWgsl.print, ChipWord.state32Wgsl.print]),
  (⟨"random", "xoshiro128_output"⟩,
    [Xoshiro128Output.plusPlusWgsl.print, Xoshiro128Output.starStarWgsl.print]),
  (⟨"random", "xoshiro128_state"⟩,
    [Xoshiro128State.nextWgsl.print, Xoshiro128State.advanceWgsl.print]),
  (⟨"random", "bounded_u32"⟩, [BoundedU32.tryWgsl.print]),
  (⟨"image", "tile_pattern"⟩,
    [TilePattern.tileWgsl.print, TilePattern.maskedWgsl.print, TilePattern.pixelWgsl.print]),
  (⟨"checksum", "crc16_ccitt_false"⟩, [Crc16.crcWgsl.print])]

#guard printedFns.map (·.1) = kernelsPackage.modules.map (·.path)

/-- A module without the function bodies, which the scanner does not read. -/
def Module.eraseBodies (m : Module) : Module :=
  { m with decls := m.decls.map fun d => { d with body := none } }

def _root_.Evidentc.Wesl.ModPath.text (p : ModPath) : String := s!"{p.domain}/{p.model}"

/-- The call of export number `i`, named `n`, in the entry, from the shape of its AST in the
package model: a `u32` function writes its result to `io[i]`; a function that returns an
array writes its first word there, and a function that updates an array in place is called
on a `var` holding the first words of `io` and writes the first word of the array there. -/
def entryCall (m : Module) (n : String) (i : Nat) : Option String :=
  let ios (k : Nat) := ", ".intercalate ((List.range k).map fun j => s!"io[{j}]")
  match (m.decls.find? (·.name == n)).bind (·.body) with
  | some (.u32 f) => some s!"    io[{i}] = {n}({ios f.params.length});\n"
  | some (.array f) =>
    some s!"    let r{i} = {n}({ios f.params.length});\n    io[{i}] = r{i}[0];\n"
  | some (.inPlace f) =>
    some (s!"    var s{i} = array<u32, {f.results.length}>({ios f.results.length});\n" ++
      s!"    {n}(&s{i});\n    io[{i}] = s{i}[0];\n")
  | none => none

/-- The entry for module `m`: an import of each exported name, and a compute entry point
that calls each exported function on words of a storage buffer (`entryCall`). The first line
records the number of declarations that `Package.link` keeps for these imports. -/
def entry (pkg : Package) (m : Module) : String :=
  let qs := m.exports.map (QName.mk m.path)
  let kept := match pkg.link qs with
    | some ds => toString ds.length
    | none => "none"
  let calls := (m.exports.zip (List.range m.exports.length)).filterMap fun (n, i) =>
    entryCall m n i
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

#guard (kernelsPackage.modules.find? (·.path == ⟨"random", "xoshiro128_state"⟩)).map
    (entry kernelsPackage) = some
  ("// lean-link-keeps: 2\n" ++
   "import evident_kernels::random::xoshiro128_state::xoshiro128_next;\n" ++
   "import evident_kernels::random::xoshiro128_state::xoshiro128_advance;\n\n" ++
   "@group(0) @binding(0) var<storage, read_write> io: array<u32>;\n\n" ++
   "@compute @workgroup_size(1)\nfn main() {\n" ++
   "    let r0 = xoshiro128_next(io[0], io[1], io[2], io[3]);\n    io[0] = r0[0];\n" ++
   "    var s1 = array<u32, 4>(io[0], io[1], io[2], io[3]);\n    xoshiro128_advance(&s1);\n" ++
   "    io[1] = s1[0];\n}\n")

end EvidentKernels
