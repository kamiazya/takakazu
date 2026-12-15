import Evidentc.Wesl.Package
import Reference.WgslLower
import Constructs

/-!
# The WESL package of the reference crate

`referencePackage` is the WESL package that `expected/` ships (`src/shaders`), in the package
model of `Evidentc.Wesl`, with three modules: `random/xorshift32`, that exports the WGSL AST
`Reference.xorshift32Wgsl` as the function `xorshift32_step`; `fixture/array_state`, that
exports `Constructs.ArrayState.nextWgsl` (`array_state_next`, which returns an array) and
`Constructs.ArrayState.advanceWgsl` (`array_state_advance`, which stores an array through a
pointer); and `fixture/guarded_div`, that exports `Constructs.GuardedDiv.wgsl`
(`guarded_div_rem`, nine parameters, which returns an array). `referencePackage_layout` is
the instance of `Evidentc.Wesl.ofKernels_layout`: the package satisfies the layout rule.

`entry` is a WESL module that imports every exported name of a module and calls each
exported function from a compute entry point; `check.sh` links the entry of each module with
the `wesl` compiler (link-check, and the generated test `wesl_module_links_and_validates` of
the module) and validates the result with naga. Its first line records how many declarations the linking model of
`Evidentc.Wesl` keeps for its imports (`Package.link`), which link-check compares with what
the `wesl` compiler keeps.
-/

namespace Reference

open Evidentc Evidentc.Wesl

/-- The name of the WESL package, as a consumer writes it in an import. -/
def packageName : String := "generation_reference"

/-- The path of the module of the reference model xorshift32. -/
def modulePath : ModPath := ⟨"random", "xorshift32"⟩

/-- The path of the module of the fixture `Constructs.ArrayState`. -/
def arrayStatePath : ModPath := ⟨"fixture", "array_state"⟩

/-- The path of the module of the fixture `Constructs.GuardedDiv`. -/
def guardedDivPath : ModPath := ⟨"fixture", "guarded_div"⟩

def _root_.Evidentc.Wesl.ModPath.text (p : ModPath) : String := s!"{p.domain}/{p.model}"

-- The AST carries the name that the package gives its declaration, so the printed function
-- has the declared name.
example : xorshift32Wgsl.name = "xorshift32_step" := rfl
example : Constructs.ArrayState.nextWgsl.name = "array_state_next" := rfl
example : Constructs.ArrayState.advanceWgsl.name = "array_state_advance" := rfl
example : Constructs.GuardedDiv.wgsl.name = "guarded_div_rem" := rfl

def referencePackage : Package :=
  .ofKernels [(modulePath, [.ofU32 (fnDefToU32 xorshift32Wgsl)]),
    (arrayStatePath, [.ofArray Constructs.ArrayState.nextWgsl,
      .ofInPlace Constructs.ArrayState.advanceWgsl]),
    (guardedDivPath, [.ofArray Constructs.GuardedDiv.wgsl])]

theorem referencePackage_layout : Layout referencePackage := by
  apply ofKernels_layout
  · decide
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;> decide

/-- The call of export number `i`, named `n`, in the entry, from the shape of its AST in the
package model: a `u32` function writes its result to `io[i]`; a function that returns an
array writes its first word there; and a function that updates an array in place is called
on a `var` holding the first words of `io`, and writes the first word of the array there. -/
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

/-- The link entry of the module at path `p` of the package. -/
def linkEntryOf (p : ModPath) : Option String :=
  (referencePackage.modules.find? (·.path == p)).map (entry referencePackage)

/-- The link entry of the module of xorshift32. -/
def linkEntry : Option String := linkEntryOf modulePath

#guard linkEntry = some
  ("// lean-link-keeps: 1\n" ++
   "import generation_reference::random::xorshift32::xorshift32_step;\n\n" ++
   "@group(0) @binding(0) var<storage, read_write> io: array<u32>;\n\n" ++
   "@compute @workgroup_size(1)\nfn main() {\n" ++
   "    io[0] = xorshift32_step(io[0]);\n}\n")

#guard linkEntryOf arrayStatePath = some
  ("// lean-link-keeps: 2\n" ++
   "import generation_reference::fixture::array_state::array_state_next;\n" ++
   "import generation_reference::fixture::array_state::array_state_advance;\n\n" ++
   "@group(0) @binding(0) var<storage, read_write> io: array<u32>;\n\n" ++
   "@compute @workgroup_size(1)\nfn main() {\n" ++
   "    let r0 = array_state_next(io[0], io[1], io[2], io[3]);\n    io[0] = r0[0];\n" ++
   "    var s1 = array<u32, 4>(io[0], io[1], io[2], io[3]);\n    array_state_advance(&s1);\n" ++
   "    io[1] = s1[0];\n}\n")

#guard linkEntryOf guardedDivPath = some
  ("// lean-link-keeps: 1\n" ++
   "import generation_reference::fixture::guarded_div::guarded_div_rem;\n\n" ++
   "@group(0) @binding(0) var<storage, read_write> io: array<u32>;\n\n" ++
   "@compute @workgroup_size(1)\nfn main() {\n" ++
   "    let r0 = guarded_div_rem(io[0], io[1], io[2], io[3], io[4], io[5], io[6], io[7], io[8]);\n" ++
   "    io[0] = r0[0];\n}\n")

end Reference
