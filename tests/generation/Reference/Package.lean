import Evidentc.Wesl.Package
import Reference.WgslLower

/-!
# The WESL package of the reference crate

`referencePackage` is the WESL package that `expected/` ships (`src/shaders`), in the package
model of `Evidentc.Wesl`: one module, `random/xorshift32`, that exports the WGSL AST
`Reference.xorshift32Wgsl` as the function `xorshift32_step`. `referencePackage_layout` is the
instance of `Evidentc.Wesl.ofKernels_layout`: the package satisfies the layout rule.

`entry` is a WESL module that imports every exported name of the module and calls each
exported function from a compute entry point; `check.sh` links it with the `wesl` compiler
(link-check, and the generated test `wesl_module_links_and_validates`) and validates the
result with naga. Its first line records how many declarations the linking model of
`Evidentc.Wesl` keeps for its imports (`Package.link`), which link-check compares with what
the `wesl` compiler keeps.
-/

namespace Reference

open Evidentc Evidentc.Wesl

/-- The name of the WESL package, as a consumer writes it in an import. -/
def packageName : String := "generation_reference"

/-- The path of the one module of the package. -/
def modulePath : ModPath := ⟨"random", "xorshift32"⟩

def _root_.Evidentc.Wesl.ModPath.text (p : ModPath) : String := s!"{p.domain}/{p.model}"

-- The AST carries the name that the package gives its declaration, so the printed function
-- has the declared name.
example : xorshift32Wgsl.name = "xorshift32_step" := rfl

def referencePackage : Package :=
  .ofKernels [(modulePath, [.ofU32 (fnDefToU32 xorshift32Wgsl)])]

theorem referencePackage_layout : Layout referencePackage := by
  apply ofKernels_layout
  · decide
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    subst hk
    decide

/-- The call of export number `i`, named `n`, in the entry: a `u32` function writes its
result to `io[i]`. The package has no other kind of function. -/
def entryCall (m : Module) (n : String) (i : Nat) : Option String :=
  let ios (k : Nat) := ", ".intercalate ((List.range k).map fun j => s!"io[{j}]")
  match (m.decls.find? (·.name == n)).bind (·.body) with
  | some (.u32 f) => some s!"    io[{i}] = {n}({ios f.params.length});\n"
  | _ => none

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

/-- The link entry of the module of the package. -/
def linkEntry : Option String :=
  (referencePackage.modules.find? (·.path == modulePath)).map (entry referencePackage)

#guard linkEntry = some
  ("// lean-link-keeps: 1\n" ++
   "import generation_reference::random::xorshift32::xorshift32_step;\n\n" ++
   "@group(0) @binding(0) var<storage, read_write> io: array<u32>;\n\n" ++
   "@compute @workgroup_size(1)\nfn main() {\n" ++
   "    io[0] = xorshift32_step(io[0]);\n}\n")

end Reference
