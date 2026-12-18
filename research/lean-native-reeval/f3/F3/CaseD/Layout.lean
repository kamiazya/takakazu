import F3.CaseD.Export1
import F3.CaseD.Export2
import F3.Tools

/-!
# Case D: two Layouts of the two Exports, and the duplicate count

A Layout places the emitted items in files. The items are:
* the shared type `Px`, printed from the Lean structure's fields (`BitVec 32` → `u32`);
* an Export's kernel, the text of its plan (`Emit.emitPlan`);
* an Export's API function, which takes a `Px` and calls the kernel.

`L1` puts everything of one target in one file. `L2` splits the Rust side into a `common` crate
(type and kernel) and a `cpu` crate (the API), and puts the WGSL side in its own file. The texts
are written by `tools/run.sh` (`out/caseD/<layout>/…`), which also compiles the Rust crates.
The type and the kernel of each target are emitted once per Layout (counted by `tools/run.sh`).
-/

namespace F3.CaseD.Layout

open Lean Meta F3.Emit

inductive Item where
  | typePx (t : Target)
  | kernel (need : Name) (t : Target)
  | api (t : Target) (kernelPath : String)
  | text (s : String)

def fieldsOf (s : Name) : MetaM (List String) := do
  let some info := getStructureInfo? (← getEnv) s | throwError "not a structure: {s}"
  return info.fieldNames.toList.map (·.toString)

unsafe def Item.render : Item → MetaM String
  | .typePx .rust => do
    let fs ← fieldsOf ``Px
    return s!"#[derive(Clone, Copy, Debug, PartialEq)]\npub struct Px \{ {", ".intercalate (fs.map (s!"pub {·}: u32"))} }"
  | .typePx .wgsl => do
    let fs ← fieldsOf ``Px
    return s!"struct Px \{ {", ".intercalate (fs.map (s!"{·}: u32"))} }"
  | .kernel need t => do
    let s ← emitPlan ``luma need t "luma_kernel"
    -- the kernel is used across crates in L2: make the Rust function public there (as #754 M3)
    return s
  | .api .rust k => do
    let fs ← fieldsOf ``Px
    return s!"pub fn luma(p: Px) -> u32 \{ {k}luma_kernel({", ".intercalate (fs.map (s!"p.{·}"))}) }"
  | .api .wgsl _ => do
    let fs ← fieldsOf ``Px
    return s!"fn luma(p: Px) -> u32 \{ return luma_kernel({", ".intercalate (fs.map (s!"p.{·}"))}); }"
  | .text s => return s

abbrev Layout := List (String × List Item)

def e1 := ``F3.CaseD.Export1.need
def e2 := ``F3.CaseD.Export2.need

def L1 : Layout :=
  [("app/src/lib.rs", [.typePx .rust, .kernel e1 .rust, .api .rust ""]),
   ("app/shaders/luma.wgsl", [.typePx .wgsl, .kernel e2 .wgsl, .api .wgsl ""])]

def L2 : Layout :=
  [("common/src/lib.rs", [.typePx .rust, .kernel e1 .rust]),
   ("cpu/src/lib.rs", [.text "pub use common::Px;", .api .rust "common::"]),
   ("gpu/luma.wgsl", [.typePx .wgsl, .kernel e2 .wgsl, .api .wgsl ""])]

/-- Prints `=== <layout>/<path>` and the file's text, for every file of both Layouts. -/
unsafe def printAll : MetaM Unit := do
  for (ln, l) in [("L1", L1), ("L2", L2)] do
    for (path, items) in l do
      IO.println s!"=== {ln}/{path}"
      for i in items do IO.println (← i.render)

/-! ## The count: declarations of case D, and duplicate groups (a copy would show up) -/

/--
info: "[F3.CaseD.Lib, F3.CaseD.Export1, F3.CaseD.Export2]: 20 definitions, 30 theorems, 3 other"
-/
#guard_msgs in
#eval Tools.countDecls [`F3.CaseD.Lib, `F3.CaseD.Export1, `F3.CaseD.Export2]
/--
info: "[F3.CaseD.Lib, F3.CaseD.Export1, F3.CaseD.Export2]: 53 declarations, 0 duplicate groups []"
-/
#guard_msgs in
#eval Tools.duplicates [`F3.CaseD.Lib, `F3.CaseD.Export1, `F3.CaseD.Export2]

end F3.CaseD.Layout
