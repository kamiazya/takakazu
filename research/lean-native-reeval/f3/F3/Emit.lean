import Lean
import F3.Registry
import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# Emission per plan (F3, new; meta code, trusted, not kernel-checked)

`emitPlan M need target name` reads the unique registered plan for `(M, need)` (as `planFor`),
takes its realization `r`, and looks in the definition of `r` (its direct constants) for **code**:
a constant whose type is `Ir.Program`, `Ir.ArrayProgram`, `Rust.U32FnDef` or `Wgsl.U32FnDef`.

* An IR program is lowered for `target` with Evidentc's checked lowerings
  (`Ir.Program.toRust?`/`toWgsl?`, `Ir.ArrayProgram.toRust?`/`toWgsl?`, theorems `*_eval`) and
  printed with Evidentc's printers (printing is outside the theorems).
* A target AST is printed as is, and only for its own target.
* No code, more than one, or a target AST for the other target: refused (`capability`).

What the realization theorem covers is the realization's `impl`, which evaluates that same
constant; that is the only link between the plan and the text, and it is found by this meta code.
-/

namespace F3.Emit

open Lean Meta Evidentc

inductive Target where
  | rust
  | wgsl
  deriving Inhabited, BEq, Repr

def progText : Target → String → Ir.Program → Except String String
  | .rust, n, p => (p.toRust? n).map (·.print)
  | .wgsl, n, p => (p.toWgsl? n).map (·.print)

def arrText : Target → String → Ir.ArrayProgram → Except String String
  | .rust, n, p => (p.toRust? n).map (·.print)
  | .wgsl, n, p => (p.toWgsl? n).map (·.print)

def rustText (f : Rust.U32FnDef) : Except String String := .ok f.print
def wgslText (f : Wgsl.U32FnDef) : Except String String := .ok f.print

/-- The code kinds, with the text function each one takes, and the target it is fixed to. -/
def codeKinds : List (Name × Option Target) :=
  [(``Ir.Program, none), (``Ir.ArrayProgram, none), (``Rust.U32FnDef, some .rust),
   (``Wgsl.U32FnDef, some .wgsl)]

/-- The constants of code type used directly in the definition of `r`, sorted by name. -/
def codeOf (r : Name) : CoreM (List (Name × Name)) := do
  let some v := (← getConstInfo r).value? | return []
  let mut out := #[]
  for c in v.getUsedConstants do
    let ty := (← getConstInfo c).type
    if let .const k _ := ty then
      if codeKinds.any (·.1 == k) then out := out.push (c, k)
  return (out.qsort (·.1.toString < ·.1.toString)).toList

/-- The realization of the unique registered plan for `(m, need)`. -/
def planned (m need : Name) : CoreM (Except String Name) := do
  match ← R.plans m need with
  | [(r, _)] => return .ok r
  | [] => return .error "refused (capability): no plan"
  | ps => return .error s!"refused (internal): several plans {(ps.map (·.2.toString)).toArray.qsort (· < ·)}"

def textExpr (t : Target) (name : String) (c k : Name) : Except String Expr :=
  let te := match t with | .rust => mkConst ``Target.rust | .wgsl => mkConst ``Target.wgsl
  if k == ``Ir.Program then .ok (mkAppN (mkConst ``progText) #[te, toExpr name, mkConst c])
  else if k == ``Ir.ArrayProgram then .ok (mkAppN (mkConst ``arrText) #[te, toExpr name, mkConst c])
  else if k == ``Rust.U32FnDef then
    if t == .rust then .ok (mkApp (mkConst ``rustText) (mkConst c))
    else .error s!"refused (capability): the code {c} is a Rust AST, not for {repr t}"
  else if t == .wgsl then .ok (mkApp (mkConst ``wgslText) (mkConst c))
  else .error s!"refused (capability): the code {c} is a WGSL AST, not for {repr t}"

/-- The text for `(m, need)` and `target`, or a refusal. `name` is the function name in the text
(it is ignored for a target AST, which carries its own name). -/
unsafe def emitPlan (m need : Name) (t : Target) (name : String) : MetaM String := do
  match ← planned m need with
  | .error e => return e
  | .ok r =>
    match ← codeOf r with
    | [] => return s!"refused (capability): the realization {r} contains no lowerable code"
    | [(c, k)] =>
      match textExpr t name c k with
      | .error e => return e
      | .ok e =>
        match ← evalExpr (Except String String) (mkApp2 (mkConst ``Except [0, 0]) (mkConst ``String) (mkConst ``String)) e with
        | .ok s => return s!"// {r} via {c} ({k})\n{s}"
        | .error s => return s!"refused (capability): lowering {c}: {s}"
    | cs => return s!"refused (precondition): the realization {r} contains several codes {cs.map (·.1)}"

/-- `emitPlan`, printed. -/
unsafe def printPlan (m need : Name) (t : Target) (name : String) : MetaM Unit := do
  IO.println (← emitPlan m need t name)

end F3.Emit
