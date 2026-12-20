import Evidentc.Ir.Storage.Lower

/-!
# Scalar parameters of the per-cell kernel, in a uniform binding

A `UProgram` is an `f32` indexed program (`core`) with `f32` and `u32` scalar parameters, as
`Evidentc.Ir.ParamProgram` (`Evidentc.Ir.Params`): the body reads an `f32` parameter as a loaded
value (`Ir.FExpr.var`) and a `u32` parameter as a counter (`Ir.Expr.var`), and
`UProgram.runWith` binds the parameters once, with `Evidentc.Ir.bindParams`, and runs the core
body from those environments. The definition was written while both were experiments, which
cannot require one another, so it repeats that of `Evidentc.Ir.ParamProgram` with the same
meaning; that the two are the same is stated, not proven.

A `UKernel` is a per-cell `Kernel` of `Evidentc.Ir.Storage` with scalar parameters read from one
uniform binding, a struct with one member per parameter, in the order of the parameters:

```
struct Params {
    a: f32,
    k: u32,
}

@group(0) @binding(0) var<storage, read> cur: array<f32, N>;
@group(0) @binding(1) var<storage, read_write> prev: array<f32, N>;
@group(0) @binding(2) var<uniform> params: Params;

@compute @workgroup_size(8, 8, 1)
fn NAME(@builtin(global_invocation_id) gid: vec3<u32>) {
    if ... { return; }
    let j = gid.y;
    let i = gid.x;
    let a = params.a;
    let k = params.k;
    ...                        -- the body, printed as by Kernel.print
}
```

## Semantics (modelled, not proven against WGSL)

`UKernel.dispatch ops o k args arrs ids` binds the members of the uniform struct to `args`
once, before any invocation, with the binding of function parameters of the evidentc library
(`Evidentc.Wgsl.bindParams`: `none` unless the arguments match the members in number and
type), and runs the invocations of `ids` as `Kernel.dispatch` does, each from the environments
of the members with its counters bound on top. Each `let p = params.p;` gives the local `p` the
value of the member `p`. What this assumes about WGSL and the host, beyond `Kernel`:

* the host writes argument `i` as a 32-bit word (the bits of the `f32` or `u32` value) at byte
  offset `4 i` of the uniform buffer, which is the offset of the `i`-th member of a struct of
  `f32` and `u32` members (alignment and size `4` each) under the memory layout of WGSL; the
  buffer does not change during the dispatch;
* a `let` declaration of a member access of a uniform variable binds the member's value,
  immutably, and the struct type, the uniform variable and the entry point are module-scope
  names distinct from the storage bindings.

## The check

`uPerCellChecked` is the per-cell check of `Evidentc.Ir.Storage.Lower` (`perCellWith`) with
`F32IndexedProgram.checked` replaced by `UProgram.checked`, the check of scalar-params without
its rule that every parameter is read (an unread `let` is not an error in WGSL): the
parameters are in scope at the start of the body, and their names, the arrays' and the
declared names are distinct and each `Target.validName`. In addition, there is at least one
parameter (WGSL has no empty struct), and no name of the program is `gid`, `params` or `Params`.
The own cells of the grid are computed by `cellsOk` without parameter values, so an own index
that reads a parameter is refused.

This module depends on Lean core and the shared evidentc library only.
-/

namespace Evidentc.Ir.Storage

open Evidentc
open Evidentc.Template (fill)

/-! ## Programs with parameters -/

/-- An `f32` indexed program with scalar parameters, bound once per run. -/
structure UProgram where
  params : List (String × Ir.Ty)
  core : Ir.F32IndexedProgram
  deriving Repr

def UProgram.paramNames (p : UProgram) : List String := p.params.map (·.1)

/-- The names of the parameters with type `t`. -/
def UProgram.namesOf (p : UProgram) (t : Ir.Ty) : List String :=
  (p.params.filter (·.2 == t)).map (·.1)

/-- The names of the parameters, of the arrays and the declared names. -/
def UProgram.names (p : UProgram) : List String := p.paramNames ++ p.core.names

section Semantics

variable {F : Type} (ops : Binary32Ops F)

/-- The arrays that the program leaves, from the parameter values `args` (`.inl` for a `u32`,
`.inr` for an `f32` parameter) and the arrays `arrs`; `none` unless the parameter names are
distinct, the arguments match the parameters and there is one array of `len` values per
array. The same definition as `ScalarParams.ParamProgram.runWith`. -/
def UProgram.runWith (o : OobOf F) (p : UProgram) (args : List (BitVec 32 ⊕ F))
    (arrs : List (List F)) : Option (List (List F)) :=
  if p.paramNames.Nodup ∧ arrs.length = p.core.arrays.length ∧ arrs.all (·.length == p.core.len) then do
    let (env, fenv) ← Ir.bindParams p.params args
    (Ir.execFIStmts ops o (env, fenv, arrs) p.core.body).map (·.2.2)
  else none

end Semantics

/-- The IR's semantics: `Binary32.rne`, and an access out of range has no value. -/
def UProgram.run (p : UProgram) (args : List (BitVec 32 ⊕ BitVec 32)) (arrs : List (List (BitVec 32))) :
    Option (List (List (BitVec 32))) :=
  p.runWith Binary32.rne OobOf.trap args arrs

/-- The check of a program with parameters (scalar-params' `ParamProgram.checked` without the
rule that every parameter is read). -/
def UProgram.checked (p : UProgram) : Bool :=
  decide (0 < p.core.len) && decide (p.core.len < 2 ^ 32) &&
    Ir.fStmtsChecked p.core.len (p.core.arrays.map (·.2)) [] p.core.body &&
    decide p.names.Nodup && p.names.all Target.validName && Ir.fLoadsRead p.core.body &&
    Ir.fInScope (p.namesOf .u32) (p.namesOf .f32) p.core.body

theorem UProgram.checked_parts {p : UProgram} (h : p.checked = true) :
    0 < p.core.len ∧ Ir.fStmtsChecked p.core.len (p.core.arrays.map (·.2)) [] p.core.body = true ∧
      p.names.Nodup := by
  simp only [UProgram.checked, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2⟩

/-! ## The kernel -/

/-- The name of the uniform variable and of its struct type. -/
def uniformName : String := "params"
def uniformType : String := "Params"

/-- A per-cell kernel with scalar parameters, the members of a uniform struct, in order. -/
structure UKernel where
  kernel : Kernel
  params : List (String × Wgsl.Ty)
  deriving Repr

/-- The kernel is one that WGSL accepts as far as the model sees: as `Kernel.valid`, with the
parameters' names, the arrays', the counters', the declared names, `gid`, the uniform variable
and its type all distinct, and at least one parameter. -/
def UKernel.valid (k : UKernel) : Bool :=
  decide (0 < k.kernel.len) && decide (1 ≤ k.kernel.counters.length) && decide (k.kernel.counters.length ≤ 3) &&
    decide (k.params.map (·.1) ++ k.kernel.arrays.map (·.1) ++ k.kernel.counters.map (·.1) ++
      Wgsl.fDeclNames k.kernel.body ++ ["gid", uniformName, uniformType]).Nodup &&
    (storedArrays k.kernel.body).all (fun a => (k.kernel.arrays.map (·.2))[a]? == some true) &&
    !k.params.isEmpty

section Semantics

variable {F : Type} (ops : Binary32Ops F)

/-- One invocation with `global_invocation_id = t`, the members bound in `ef`. -/
def UKernel.invoke (o : OobOf F) (k : UKernel) (ef : Ir.Env × List (String × F)) (arrs : List (List F))
    (t : Gid) : Option (List (List F)) :=
  if k.kernel.boundsCheck && !k.kernel.inGrid t then some arrs
  else (Wgsl.execFIStmts ops o (bindCounters k.kernel.counters (k.kernel.counterValues t) ef.1, ef.2, arrs)
    k.kernel.body).map (·.2.2)

/-- The members of the uniform struct bound to `args` once, then the invocations of `ids`, each
to its end, in the order of the list; `none` unless the kernel is `valid`, the buffers have the
shape of the arrays and the arguments match the members. -/
def UKernel.dispatch (o : OobOf F) (k : UKernel) (args : List (BitVec 32 ⊕ F)) (arrs : List (List F))
    (ids : List Gid) : Option (List (List F)) :=
  if arrs.length = k.kernel.arrays.length ∧ arrs.all (·.length == k.kernel.len) ∧ k.valid then do
    let ef ← Wgsl.bindParams k.params args
    ids.foldlM (k.invoke ops o ef) arrs
  else none

end Semantics

/-! ## Printer -/

def structTemplate : String := "struct $type {\n$members}\n"
def memberTemplate : String := "    $name: $type,\n"
def uniformBindingTemplate : String := "@group(0) @binding($binding) var<uniform> $name: $type;"
def memberLetTemplate : String := "let $name = $var.$member;"

/-- The text of the kernel. `reads` gives the member that the `let` of each parameter reads; the
generator prints the member of the same name (`UKernel.print`); a negative control prints
another one. -/
def UKernel.printWith (k : UKernel) (reads : String → String) : String :=
  let line (s : String) : String := fill Wgsl.stmtLineTemplate [("stmt", s)] ++ "\n"
  let kk := k.kernel
  let members := String.join (k.params.map fun (n, t) => fill memberTemplate [("name", n), ("type", t.token)])
  let bindings := (kk.arrays.zipIdx).map fun ((n, w), i) =>
    fill bindingTemplate [("binding", toString i), ("access", if w then accessReadWrite else accessRead),
      ("name", n), ("type", Wgsl.f32ArrayType kk.len)] ++ "\n"
  let uniform := fill uniformBindingTemplate [("binding", toString kk.arrays.length), ("name", uniformName),
    ("type", uniformType)] ++ "\n"
  let bounds := boundSeparator.intercalate ((compNames.zip kk.compCounts).map fun (c, n) =>
    fill boundTemplate [("comp", c), ("count", (Wgsl.Expr.lit n).print)])
  let check := if kk.boundsCheck then
      line (fill boundsTemplate [("cond", bounds)]) ++ line (fill Wgsl.stmtLineTemplate [("stmt", returnLine)]) ++
        line Wgsl.blockEndTemplate
    else ""
  let counters := (kk.counters.reverse.zip compNames).reverse.map fun ((c, _), comp) =>
    line (fill counterTemplate [("var", c), ("comp", comp)])
  let lets := k.params.map fun (n, _) =>
    line (fill memberLetTemplate [("name", n), ("var", uniformName), ("member", reads n)])
  let body := (kk.body.flatMap (stmtLine (kk.arrays.map (·.1)))).map line
  fill structTemplate [("type", uniformType), ("members", members)] ++ "\n" ++
    String.join bindings ++ uniform ++ "\n" ++
    fill entryTemplate [("size", ", ".intercalate ((workgroupSize kk.counters.length).map toString)),
      ("fn_name", kk.name), ("body", check ++ String.join counters ++ String.join lets ++ String.join body)]

/-- The text of the kernel: each parameter reads the member of its name. -/
def UKernel.print (k : UKernel) : String := k.printWith id

/-! ## The check and the lowering -/

/-- The per-cell check of a program with parameters, with the own index `e₀`. -/
def uPerCellWith (p : UProgram) (e₀ : Ir.Expr) : Bool :=
  let cs := PerCell.counters p.core
  let inner := PerCell.inner p.core
  p.checked && decide (1 ≤ cs.length) && decide (cs.length ≤ 3) && cs.all (fun c => decide (c.2 < 2 ^ 32)) &&
    ownCellOnly (irStored inner) e₀ inner && cellsOk cs e₀ p.core.len &&
    (irStored inner).all (fun a => (p.core.arrays.map (·.2))[a]? == some true) &&
    !p.names.contains "gid" && !p.names.contains uniformName && !p.names.contains uniformType &&
    !p.params.isEmpty

/-- The per-cell check: there is a store, and the program passes `uPerCellWith` with the index
of the first store. -/
def uPerCellChecked (p : UProgram) : Bool :=
  match ownIndex (PerCell.inner p.core) with
  | some e₀ => uPerCellWith p e₀
  | none => false

/-- The kernel of a program with parameters, with the bounds check. -/
def toUKernel (name : String) (p : UProgram) : UKernel where
  kernel := toKernel name p.core
  params := p.params.map fun (n, t) => (n, t.toWgsl)

/-- The name of the entry point is an identifier, not predeclared, and not the name of an
array, of the uniform variable or of its type (all are declared at module scope). -/
def uEntryNameOk (name : String) (p : UProgram) : Bool :=
  entryNameOk name p.core && name != uniformName && name != uniformType

def uPerCellMessage : String :=
  perCellMessage ++ "; with parameters: or the program has no parameter, or a parameter is named " ++
  "like another parameter, an array or a declaration, or a name of the program is params or " ++
  "Params, or the entry point is named so"

/-- The checked lowering: refuses a program that does not pass `uPerCellChecked`. -/
def toUKernel? (name : String) (p : UProgram) : Except String UKernel :=
  if uPerCellChecked p && uEntryNameOk name p then .ok (toUKernel name p) else .error uPerCellMessage


/-! ## Refused entry point names

As for `toKernel?` (`uEntryNameOk` includes `entryNameOk`, which requires `Target.validName`),
checked by the kernel on a program that the lowering accepts with a valid name. -/

namespace NameTest

/-- `b[i] = a[i] * s` for `i < 3`, with an `f32` parameter `s`. -/
private def scale : UProgram :=
  ⟨[("s", .f32)], ⟨3, [("a", false), ("b", true)],
    [.loop "i" 3 [.load "x" 0 (.var "i"), .store 1 (.var "i") (.mul (.var "x") (.var "s"))]]⟩⟩

example : ["f(x: u32) -> u32 { 0 }\npub fn g", "", "fn", "loop", "CamelCase"].all (fun n =>
    !(toUKernel? n scale).toBool) = true := by
  decide +kernel
example : (toUKernel? "scale" scale).toBool = true := by decide +kernel

end NameTest

end Evidentc.Ir.Storage
