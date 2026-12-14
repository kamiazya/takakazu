import Evidentc.Target.RustF32Indexed
import Evidentc.Target.WgslF32Indexed

/-!
# Rust and WGSL functions with arrays and scalar parameters

Siblings of `Evidentc.Rust.FIndexedFnDef` and `Evidentc.Wgsl.FIndexedFnDef`: a function of the
evidentc library's `f32` indexed form (the field `fn`), with scalar parameters of type `u32`
or `f32` after the arrays,

```
pub fn NAME(cur: &[f32; N], prev: &mut [f32; N], a: f32, k: u32) { ... }
fn NAME(cur: ptr<function, array<f32, N>>, prev: ptr<function, array<f32, N>>, a: f32, k: u32) { ... }
```

The body is the library's (`Rust.FIStmt`, `Wgsl.FIStmt`), unchanged; it reads a scalar parameter
by its name.

## Semantics

`run ops args arrs` binds the scalar parameters to `args` with the binding of the library's
functions with scalar parameters (`Rust.bindParams`, `Wgsl.bindParams`, as for
`Rust.F32FnDef.evalF32`) and runs the body from those environments, with the library's semantics
of the statements (`Rust.execFIStmts`, `Wgsl.execFIStmts`). What this assumes about the targets,
beyond what the library assumes for its `f32` indexed functions and for its functions with
scalar parameters (not proven here):

* a parameter `a: f32` or `k: u32` binds `a` or `k`, immutably, to the argument for the whole
  call (in Rust a parameter without `mut` cannot be assigned; in WGSL a value parameter is not
  a reference and cannot be assigned, § 11.1);
* the function is given a value only when the arguments match the scalar parameters in number
  and type, there is one array of `N` values per array parameter, the names of all parameters
  are distinct, and none is declared in the body (Rust) or all of them and the declared names
  are distinct (WGSL), as for the library's functions; in WGSL also `N ≥ 1`.

`PFnDef.run_nil`: with no scalar parameters, the function is the library's.

## Printer

`PFnDef.print` prints the library's function with the scalar parameters appended to the
parameter list, through the library's templates (`Rust.paramTemplate`, `Rust.Ty.token`, and
the WGSL ones); with no scalar parameters it prints exactly what the library prints
(`PFnDef.print_nil`).

Incubated in experiments/scalar-params (as `ScalarParams.Target`, namespaces `ScalarParams.Rust` and
`ScalarParams.Wgsl`).
-/

namespace Evidentc

open Evidentc
open Evidentc.Template (fill)

/-! ## Rust -/

namespace Rust

open Evidentc.Rust

/-- A Rust `f32` indexed function with scalar parameters after the arrays. -/
structure PFnDef where
  fn : FIndexedFnDef
  params : List (String × Ty)
  deriving Repr

/-- The arrays that `f(&a, &mut b, ..., x, k, ...)` leaves, from the scalar arguments `args`
and the arrays `arrs`, over `ops`. -/
def PFnDef.run {F : Type} (ops : Binary32Ops F) (f : PFnDef) (args : List (BitVec 32 ⊕ F))
    (arrs : List (List F)) : Option (List (List F)) :=
  let names := f.params.map (·.1) ++ f.fn.arrays.map (·.1)
  if arrs.length = f.fn.arrays.length ∧ arrs.all (·.length == f.fn.len) ∧ names.Nodup ∧
      ∀ n ∈ names, n ∉ fDeclNames f.fn.body then do
    let (env, fenv) ← bindParams f.params args
    (execFIStmts ops (f.fn.arrays.map (·.2)) (env, fenv, arrs) f.fn.body).map (·.2.2)
  else none

/-- The text of the parameters: the arrays, then the scalars. -/
def PFnDef.paramTexts (f : PFnDef) : List String :=
  (f.fn.arrays.map fun (n, w) =>
    fill paramTemplate [("param_name", n),
      ("param_type", fill (if w then refMutTemplate else refTemplate) [("type", f32ArrayType f.fn.len)])]) ++
  f.params.map fun (n, t) => fill paramTemplate [("param_name", n), ("param_type", t.token)]

def PFnDef.print (f : PFnDef) : String :=
  fill fIndexedFnTemplate [("fn_name", f.fn.name), ("params", paramSeparator.intercalate f.paramTexts),
    ("body", String.join ((fStmtsLines (f.fn.arrays.map (·.1)) f.fn.body).map fun l =>
      fill stmtLineTemplate [("stmt", l)] ++ "\n"))]

/-- With no scalar parameters, the printer prints the library's function. -/
theorem PFnDef.print_nil (f : FIndexedFnDef) : (PFnDef.mk f []).print = f.print := by
  simp only [PFnDef.print, PFnDef.paramTexts, List.map_nil, List.append_nil, FIndexedFnDef.print]

/-- With no scalar parameters and no arguments, the function runs as the library's. -/
theorem PFnDef.run_nil {F : Type} (ops : Binary32Ops F) (f : FIndexedFnDef) (arrs : List (List F)) :
    (PFnDef.mk f []).run ops [] arrs = f.run ops arrs := by
  simp only [PFnDef.run, FIndexedFnDef.run, List.map_nil, List.nil_append, bindParams]
  split <;> rfl

end Rust

/-! ## WGSL -/

namespace Wgsl

open Evidentc.Wgsl

/-- A WGSL `f32` indexed function with scalar parameters after the array pointers. -/
structure PFnDef where
  fn : FIndexedFnDef
  params : List (String × Ty)
  deriving Repr

/-- The arrays that `f(&a, &b, ..., x, k, ...)` leaves in the arrays its pointer arguments
point to, from the scalar arguments `args` and the arrays `arrs`, over `ops` and with `o` for
the accesses out of range. -/
def PFnDef.run {F : Type} (ops : Binary32Ops F) (o : OobOf F) (f : PFnDef) (args : List (BitVec 32 ⊕ F))
    (arrs : List (List F)) : Option (List (List F)) :=
  if arrs.length = f.fn.arrays.length ∧ arrs.all (·.length == f.fn.len) ∧ 0 < f.fn.len ∧
      (f.params.map (·.1) ++ f.fn.arrays ++ fDeclNames f.fn.body).Nodup then do
    let (env, fenv) ← bindParams f.params args
    (execFIStmts ops o (env, fenv, arrs) f.fn.body).map (·.2.2)
  else none

/-- The text of the parameters: the array pointers, then the scalars. -/
def PFnDef.paramTexts (f : PFnDef) : List String :=
  (f.fn.arrays.map fun n =>
    fill paramTemplate [("param_name", n),
      ("param_type", fill ptrTypeTemplate [("address_space", addressSpace), ("type", f32ArrayType f.fn.len)])]) ++
  f.params.map fun (n, t) => fill paramTemplate [("param_name", n), ("param_type", t.token)]

def PFnDef.print (f : PFnDef) : String :=
  fill fIndexedFnTemplate [("fn_name", f.fn.name), ("params", paramSeparator.intercalate f.paramTexts),
    ("body", String.join ((fStmtsLines f.fn.arrays f.fn.body).map fun l =>
      fill stmtLineTemplate [("stmt", l)] ++ "\n"))]

/-- No `+`, `-`, `*` or `/` of the body is a const-expression. -/
def PFnDef.noConstArith (f : PFnDef) : Bool := f.fn.noConstArith

/-- With no scalar parameters, the printer prints the library's function. -/
theorem PFnDef.print_nil (f : FIndexedFnDef) : (PFnDef.mk f []).print = f.print := by
  simp only [PFnDef.print, PFnDef.paramTexts, List.map_nil, List.append_nil, FIndexedFnDef.print]

/-- With no scalar parameters and no arguments, the function runs as the library's. -/
theorem PFnDef.run_nil {F : Type} (ops : Binary32Ops F) (o : OobOf F) (f : FIndexedFnDef)
    (arrs : List (List F)) : (PFnDef.mk f []).run ops o [] arrs = f.run ops o arrs := by
  simp only [PFnDef.run, FIndexedFnDef.run, List.map_nil, List.nil_append, bindParams]
  split <;> rfl

end Wgsl

end Evidentc
