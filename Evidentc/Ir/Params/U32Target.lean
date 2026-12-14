import Evidentc.Target.RustIndexed
import Evidentc.Target.WgslIndexed
import Evidentc.Target.RustF32Indexed
import Evidentc.Target.WgslF32Indexed

/-!
# Rust and WGSL indexed functions with `u32` parameters

Siblings of `Evidentc.Rust.IndexedFnDef` and `Evidentc.Wgsl.IndexedFnDef`: a function of the
evidentc library's indexed form (the field `fn`), with `u32` parameters after the array,

```
pub fn NAME(state: &mut [u32; N], p: u32, q: u32) { ... }
fn NAME(state: ptr<function, array<u32, N>>, p: u32, q: u32) { ... }
```

The body is the library's (`Rust.IStmt`, `Wgsl.IStmt`), unchanged; it reads a parameter by its
name.

## Semantics

`run args s` binds the parameters to `args` with the binding of the library's functions with
scalar parameters (`Rust.bindParams`, `Wgsl.bindParams`, every parameter of type `u32`) and runs
the body from that environment, with the library's semantics of the indexed statements
(`Rust.execIStmts`, `Wgsl.execIStmts`). What this assumes about the targets, beyond what the
library assumes for its indexed functions and for its functions with scalar parameters (not
proven here):

* a parameter `p: u32` binds `p`, immutably, to the argument for the whole call (in Rust a
  parameter without `mut` cannot be assigned; in WGSL a value parameter is not a reference and
  cannot be assigned, § 11.1);
* the function is given a value only when the number of arguments is the number of parameters,
  the array has `N` words, and the names of the parameters and of the array are distinct and none
  is declared in the body (Rust), or all of them and the declared names are distinct (WGSL), as
  for the library's indexed functions; in WGSL also `N ≥ 1`.

`run_nil`: with no parameters, the function is the library's.

## Printer

`print` prints the library's function, with the parameters after the array, through the library's
templates of functions with a parameter list (`Rust.fIndexedFnTemplate`, `Rust.paramTemplate`,
`Rust.refMutTemplate`, `Rust.arrayType`, and the WGSL ones). With no parameters it prints the
library's function itself, `IndexedFnDef.print` (`print_nil`), which is the same text (checked on
examples below, since `Template.fill` is not unfolded by proofs).

Incubated in experiments/scalar-params (as `ScalarParams.U32Target`, namespaces `ScalarParams.Rust` and
`ScalarParams.Wgsl`).
-/

namespace Evidentc

open Evidentc
open Evidentc.Template (fill)

/-! ## Rust -/

namespace Rust

open Evidentc.Rust

/-- A Rust indexed function with `u32` parameters after the array. -/
structure U32PFnDef where
  fn : IndexedFnDef
  params : List String
  deriving Repr

/-- The words that `f(&mut a, p, q, ...)` leaves in the array `a`, whose words are `s`, from the
arguments `args`. -/
def U32PFnDef.run (f : U32PFnDef) (args s : List (BitVec 32)) : Option (List (BitVec 32)) :=
  let names := f.params ++ [f.fn.state]
  if s.length = f.fn.len ∧ names.Nodup ∧ ∀ n ∈ names, n ∉ iDeclNames f.fn.body then do
    let (env, _) ← bindParams (f.params.map (·, Ty.u32)) (args.map (Sum.inl (β := Empty)))
    (execIStmts (env, s) f.fn.body).map (·.2)
  else none

/-- The text of the parameters: the array, then the `u32` parameters. -/
def U32PFnDef.paramTexts (f : U32PFnDef) : List String :=
  fill paramTemplate [("param_name", f.fn.state),
    ("param_type", fill refMutTemplate [("type", arrayType f.fn.len)])] ::
  f.params.map fun n => fill paramTemplate [("param_name", n), ("param_type", Ty.u32.token)]

/-- The function with its parameter list printed through `fIndexedFnTemplate`. -/
def U32PFnDef.printList (f : U32PFnDef) : String :=
  fill fIndexedFnTemplate [("fn_name", f.fn.name), ("params", paramSeparator.intercalate f.paramTexts),
    ("body", String.join ((iStmtsLines f.fn.state f.fn.body).map fun l =>
      fill stmtLineTemplate [("stmt", l)] ++ "\n"))]

def U32PFnDef.print (f : U32PFnDef) : String :=
  if f.params = [] then f.fn.print else f.printList

/-- With no parameters, the printer prints the library's function. -/
theorem U32PFnDef.print_nil (f : IndexedFnDef) : (U32PFnDef.mk f []).print = f.print := by
  simp [U32PFnDef.print]

/-- With no parameters and no arguments, the function runs as the library's. -/
theorem U32PFnDef.run_nil (f : IndexedFnDef) (s : List (BitVec 32)) :
    (U32PFnDef.mk f []).run [] s = f.run s := by
  simp only [U32PFnDef.run, IndexedFnDef.run, List.map_nil, List.nil_append, bindParams,
    List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self,
    List.mem_singleton, forall_eq, true_and]
  split <;> rfl

end Rust

/-! ## WGSL -/

namespace Wgsl

open Evidentc.Wgsl

/-- A WGSL indexed function with `u32` parameters after the array pointer. -/
structure U32PFnDef where
  fn : IndexedFnDef
  params : List String
  deriving Repr

/-- The words that `f(&a, p, q, ...)` leaves in the array its pointer argument points to, whose
words are `s`, from the arguments `args`, with `o` for the accesses out of range. -/
def U32PFnDef.run (o : Oob) (f : U32PFnDef) (args s : List (BitVec 32)) : Option (List (BitVec 32)) :=
  if s.length = f.fn.len ∧ 0 < f.fn.len ∧ (f.params ++ [f.fn.state] ++ iDeclNames f.fn.body).Nodup then do
    let (env, _) ← bindParams (f.params.map (·, Ty.u32)) (args.map (Sum.inl (β := Empty)))
    (execIStmts o (env, s) f.fn.body).map (·.2)
  else none

/-- The text of the parameters: the array pointer, then the `u32` parameters. -/
def U32PFnDef.paramTexts (f : U32PFnDef) : List String :=
  fill paramTemplate [("param_name", f.fn.state),
    ("param_type", fill ptrTypeTemplate [("address_space", addressSpace), ("type", arrayType f.fn.len)])] ::
  f.params.map fun n => fill paramTemplate [("param_name", n), ("param_type", Ty.u32.token)]

/-- The function with its parameter list printed through `fIndexedFnTemplate`. -/
def U32PFnDef.printList (f : U32PFnDef) : String :=
  fill fIndexedFnTemplate [("fn_name", f.fn.name), ("params", paramSeparator.intercalate f.paramTexts),
    ("body", String.join ((iStmtsLines f.fn.state f.fn.body).map fun l =>
      fill stmtLineTemplate [("stmt", l)] ++ "\n"))]

def U32PFnDef.print (f : U32PFnDef) : String :=
  if f.params = [] then f.fn.print else f.printList

/-- No `+` or `*` of the body is a const-expression. -/
def U32PFnDef.noConstArith (f : U32PFnDef) : Bool := f.fn.noConstArith

/-- With no parameters, the printer prints the library's function. -/
theorem U32PFnDef.print_nil (f : IndexedFnDef) : (U32PFnDef.mk f []).print = f.print := by
  simp [U32PFnDef.print]

/-- With no parameters and no arguments, the function runs as the library's. -/
theorem U32PFnDef.run_nil (o : Oob) (f : IndexedFnDef) (s : List (BitVec 32)) :
    (U32PFnDef.mk f []).run o [] s = f.run o s := by
  simp only [U32PFnDef.run, IndexedFnDef.run, List.map_nil, List.nil_append, bindParams,
    List.singleton_append, List.nodup_cons]
  have : ∀ a b c d : Prop, (a ∧ b ∧ d ∧ c) ↔ (a ∧ b ∧ c ∧ d) := by
    intro a b c d; constructor <;> (intro h; exact ⟨h.1, h.2.1, h.2.2.2, h.2.2.1⟩)
  by_cases hc : s.length = f.len ∧ 0 < f.len ∧ (iDeclNames f.body).Nodup ∧ f.state ∉ iDeclNames f.body
  · rw [if_pos ((this _ _ _ _).mpr hc), if_pos hc]; rfl
  · rw [if_neg (fun h => hc ((this _ _ _ _).mp h)), if_neg hc]

end Wgsl

/-! ## The printers with a parameter list print the library's text when there is none -/

private def shiftLeft : Evidentc.Rust.IndexedFnDef :=
  ⟨"shift", "state", 3, [.load "first" (.lit 0),
    .forRange "i" 2 [.load "next" (.bin .add (.var "i") (.lit 1)), .store (.var "i") (.var "next")],
    .store (.lit 2) (.var "first")]⟩

private def shiftLeftWgsl : Evidentc.Wgsl.IndexedFnDef :=
  ⟨"shift", "state", 3, [.load "first" (.lit 0),
    .forRange "i" 2 [.load "next" (.bin .add (.var "i") (.lit 1)), .store (.var "i") (.var "next")],
    .store (.lit 2) (.var "first")]⟩

#guard (Rust.U32PFnDef.mk shiftLeft []).printList = shiftLeft.print
#guard (Wgsl.U32PFnDef.mk shiftLeftWgsl []).printList = shiftLeftWgsl.print
#guard (Rust.U32PFnDef.mk shiftLeft ["k"]).print.startsWith "pub fn shift(state: &mut [u32; 3], k: u32) {\n"
#guard (Wgsl.U32PFnDef.mk shiftLeftWgsl ["k"]).print.startsWith
  "fn shift(state: ptr<function, array<u32, 3>>, k: u32) {\n"

end Evidentc
