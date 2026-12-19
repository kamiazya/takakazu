import Evidentc.Target.WgslIndexed

/-!
# WGSL functions that read and write single `f32` values of several arrays by a run-time index

An extension of the WGSL AST (`Evidentc.Wgsl`) for the `f32` indexed programs of the IR
(`Evidentc.Ir.F32IndexedProgram`): a function

```
fn NAME(cur: ptr<function, array<f32, N>>, prev: ptr<function, array<f32, N>>) {
    let x = (*cur)[i];                      -- FIStmt.load, from array 0
    (*prev)[i] = (x) * (2.0);               -- FIStmt.store, to array 1
    for (var i = 0u; i < Mu; i++) { ... }   -- FIStmt.forRange
}
```

with one pointer parameter per array. An array is named by its position in the list of
parameters. Indices are `u32` expressions of the `u32` subset, stored values `f32` expressions
of the `f32` subset.

## Semantics

`FIndexedFnDef.run ops o` gives the arrays that the function leaves in the arrays its pointer
arguments point to, as `Option (List (List F))`, over the binary32 interface `ops`, with
`o : OobOf F` for an access out of range. What the semantics says about WGSL, besides what
`Evidentc.Wgsl` and `Evidentc.Wgsl.IndexedFnDef` say about the `u32` and `f32` subsets,
pointers into the `function` address space, indexing, out-of-bounds accesses and loops (not
proven here):

* each parameter `a: ptr<function, array<f32, N>>` points to an array of `N` `f32` values,
  with access mode `read_write` (§ 6.5.3, § 14.3); `let x = (*a)[k];` binds `x` to the value
  loaded from element `k`, and `(*a)[k] = v;` writes `v` to it. The arrays of different
  parameters are different arrays: the semantics keeps them apart. This is an assumption
  on the caller, which passes pointers to distinct variables; WGSL's alias analysis (the
  section Alias Analysis of the specification) rejects a call that passes two pointers to
  the same variable when the function writes through one of them;
* the semantics does not distinguish arrays that the function only reads: every pointer
  parameter has access mode `read_write`;
* an access out of range has the outcome `o` (§ 6.5.7), for the array it indexes; with a
  const-expression index it would be a shader-creation error instead, which is not modelled
  (a checked program has no index out of range);
* the function is given a value only when there is one array of `N` values per parameter,
  `N` is at least `1`, and the names of the parameters and of the declarations in the body
  are distinct (§ 5 Declaration and Scope; a loop counter is declared too).

This module depends on Lean core only.
-/

namespace Evidentc.Wgsl

open Evidentc.Template (fill)

/-- A statement of an `f32` indexed function. -/
inductive FIStmt where
  /-- `let name = (*arr)[idx];` -/
  | load (name : String) (arr : Nat) (idx : Expr)
  /-- `(*arr)[idx] = val;` -/
  | store (arr : Nat) (idx val : Expr)
  /-- `for (var var = 0u; var < countu; var++) { body }` -/
  | forRange (var : String) (count : Nat) (body : List FIStmt)
  deriving Repr

/-- `fn name(a: ptr<function, array<f32, len>>, ...) { body }`. -/
structure FIndexedFnDef where
  name : String
  arrays : List String
  len : Nat
  body : List FIStmt
  deriving Repr

mutual
/-- The names that the statement declares. -/
def FIStmt.declNames : FIStmt → List String
  | .load n _ _ => [n]
  | .store _ _ _ => []
  | .forRange i _ body => i :: fDeclNames body

/-- The names that the statements declare, in order. -/
def fDeclNames : List FIStmt → List String
  | [] => []
  | s :: ss => s.declNames ++ fDeclNames ss
end

section Semantics

variable {F : Type} (ops : Binary32Ops F)

mutual
/-- Run one statement, with `o` for the accesses out of range. -/
def FIStmt.exec (o : OobOf F) (st : Env × List (String × F) × List (List F)) :
    FIStmt → Option (Env × List (String × F) × List (List F))
  | .load n a e => do
    let k ← e.eval st.1
    let arr ← st.2.2[a]?
    let v ← o.load arr k
    pure (st.1, (n, v) :: st.2.1, st.2.2)
  | .store a e x => do
    let k ← e.eval st.1
    let v ← x.evalF32 ops st.1 st.2.1
    let arr ← st.2.2[a]?
    let arr' ← o.store arr k v
    pure (st.1, st.2.1, st.2.2.set a arr')
  | .forRange i n body =>
    if n < 2 ^ 32 ∧ i ∉ fDeclNames body then
      forRange (fun k st' => (execFIStmts o ((i, false, BitVec.ofNat 32 k) :: st'.1, st'.2.1, st'.2.2)
        body).map fun r => (st'.1, st'.2.1, r.2.2)) n st
    else none

/-- Run the statements in order. -/
def execFIStmts (o : OobOf F) (st : Env × List (String × F) × List (List F)) :
    List FIStmt → Option (Env × List (String × F) × List (List F))
  | [] => some st
  | s :: ss => do execFIStmts o (← s.exec o st) ss
end

end Semantics

/-- The arrays that `f(&a, &b, ...)` leaves, from the arrays `arrs`, over `ops` and with `o`
for the accesses out of range; `none` unless there is one array of `len` values per
parameter, `len` is not `0`, and the names of the parameters and the declared names are
distinct. -/
def FIndexedFnDef.run {F : Type} (ops : Binary32Ops F) (o : OobOf F) (f : FIndexedFnDef)
    (arrs : List (List F)) : Option (List (List F)) :=
  if arrs.length = f.arrays.length ∧ arrs.all (·.length == f.len) ∧ 0 < f.len ∧
      (f.arrays ++ fDeclNames f.body).Nodup then
    (execFIStmts ops o ([], [], arrs) f.body).map (·.2.2)
  else none

mutual
/-- No `+`, `-`, `*` or `/` in the statement is a const-expression (`Expr.noConstArith`). -/
def FIStmt.noConstArith : FIStmt → Bool
  | .load _ _ e => e.noConstArith
  | .store _ e v => e.noConstArith && v.noConstArith
  | .forRange _ _ body => fStmtsNoConstArith body

/-- `FIStmt.noConstArith` of every statement. -/
def fStmtsNoConstArith : List FIStmt → Bool
  | [] => true
  | s :: ss => s.noConstArith && fStmtsNoConstArith ss
end

/-- No `+`, `-`, `*` or `/` in the function is a const-expression. -/
def FIndexedFnDef.noConstArith (f : FIndexedFnDef) : Bool := fStmtsNoConstArith f.body

/-! ## Printer -/

def ptrTypeTemplate : String := "ptr<$address_space, $type>"
def fIndexedFnTemplate : String := "fn $fn_name($params) {\n$body}"

/-- `array<f32, n>`. -/
def f32ArrayType (n : Nat) : String :=
  fill arrayTypeTemplate [("elem_type", Ty.f32.token), ("len", toString n)]

mutual
/-- The lines of a statement, without the indentation of the block it is in; `names` are the
names of the arrays. -/
def FIStmt.lines (names : List String) : FIStmt → List String
  | .load n a e => [fill loadTemplate [("name", n), ("state", names.getD a ""), ("index", e.print)]]
  | .store a e v =>
    [fill indexStoreTemplate [("state", names.getD a ""), ("index", e.print), ("value", v.print)]]
  | .forRange i n body =>
    fill forTemplate [("var", i), ("start", (Expr.lit 0).print), ("count", (Expr.lit n).print)] ::
      ((fStmtsLines names body).map fun l => fill stmtLineTemplate [("stmt", l)]) ++ [blockEndTemplate]

/-- The lines of the statements, in order. -/
def fStmtsLines (names : List String) : List FIStmt → List String
  | [] => []
  | s :: ss => s.lines names ++ fStmtsLines names ss
end

def FIndexedFnDef.print (f : FIndexedFnDef) : String :=
  let params := f.arrays.map fun n =>
    fill paramTemplate [("param_name", n),
      ("param_type", fill ptrTypeTemplate [("address_space", addressSpace), ("type", f32ArrayType f.len)])]
  fill fIndexedFnTemplate [("fn_name", f.name), ("params", paramSeparator.intercalate params),
    ("body", String.join ((fStmtsLines f.arrays f.body).map fun l =>
      fill stmtLineTemplate [("stmt", l)] ++ "\n"))]

private def middleSum : FIndexedFnDef :=
  ⟨"middle", ["a", "b"], 3,
    [.forRange "i" 1 [.load "l" 0 (.var "i"), .load "r" 0 (.bin .add (.var "i") (.lit 2)),
      .store 1 (.bin .add (.var "i") (.lit 1)) (.bin .add (.paren (.var "l")) (.paren (.var "r")))]]⟩

#guard middleSum.print = "fn middle(a: ptr<function, array<f32, 3>>, b: ptr<function, array<f32, 3>>) {\n" ++
  "    for (var i = 0u; i < 1u; i++) {\n" ++
  "        let l = (*a)[i];\n" ++
  "        let r = (*a)[i + 2u];\n" ++
  "        (*b)[i + 1u] = (l) + (r);\n" ++
  "    }\n}"
#guard middleSum.run Binary32.rne OobOf.trap [[0x3F800000, 0, 0x40000000], [0, 0, 0]] =
  some [[0x3F800000, 0, 0x40000000], [0, 0x40400000, 0]]
#guard middleSum.noConstArith

end Evidentc.Wgsl
