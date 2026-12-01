import Evidentc.Target.RustIndexed

/-!
# Rust functions that read and write single `f32` values of several arrays by a run-time index

An extension of the Rust AST (`Evidentc.Rust`) for the `f32` indexed programs of the IR
(`Evidentc.Ir.F32IndexedProgram`): a function

```
pub fn NAME(cur: &[f32; N], prev: &mut [f32; N]) {
    let x = cur[i as usize];                -- FIStmt.load, from array 0
    prev[i as usize] = (x) * (2.0);         -- FIStmt.store, to array 1
    for i in 0..Mu32 { ... }                -- FIStmt.forRange
}
```

with one parameter per array, `&[f32; N]` for an array that the function only reads and
`&mut [f32; N]` for one that it may write. An array is named by its position in the list of
parameters. Indices are `u32` expressions of the `u32` subset, printed as in
`Evidentc.Rust.IndexedFnDef`; stored values are `f32` expressions of the `f32` subset.

## Semantics

`FIndexedFnDef.run ops` gives the arrays that the function leaves, as
`Option (List (List F))`, over the binary32 interface `ops`. `u32` expressions are evaluated
as in `Evidentc.Rust` (`Expr.eval`), on an environment that holds the loop counters, and
`f32` expressions as in its `f32` subset (`Expr.evalF32`), on the loaded values. What the
semantics assumes about Rust, besides what `Evidentc.Rust` and `Evidentc.Rust.IndexedFnDef`
assume about the `u32` and `f32` subsets, indexing and loops (from the Rust reference, not
proven here):

* each parameter `a: &[f32; N]` or `a: &mut [f32; N]` refers to an array of `N` values of
  the caller, and the arrays of different parameters are different arrays (Rust's borrow
  rules forbid a `&mut` reference to an array that another reference also refers to).
  `let x = a[k];` binds `x`, immutably, to element `k` (`f32` is `Copy`), and `a[k] = v;`
  writes `v` to element `k` of the caller's array; it is given a value only when `a` is a
  `&mut` parameter, as rustc rejects an assignment through `&`;
* an index that is not below `N` panics; the semantics gives such an access no value
  (`OobOf.trap`);
* the function is given a value only when there is one array of `N` values per parameter,
  the parameter names are distinct (rustc rejects a repeated parameter name) and none is
  declared in the body, where a binding of that name would shadow the reference.

This module depends on Lean core only.
-/

namespace Evidentc.Rust

open Evidentc.Template (fill)

/-- A statement of an `f32` indexed function. -/
inductive FIStmt where
  /-- `let name = arr[idx];` -/
  | load (name : String) (arr : Nat) (idx : Expr)
  /-- `arr[idx] = val;` -/
  | store (arr : Nat) (idx val : Expr)
  /-- `for var in 0..countu32 { body }` -/
  | forRange (var : String) (count : Nat) (body : List FIStmt)
  deriving Repr

/-- `pub fn name(a: &[f32; len], b: &mut [f32; len], ...) { body }`: each array is a name and
whether the function may write it. -/
structure FIndexedFnDef where
  name : String
  arrays : List (String × Bool)
  len : Nat
  body : List FIStmt
  deriving Repr

section Semantics

variable {F : Type} (ops : Binary32Ops F)

mutual
/-- Run one statement, with `ws` saying which arrays may be written; an index out of range
panics (`OobOf.trap`). -/
def FIStmt.exec (ws : List Bool) (st : Env × List (String × F) × List (List F)) :
    FIStmt → Option (Env × List (String × F) × List (List F))
  | .load n a e => do
    let k ← e.eval st.1
    let arr ← st.2.2[a]?
    let v ← OobOf.trap.load arr k
    pure (st.1, (n, v) :: st.2.1, st.2.2)
  | .store a e x => do
    let k ← e.eval st.1
    let v ← x.evalF32 ops st.1 st.2.1
    match ws[a]? with
    | some true =>
      let arr ← st.2.2[a]?
      let arr' ← OobOf.trap.store arr k v
      pure (st.1, st.2.1, st.2.2.set a arr')
    | _ => none
  | .forRange i n body =>
    if n < 2 ^ 32 then
      forRange (fun k st' => (execFIStmts ws ((i, false, BitVec.ofNat 32 k) :: st'.1, st'.2.1, st'.2.2)
        body).map fun r => (st'.1, st'.2.1, r.2.2)) n st
    else none

/-- Run the statements in order. -/
def execFIStmts (ws : List Bool) (st : Env × List (String × F) × List (List F)) :
    List FIStmt → Option (Env × List (String × F) × List (List F))
  | [] => some st
  | s :: ss => do execFIStmts ws (← s.exec ws st) ss
end

end Semantics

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

/-- The arrays that `f(&a, &mut b, ...)` leaves, from the arrays `arrs`, over `ops`; `none`
unless there is one array of `len` values per parameter, the parameter names are distinct
and none is declared in the body. -/
def FIndexedFnDef.run {F : Type} (ops : Binary32Ops F) (f : FIndexedFnDef) (arrs : List (List F)) :
    Option (List (List F)) :=
  if arrs.length = f.arrays.length ∧ arrs.all (·.length == f.len) ∧ (f.arrays.map (·.1)).Nodup ∧
      ∀ n ∈ f.arrays.map (·.1), n ∉ fDeclNames f.body then
    (execFIStmts ops (f.arrays.map (·.2)) ([], [], arrs) f.body).map (·.2.2)
  else none

/-! ## Printer -/

def refTemplate : String := "&$type"
def refMutTemplate : String := "&mut $type"
def fIndexedFnTemplate : String := "pub fn $fn_name($params) {\n$body}"

/-- `[f32; n]`. -/
def f32ArrayType (n : Nat) : String :=
  fill arrayTypeTemplate [("elem_type", Ty.f32.token), ("len", toString n)]

mutual
/-- The lines of a statement, without the indentation of the block it is in; `names` are the
names of the arrays. -/
def FIStmt.lines (names : List String) : FIStmt → List String
  | .load n a e => [fill loadTemplate [("name", n), ("state", names.getD a ""), ("index", e.indexText)]]
  | .store a e v =>
    [fill storeTemplate [("state", names.getD a ""), ("index", e.indexText), ("value", v.print)]]
  | .forRange i n body =>
    fill forTemplate [("var", i), ("count", (Expr.lit n).print), ("count_type", Ty.u32.token)] ::
      ((fStmtsLines names body).map fun l => fill stmtLineTemplate [("stmt", l)]) ++ [blockEndTemplate]

/-- The lines of the statements, in order. -/
def fStmtsLines (names : List String) : List FIStmt → List String
  | [] => []
  | s :: ss => s.lines names ++ fStmtsLines names ss
end

def FIndexedFnDef.print (f : FIndexedFnDef) : String :=
  let params := f.arrays.map fun (n, w) =>
    fill paramTemplate [("param_name", n),
      ("param_type", fill (if w then refMutTemplate else refTemplate) [("type", f32ArrayType f.len)])]
  fill fIndexedFnTemplate [("fn_name", f.name), ("params", paramSeparator.intercalate params),
    ("body", String.join ((fStmtsLines (f.arrays.map (·.1)) f.body).map fun l =>
      fill stmtLineTemplate [("stmt", l)] ++ "\n"))]

private def middleSum : FIndexedFnDef :=
  ⟨"middle", [("a", false), ("b", true)], 3,
    [.forRange "i" 1 [.load "l" 0 (.var "i"), .load "r" 0 (.method .wrappingAdd (.var "i") (.lit 2)),
      .store 1 (.method .wrappingAdd (.var "i") (.lit 1)) (.bin .add (.paren (.var "l")) (.paren (.var "r")))]]⟩

#guard middleSum.print = "pub fn middle(a: &[f32; 3], b: &mut [f32; 3]) {\n" ++
  "    for i in 0..1u32 {\n" ++
  "        let l = a[i as usize];\n" ++
  "        let r = a[i.wrapping_add(2) as usize];\n" ++
  "        b[i.wrapping_add(1) as usize] = (l) + (r);\n" ++
  "    }\n}"
#guard middleSum.run Binary32.rne [[0x3F800000, 0, 0x40000000], [0, 0, 0]] =
  some [[0x3F800000, 0, 0x40000000], [0, 0x40400000, 0]]
-- A store through `&` has no value.
#guard (FIndexedFnDef.mk "f" [("a", false)] 1 [.store 0 (.lit 0) (.f32Lit 1 0)]).run Binary32.rne [[0]] = none
#guard (FIndexedFnDef.mk "f" [("a", true)] 1 [.store 0 (.lit 0) (.f32Lit 1 0)]).run Binary32.rne [[0]] =
  some [[0x3F800000]]

end Evidentc.Rust
