import Evidentc.Target.Wgsl
import Evidentc.Target.Memory

/-!
# WGSL functions that read and write single words of an array by a run-time index

An extension of the WGSL AST (`Evidentc.Wgsl`) for the indexed programs of the IR
(`Evidentc.Ir.IndexedProgram`): a function

```
fn NAME(state: ptr<function, array<u32, N>>) {
    let x = (*state)[i];             -- IStmt.load
    (*state)[i + 1u] = e;            -- IStmt.store
    for (var i = 0u; i < Mu; i++) { ... }   -- IStmt.forRange
}
```

whose statements are the `u32` statements of `Evidentc.Wgsl` (`IStmt.stmt`), `let`
declarations of a word of the array (`IStmt.load`), assignments to a word of the array
(`IStmt.store`), and `for` loops over such statements (`IStmt.forRange`). An index is any
`u32` expression of the `u32` subset.

## Semantics

`IndexedFnDef.run o` gives the words that the function leaves in the array that its pointer
argument points to, as `Option (List (BitVec 32))`, where `o : Oob` is what an access out of
range does (`Evidentc.Target.Memory`). Statements and expressions of the `u32` subset are
evaluated as in `Evidentc.Wgsl`. What the semantics says about WGSL (Candidate Recommendation
Draft, 28 November 2026, as in `Evidentc.Wgsl`; not proven here):

* the parameter `state: ptr<function, array<u32, N>>` points to an array of `N` words in the
  `function` address space, with access mode `read_write` (§ 6.5.3, § 14.3), as in
  `Evidentc.Wgsl.InPlaceFnDef`. `*state` is the reference to the array (§ 8.15 Indirection
  Expression) and `(*state)[k]`, with `k` a `u32`, the reference to its element `k`
  (§ 8.5.3 Array Access Expression, "Getting a reference to an array element from a memory
  view to an array"). `let x = (*state)[k];` binds `x` to the value loaded from it (§ 7.2.3
  let Declarations, the Load Rule of § 6.5.8), and `(*state)[k] = v;` evaluates the
  reference, then the value, and writes the value to element `k` (§ 9.2.1 Simple Assignment);
* when `k` is outside `[0, N - 1]`: if the index is a const-expression, the program is a
  shader-creation error, which this semantics does not model (it treats such an index like
  any other, through `o`; a checked program has no out-of-range index); otherwise `(*state)[k]` evaluates to an invalid memory reference
  (§ 8.5.3, § 6.5.5 Valid and Invalid Memory References), and a load or store through it is
  an out-of-bounds access, a dynamic error whose outcomes include, but are not limited to,
  a trap, a load that returns a value from any location of the originating variable or the
  zero value, and a store to any location of the originating variable or no store at all
  (§ 6.5.7 Out-of-Bounds Access). The semantics takes the outcome as the parameter `o`: an
  access out of range reads `o.read` and writes `o.write` (`Oob.load`, `Oob.store`). A
  theorem that holds for every `o` holds whatever outcome an implementation chooses, as long
  as it is one of these for each access; the lowering theorems of indexed programs hold for
  every `o`, because no access of a checked program is out of range;
* `for (var i = 0u; i < Nu; i++) { body }` runs as in `Evidentc.Wgsl`, its body now of
  indexed statements, and is given a value only when `N < 2^32` and the body does not
  declare `i`. A loop of this form keeps control flow uniform, as argued in `Evidentc.Wgsl`;
  the statements added here are declarations and assignments, with behavior {Next};
* the function is given a value only when the array has `N` words, `N` is at least `1`
  (§ 6.2.9 Array Types), the names that the body declares are distinct (§ 5 Declaration and
  Scope) and the name of the pointer is not declared in the body. An expression that reads
  the pointer itself has no value.

This module depends on Lean core only.
-/

namespace Evidentc.Wgsl

open Evidentc.Template (fill)

/-- A statement of an indexed function. -/
inductive IStmt where
  /-- A statement of the `u32` subset. -/
  | stmt (s : Stmt)
  /-- `let name = (*state)[idx];` -/
  | load (name : String) (idx : Expr)
  /-- `(*state)[idx] = val;` -/
  | store (idx val : Expr)
  /-- `for (var var = 0u; var < countu; var++) { body }` -/
  | forRange (var : String) (count : Nat) (body : List IStmt)
  deriving Repr

/-- `fn name(state: ptr<function, array<u32, len>>) { body }`. -/
structure IndexedFnDef where
  name : String
  state : String
  len : Nat
  body : List IStmt
  deriving Repr

mutual
/-- The names that the statement declares. -/
def IStmt.declNames : IStmt → List String
  | .stmt s => s.declNames
  | .load n _ => [n]
  | .store _ _ => []
  | .forRange i _ body => i :: iDeclNames body

/-- The names that the statements declare, in order. -/
def iDeclNames : List IStmt → List String
  | [] => []
  | s :: ss => s.declNames ++ iDeclNames ss
end

mutual
/-- Run one statement on an environment and the words of the array, with `o` for the
accesses out of range. -/
def IStmt.exec (o : Oob) (st : Env × List (BitVec 32)) : IStmt → Option (Env × List (BitVec 32))
  | .stmt s => (s.exec st.1).map (·, st.2)
  | .load n e => do
    let k ← e.eval st.1
    let v ← o.load st.2 k
    pure ((n, false, v) :: st.1, st.2)
  | .store e x => do
    let k ← e.eval st.1
    let v ← x.eval st.1
    let a ← o.store st.2 k v
    pure (st.1, a)
  | .forRange i n body =>
    if n < 2 ^ 32 ∧ i ∉ iDeclNames body then
      forRange (fun k st' => (execIStmts o ((i, false, BitVec.ofNat 32 k) :: st'.1, st'.2) body).map
        fun r => (dropScope st'.1 r.1, r.2)) n st
    else none

/-- Run the statements in order. -/
def execIStmts (o : Oob) (st : Env × List (BitVec 32)) : List IStmt → Option (Env × List (BitVec 32))
  | [] => some st
  | s :: ss => do execIStmts o (← s.exec o st) ss
end

/-- The words that `f(&a)` leaves in the array `a`, whose words are `s`, with `o` for the
accesses out of range; `none` if `s` does not have `len` words, `len` is `0`, the body
declares a name twice or declares the name of the pointer. -/
def IndexedFnDef.run (o : Oob) (f : IndexedFnDef) (s : List (BitVec 32)) :
    Option (List (BitVec 32)) :=
  if s.length = f.len ∧ 0 < f.len ∧ (iDeclNames f.body).Nodup ∧ f.state ∉ iDeclNames f.body then
    (execIStmts o ([], s) f.body).map (·.2)
  else none

mutual
/-- No `+` or `*` in the statement is a const-expression (`Expr.noConstArith`). -/
def IStmt.noConstArith : IStmt → Bool
  | .stmt s => s.noConstArith
  | .load _ e => e.noConstArith
  | .store e v => e.noConstArith && v.noConstArith
  | .forRange _ _ body => iStmtsNoConstArith body

/-- `IStmt.noConstArith` of every statement. -/
def iStmtsNoConstArith : List IStmt → Bool
  | [] => true
  | s :: ss => s.noConstArith && iStmtsNoConstArith ss
end

/-- No `+` or `*` in the function is a const-expression (`Expr.noConstArith`). -/
def IndexedFnDef.noConstArith (f : IndexedFnDef) : Bool := iStmtsNoConstArith f.body

/-! ## Printer -/

def indexStoreTemplate : String := "(*$state)[$index] = $value;"
def indexedFnTemplate : String :=
  "fn $fn_name($state: ptr<$address_space, $state_type>) {\n$body}"

mutual
/-- The lines of a statement, without the indentation of the block it is in. -/
def IStmt.lines (state : String) : IStmt → List String
  | .stmt s => s.lines
  | .load n e => [fill loadTemplate [("name", n), ("state", state), ("index", e.print)]]
  | .store e v => [fill indexStoreTemplate [("state", state), ("index", e.print), ("value", v.print)]]
  | .forRange i n body =>
    fill forTemplate [("var", i), ("start", (Expr.lit 0).print), ("count", (Expr.lit n).print)] ::
      ((iStmtsLines state body).map fun l => fill stmtLineTemplate [("stmt", l)]) ++ [blockEndTemplate]

/-- The lines of the statements, in order. -/
def iStmtsLines (state : String) : List IStmt → List String
  | [] => []
  | s :: ss => s.lines state ++ iStmtsLines state ss
end

def IndexedFnDef.print (f : IndexedFnDef) : String :=
  fill indexedFnTemplate [("fn_name", f.name), ("state", f.state),
    ("address_space", addressSpace), ("state_type", arrayType f.len),
    ("body", String.join ((iStmtsLines f.state f.body).map fun l =>
      fill stmtLineTemplate [("stmt", l)] ++ "\n"))]

private def shiftLeft : IndexedFnDef :=
  ⟨"shift", "state", 3, [.load "first" (.lit 0),
    .forRange "i" 2 [.load "next" (.bin .add (.var "i") (.lit 1)),
      .store (.var "i") (.var "next")],
    .store (.lit 2) (.var "first")]⟩

#guard shiftLeft.print = "fn shift(state: ptr<function, array<u32, 3>>) {\n" ++
  "    let first = (*state)[0u];\n" ++
  "    for (var i = 0u; i < 2u; i++) {\n" ++
  "        let next = (*state)[i + 1u];\n" ++
  "        (*state)[i] = next;\n" ++
  "    }\n" ++
  "    (*state)[2u] = first;\n}"
#guard shiftLeft.run Oob.trap [1, 2, 3] = some [2, 3, 1]
#guard shiftLeft.noConstArith
#guard (IndexedFnDef.mk "f" "state" 2 [.load "x" (.lit 2)]).run Oob.trap [1, 2] = none
#guard (IndexedFnDef.mk "f" "state" 2 [.load "x" (.lit 2), .store (.lit 0) (.var "x")]).run
  Oob.zeroSkip [1, 2] = some [0, 2]
#guard (IndexedFnDef.mk "f" "state" 2 [.load "x" (.lit 1), .load "x" (.lit 0)]).run Oob.trap [1, 2] = none

end Evidentc.Wgsl
