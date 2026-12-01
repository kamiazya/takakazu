import Evidentc.Target.Rust
import Evidentc.Target.Memory

/-!
# Rust functions that read and write single words of an array by a run-time index

An extension of the Rust AST (`Evidentc.Rust`) for the indexed programs of the IR
(`Evidentc.Ir.IndexedProgram`): a function

```
pub fn NAME(state: &mut [u32; N]) {
    let x = state[i as usize];          -- IStmt.load, a run-time index
    let y = state[0];                   -- IStmt.load, a literal index
    state[i.wrapping_add(1) as usize] = e;   -- IStmt.store
    for i in 0..Mu32 { ... }            -- IStmt.forRange
}
```

whose statements are the `u32` statements of `Evidentc.Rust` (`IStmt.stmt`), immutable
bindings of a word of the array (`IStmt.load`), assignments to a word of the array
(`IStmt.store`), and `for` loops over such statements (`IStmt.forRange`). An index is a `u32`
expression of the `u32` subset; it is printed as the literal itself when it is a literal, and
as `e as usize` otherwise (with `e` parenthesized when it is a binary operation or an `if`
expression, as for `as f32`).

## Semantics

`IndexedFnDef.run` gives the words that the function leaves in the array it is called with,
as `Option (List (BitVec 32))`. Statements and expressions of the `u32` subset are evaluated
as in `Evidentc.Rust`. What the semantics assumes about Rust (from the Rust reference, not
proven here):

* the parameter `state: &mut [u32; N]` refers to the caller's array of `N` words. In
  `state[k]`, the indexing expression auto-dereferences the reference (Array and slice
  indexing expressions). `let x = state[k];` binds `x`, immutably, to word `k` (`u32` is
  `Copy`), and `state[k] = v;` writes `v` to word `k` of the caller's array, so the caller's
  array holds the written words when the function returns (Assignment expressions; the value
  is evaluated before the place, which makes no difference here, since neither has side
  effects other than stopping the program);
* an index must have type `usize`. `e as usize`, with `e` of type `u32`, is the same number
  whenever it is below `N`: a cast between integers that does not narrow is exact, and one
  that narrows (on a target whose `usize` has fewer than 32 bits) keeps the low bits, which
  hold the whole number when it is below `N`, since an array of `N` words must fit in
  `isize::MAX` bytes (rustc rejects a larger array type). A literal index is an unsuffixed
  integer literal, whose type is inferred as `usize`;
* an index that is not below `N` panics at run time ("index out of bounds"), whatever the
  overflow checks; for a literal index rustc rejects the program (the deny-by-default
  `unconditional_panic` lint). The semantics gives such an access no value: the
  out-of-range behavior is `Oob.trap` (`Evidentc.Target.Memory`). A theorem that concludes
  `some` therefore also shows that no access was out of range;
* `for i in 0..Nu32 { body }` runs as in `Evidentc.Rust`, its body now of indexed statements;
* the function is given a value only when the array has `N` words and the name of the
  reference is not declared in the body, where a binding of that name would shadow the
  reference. An expression that reads the reference itself has no value (it is not bound in
  the environment).

This module depends on Lean core only.
-/

namespace Evidentc.Rust

open Evidentc.Template (fill)

/-- A statement of an indexed function. -/
inductive IStmt where
  /-- A statement of the `u32` subset. -/
  | stmt (s : Stmt)
  /-- `let name = state[idx];` -/
  | load (name : String) (idx : Expr)
  /-- `state[idx] = val;` -/
  | store (idx val : Expr)
  /-- `for var in 0..countu32 { body }` -/
  | forRange (var : String) (count : Nat) (body : List IStmt)
  deriving Repr

/-- `pub fn name(state: &mut [u32; len]) { body }`. -/
structure IndexedFnDef where
  name : String
  state : String
  len : Nat
  body : List IStmt
  deriving Repr

mutual
/-- Run one statement on an environment and the words of the array; an index out of range
panics (`Oob.trap`). -/
def IStmt.exec (st : Env × List (BitVec 32)) : IStmt → Option (Env × List (BitVec 32))
  | .stmt s => (s.exec st.1).map (·, st.2)
  | .load n e => do
    let k ← e.eval st.1
    let v ← Oob.trap.load st.2 k
    pure ((n, false, v) :: st.1, st.2)
  | .store e x => do
    let k ← e.eval st.1
    let v ← x.eval st.1
    let a ← Oob.trap.store st.2 k v
    pure (st.1, a)
  | .forRange i n body =>
    if n < 2 ^ 32 then
      forRange (fun k st' => (execIStmts ((i, false, BitVec.ofNat 32 k) :: st'.1, st'.2) body).map
        fun r => (dropScope st'.1 r.1, r.2)) n st
    else none

/-- Run the statements in order. -/
def execIStmts (st : Env × List (BitVec 32)) : List IStmt → Option (Env × List (BitVec 32))
  | [] => some st
  | s :: ss => do execIStmts (← s.exec st) ss
end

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

/-- The words that `f(&mut a)` leaves in the array `a`, whose words are `s`; `none` if `s` does
not have `len` words or the body declares the name of the reference. -/
def IndexedFnDef.run (f : IndexedFnDef) (s : List (BitVec 32)) : Option (List (BitVec 32)) :=
  if s.length = f.len ∧ f.state ∉ iDeclNames f.body then
    (execIStmts ([], s) f.body).map (·.2)
  else none

/-! ## Printer -/

def indexCastTemplate : String := "$expr as usize"
def storeTemplate : String := "$state[$index] = $value;"
def indexedFnTemplate : String := "pub fn $fn_name($state: &mut $state_type) {\n$body}"

/-- An index: a literal as itself, any other expression cast to `usize`. -/
def Expr.indexText : Expr → String
  | .lit n => toString n
  | e@(.bin ..) | e@(.ifElse ..) =>
    fill indexCastTemplate [("expr", fill parenTemplate [("expr", e.print)])]
  | e => fill indexCastTemplate [("expr", e.print)]

mutual
/-- The lines of a statement, without the indentation of the block it is in. -/
def IStmt.lines (state : String) : IStmt → List String
  | .stmt s => s.lines
  | .load n e => [fill loadTemplate [("name", n), ("state", state), ("index", e.indexText)]]
  | .store e v => [fill storeTemplate [("state", state), ("index", e.indexText), ("value", v.print)]]
  | .forRange i n body =>
    fill forTemplate [("var", i), ("count", (Expr.lit n).print), ("count_type", Ty.u32.token)] ::
      ((iStmtsLines state body).map fun l => fill stmtLineTemplate [("stmt", l)]) ++ [blockEndTemplate]

/-- The lines of the statements, in order. -/
def iStmtsLines (state : String) : List IStmt → List String
  | [] => []
  | s :: ss => s.lines state ++ iStmtsLines state ss
end

def IndexedFnDef.print (f : IndexedFnDef) : String :=
  fill indexedFnTemplate [("fn_name", f.name), ("state", f.state),
    ("state_type", arrayType f.len),
    ("body", String.join ((iStmtsLines f.state f.body).map fun l =>
      fill stmtLineTemplate [("stmt", l)] ++ "\n"))]

private def shiftLeft : IndexedFnDef :=
  ⟨"shift", "state", 3, [.load "first" (.lit 0),
    .forRange "i" 2 [.load "next" (.method .wrappingAdd (.var "i") (.lit 1)),
      .store (.var "i") (.var "next")],
    .store (.lit 2) (.var "first")]⟩

#guard shiftLeft.print = "pub fn shift(state: &mut [u32; 3]) {\n" ++
  "    let first = state[0];\n" ++
  "    for i in 0..2u32 {\n" ++
  "        let next = state[i.wrapping_add(1) as usize];\n" ++
  "        state[i as usize] = next;\n" ++
  "    }\n" ++
  "    state[2] = first;\n}"
#guard shiftLeft.run [1, 2, 3] = some [2, 3, 1]
#guard shiftLeft.run [1, 2] = none
#guard (IndexedFnDef.mk "f" "state" 2 [.load "x" (.lit 2)]).run [1, 2] = none
#guard (IndexedFnDef.mk "f" "state" 2 [.load "state" (.lit 1)]).run [1, 2] = none
#guard (Expr.bin .xor (.var "i") (.lit 1)).indexText = "(i ^ 1) as usize"

end Evidentc.Rust
