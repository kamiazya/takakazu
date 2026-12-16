import Evidentc.Ir

/-!
# A small Go AST for straight-line `uint32` functions, and its semantics

Research probe (branch `research/third-target-probe`). Not part of evidentc.

A function has `uint32` parameters, a body of `var n uint32 = e` declarations and `n = e`
assignments, and one result (`U32FnDef`) or a fixed-size array of results (`ArrayFnDef`,
`[N]uint32`). Expressions are variables, literals, the binary operators `^ & | + - * / %`, the
shifts `<<` and `>>` by an expression or by a constant, and a call of one of the helpers
`selEq(a, b, t, f)` / `selLt(a, b, t, f)` (Go has no conditional expression).

## What the semantics assumes about Go (The Go Programming Language Specification, go1.24)

Not proven; this is the modelled reading of the specification, and it is tested only on the
emitted files (see `research/third-target-probe/RESULTS.md`).

* `+ - *` on `uint32` are computed modulo `2^32` ("Integer overflow": "for unsigned integer
  values, the operations +, -, *, and << are computed modulo 2^n").
* `x << n` and `x >> n` on `uint32` with an unsigned count: "shifts behave as if the left operand
  is shifted n times by 1", so a count of 32 or more gives `0` (`BitVec`'s shifts give the same).
  A negative count panics; the counts here are `uint32` or non-negative constants.
* `/` and `%` by a zero divisor at run time cause a run-time panic ("Integer operators": "If the
  divisor is zero at run time, a run-time panic occurs"); the semantics gives them no value
  (`none`). A constant zero divisor is a compile-time error; also `none`.
* Function arguments are all evaluated before the call ("Calls"), so `selEq(a, b, t, f)`
  evaluates all four operands, as the IR's `select`; the helpers are emitted Go text
  (`Probe.Go.Print.helpers`) whose meaning (`t` if `a == b`, resp. `a < b`, else `f`) is
  assumed here and tested.
* Every variable is assignable (parameters too). The environment is `Evidentc.Ir.Env`, whose
  mutability flag this semantics never reads.
* A literal is printed as its decimal value below `2^32`; constant subexpressions are evaluated
  exactly by the Go compiler, and the checked lowering admits only constant subexpressions built
  from `^ & | %` and literals (no constant `+ - * << >> /`), whose exact values stay below `2^32`.
  This is an argument about the printed text, not a theorem.
-/

namespace Probe.Go

open Evidentc

inductive BinOp where
  | xor | and | or | add | sub | mul | div | rem | shl | shr
  deriving Repr, DecidableEq

/-- The value of a binary operator on two `uint32` values; `none` is a run-time panic. -/
def BinOp.apply : BinOp → BitVec 32 → BitVec 32 → Option (BitVec 32)
  | .xor, x, y => some (x ^^^ y)
  | .and, x, y => some (x &&& y)
  | .or, x, y => some (x ||| y)
  | .add, x, y => some (x + y)
  | .sub, x, y => some (x - y)
  | .mul, x, y => some (x * y)
  | .div, x, y => if y = 0 then none else some (x / y)
  | .rem, x, y => if y = 0 then none else some (x % y)
  | .shl, x, y => some (x <<< y.toNat)
  | .shr, x, y => some (x >>> y.toNat)

/- The cases of `BinOp.apply`, by `rfl`. (Unfolding `BinOp.apply` with `simp` generates its
equation lemmas, whose kernel check timed out in Lean v4.36.0.) -/
theorem apply_xor (x y : BitVec 32) : BinOp.apply .xor x y = some (x ^^^ y) := rfl
theorem apply_div (x y : BitVec 32) :
    BinOp.apply .div x y = if y = 0 then none else some (x / y) := rfl
theorem apply_rem (x y : BitVec 32) :
    BinOp.apply .rem x y = if y = 0 then none else some (x % y) := rfl

inductive Expr where
  | var (n : String)
  | lit (v : BitVec 32)
  | bin (op : BinOp) (a b : Expr)
  /-- `a << k` with a constant count `k`. -/
  | shlK (a : Expr) (k : Nat)
  /-- `a >> k` with a constant count `k`. -/
  | shrK (a : Expr) (k : Nat)
  /-- `selEq(a, b, t, f)` or `selLt(a, b, t, f)`. -/
  | sel (op : Ir.CmpOp) (a b t f : Expr)
  deriving Repr, DecidableEq

inductive Stmt where
  /-- `var n uint32 = e` -/
  | varDecl (n : String) (e : Expr)
  /-- `n = e` -/
  | assign (n : String) (e : Expr)
  deriving Repr, DecidableEq

structure U32FnDef where
  name : String
  params : List String
  body : List Stmt
  result : Expr
  deriving Repr, DecidableEq

structure ArrayFnDef where
  name : String
  params : List String
  body : List Stmt
  results : List Expr
  deriving Repr, DecidableEq

def Expr.eval (env : Ir.Env) : Expr → Option (BitVec 32)
  | .var n => (env.lookup n).map (·.2)
  | .lit v => some v
  | .bin op a b => do op.apply (← a.eval env) (← b.eval env)
  | .shlK a k => do pure ((← a.eval env) <<< k)
  | .shrK a k => do pure ((← a.eval env) >>> k)
  | .sel op a b t f => do
    let x ← a.eval env
    let y ← b.eval env
    let vt ← t.eval env
    let vf ← f.eval env
    pure (if op.apply x y then vt else vf)

/-- A declaration binds a new variable; an assignment needs a variable in scope (otherwise the
program does not compile: `none`) and overwrites the innermost binding. -/
def Stmt.exec (env : Ir.Env) : Stmt → Option Ir.Env
  | .varDecl n e => do pure ((n, true, ← e.eval env) :: env)
  | .assign n e => do
    let _ ← env.lookup n
    let w ← e.eval env
    pure (env.set n w)

def execStmts (env : Ir.Env) : List Stmt → Option Ir.Env
  | [] => some env
  | s :: ss => do execStmts (← s.exec env) ss

/-- Duplicate parameter names and a call with the wrong number of arguments do not compile. -/
def U32FnDef.eval (f : U32FnDef) (args : List (BitVec 32)) : Option (BitVec 32) :=
  if f.params.Nodup ∧ args.length = f.params.length then do
    let env ← execStmts (Ir.paramEnv f.params args) f.body
    f.result.eval env
  else none

def ArrayFnDef.eval (f : ArrayFnDef) (args : List (BitVec 32)) : Option (List (BitVec 32)) :=
  if f.params.Nodup ∧ args.length = f.params.length then do
    let env ← execStmts (Ir.paramEnv f.params args) f.body
    f.results.mapM (·.eval env)
  else none

end Probe.Go
