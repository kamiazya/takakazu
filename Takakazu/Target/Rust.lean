/-!
# A Rust AST for a small `u32` subset, its semantics and its printer

A typed target for generators that emit Rust. The AST covers a small subset of Rust: a
function with one `u32` parameter and a `u32` result, `let mut` bindings, compound
assignments such as `x ^= e`, the binary operators `^`, `<<` and `>>`, variables and
integer literals, and a tail expression. It grows only when a generator needs more.
Lowerings from a model to this AST, and the proofs that they preserve the model's
meaning, belong to the generator that defines the model.

## Semantics

`FnDef.eval` gives the value the function returns, as `Option (BitVec 32)`; `none`
means the program is rejected or has no defined result. Every value has Rust type `u32`.
What the semantics assumes about Rust (from the Rust reference, not proven here):

* `a ^ b` on `u32` is bitwise xor;
* `a << b` and `a >> b` on `u32` with `b < 32` are the logical shifts of `BitVec 32`
  (bits shifted out are discarded, `>>` on an unsigned type fills with zeros);
* a shift by 32 or more is not given a value: a constant shift amount of 32 or more on
  `u32` is rejected by rustc (the deny-by-default `arithmetic_overflow` lint), and a
  run-time one panics with overflow checks on and masks the amount with them off. The
  semantics returns `none` for it, so a theorem that concludes `some` also shows that
  no such shift is evaluated;
* an integer literal denotes its value; a literal of `2^32` or more is not given a value.
  When the right operand of a shift is an integer literal, it is untyped in the printed
  code (rustc infers `i32`); its value is below 32 whenever the semantics gives a result;
* reading a variable reads the innermost binding with that name; a compound assignment
  needs a mutable binding.

Types are not checked beyond this: the semantics does not model a Rust type checker.
Whether printed text parses and type-checks is not proven here; a generator that uses
this AST checks it by running rustc on its output.

## Printer

`FnDef.print` turns the AST into Rust source through the templates below. The printer
is not proven to produce text that parses to the same AST.

This module depends on Lean core only.
-/

namespace Takakazu.Rust

inductive Ty where
  | u32
  deriving Repr, DecidableEq

inductive BinOp where
  | xor
  | shl
  | shr
  deriving Repr, DecidableEq

inductive Expr where
  | var (name : String)
  | lit (n : Nat)
  | bin (op : BinOp) (lhs rhs : Expr)
  deriving Repr, DecidableEq

inductive Stmt where
  /-- `let mut name = init;` -/
  | letMut (name : String) (init : Expr)
  /-- `name op= rhs;` -/
  | opAssign (op : BinOp) (name : String) (rhs : Expr)
  deriving Repr, DecidableEq

/-- `pub fn name(param: paramTy) -> retTy { body; result }` -/
structure FnDef where
  name : String
  param : String
  paramTy : Ty
  retTy : Ty
  body : List Stmt
  result : Expr
  deriving Repr, DecidableEq

/-! ## Semantics -/

/-- A binding: name, whether it is mutable, and its value. The head is innermost. -/
abbrev Env := List (String × Bool × BitVec 32)

def Env.lookup : Env → String → Option (Bool × BitVec 32)
  | [], _ => none
  | (m, mu, v) :: rest, n => if m = n then some (mu, v) else Env.lookup rest n

/-- Overwrite the innermost binding of `n`. -/
def Env.set : Env → String → BitVec 32 → Env
  | [], _, _ => []
  | (m, mu, v) :: rest, n, w => if m = n then (m, mu, w) :: rest else (m, mu, v) :: Env.set rest n w

def BinOp.apply : BinOp → BitVec 32 → BitVec 32 → Option (BitVec 32)
  | .xor, a, b => some (a ^^^ b)
  | .shl, a, b => if b.toNat < 32 then some (a <<< b.toNat) else none
  | .shr, a, b => if b.toNat < 32 then some (a >>> b.toNat) else none

def Expr.eval (env : Env) : Expr → Option (BitVec 32)
  | .var n => (env.lookup n).map (·.2)
  | .lit n => if n < 2 ^ 32 then some (BitVec.ofNat 32 n) else none
  | .bin op a b => do op.apply (← a.eval env) (← b.eval env)

def Stmt.exec (env : Env) : Stmt → Option Env
  | .letMut n e => do pure ((n, true, ← e.eval env) :: env)
  | .opAssign op n rhs => do
    let (mu, old) ← env.lookup n
    if mu then
      let r ← rhs.eval env
      let w ← op.apply old r
      pure (env.set n w)
    else none

def execStmts (env : Env) : List Stmt → Option Env
  | [] => some env
  | s :: ss => do execStmts (← s.exec env) ss

/-- The value `f(arg)` returns. -/
def FnDef.eval (f : FnDef) (arg : BitVec 32) : Option (BitVec 32) := do
  let env ← execStmts [(f.param, false, arg)] f.body
  f.result.eval env

/-! ## Printer -/

/-- Replace each `$name` placeholder (lowercase letters and `_`) found in `subst` in one
left-to-right pass. Substituted text is not scanned again; an unknown placeholder is
kept. -/
partial def fill (tpl : String) (subst : List (String × String)) : String :=
  let isName (c : Char) : Bool := c.isLower || c == '_'
  let rec go : List Char → String → String
    | [], acc => acc
    | '$' :: rest, acc =>
      let name := String.mk (rest.takeWhile isName)
      match subst.lookup name with
      | some v => go (rest.dropWhile isName) (acc ++ v)
      | none => go rest (acc.push '$')
    | c :: rest, acc => go rest (acc.push c)
  go tpl.toList ""

/-- Printer rules. Each is a template; together with `BinOp.token` and `Ty.token` they
are all the text the printer adds. -/
def fnTemplate : String :=
  "pub fn $fn_name($param_name: $param_type) -> $return_type {\n$body\n    $result\n}"
def stmtLineTemplate : String := "    $stmt"
def letMutTemplate : String := "let mut $name = $init;"
def opAssignTemplate : String := "$name $op= $rhs;"
def binTemplate : String := "$lhs $op $rhs"
def parenTemplate : String := "($expr)"

def BinOp.token : BinOp → String
  | .xor => "^"
  | .shl => "<<"
  | .shr => ">>"

def Ty.token : Ty → String
  | .u32 => "u32"

def allBinOps : List BinOp := [.xor, .shl, .shr]
example : ∀ o : BinOp, o ∈ allBinOps := by intro o; cases o <;> decide
def allTys : List Ty := [.u32]
example : ∀ t : Ty, t ∈ allTys := by intro t; cases t; decide

/-- An operand of a binary operator: compound operands are parenthesized. -/
def Expr.print : Expr → String
  | .var n => n
  | .lit n => toString n
  | .bin op a b =>
    let operand (e : Expr) (s : String) : String :=
      match e with
      | .bin .. => fill parenTemplate [("expr", s)]
      | _ => s
    fill binTemplate [("lhs", operand a a.print), ("op", op.token), ("rhs", operand b b.print)]

def Stmt.print : Stmt → String
  | .letMut n e => fill letMutTemplate [("name", n), ("init", e.print)]
  | .opAssign op n rhs => fill opAssignTemplate [("name", n), ("op", op.token), ("rhs", rhs.print)]

def FnDef.print (f : FnDef) : String :=
  fill fnTemplate [("fn_name", f.name), ("param_name", f.param), ("param_type", f.paramTy.token),
    ("return_type", f.retTy.token),
    ("body", "\n".intercalate (f.body.map fun s => fill stmtLineTemplate [("stmt", s.print)])),
    ("result", f.result.print)]

#guard fill "$a-$ab-$b" [("a", "$b"), ("ab", "X")] = "$b-X-$b"
#guard (Expr.bin .xor (.var "x") (.bin .shl (.var "x") (.lit 3))).print = "x ^ (x << 3)"

end Takakazu.Rust
