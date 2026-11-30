import Evidentc.Template

/-!
# A WGSL AST for a small `u32` subset, its semantics and its printer

A typed target for generators that emit WGSL (or WESL that uses no WESL-only syntax).
The AST covers a small subset of WGSL: a function with one `u32` parameter and a `u32`
result, function-scope `var` declarations with an initializer, assignments `x = e;`, the
binary operators `^`, `<<` and `>>`, variables and `u32` literals such as `13u`, and a
final `return e;`. It grows only when a generator needs more. Lowerings from a model to
this AST, and the proofs that they preserve the model's meaning, belong to the generator
that defines the model.

## Semantics

`FnDef.eval` gives the value the function returns, as `Option (BitVec 32)`; `none`
means the program is rejected or has no defined result. Every value has WGSL type `u32`.
What the semantics assumes about WGSL (from the WGSL specification, not proven here):

* `a ^ b` on `u32` is bitwise exclusive or;
* `a << b` and `a >> b` on `u32` with `b < 32` are the logical shifts of `BitVec 32`
  (bits shifted out are discarded, `>>` on an unsigned type fills with zeros);
* a shift by 32 or more is not given a value. WGSL makes a shift amount that is a
  const-expression of 32 or more a shader-creation error (naga rejects it), makes an
  override-expression one a pipeline-creation error, and takes a run-time amount modulo 32. The semantics returns
  `none` for every such shift, so a theorem that concludes `some` also shows that no such
  shift is evaluated. For a run-time amount this is stricter than WGSL, never more
  permissive;
* a literal `nu` denotes its value as a `u32`; a literal of `2^32` or more (a
  shader-creation error in WGSL) is not given a value;
* WGSL has further shader-creation rules for a shift whose left operand is itself a
  const-expression (bits shifted out of a constant). They are not modelled: the
  semantics treats such a shift like any other. A lowering that wants them to be
  irrelevant keeps the left operand of every shift a variable;
* reading a variable reads the innermost binding with that name; an assignment needs a
  `var` binding (a function parameter cannot be assigned); `var x = e;` takes the type
  of `e`, which is `u32` here;
* `return e;` ends the function with the value of `e`. It is the last statement of the
  function body and the only `return`.

Types are not checked beyond this: the semantics does not model a WGSL type checker, and
the uniformity analysis and resource rules of WGSL do not arise in this subset. Whether
printed text parses and validates is not proven here; a generator that uses this AST
checks it by running a WGSL validator (such as naga) on its output.

## Printer

`FnDef.print` turns the AST into WGSL source through the templates below, filled by
`Evidentc.Template.fill`. The printer is not proven to produce text that parses to the
same AST.

This module depends on Lean core only.
-/

namespace Evidentc.Wgsl

open Evidentc.Template (fill)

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
  /-- A `u32` literal, printed with the suffix `u`, as in `13u`. -/
  | lit (n : Nat)
  | bin (op : BinOp) (lhs rhs : Expr)
  deriving Repr, DecidableEq

inductive Stmt where
  /-- `var name = init;` -/
  | varDecl (name : String) (init : Expr)
  /-- `name = rhs;` -/
  | assign (name : String) (rhs : Expr)
  deriving Repr, DecidableEq

/-- `fn name(param: paramTy) -> retTy { body; return result; }` -/
structure FnDef where
  name : String
  param : String
  paramTy : Ty
  retTy : Ty
  body : List Stmt
  result : Expr
  deriving Repr, DecidableEq

/-! ## Semantics -/

/-- A binding: name, whether it is a `var` (assignable), and its value. The head is
innermost. -/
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
  | .varDecl n e => do pure ((n, true, ← e.eval env) :: env)
  | .assign n rhs => do
    let (mu, _) ← env.lookup n
    if mu then
      let w ← rhs.eval env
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

/-- Printer rules. Each is a template; together with `BinOp.token`, `Ty.token` and
`Ty.literalSuffix` they are all the text the printer adds. -/
def fnTemplate : String :=
  "fn $fn_name($param_name: $param_type) -> $return_type {\n$body\n$return\n}"
def stmtLineTemplate : String := "    $stmt"
def varDeclTemplate : String := "var $name = $init;"
def assignTemplate : String := "$name = $rhs;"
def returnTemplate : String := "return $expr;"
def binTemplate : String := "$lhs $op $rhs"
def parenTemplate : String := "($expr)"
def litTemplate : String := "$digits$suffix"

def BinOp.token : BinOp → String
  | .xor => "^"
  | .shl => "<<"
  | .shr => ">>"

def Ty.token : Ty → String
  | .u32 => "u32"

/-- The suffix of an integer literal of this type. -/
def Ty.literalSuffix : Ty → String
  | .u32 => "u"

def allBinOps : List BinOp := [.xor, .shl, .shr]
example : ∀ o : BinOp, o ∈ allBinOps := by intro o; cases o <;> decide
def allTys : List Ty := [.u32]
example : ∀ t : Ty, t ∈ allTys := by intro t; cases t; decide

/-- An operand of a binary operator: compound operands are parenthesized. -/
def Expr.print : Expr → String
  | .var n => n
  | .lit n => fill litTemplate [("digits", toString n), ("suffix", Ty.u32.literalSuffix)]
  | .bin op a b =>
    let operand (e : Expr) (s : String) : String :=
      match e with
      | .bin .. => fill parenTemplate [("expr", s)]
      | _ => s
    fill binTemplate [("lhs", operand a a.print), ("op", op.token), ("rhs", operand b b.print)]

def Stmt.print : Stmt → String
  | .varDecl n e => fill varDeclTemplate [("name", n), ("init", e.print)]
  | .assign n rhs => fill assignTemplate [("name", n), ("rhs", rhs.print)]

def FnDef.print (f : FnDef) : String :=
  let line (s : String) : String := fill stmtLineTemplate [("stmt", s)]
  fill fnTemplate [("fn_name", f.name), ("param_name", f.param), ("param_type", f.paramTy.token),
    ("return_type", f.retTy.token),
    ("body", "\n".intercalate (f.body.map fun s => line s.print)),
    ("return", line (fill returnTemplate [("expr", f.result.print)]))]

#guard (Expr.bin .xor (.var "x") (.bin .shl (.var "x") (.lit 3))).print = "x ^ (x << 3u)"
#guard (Stmt.assign "x" (.bin .xor (.var "x") (.bin .shr (.var "x") (.lit 17)))).print =
  "x = x ^ (x >> 17u);"

end Evidentc.Wgsl
