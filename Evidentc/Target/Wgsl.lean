import Evidentc.Template
import Evidentc.Target.Binary32

/-!
# A WGSL AST for small `u32` and `f32` subsets, their semantics and the printer

A typed target for generators that emit WGSL (or WESL that uses no WESL-only syntax).
The AST covers two small subsets of WGSL. The `u32` subset: a function with one `u32`
parameter and a `u32` result (`FnDef`), or with any number of `u32` parameters and a `u32`
result (`U32FnDef`), function-scope `var` declarations with an initializer,
assignments `x = e;`, the binary operators `^`, `<<`, `>>`, `+` and `*`, variables and
`u32` literals such as `13u`, and a final `return e;`. The `f32` subset: a function with one
`f32` parameter and an `f32` result whose body is a single `return e;`, where `e` is built
from the binary operators `*` and `/`, the parameter, decimal literals such as `1000.0`,
and parentheses. It grows only when a generator needs more. Lowerings from a model to
this AST, and the proofs that they preserve the model's meaning, belong to the generator
that defines the model.

## Semantics of the `u32` subset

`FnDef.eval` and `U32FnDef.eval` give the value the function returns, as
`Option (BitVec 32)`; `none` means the program is rejected or has no defined result. Every value has WGSL type `u32`.
The `f32` constructs (`/` and decimal literals) are not given a `u32` value; `(e)`
denotes `e`. What the semantics assumes about WGSL (from the WGSL specification, W3C
Candidate Recommendation Draft, 28 November 2026,
<https://www.w3.org/TR/2026/CRD-WGSL-20261128/>, not proven here):

* `a ^ b` on `u32` is bitwise exclusive or (§ 8.10 Bit Expressions);
* `a + b` and `a * b` on `u32` are addition and multiplication (§ 8.8 Arithmetic
  Expressions) modulo `2^32`: "Expressions on concrete integer types that overflow
  produce a result that is modulo 2^bitwidth" (§ 6.2.3 Integer Types);
* `a + b` and `a * b` are given a value only when one of their operands reads a
  variable, that is, when the expression is not a const-expression (§ 8.1.1). That
  version of the specification gives an overflowing concrete integer const-expression
  the wrapped value too (§ 6.2.3; § 6.2.1 has the example `-1 * i32(-2147483648)`, which
  "does not result in a shader-creation error"), and naga 30.0.2 accepts
  `4294967295u + 1u`. The rule here keeps the emitted code independent of how an
  implementation evaluates such a constant; it is stricter than WGSL, never more
  permissive;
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
* the parameters of a function are bindings of the arguments that cannot be assigned. A
  function whose parameter names are not distinct (a shader-creation error), or a call
  with a number of arguments other than the number of parameters, is not given a value;
* `return e;` ends the function with the value of `e`. It is the last statement of the
  function body and the only `return`.

## Semantics of the `f32` subset

`FnDef.evalF32 ops` gives the value the function returns, as `Option F`, where `F` and
`ops : Binary32Ops F` are an abstract carrier of `f32` values and its operations
(`Evidentc.Binary32Ops`). Rounding is a parameter, not a definition: nothing about it is
proven. It gives a value only to a function whose parameter and result types are `f32`
and whose body is a single `return e;`. What the semantics assumes about WGSL (not proven
here):

* `a * b` and `a / b` on `f32` are `ops.mul a b` and `ops.div a b`, functions of their
  operands. This is an idealization of WGSL. The WGSL specification fixes no rounding
  mode (a result may be rounded up or down), requires only 2.5 ULP accuracy for `x / y`,
  allows subnormal inputs and outputs to be flushed to zero, and allows an implementation
  to assume that no overflow, infinity or NaN occurs at run time (the result is then an
  indeterminate value). Reading `ops` as IEEE-754 binary32 with round-to-nearest-even is
  therefore an assumption stronger than the specification guarantees; a generator records
  it as a claim;
* a decimal literal `m / 10 ^ e`, printed without a suffix (as in `1000.0`), is an
  `AbstractFloat` that is converted to `f32` where it meets an `f32` operand. It denotes
  `ops.ofDecimal m e`. The specification rounds through `AbstractFloat`, so the literal
  may be rounded twice, and fixes no rounding direction; the semantics does not model
  this and does not check that the literal is converted to `f32`;
* `(e)` denotes `e`, and reading a variable reads the innermost binding with that name;
* the `u32` constructs (`^`, `<<`, `>>`, `+` and `u32` literals) are not given an `f32`
  value, and neither is a function with statements.

Types are not checked beyond this: the semantics does not model a WGSL type checker, and
the uniformity analysis and resource rules of WGSL do not arise in this subset. Whether
printed text parses and validates is not proven here; a generator that uses this AST
checks it by running a WGSL validator (such as naga) on its output.

## Printer

`FnDef.print` and `U32FnDef.print` turn the AST into WGSL source through the templates below, filled by
`Evidentc.Template.fill`. The printer is not proven to produce text that parses to the
same AST.

This module depends on Lean core only.
-/

namespace Evidentc.Wgsl

open Evidentc.Template (fill)

inductive Ty where
  | u32
  | f32
  deriving Repr, DecidableEq

inductive BinOp where
  | xor
  | shl
  | shr
  /-- `+`, given a value on `u32` only. -/
  | add
  /-- `*`, on `u32` and on `f32`. -/
  | mul
  /-- `/`, given a value on `f32` only. -/
  | div
  deriving Repr, DecidableEq

inductive Expr where
  | var (name : String)
  /-- A `u32` literal, printed with the suffix `u`, as in `13u`. -/
  | lit (n : Nat)
  /-- An `f32` decimal literal: digits `m` with `e` digits after the decimal point, which
  denotes `m / 10 ^ e`. Printed without a suffix, as in `1000.0` (`m = 10000`, `e = 1`);
  with `e = 0` it is printed with a trailing point, as in `5.`. -/
  | f32Lit (m e : Nat)
  /-- `(e)`. -/
  | paren (e : Expr)
  | bin (op : BinOp) (lhs rhs : Expr)
  deriving Repr, DecidableEq

inductive Stmt where
  /-- `var name = init;` -/
  | varDecl (name : String) (init : Expr)
  /-- `name = rhs;` -/
  | assign (name : String) (rhs : Expr)
  deriving Repr, DecidableEq

/-- `fn name(param: paramTy) -> retTy { body; return result; }`; the body may be empty. -/
structure FnDef where
  name : String
  param : String
  paramTy : Ty
  retTy : Ty
  body : List Stmt
  result : Expr
  deriving Repr, DecidableEq

/-- `fn name(p1: u32, p2: u32, ...) -> u32 { body; return result; }`: every parameter and
the result have type `u32`; the body may be empty. -/
structure U32FnDef where
  name : String
  params : List String
  body : List Stmt
  result : Expr
  deriving Repr, DecidableEq

/-! ## Semantics of the `u32` subset -/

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
  | .add, a, b => some (a + b)
  | .mul, a, b => some (a * b)
  | .div, _, _ => none

/-- `+` and `*`, which can overflow. -/
def BinOp.canOverflow : BinOp → Bool
  | .add | .mul => true
  | _ => false

/-- The expression reads a variable, so it is not a const-expression. -/
def Expr.hasVar : Expr → Bool
  | .var _ => true
  | .lit _ | .f32Lit _ _ => false
  | .paren a => a.hasVar
  | .bin _ a b => a.hasVar || b.hasVar

/-- No `+` or `*` in the expression is a const-expression: each has an operand that reads a
variable. A `u32` overflow can then only happen at run time, where it wraps. -/
def Expr.noConstArith : Expr → Bool
  | .var _ | .lit _ | .f32Lit _ _ => true
  | .paren a => a.noConstArith
  | .bin op a b => (!op.canOverflow || a.hasVar || b.hasVar) && a.noConstArith && b.noConstArith

def Stmt.expr : Stmt → Expr
  | .varDecl _ e | .assign _ e => e

/-- No `+` or `*` in the function is a const-expression (`Expr.noConstArith`). -/
def U32FnDef.noConstArith (f : U32FnDef) : Bool :=
  f.body.all (·.expr.noConstArith) && f.result.noConstArith

def Expr.eval (env : Env) : Expr → Option (BitVec 32)
  | .var n => (env.lookup n).map (·.2)
  | .lit n => if n < 2 ^ 32 then some (BitVec.ofNat 32 n) else none
  | .f32Lit _ _ => none
  | .paren a => a.eval env
  | .bin op a b =>
    if op.canOverflow && !a.hasVar && !b.hasVar then none
    else do op.apply (← a.eval env) (← b.eval env)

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

/-- The environment at the start of the body: each parameter bound, not assignable, to its
argument. -/
def paramEnv (params : List String) (args : List (BitVec 32)) : Env :=
  (params.zip args).map fun (n, v) => (n, false, v)

/-- The value `f(args)` returns; `none` if the parameter names are not distinct or the
number of arguments is not the number of parameters. -/
def U32FnDef.eval (f : U32FnDef) (args : List (BitVec 32)) : Option (BitVec 32) :=
  if f.params.Nodup ∧ args.length = f.params.length then do
    let env ← execStmts (paramEnv f.params args) f.body
    f.result.eval env
  else none

/-! ## Semantics of the `f32` subset -/

section F32

variable {F : Type} (ops : Binary32Ops F)

/-- The value of an `f32` expression; `env` binds names to values, the head innermost. -/
def Expr.evalF32 (env : List (String × F)) : Expr → Option F
  | .var n => env.lookup n
  | .lit _ => none
  | .f32Lit m e => some (ops.ofDecimal m e)
  | .paren a => a.evalF32 env
  | .bin .mul a b => do pure (ops.mul (← a.evalF32 env) (← b.evalF32 env))
  | .bin .div a b => do pure (ops.div (← a.evalF32 env) (← b.evalF32 env))
  | .bin _ _ _ => none

/-- The value `f(arg)` returns, for a function `f32 -> f32` whose body is a single
`return e;`. -/
def FnDef.evalF32 (f : FnDef) (arg : F) : Option F :=
  if f.paramTy = .f32 ∧ f.retTy = .f32 ∧ f.body = [] then
    f.result.evalF32 ops [(f.param, arg)]
  else none

end F32

/-! ## Printer -/

/-- Printer rules. Each is a template (`paramSeparator` is fixed text between parameters);
together with `BinOp.token`, `Ty.token`, `Ty.literalSuffix`, the digits of literals
(`Evidentc.decimalParts` for `f32` literals) and the line break after each statement line,
they are all the text the printer adds. -/
def fnTemplate : String :=
  "fn $fn_name($param_name: $param_type) -> $return_type {\n$body$return\n}"
def stmtLineTemplate : String := "    $stmt"
def varDeclTemplate : String := "var $name = $init;"
def assignTemplate : String := "$name = $rhs;"
def returnTemplate : String := "return $expr;"
def u32FnTemplate : String := "fn $fn_name($params) -> $return_type {\n$body$return\n}"
def paramTemplate : String := "$param_name: $param_type"
def paramSeparator : String := ", "
def binTemplate : String := "$lhs $op $rhs"
def parenTemplate : String := "($expr)"
def litTemplate : String := "$digits$suffix"
def f32LitTemplate : String := "$int.$frac"

def BinOp.token : BinOp → String
  | .xor => "^"
  | .shl => "<<"
  | .shr => ">>"
  | .add => "+"
  | .mul => "*"
  | .div => "/"

def Ty.token : Ty → String
  | .u32 => "u32"
  | .f32 => "f32"

/-- The suffix of a literal of this type. The printer uses it for `u32` literals only:
`f32` literals (`Expr.f32Lit`) are printed without a suffix. -/
def Ty.literalSuffix : Ty → String
  | .u32 => "u"
  | .f32 => "f"

def allBinOps : List BinOp := [.xor, .shl, .shr, .add, .mul, .div]
example : ∀ o : BinOp, o ∈ allBinOps := by intro o; cases o <;> decide
def allTys : List Ty := [.u32, .f32]
example : ∀ t : Ty, t ∈ allTys := by intro t; cases t <;> decide

/-- An operand of a binary operator: compound operands are parenthesized. -/
def Expr.print : Expr → String
  | .var n => n
  | .lit n => fill litTemplate [("digits", toString n), ("suffix", Ty.u32.literalSuffix)]
  | .f32Lit m e =>
    let (i, f) := decimalParts m e
    fill f32LitTemplate [("int", i), ("frac", f)]
  | .paren a => fill parenTemplate [("expr", a.print)]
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
    ("body", String.join (f.body.map fun s => line s.print ++ "\n")),
    ("return", line (fill returnTemplate [("expr", f.result.print)]))]

def U32FnDef.print (f : U32FnDef) : String :=
  let line (s : String) : String := fill stmtLineTemplate [("stmt", s)]
  let params := f.params.map fun p =>
    fill paramTemplate [("param_name", p), ("param_type", Ty.u32.token)]
  fill u32FnTemplate [("fn_name", f.name), ("params", paramSeparator.intercalate params),
    ("return_type", Ty.u32.token),
    ("body", String.join (f.body.map fun s => line s.print ++ "\n")),
    ("return", line (fill returnTemplate [("expr", f.result.print)]))]

#guard (Expr.bin .xor (.var "x") (.bin .shl (.var "x") (.lit 3))).print = "x ^ (x << 3u)"
#guard (Stmt.assign "x" (.bin .xor (.var "x") (.bin .shr (.var "x") (.lit 17)))).print =
  "x = x ^ (x >> 17u);"
#guard (Expr.bin .div (.paren (.f32Lit 124062 8)) (.paren (.var "x"))).print = "(0.00124062) / (x)"
#guard (FnDef.mk "f" "x" .f32 .f32 [] (.bin .mul (.var "x") (.f32Lit 10000 1))).print =
  "fn f(x: f32) -> f32 {\n    return x * 1000.0;\n}"
#guard (FnDef.mk "f" "x" .u32 .u32 [.varDecl "y" (.var "x")] (.var "y")).print =
  "fn f(x: u32) -> u32 {\n    var y = x;\n    return y;\n}"
#guard (U32FnDef.mk "f" ["a", "b"] [.varDecl "y" (.var "a"), .assign "y" (.var "b")] (.var "y")).print =
  "fn f(a: u32, b: u32) -> u32 {\n    var y = a;\n    y = b;\n    return y;\n}"
#guard (U32FnDef.mk "f" ["a", "b"] [.varDecl "y" (.var "a"), .assign "y" (.var "b")] (.var "y")).eval
  [1, 2] = some 2
#guard (U32FnDef.mk "f" ["a", "a"] [] (.var "a")).eval [1, 2] = none
#guard (Expr.bin .add (.bin .mul (.var "x") (.lit 5)) (.var "y")).print = "(x * 5u) + y"
#guard (U32FnDef.mk "f" ["a"] [] (.bin .add (.var "a") (.lit 1))).eval [0xFFFFFFFF] = some 0
#guard (U32FnDef.mk "f" ["a"] [] (.bin .mul (.lit 65536) (.var "a"))).eval [65537] = some 65536
-- `+` and `*` of two const-expressions are not given a value.
#guard (U32FnDef.mk "f" ["a"] [] (.bin .add (.lit 1) (.lit 2))).eval [0] = none
#guard (U32FnDef.mk "f" ["a"] [] (.bin .mul (.var "a") (.paren (.bin .mul (.lit 2) (.lit 3))))).eval [1] = none
#guard (U32FnDef.mk "f" ["a"] [] (.bin .xor (.lit 1) (.lit 2))).eval [0] = some 3
#guard (U32FnDef.mk "f" ["a"] [] (.bin .add (.lit 1) (.lit 2))).noConstArith = false
#guard (U32FnDef.mk "f" ["a"] [.varDecl "y" (.bin .mul (.lit 2) (.lit 3))] (.var "a")).noConstArith = false
#guard (U32FnDef.mk "f" ["a"] [] (.bin .mul (.lit 3) (.bin .add (.var "a") (.lit 1)))).noConstArith = true
#guard (U32FnDef.mk "f" ["a", "b"] [.assign "a" (.var "b")] (.var "a")).eval [1, 2] = none

end Evidentc.Wgsl
