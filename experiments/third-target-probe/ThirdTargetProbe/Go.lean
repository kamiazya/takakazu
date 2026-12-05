import Evidentc

/-!
# A Go AST for `uint32` functions, its semantics and its printer

The fragment is what the shared `u32` IR (`Evidentc.Ir.Program`) needs: `uint32` parameters,
short variable declarations, assignments, a counting `for` loop and one `uint32` result.

```
func NAME(p1 uint32, p2 uint32) uint32 {
	v := e
	v = e
	for i := uint32(0); i < N; i++ {
		...
	}
	return e
}
```

The semantics follows the Go specification of the pinned toolchain (go1.24.7, "Language
version go1.24"), section by section:

* `+`, `-`, `*` and `<<` on `uint32` are computed modulo `2^32` (§ Integer overflow).
* A shift by any count is defined: "There is no upper limit on the shift count" (§ Arithmetic
  operators, Integer operators); a constant count must be representable by `uint`, which has
  at least 32 bits (§ Numeric types), so a count below `2^32` is always accepted.
* `x / y` and `x % y` panic when `y` is zero at run time, and a constant zero divisor is a
  compile-time error (§ Integer operators); both are modelled as no value.
* A typed constant expression is evaluated exactly at compile time and is illegal when the
  result is not representable in its type (§ Constant expressions). The semantics here does
  not evaluate constant expressions: it gives `+`, `-`, `*`, `<<` and a shift by an expression
  whose operands are both constant no value. This under-approximates Go (a constant `3 + 4`
  is legal Go), so a lowering theorem that holds for it holds for Go on the expressions it
  gives a value.
* A rotation is the call `mathBits.RotateLeft32(x, k)` of the standard library, which "returns
  the value of x rotated left by (k mod 32) bits" (`math/bits/bits.go` of go1.24.7); its
  constant `k` must be representable by `int` (at least 32 bits), so `k < 2^31`.
* `selectU32(a < b, t, f)` is a call of a helper function that the printer emits with every
  file; Go evaluates all arguments of a call before the call (§ Calls, § Order of evaluation),
  so all four operands are evaluated, as in the IR.
* `for i := uint32(0); i < N; i++ { body }` runs the body for `i = 0, ..., N - 1`, with `i`
  declared in the loop's implicit block and the body a nested block (§ Blocks, § For
  statements with for clause); the untyped constant `N` must be representable as `uint32`.

Bindings, their mutability and scopes are those of the IR (`Evidentc.Ir.Env`): a parameter or
a loop counter is not assigned here (Go would allow it; the IR does not), which again only
under-approximates Go. That this semantics agrees with the Go compiler on the emitted subset
is an assumption (`go_semantics_faithful`), as is the agreement of the printer
(`go_printer_faithful`).
-/

namespace ThirdTargetProbe.Go

open Evidentc

/-- A `uint32` expression of the fragment. -/
inductive Expr where
  /-- A variable. -/
  | ident (n : String)
  /-- `uint32(v)`, a typed constant. -/
  | lit (v : BitVec 32)
  | xor (a b : Expr)
  | and (a b : Expr)
  | or (a b : Expr)
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)
  /-- `a / b` -/
  | quo (a b : Expr)
  /-- `a % b` -/
  | rem (a b : Expr)
  /-- `a << k`, the count an untyped constant. -/
  | shlK (a : Expr) (k : Nat)
  /-- `a >> k`, the count an untyped constant (a logical shift on `uint32`). -/
  | shrK (a : Expr) (k : Nat)
  /-- `a << b`, the count a `uint32` expression. -/
  | shl (a b : Expr)
  /-- `a >> b`, the count a `uint32` expression. -/
  | shr (a b : Expr)
  /-- `mathBits.RotateLeft32(a, k)`, the count an untyped constant. -/
  | rotl (a : Expr) (k : Nat)
  /-- `selectU32(a op b, t, f)`. -/
  | sel (op : Ir.CmpOp) (a b t f : Expr)
  deriving Repr, DecidableEq

/-- The expression is a Go constant expression: no variable and no call. -/
def Expr.isConst : Expr → Bool
  | .ident _ => false
  | .lit _ => true
  | .xor a b | .and a b | .or a b | .add a b | .sub a b | .mul a b | .quo a b | .rem a b
  | .shl a b | .shr a b => a.isConst && b.isConst
  | .shlK a _ | .shrK a _ => a.isConst
  | .rotl _ _ | .sel _ _ _ _ _ => false

/-- The value of an expression; `none` for a read of an unbound name, a zero divisor (a
run-time panic or a compile-time error), a constant count out of range, and the constant
expressions that the semantics does not evaluate. -/
def Expr.eval (env : Ir.Env) : Expr → Option (BitVec 32)
  | .ident n => (env.lookup n).map (·.2)
  | .lit v => some v
  | .xor a b => do pure ((← a.eval env) ^^^ (← b.eval env))
  | .and a b => do pure ((← a.eval env) &&& (← b.eval env))
  | .or a b => do pure ((← a.eval env) ||| (← b.eval env))
  | .add a b => if a.isConst && b.isConst then none else do pure ((← a.eval env) + (← b.eval env))
  | .sub a b => if a.isConst && b.isConst then none else do pure ((← a.eval env) - (← b.eval env))
  | .mul a b => if a.isConst && b.isConst then none else do pure ((← a.eval env) * (← b.eval env))
  | .quo a b => do
    let x ← a.eval env
    let y ← b.eval env
    if y = 0 then none else pure (x / y)
  | .rem a b => do
    let x ← a.eval env
    let y ← b.eval env
    if y = 0 then none else pure (x % y)
  | .shlK a k => if k < 2 ^ 32 && !a.isConst then do pure ((← a.eval env) <<< k) else none
  | .shrK a k => if k < 2 ^ 32 then do pure ((← a.eval env) >>> k) else none
  | .shl a b => if a.isConst && b.isConst then none else
      do pure ((← a.eval env) <<< (← b.eval env).toNat)
  | .shr a b => do pure ((← a.eval env) >>> (← b.eval env).toNat)
  | .rotl a k => if k < 2 ^ 31 then do pure ((← a.eval env).rotateLeft k) else none
  | .sel op a b t f => do
    let x ← a.eval env
    let y ← b.eval env
    let vt ← t.eval env
    let vf ← f.eval env
    pure (if op.apply x y then vt else vf)

/-- A statement of the fragment. -/
inductive Stmt where
  /-- `n := e` -/
  | define (n : String) (e : Expr)
  /-- `n = e` -/
  | assign (n : String) (e : Expr)
  /-- `for i := uint32(0); i < count; i++ { body }` -/
  | forUpTo (i : String) (count : Nat) (body : List Stmt)
  deriving Repr

mutual
def Stmt.exec (env : Ir.Env) : Stmt → Option Ir.Env
  | .define n e => do pure ((n, true, ← e.eval env) :: env)
  | .assign n rhs => do
    let (mu, _) ← env.lookup n
    if mu then
      let w ← rhs.eval env
      pure (env.set n w)
    else none
  | .forUpTo i n body =>
    if n < 2 ^ 32 then
      forRange
        (fun k e => (execStmts ((i, false, BitVec.ofNat 32 k) :: e) body).map (dropScope e)) n env
    else none

def execStmts (env : Ir.Env) : List Stmt → Option Ir.Env
  | [] => some env
  | s :: ss => do execStmts (← s.exec env) ss
end

/-- A function with `uint32` parameters and a `uint32` result. -/
structure FnDef where
  name : String
  params : List String
  body : List Stmt
  result : Expr
  deriving Repr

/-- The value `f(args)` returns; `none` if the parameter names are not distinct or the number
of arguments is not the number of parameters. -/
def FnDef.eval (f : FnDef) (args : List (BitVec 32)) : Option (BitVec 32) :=
  if f.params.Nodup ∧ args.length = f.params.length then do
    let env ← execStmts (Ir.paramEnv f.params args) f.body
    f.result.eval env
  else none

/-! ## Printer -/

def printCmp : Ir.CmpOp → String
  | .eq => "=="
  | .lt => "<"

/-- Every binary operation parenthesized, so Go's precedence does not matter. -/
def Expr.print : Expr → String
  | .ident n => n
  | .lit v => s!"uint32({v.toNat})"
  | .xor a b => s!"({a.print} ^ {b.print})"
  | .and a b => s!"({a.print} & {b.print})"
  | .or a b => s!"({a.print} | {b.print})"
  | .add a b => s!"({a.print} + {b.print})"
  | .sub a b => s!"({a.print} - {b.print})"
  | .mul a b => s!"({a.print} * {b.print})"
  | .quo a b => s!"({a.print} / {b.print})"
  | .rem a b => s!"({a.print} % {b.print})"
  | .shlK a k => s!"({a.print} << {k})"
  | .shrK a k => s!"({a.print} >> {k})"
  | .shl a b => s!"({a.print} << {b.print})"
  | .shr a b => s!"({a.print} >> {b.print})"
  | .rotl a k => s!"mathBits.RotateLeft32({a.print}, {k})"
  | .sel op a b t f => s!"selectU32({a.print} {printCmp op} {b.print}, {t.print}, {f.print})"

mutual
def Stmt.print (indent : String) : Stmt → String
  | .define n e => s!"{indent}{n} := {e.print}\n"
  | .assign n e => s!"{indent}{n} = {e.print}\n"
  | .forUpTo i n body =>
    s!"{indent}for {i} := uint32(0); {i} < {n}; {i}++ \{\n" ++ printStmts (indent ++ "\t") body ++
      s!"{indent}}\n"

def printStmts (indent : String) : List Stmt → String
  | [] => ""
  | s :: ss => s.print indent ++ printStmts indent ss
end

def FnDef.print (f : FnDef) : String :=
  let ps := ", ".intercalate (f.params.map (· ++ " uint32"))
  s!"func {f.name}({ps}) uint32 \{\n" ++ printStmts "\t" f.body ++
    s!"\treturn {f.result.print}\n}\n"

/-- The fixed text of every emitted file: the package clause, the import of `math/bits` (kept
used by a blank declaration, so a file without a rotation compiles), and the helper of
`selectU32`. Its names `mathBits` and `selectU32` are not lower snake case, so no IR name can
shadow them. -/
def fileHeader (pkg : String) : String :=
  s!"// Generated by the third-target-probe experiment; do not edit.\n\npackage {pkg}\n\n" ++
  "import mathBits \"math/bits\"\n\nvar _ = mathBits.RotateLeft32\n\n" ++
  "func selectU32(c bool, t, f uint32) uint32 {\n\tif c {\n\t\treturn t\n\t}\n\treturn f\n}\n"

/-- A Go file with the functions `fs`. -/
def printFile (pkg : String) (fs : List FnDef) : String :=
  fileHeader pkg ++ String.join (fs.map fun f => "\n" ++ f.print)

end ThirdTargetProbe.Go
