import Evidentc.Assumed
import Evidentc.Target.Rust
import Evidentc.Target.Wgsl

/-!
# Rust and WGSL functions with calls of assumed operations

Siblings of the library's `Evidentc.Rust.F32FnDef` and `Evidentc.Wgsl.F32FnDef` whose bindings
`let y: f32 = ...;` are either the library's (`Let.core`, an expression of the target AST) or a
call of an assumed operation on variables (`Let.call`), printed as `x.exp()` in Rust and
`exp(x)` in WGSL. Their semantics is relational in the same way as the IR's
(`AProgram.Permits`): a call returns any result that the *target's* contract permits,
each call independently (`FnDef.Results`). The other bindings, the parameters, the `u32`
statements and the result are read by the library's semantics (`Rust.Expr.evalF32`,
`Rust.bindParams`, `Rust.execStmts`, and the WGSL ones), and printed by the library's templates.

That the semantics of a call is what rustc's `f32::exp` and a WGSL implementation's `exp` do is
the assumption of the target's contract; that the printer's text is read as the AST is assumed
as for the library's printers.

`FnDef.ofCore` reads a library function as one without calls; it prints the library's text
(`Rust.FnDef.print_ofCore`, `Wgsl.FnDef.print_ofCore`).

Incubated in experiments/assumed-ops (as `AssumedOps.Target`, namespace `AssumedOps`).
-/

namespace Evidentc.Assumed

open Evidentc Evidentc.Template

namespace Rust

/-- A binding of a function: the library's `let x: f32 = e;`, or `let y: f32 = x.op();`. -/
inductive Let where
  | core (name : String) (e : Evidentc.Rust.Expr)
  | call (name : String) (op : AssumedOp) (args : List String)
  deriving Repr, DecidableEq

/-- `pub fn name(params) -> f32 { body; lets; result }`, as `Evidentc.Rust.F32FnDef` with the
bindings of `Let`. -/
structure FnDef where
  name : String
  params : List (String × Evidentc.Rust.Ty)
  body : List Evidentc.Rust.Stmt
  lets : List Let
  result : Evidentc.Rust.Expr
  deriving Repr, DecidableEq

section Semantics

variable {F : Type} (ops : Binary32Ops F) (B : Contract F)

/-- The bindings run from `fenv` to `out`; a call binds any result that `B` permits. -/
inductive ExecLets (env : Evidentc.Rust.Env) : List Let → List (String × F) → List (String × F) → Prop
  | nil (fenv : List (String × F)) : ExecLets env [] fenv fenv
  | core {n : String} {e : Evidentc.Rust.Expr} {ls : List Let} {fenv out : List (String × F)}
      {v : F} :
      e.evalF32 ops env fenv = some v → ExecLets env ls ((n, v) :: fenv) out →
      ExecLets env (.core n e :: ls) fenv out
  | call {n : String} {op : AssumedOp} {args : List String} {ls : List Let}
      {fenv out : List (String × F)} {xs : List F} {y : F} :
      args.mapM (fenv.lookup ·) = some xs → B.allowed op xs y →
      ExecLets env ls ((n, y) :: fenv) out → ExecLets env (.call n op args :: ls) fenv out

/-- `z` is a result of `f(args)` when each call returns a result that `B` permits. -/
def FnDef.Results (f : FnDef) (args : List (BitVec 32 ⊕ F)) (z : F) : Prop :=
  (f.params.map (·.1)).Nodup ∧ ∃ env fenv env' fenv',
    Evidentc.Rust.bindParams f.params args = some (env, fenv) ∧
    Evidentc.Rust.execStmts env f.body = some env' ∧ ExecLets ops B env' f.lets fenv fenv' ∧
    f.result.evalF32 ops env' fenv' = some z

end Semantics

/-- The call `x.op()`. -/
def callTemplate : String := "$receiver.$method()"

/-- The text of a binding, without the indentation. -/
def Let.text : Let → String
  | .core n e => fill Evidentc.Rust.letF32Template
      [("name", n), ("type", Evidentc.Rust.Ty.f32.token), ("init", e.print)]
  | .call n op args => fill Evidentc.Rust.letF32Template
      [("name", n), ("type", Evidentc.Rust.Ty.f32.token),
        ("init", fill callTemplate [("receiver", args.headD ""), ("method", op.rustMethod)])]

/-- The text of the function, as `Evidentc.Rust.F32FnDef.print` with `Let.text`. -/
def FnDef.print (f : FnDef) : String :=
  let params := f.params.map fun (p, t) =>
    fill Evidentc.Rust.paramTemplate [("param_name", p), ("param_type", t.token)]
  let line (s : String) : String := fill Evidentc.Rust.stmtLineTemplate [("stmt", s)] ++ "\n"
  fill Evidentc.Rust.u32FnTemplate [("fn_name", f.name),
    ("params", Evidentc.Rust.paramSeparator.intercalate params),
    ("return_type", Evidentc.Rust.Ty.f32.token),
    ("body", Evidentc.Rust.bodyText f.body ++ String.join ((f.lets.map Let.text).map line)),
    ("result", f.result.print)]

/-- A library function as one without calls. -/
def FnDef.ofCore (f : Evidentc.Rust.F32FnDef) : FnDef :=
  ⟨f.name, f.params, f.body, f.lets.map fun (n, e) => .core n e, f.result⟩

/-- **H1, the printer.** A function without calls prints the library's text. -/
theorem FnDef.print_ofCore (f : Evidentc.Rust.F32FnDef) : (FnDef.ofCore f).print = f.print := by
  simp only [FnDef.print, FnDef.ofCore, Evidentc.Rust.F32FnDef.print, List.map_map]
  rfl

end Rust

namespace Wgsl

/-- A binding of a function: the library's `let x: f32 = e;`, or `let y: f32 = op(x);`. -/
inductive Let where
  | core (name : String) (e : Evidentc.Wgsl.Expr)
  | call (name : String) (op : AssumedOp) (args : List String)
  deriving Repr, DecidableEq

/-- `fn name(params) -> f32 { body; lets; return result; }`, as `Evidentc.Wgsl.F32FnDef` with
the bindings of `Let`. -/
structure FnDef where
  name : String
  params : List (String × Evidentc.Wgsl.Ty)
  body : List Evidentc.Wgsl.Stmt
  lets : List Let
  result : Evidentc.Wgsl.Expr
  deriving Repr, DecidableEq

section Semantics

variable {F : Type} (ops : Binary32Ops F) (B : Contract F)

/-- The bindings run from `fenv` to `out`; a call binds any result that `B` permits. -/
inductive ExecLets (env : Evidentc.Wgsl.Env) : List Let → List (String × F) → List (String × F) → Prop
  | nil (fenv : List (String × F)) : ExecLets env [] fenv fenv
  | core {n : String} {e : Evidentc.Wgsl.Expr} {ls : List Let} {fenv out : List (String × F)}
      {v : F} :
      e.evalF32 ops env fenv = some v → ExecLets env ls ((n, v) :: fenv) out →
      ExecLets env (.core n e :: ls) fenv out
  | call {n : String} {op : AssumedOp} {args : List String} {ls : List Let}
      {fenv out : List (String × F)} {xs : List F} {y : F} :
      args.mapM (fenv.lookup ·) = some xs → B.allowed op xs y →
      ExecLets env ls ((n, y) :: fenv) out → ExecLets env (.call n op args :: ls) fenv out

/-- `z` is a result of `f(args)` when each call returns a result that `B` permits. -/
def FnDef.Results (f : FnDef) (args : List (BitVec 32 ⊕ F)) (z : F) : Prop :=
  (f.params.map (·.1)).Nodup ∧ ∃ env fenv env' fenv',
    Evidentc.Wgsl.bindParams f.params args = some (env, fenv) ∧
    Evidentc.Wgsl.execStmts env f.body = some env' ∧ ExecLets ops B env' f.lets fenv fenv' ∧
    f.result.evalF32 ops env' fenv' = some z

end Semantics

/-- No `+`, `-`, `*`, `/`, `sqrt` or `trunc` is a const-expression; a call reads a variable, so
it is not one either. -/
def Let.noConstArith : Let → Bool
  | .core _ e => e.noConstArith
  | .call _ _ _ => true

def FnDef.noConstArith (f : FnDef) : Bool :=
  Evidentc.Wgsl.stmtsNoConstArith f.body && f.lets.all Let.noConstArith && f.result.noConstArith

/-- The call `op(x)`. -/
def callTemplate : String := "$func($arg)"

/-- The text of a binding, without the indentation. -/
def Let.text : Let → String
  | .core n e => fill Evidentc.Wgsl.letTemplate
      [("name", n), ("type", Evidentc.Wgsl.Ty.f32.token), ("init", e.print)]
  | .call n op args => fill Evidentc.Wgsl.letTemplate
      [("name", n), ("type", Evidentc.Wgsl.Ty.f32.token),
        ("init", fill callTemplate [("func", op.wgslFn), ("arg", args.headD "")])]

/-- The text of the function, as `Evidentc.Wgsl.F32FnDef.print` with `Let.text`. -/
def FnDef.print (f : FnDef) : String :=
  let line (s : String) : String := fill Evidentc.Wgsl.stmtLineTemplate [("stmt", s)]
  let params := f.params.map fun (p, t) =>
    fill Evidentc.Wgsl.paramTemplate [("param_name", p), ("param_type", t.token)]
  fill Evidentc.Wgsl.u32FnTemplate [("fn_name", f.name),
    ("params", Evidentc.Wgsl.paramSeparator.intercalate params),
    ("return_type", Evidentc.Wgsl.Ty.f32.token),
    ("body", Evidentc.Wgsl.bodyText f.body ++
      String.join ((f.lets.map Let.text).map fun l => line l ++ "\n")),
    ("return", line (fill Evidentc.Wgsl.returnTemplate [("expr", f.result.print)]))]

/-- A library function as one without calls. -/
def FnDef.ofCore (f : Evidentc.Wgsl.F32FnDef) : FnDef :=
  ⟨f.name, f.params, f.body, f.lets.map fun (n, e) => .core n e, f.result⟩

/-- **H1, the printer.** A function without calls prints the library's text. -/
theorem FnDef.print_ofCore (f : Evidentc.Wgsl.F32FnDef) : (FnDef.ofCore f).print = f.print := by
  simp only [FnDef.print, FnDef.ofCore, Evidentc.Wgsl.F32FnDef.print, List.map_map]
  rfl

end Wgsl

end Evidentc.Assumed
