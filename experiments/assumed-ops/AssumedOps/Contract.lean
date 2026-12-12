import Evidentc

/-!
# Assumed operations of the `f32` IR: the program family, its check and its semantics

An *assumed operation* (`AssumedOp`) is an operation that a target provides, such as `exp`,
whose result is not defined by the IR but only *assumed* to lie within a stated bound of a
mathematical reference. A program of the `f32` IR may call one (`AProgram`): a call is a
declaration `let y = op(x)` whose arguments are variables, beside the library's declarations
`let y = e` (`Evidentc.Ir.FExpr`), which keep their one meaning.

The semantics is relational. A *contract* (`Contract`) gives, for each assumed operation, the
results it permits on given arguments. `AProgram.Permits ops C args z` says that `z` is a
result of the program over the binary32 interface `ops` when each call returns *some* result
that `C` permits, chosen independently at each call: Rust's documentation says the precision of
`f32::exp` may differ between two calls in one run, so a realization that is a fixed function
is only a special case. The concrete contracts of `exp`, stated against `Real.exp`, are in
`AssumedOps.Bound` of experiments/assumed-ops-bound (mathlib); here a contract is any relation,
and the theorems hold for all of them.

* `AProgram.checked`: the library's check (`Evidentc.Ir.F32Program.checked`) of the program in
  which each call `y = op(x)` stands for the declaration `y = sqrt(x)`, a unary operation of a
  variable (the same rules on names, scope and reads), and every call has as many arguments as
  its operation's arity, which is 1.
* H1, conservative extension: `AProgram.ofCore` reads a library program as one without calls;
  its check is the library's (`checked_ofCore`) and its permitted results are exactly the
  library's value (`permits_ofCore`), for every contract.
* `permits_mono`: a contract that permits less permits fewer results of every program.

This module depends on Lean core, evident-std and evidentc only.
-/

namespace AssumedOps

open Evidentc Evidentc.Ir

/-- An operation whose result is assumed to lie within a stated bound of a mathematical
reference: its name, its arity, the name of its reference, its domain in words (outside it a
contract permits every result), and its printed forms in Rust (a method of `f32`) and WGSL (a
built-in function). -/
structure AssumedOp where
  name : String
  arity : Nat
  reference : String
  domain : String
  rustMethod : String
  wgslFn : String
  deriving Repr, DecidableEq

/-- The exponential function, the first assumed operation: `Real.exp` of mathlib is its
reference, `x.exp()` its Rust form and `exp(x)` its WGSL form. -/
def expOp : AssumedOp where
  name := "exp"
  arity := 1
  reference := "Real.exp"
  domain := "finite x with |x| ≤ 87"
  rustMethod := "exp"
  wgslFn := "exp"

/-- A declaration: an `f32` expression of the library (`core`), or a call of an assumed
operation on variables (`call`). -/
inductive Decl where
  | core (name : String) (e : FExpr)
  | call (name : String) (op : AssumedOp) (args : List String)
  deriving Repr, DecidableEq

/-- A program of the `f32` IR with calls of assumed operations: the library's
`F32Program` with each declaration a `Decl`. -/
structure AProgram where
  params : List (String × Ty)
  body : List Stmt
  decls : List Decl
  result : FExpr
  deriving Repr, DecidableEq

/-! ## Check -/

/-- What the library's check reads for a declaration: the expression of a core declaration,
and for a call `y = op(x)` the declaration `y = sqrt(x)`, a unary operation of the variable
`x`, so that the names, the scope and the reads of a call are checked as those of `sqrt`. A
call with another number of arguments stands for the literal `0.0`, and is refused by
`Decl.arityOk`. -/
def Decl.shape : Decl → String × FExpr
  | .core n e => (n, e)
  | .call n _ [x] => (n, .sqrt (.var x))
  | .call n _ _ => (n, .lit 0 1)

/-- A call has as many arguments as its operation's arity, which is `1`: this experiment
admits unary assumed operations only. -/
def Decl.arityOk : Decl → Bool
  | .core _ _ => true
  | .call _ op args => op.arity == 1 && args.length == 1

/-- The library program that the check reads (`Decl.shape`). -/
def AProgram.shape (p : AProgram) : F32Program :=
  ⟨p.params, p.body, p.decls.map Decl.shape, p.result⟩

/-- The library's check of `shape`, and every call unary (`Decl.arityOk`). -/
def AProgram.checked (p : AProgram) : Bool :=
  p.shape.checked && p.decls.all Decl.arityOk

/-- A library program as a program without calls. -/
def AProgram.ofCore (q : F32Program) : AProgram :=
  ⟨q.params, q.body, q.decls.map fun (n, e) => .core n e, q.result⟩

theorem AProgram.shape_ofCore (q : F32Program) : (AProgram.ofCore q).shape = q := by
  simp only [AProgram.shape, AProgram.ofCore, List.map_map]
  have : (Decl.shape ∘ fun (d : String × FExpr) => Decl.core d.1 d.2) = id := by
    funext d; rfl
  rw [this, List.map_id]

/-- **H1, the check.** A program without calls passes the check exactly when the library
program does. -/
theorem AProgram.checked_ofCore (q : F32Program) : (AProgram.ofCore q).checked = q.checked := by
  rw [AProgram.checked, AProgram.shape_ofCore]
  simp only [AProgram.ofCore, List.all_map]
  have : (Decl.arityOk ∘ fun (d : String × FExpr) => Decl.core d.1 d.2) = fun _ => true := by
    funext d; rfl
  rw [this]
  simp

theorem AProgram.checked_shape {p : AProgram} (h : p.checked = true) : p.shape.checked = true := by
  simp only [AProgram.checked, Bool.and_eq_true] at h
  exact h.1

theorem AProgram.checked_body {p : AProgram} (h : p.checked = true) : stmtsChecked p.body = true :=
  F32Program.checked_body (AProgram.checked_shape h)

theorem AProgram.checked_result {p : AProgram} (h : p.checked = true) : p.result.checked = true :=
  F32Program.checked_result (AProgram.checked_shape h)

/-- The expression of every core declaration of a checked program is checked. -/
theorem AProgram.checked_core {p : AProgram} (h : p.checked = true) :
    ∀ n e, Decl.core n e ∈ p.decls → e.checked = true := fun n e hd =>
  F32Program.checked_decls (AProgram.checked_shape h) (n, e)
    (List.mem_map.2 ⟨.core n e, hd, rfl⟩)

/-! ## Contracts and the relational semantics -/

/-- A contract: for each assumed operation, the results it permits on given arguments. -/
structure Contract (F : Type) where
  allowed : AssumedOp → List F → F → Prop

/-- `B` permits at most what `C` permits. -/
def Contract.Sub {F : Type} (B C : Contract F) : Prop :=
  ∀ op xs y, B.allowed op xs y → C.allowed op xs y

section Semantics

variable {F : Type} (ops : Binary32Ops F) (C : Contract F)

/-- The declarations run from `fenv` to `out`: a core declaration binds the value of its
expression (`FExpr.evalWith ops`), a call binds some result that `C` permits on the values of
its arguments, chosen at that call. -/
inductive ExecDecls (env : Env) : List Decl → List (String × F) → List (String × F) → Prop
  | nil (fenv : List (String × F)) : ExecDecls env [] fenv fenv
  | core {n : String} {e : FExpr} {ds : List Decl} {fenv out : List (String × F)} {v : F} :
      e.evalWith ops env fenv = some v → ExecDecls env ds ((n, v) :: fenv) out →
      ExecDecls env (.core n e :: ds) fenv out
  | call {n : String} {op : AssumedOp} {args : List String} {ds : List Decl}
      {fenv out : List (String × F)} {xs : List F} {y : F} :
      args.mapM (fenv.lookup ·) = some xs → C.allowed op xs y →
      ExecDecls env ds ((n, y) :: fenv) out → ExecDecls env (.call n op args :: ds) fenv out

/-- `z` is a result that the program permits on `args` over `ops` under the contract `C`: the
parameter names are distinct, the arguments bind them, the `u32` statements run, the
declarations run (`ExecDecls`), and the result has the value `z`. -/
def AProgram.Permits (p : AProgram) (args : List (BitVec 32 ⊕ F)) (z : F) : Prop :=
  (p.params.map (·.1)).Nodup ∧ ∃ env fenv env' fenv',
    bindParams p.params args = some (env, fenv) ∧ execStmts env p.body = some env' ∧
    ExecDecls ops C env' p.decls fenv fenv' ∧ p.result.evalWith ops env' fenv' = some z

end Semantics

section Lemmas

variable {F : Type} (ops : Binary32Ops F)

/-- Core declarations run as the library's `execFDecls`. -/
theorem execDecls_core (C : Contract F) (env : Env) :
    ∀ (ds : List (String × FExpr)) (fenv out : List (String × F)),
      ExecDecls ops C env (ds.map fun (n, e) => .core n e) fenv out ↔
        execFDecls ops env ds fenv = some out
  | [], fenv, out => by
    simp only [List.map_nil, execFDecls, Option.some.injEq]
    constructor
    · intro h; cases h; rfl
    · intro h; subst h; exact .nil _
  | (n, e) :: ds, fenv, out => by
    simp only [List.map_cons, execFDecls]
    constructor
    · intro h
      cases h with
      | core he hds =>
        rw [he]
        exact (execDecls_core C env ds _ out).1 hds
    · intro h
      cases he : e.evalWith ops env fenv with
      | none => rw [he] at h; cases h
      | some v =>
        rw [he] at h
        exact .core he ((execDecls_core C env ds _ out).2 h)

/-- **H1, the semantics.** For every contract, the results that a program without calls
permits are exactly the library program's value: none if it has none. -/
theorem permits_ofCore (C : Contract F) (q : F32Program) (args : List (BitVec 32 ⊕ F)) (z : F) :
    (AProgram.ofCore q).Permits ops C args z ↔ q.evalWith ops args = some z := by
  simp only [AProgram.Permits, AProgram.ofCore, F32Program.evalWith, execDecls_core]
  constructor
  · rintro ⟨hn, env, fenv, env', fenv', hb, hs, hd, hr⟩
    rw [if_pos hn]
    simp [hb, hs, hd, hr]
  · intro h
    split at h
    · next hn =>
      refine ⟨hn, ?_⟩
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
      obtain ⟨env, fenv, hb, env', hs, fenv', hd, hr⟩ := h
      exact ⟨env, fenv, env', fenv', hb, hs, hd, hr⟩
    · cases h

/-- A contract that permits less runs the declarations to fewer environments. -/
theorem ExecDecls.mono {B C : Contract F} (hBC : B.Sub C) {env : Env} :
    ∀ {ds : List Decl} {fenv out : List (String × F)},
      ExecDecls ops B env ds fenv out → ExecDecls ops C env ds fenv out
  | _, _, _, .nil _ => .nil _
  | _, _, _, .core he h => .core he (ExecDecls.mono hBC h)
  | _, _, _, .call ha hy h => .call ha (hBC _ _ _ hy) (ExecDecls.mono hBC h)

/-- **Monotonicity.** A contract that permits less permits fewer results of every program. -/
theorem permits_mono {B C : Contract F} (hBC : B.Sub C) (p : AProgram)
    (args : List (BitVec 32 ⊕ F)) (z : F) : p.Permits ops B args z → p.Permits ops C args z := by
  rintro ⟨hn, env, fenv, env', fenv', hb, hs, hd, hr⟩
  exact ⟨hn, env, fenv, env', fenv', hb, hs, hd.mono ops hBC, hr⟩

/-- The declarations run alike on `u32` environments with the same names and values. -/
theorem ExecDecls.vals {C : Contract F} {r e : Env} (h : r.vals = e.vals) :
    ∀ {ds : List Decl} {fenv out : List (String × F)},
      ExecDecls ops C r ds fenv out → ExecDecls ops C e ds fenv out
  | _, _, _, .nil _ => .nil _
  | _, _, _, .core (e := x) he hds =>
    .core (by rw [← FExpr.evalWith_vals ops h]; exact he) (ExecDecls.vals h hds)
  | _, _, _, .call ha hy hds => .call ha hy (ExecDecls.vals h hds)

end Lemmas

end AssumedOps
