import Evidentc.Frontend.Translate
import Evidentc.Transform.Refusal
import Lean.Elab.Command

/-!
# B: a direct walker from `Lean.Expr` to `Ir.Program`

`b_frontend M from spec` reads the Lean definition at the head of `spec` (a constant, possibly
applied to type and instance arguments) and adds the program `M : Evidentc.Ir.Program`, with no
term language in between, and the theorem

```
theorem M.eval_eq : ∀ (x₁ … xₖ : BitVec 32), M.eval [x₁, …, xₖ] = some (spec x₁ … xₖ)
theorem M.eval_eq : ∀ (x₁ … xₖ : UInt32), M.eval [x₁.toBitVec, …] = some (spec x₁ … xₖ).toBitVec
```

(the second template for the carrier `UInt32`). The proof is `rfl`, checked by the kernel, so
the walker is not trusted for the value, except at a conditional `if a < b then t else f`: the
IR's `select .lt` evaluates to `selectLt`, and the proof carries `selectLt_eq` up the term by
congruence. With
`reassociating`, the result `(x ∘ y) ∘ z` is first rewritten to `x ∘ (y ∘ z)`, and the proof is
the law `Std.Associative.assoc` for the witness found for that exact operation `∘`.

An operation is accepted only if it is **identical as an `Expr`** (layer L1) to the standard one,
which is the body of a reference definition below, elaborated by Lean (`Ref`), with the operands
put in. An instance argument of the specialization must be written (named or positional): one
that elaboration filled with a metavariable was not written (layer L4, read from the elaborated
term before its metavariables are instantiated). Refusals are errors
`b_frontend [<Refusal.Kind>]: …`; when one is raised, nothing is left in the environment.
-/

namespace LeanNativeFrontend.B

open Lean Meta Elab Command Evidentc
open Evidentc.Transform (Refusal.Kind)

/-! ## The standard operations, as Lean elaborates them -/

namespace Ref
def xor (x y : BitVec 32) : BitVec 32 := x ^^^ y
def and (x y : BitVec 32) : BitVec 32 := x &&& y
def or (x y : BitVec 32) : BitVec 32 := x ||| y
def not (x : BitVec 32) : BitVec 32 := ~~~x
def add (x y : BitVec 32) : BitVec 32 := x + y
def sub (x y : BitVec 32) : BitVec 32 := x - y
def mul (x y : BitVec 32) : BitVec 32 := x * y
def div (x y : BitVec 32) : BitVec 32 := x / y
def rem (x y : BitVec 32) : BitVec 32 := x % y
def shlBy (x y : BitVec 32) : BitVec 32 := x <<< y
def shrBy (x y : BitVec 32) : BitVec 32 := x >>> y
def ltSelect (x y t f : BitVec 32) : BitVec 32 := if x < y then t else f
def eqSelect (x y t f : BitVec 32) : BitVec 32 := if x = y then t else f
def addU (x y : UInt32) : UInt32 := x + y
end Ref

/-- What the IR's `select .lt x y t f` evaluates to. -/
def selectLt (x y t f : BitVec 32) : BitVec 32 := if Ir.CmpOp.lt.apply x y then t else f

theorem selectLt_eq (x y t f : BitVec 32) : selectLt x y t f = if x < y then t else f := by
  simp [selectLt, Ir.CmpOp.apply, BitVec.ult_iff_lt]

/-- What the IR's `select .eq x y t f` evaluates to. -/
def selectEq (x y t f : BitVec 32) : BitVec 32 := if Ir.CmpOp.eq.apply x y then t else f

theorem selectEq_eq (x y t f : BitVec 32) : selectEq x y t f = if x = y then t else f := by
  simp [selectEq, Ir.CmpOp.apply]

/-- A row of the table: the reference definition and the IR constructor of the operation, with
its leading arguments; for an operation whose IR evaluation is not `rfl`-equal to the reference,
the definition it evaluates to and the theorem relating the two (`bridge`). -/
structure Op where
  ref : Name
  ir : Name
  irArgs : Array Expr := #[]
  bridge : Option (Name × Name) := none

def table : List Op :=
  [⟨``Ref.xor, ``Ir.Expr.xor, #[], none⟩, ⟨``Ref.and, ``Ir.Expr.and, #[], none⟩,
   ⟨``Ref.or, ``Ir.Expr.or, #[], none⟩, ⟨``Ref.not, ``Ir.Expr.not, #[], none⟩,
   ⟨``Ref.add, ``Ir.Expr.add, #[], none⟩, ⟨``Ref.sub, ``Ir.Expr.sub, #[], none⟩,
   ⟨``Ref.mul, ``Ir.Expr.mul, #[], none⟩, ⟨``Ref.div, ``Ir.Expr.div, #[], none⟩,
   ⟨``Ref.rem, ``Ir.Expr.rem, #[], none⟩, ⟨``Ref.shlBy, ``Ir.Expr.shlBy, #[], none⟩,
   ⟨``Ref.shrBy, ``Ir.Expr.shrBy, #[], none⟩,
   ⟨``Ref.ltSelect, ``Ir.Expr.select, #[mkConst ``Ir.CmpOp.lt], some (``selectLt, ``selectLt_eq)⟩,
   ⟨``Ref.eqSelect, ``Ir.Expr.select, #[mkConst ``Ir.CmpOp.eq], some (``selectEq, ``selectEq_eq)⟩]

/-! ## Refusals -/

def kindName : Refusal.Kind → String
  | .capability => "capability" | .precondition => "precondition"
  | .evidence => "evidence" | .internal => "internal"

def refuse {α : Type} (k : Refusal.Kind) (msg : MessageData) : MetaM α :=
  throwError m!"b_frontend [{kindName k}]: {msg}"

def showRef (e : Expr) : MetaM MessageData := do
  return m!"{← withOptions (pp.explicit.set · true) (ppExpr e)}"

def bv32 : Expr := mkApp (mkConst ``BitVec) (mkNatLit 32)

/-- A carrier: its type, its operations, how a value is read as the IR's `BitVec 32`, and
whether literals are read. -/
structure Carrier where
  ty : Expr
  rows : List Op
  toBv : Expr → Expr
  lits : Bool

def bv32C : Carrier := ⟨bv32, table, id, true⟩
def u32C : Carrier := ⟨mkConst ``UInt32, [⟨``Ref.addU, ``Ir.Expr.add, #[], none⟩], mkApp (mkConst ``UInt32.toBitVec), false⟩

def Carrier.isOf (c : Carrier) (t : Expr) : MetaM Bool := withNewMCtxDepth (isDefEq t c.ty)

/-- `h₁.trans h₂`, where `none` is `rfl`. -/
def trans? : Option Expr → Option Expr → MetaM (Option Expr)
  | some h₁, some h₂ => some <$> mkEqTrans h₁ h₂
  | h₁, h₂ => pure (h₁ <|> h₂)

/-- `f d₁ … dₖ = f o₁ … oₖ` from proofs of `dᵢ = oᵢ` (`none` is `rfl`), or `none`. -/
def congrN (f : Expr) (hs : Array (Option Expr)) (os : Array Expr) : MetaM (Option Expr) := do
  if hs.all (·.isNone) then return none
  let mut h ← mkEqRefl f
  for (p, o) in hs.zip os do h ← mkCongr h (← p.getDM (mkEqRefl o))
  return h

/-! ## The walker -/

/-- The subterm of `e` at the first place where `x` occurs in `pat`, walking both in step. -/
partial def at? (pat x e : Expr) : Option Expr :=
  if pat == x then some e else match pat, e with
    | .app f a, .app g b => at? f x g <|> at? a x b
    | _, _ => none

/-- The operands of `e` for the row `op` (`none` if the head differs), and whether `e` is the
standard operation itself: the reference with the operands put in, identical as an `Expr`. -/
def Op.match? (op : Op) (e : Expr) : MetaM (Option (Array Expr × Bool)) := do
  let some v := (← getConstInfo op.ref).value? | return none
  lambdaTelescope v fun xs body => do
    unless body.getAppFn == e.getAppFn && body.getAppNumArgs == e.getAppNumArgs do return none
    let some ops := xs.mapM (at? body · e) | return none
    return some (ops, body.replaceFVars xs ops == e)

/-- The IR expression of `e`, with `vars` the variables in scope and their names; the term `d`
that its evaluation reduces to; and a proof of `d = e`, or `none` when `d` is `e`. -/
partial def walk (fn : Name) (c : Carrier) (vars : Array (Expr × String)) (e : Expr) :
    MetaM (Expr × Expr × Option Expr) := do
  let e := e.consumeMData
  let ty ← inferType e
  unless ← c.isOf ty do
    refuse .precondition m!"in {fn}, the term{indentExpr e}\nhas type{indentExpr ty}\nnot {c.ty}"
  if e.isFVar then
    let some i := vars.findIdx? (·.1 == e)
      | refuse .precondition m!"in {fn}, the variable {e} is not in scope"
    return (mkApp (mkConst ``Ir.Expr.var) (mkStrLit vars[i]!.2), e, none)
  if c.lits && !e.hasFVar && (e.isAppOfArity ``OfNat.ofNat 3 || e.isAppOfArity ``BitVec.ofNat 2 ||
      e.isAppOfArity ``NatCast.natCast 3 || e.isAppOfArity ``Nat.cast 3) then
    return (mkApp (mkConst ``Ir.Expr.lit) e, e, none)
  let found ← c.rows.filterMapM fun op => return (← op.match? e).map (op, ·)
  match found.filter (·.2.2) with
  | [(op, ops, _)] =>
    let subs ← ops.mapM (walk fn c vars)
    let ir := mkAppN (mkConst op.ir) (op.irArgs ++ subs.map (·.1))
    let some v := (← getConstInfo op.ref).value? | refuse .internal m!"{op.ref} has no value"
    let (f, last) := match op.bridge with
      | some (d, br) => (mkConst d, some (mkAppN (mkConst br) ops))
      | none => (v, none)
    let ds := subs.map (·.2.1)
    return (ir, f.beta ds, ← trans? (← congrN f (subs.map (·.2.2)) ops) last)
  | [] =>
    if let (op, _) :: _ := found then
      refuse .capability m!"in {fn}, the operation{indentD (← showRef e)}\nis not the standard \
        operation {op.ref} (its type or instance arguments differ)"
    refuse .capability m!"in {fn}, unsupported term{indentD (← showRef e)}"
  | many => refuse .internal m!"in {fn}, the rows {many.map fun (o, _) => (o.ref, o.ir)} all match{indentD (← showRef e)}"

/-- The statements and the result of a body, the term its evaluation reduces to, and a proof
that this term is the body (`none` for `rfl`). -/
partial def walkBody (fn : Name) (c : Carrier) (vars : Array (Expr × String)) (e : Expr) :
    MetaM (Array Expr × Expr × Expr × Option Expr) := do
  match e.consumeMData with
  | .letE x ty v b _ =>
    unless ← c.isOf ty do
      refuse .precondition m!"in {fn}, the let {x} has type{indentExpr ty}\nnot {c.ty}"
    let s := x.eraseMacroScopes.toString
    if vars.any (·.2 == s) then refuse .precondition (Frontend.boundTwiceMessage s)
    let (iv, dv, pv) ← walk fn c vars v
    withLocalDeclD x ty fun fv => do
      let rest := b.instantiate1 fv
      let (ss, r, dr, pr) ← walkBody fn c (vars.push (fv, s)) rest
      let pf ← if pv.isNone && pr.isNone then pure none else some <$> (mkAppM ``let_congr
        #[← pv.getDM (mkEqRefl v), ← mkLambdaFVars #[fv] (← pr.getDM (mkEqRefl rest))])
      return (#[mkApp2 (mkConst ``Ir.Stmt.decl) (mkStrLit s) iv] ++ ss, r,
        .letE x ty dv (dr.abstract #[fv]) false, pf)
  | e => return (#[], ← walk fn c vars e)

/-! ## The law step -/

/-- `x ∘ (y ∘ z)` for `e = (x ∘ y) ∘ z`, and a proof `x ∘ (y ∘ z) = e` by the `Std.Associative`
witness found for the exact operation `∘` (its head, types and instance). -/
def reassociate (fn : Name) (e : Expr) : MetaM (Expr × Expr) := do
  let split (e : Expr) : Option (Expr × Expr × Expr) :=
    if e.getAppNumArgs ≥ 2 then some (e.appFn!.appFn!, e.appFn!.appArg!, e.appArg!) else none
  let some (op, l, z) := split e.consumeMData
    | refuse .precondition m!"in {fn}, reassociating: the result is not (x ∘ y) ∘ z{indentExpr e}"
  let some (op', x, y) := split l.consumeMData
    | refuse .precondition m!"in {fn}, reassociating: the result is not (x ∘ y) ∘ z{indentExpr e}"
  unless op' == op do
    refuse .precondition m!"in {fn}, reassociating: two different operations{indentExpr e}"
  let some w ← synthInstance? (← mkAppM ``Std.Associative #[op])
    | refuse .evidence m!"in {fn}, no Std.Associative witness for the operation{indentD (← showRef op)}"
  logInfo m!"b_frontend: {fn}: reassociated with the witness {← showRef w}"
  let assoc ← mkAppOptM ``Std.Associative.assoc #[none, op, w, x, y, z]
  return (mkApp2 op x (mkApp2 op y z), ← mkEqSymm assoc)

/-! ## The command -/

syntax (name := bFrontend) "b_frontend " ident " from " term (" reassociating")? : command

@[command_elab bFrontend]
def elabBFrontend : CommandElab := fun stx => do
  let name := (← getCurrNamespace) ++ stx[1].getId
  liftTermElabM do
    let raw ← Term.elabTerm stx[3] none
    Term.synthesizeSyntheticMVarsNoPostponing
    let spec ← instantiateMVars raw
    if spec.hasMVar || spec.hasFVar then
      refuse .precondition m!"the specification{indentExpr spec}\nis not closed"
    let .const f us := spec.getAppFn
      | refuse .capability m!"the specification{indentExpr spec}\nis not a constant applied"
    -- L4: an instance argument that elaboration filled (a metavariable) was not written.
    let info ← getFunInfo spec.getAppFn
    for i in [0:spec.getAppNumArgs] do
      if info.paramInfo[i]?.any (·.isInstImplicit) && (raw.getArg! i).consumeMData.isMVar then
        refuse .precondition m!"the instance argument {i} of {f}, {spec.getArg! i}, is not written"
    let ci ← getConstInfo f
    let some val := ci.value? (allowOpaque := false)
      | refuse .capability m!"{f} is not a definition with a value (opaque or partial)"
    let val := (val.instantiateLevelParams ci.levelParams us).beta spec.getAppArgs
    lambdaTelescope val fun xs body => do
      let (src, law?) ← if stx[4].isNone then pure (body, none) else do
        let (b', p) ← reassociate f body
        pure (b', some p)
      let some c ← [bv32C, u32C].findM? (·.isOf (← inferType body))
        | refuse .precondition m!"the value of {f} is not written with its parameters, or its result is not BitVec 32 or UInt32"
      let mut vars := #[]
      for x in xs do
        let xName := (← x.fvarId!.getUserName).eraseMacroScopes.toString
        unless ← c.isOf (← inferType x) do
          refuse .precondition m!"the parameter {xName} of {f} has type{indentExpr (← inferType x)}\nnot {c.ty}"
        if vars.any (·.2 == xName) then refuse .precondition Frontend.duplicateParamMessage
        vars := vars.push (x, xName)
      let (ss, r, _, pf) ← walkBody f c vars src
      let prog := mkApp3 (mkConst ``Ir.Program.mk)
        (← mkListLit (mkConst ``String) (vars.map (mkStrLit ·.2)).toList)
        (← mkListLit (mkConst ``Ir.Stmt) ss.toList) r
      -- The statement: the template `∀ xs, M.eval [toBv xs] = some (toBv (spec xs))`, one per
      -- carrier (`toBv` is the identity on `BitVec 32`, `UInt32.toBitVec` on `UInt32`).
      let some_ (v : Expr) := mkApp2 (mkConst ``Option.some [0]) bv32 (c.toBv v)
      let lhs := mkApp2 (mkConst ``Ir.Program.eval) (mkConst name) (← mkListLit bv32 (xs.map c.toBv).toList)
      let type ← mkForallFVars xs (← mkEq lhs (some_ (mkAppN spec xs)))
      let cert ← match ← trans? pf law? with
        | none => mkEqRefl (some_ body)
        | some p => mkCongrArg (.lam `z c.ty (some_ (.bvar 0)) .default) p
      let value ← mkLambdaFVars xs cert
      let env ← getEnv
      -- Checked synchronously: with `Elab.async` (on in `lean` and `lake build`), a kernel error
      -- would be reported later, after the rejected theorem was added, and this rollback skipped.
      try withOptions (Elab.async.set · false) do
        addAndCompile <| .defnDecl {
          name, levelParams := [], type := mkConst ``Ir.Program, value := prog
          hints := .regular 0, safety := .safe }
        addDecl <| .thmDecl { name := name ++ `eval_eq, levelParams := [], type, value }
      catch ex =>
        setEnv env
        throw ex

end LeanNativeFrontend.B
