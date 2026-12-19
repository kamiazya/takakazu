import Evidentc.Frontend.Translate
import Evidentc.Transform.Refusal
import Lean.Elab.Command

/-!
# The hybrid frontend (C): semantic references, a registry of theorems, a checked boundary

`hybrid_frontend M from spec` reads the Lean definition at the head of `spec` (a constant,
possibly applied to type and instance arguments: a specialization) and adds the model
`M : Evidentc.Frontend.Model` of the existing term language and the theorem

```
theorem M.denote_eq : ∀ (x₁ … xₖ : BitVec 32), M.denote [x₁, …, xₖ] = spec x₁ … xₖ
```

the same statement template as `model_frontend`. Its proof is not `rfl`: it is assembled from
the theorems registered with `@[hybrid_realizes]`, one per operation node, so each operation of
the definition is justified by a theorem whose right-hand side is that exact operation: head
constant, universe levels, type arguments and instance argument, compared by `Expr` identity,
not up to definitional equality. An operation with no registered theorem is refused, naming it,
before anything is added. With `reassociating`, the result `(x ∘ y) ∘ z` is first rewritten to
`x ∘ (y ∘ z)` with the `Std.Associative` witness found for that exact operation `∘`, so the
witness is a constant of the proof.

A registered theorem has the fixed shape (k operands, `C` a constructor of `Exp`):

```
∀ {n} (ρ : List (BitVec 32)) (a₁ … aₖ : Exp n) (x₁ … xₖ : BitVec 32),
  a₁.denote ρ = x₁ → … → aₖ.denote ρ = xₖ → (C a₁ … aₖ).denote ρ = c t₁ … tₘ
```

where each `tⱼ` is one of the `xᵢ` (each exactly once) or a closed term. The registry keeps only
the head constant and the theorem's name; the shape is read again from the theorem's statement
at every use. Registration is global only.

Refusals are errors `hybrid_frontend [<Refusal.Kind>]: …`; when one is raised, nothing is left
in the environment.
-/

namespace LeanNativeFrontend

open Lean Meta Elab Command
open Evidentc.Frontend
open Evidentc.Transform (Refusal.Kind)

/-- The one structural lemma of the certificates: a `let`. -/
theorem let_cert {n : Nat} (s : String) (e : Exp n) (rest : Body (n + 1)) (ρ : List (BitVec 32))
    (v : BitVec 32) (g : BitVec 32 → BitVec 32) (he : e.denote ρ = v)
    (hr : ∀ x, rest.denote (x :: ρ) = g x) : (Body.let_ s e rest).denote ρ = g v := by
  simp [Body.denote, he, hr]

/-! ## Refusals -/

def kindName : Refusal.Kind → String
  | .capability => "capability" | .precondition => "precondition"
  | .evidence => "evidence" | .internal => "internal"

def refuse {α : Type} (k : Refusal.Kind) (msg : MessageData) : MetaM α :=
  throwError m!"hybrid_frontend [{kindName k}]: {msg}"

/-- An operation as a reference: its head with every argument written out. -/
def showRef (e : Expr) : MetaM MessageData := do
  return m!"{← withOptions (pp.explicit.set · true) (ppExpr e)}"

/-! ## The registry -/

structure Entry where
  head : Name
  thm : Name
  deriving Inhabited

initialize realizesExt : SimpleScopedEnvExtension Entry (Array Entry) ←
  registerSimpleScopedEnvExtension { addEntry := Array.push, initial := #[] }

def bv32 : Expr := mkApp (mkConst ``BitVec) (mkNatLit 32)

def isBv32 (t : Expr) : MetaM Bool := withNewMCtxDepth (isDefEq t bv32)

/-- The shape of a registered theorem, read from its statement. -/
structure Shape where
  thm : Name
  /-- The head constant, with its universe levels. -/
  head : Expr
  /-- Each argument of the right-hand side: the index of an operand, or a closed term. -/
  args : Array (Nat ⊕ Expr)
  ctor : Name
  arity : Nat

def shapeOf (thm : Name) : MetaM Shape := do
  let ci ← getConstInfo thm
  let bad (why : MessageData) : MetaM Shape :=
    refuse .internal m!"the theorem {thm} does not have the shape of a realization: {why}"
  unless ci.levelParams.isEmpty && ci.isTheorem do return ← bad "not a theorem without universes"
  forallTelescope ci.type fun xs concl => do
    let k := (xs.size - 2) / 3
    unless xs.size == 3 * k + 2 do return ← bad "wrong number of hypotheses"
    let n := xs[0]!; let ρ := xs[1]!
    let ops := xs[2:2 + k].toArray; let vals := xs[2 + k:2 + 2 * k].toArray
    for i in [0:k] do
      let hTy ← inferType xs[2 + 2 * k + i]!
      let d := mkApp3 (mkConst ``Exp.denote) n ρ ops[i]!
      unless hTy == (← mkEq d vals[i]!) || hTy == (← mkEq d (mkApp (mkConst ``Int32.toBitVec) vals[i]!)) do
        return ← bad m!"hypothesis {i} is not {ops[i]!}.denote ρ = {vals[i]!}"
    let some (_, lhs, rhs) := concl.eq? | return ← bad "the conclusion is not an equation"
    let node := lhs.getArg! 2
    let .const ctor [] := node.getAppFn | return ← bad "the left side is not a constructor"
    unless (← getEnv).isConstructor ctor && ctor.getPrefix == ``Exp &&
        lhs == mkApp3 (mkConst ``Exp.denote) n ρ node &&
        node.getAppArgs == #[n] ++ ops do
      return ← bad "the left side is not (C a₁ … aₖ).denote ρ"
    let rhs := if rhs.isAppOfArity ``Int32.toBitVec 1 then rhs.appArg! else rhs
    let .const _ _ := rhs.getAppFn | return ← bad "the right side is not a constant applied"
    let args := rhs.getAppArgs.map fun t => match vals.idxOf? t with
      | some i => Sum.inl i | none => Sum.inr t
    unless (List.range k).all (fun i => (args.filter fun | .inl j => j == i | .inr _ => false).size == 1) &&
        args.all (fun | .inr t => !t.hasFVar | .inl _ => true) do
      return ← bad "each value must occur once, and every other argument must be closed"
    return { thm, head := rhs.getAppFn, args, ctor, arity := k }

initialize registerBuiltinAttribute {
  name := `hybrid_realizes
  descr := "a theorem realizing a Lean operation by a constructor of Evidentc.Frontend.Exp"
  add := fun decl _ kind => do
    unless kind == .global do
      throwError "hybrid_realizes: {decl}: only a global registration is accepted"
    let s ← (shapeOf decl).run'
    realizesExt.add { head := s.head.constName!, thm := decl } kind }

/-! ## The walker -/

/-- The operands of `e` if it is the operation of `s`, compared by identity. -/
def Shape.match? (s : Shape) (e : Expr) : Option (Array Expr) := Id.run do
  let args := e.getAppArgs
  unless e.getAppFn == s.head && args.size == s.args.size do return none
  let mut ops := Array.replicate s.arity default
  for (a, p) in args.zip s.args do
    match p with
    | .inl i => ops := ops.set! i a
    | .inr t => unless a == t do return none
  return some ops

/-- The term `Exp n` of `e` and a proof of `t.denote ρ = e`, with `vars` the variables in scope. -/
partial def walk (fn : Name) (vars : List Expr) (ρ : Expr) (e : Expr) : MetaM (Expr × Expr) := do
  let e := e.consumeMData
  let n := mkNatLit vars.length
  let ty ← inferType e
  let i ← withNewMCtxDepth (isDefEq ty (mkConst ``Int32))
  let w := if i then mkApp (mkConst ``Int32.toBitVec) e else e
  let byRfl (t : Expr) : MetaM (Expr × Expr) := do
    return (t, ← mkExpectedTypeHint (← mkEqRefl w) (← mkEq (mkApp3 (mkConst ``Exp.denote) n ρ t) w))
  unless i || (← isBv32 ty) do
    refuse .precondition m!"in {fn}, the term{indentExpr e}\nhas type{indentExpr ty}\nnot BitVec 32 or Int32"
  if e.isFVar then
    let some i := vars.idxOf? e | refuse .precondition m!"in {fn}, the variable {e} is not in scope"
    let lt := mkApp4 (mkConst ``LT.lt [0]) (mkConst ``Nat) (mkConst ``instLTNat) (mkNatLit i) n
    return ← byRfl (mkApp3 (mkConst ``Exp.var) n (mkNatLit i) (← mkDecideProof lt))
  if !i && !e.hasFVar && (e.isAppOfArity ``OfNat.ofNat 3 || e.isAppOfArity ``BitVec.ofNat 2 ||
      e.isAppOfArity ``NatCast.natCast 3 || e.isAppOfArity ``Nat.cast 3) then
    return ← byRfl (mkApp2 (mkConst ``Exp.lit) n e)
  let .const c _ := e.getAppFn | refuse .capability m!"in {fn}, unsupported term{indentExpr e}"
  let entries := (realizesExt.getState (← getEnv)).filter (·.head == c)
  let found ← entries.filterMapM fun en => do
    let s ← shapeOf en.thm
    return (s.match? e).map (s, ·)
  match found.toList with
  | [] => refuse .capability m!"in {fn}, no realization is registered for{indentD (← showRef e)}"
  | [(s, ops)] =>
    let subs ← ops.mapM (walk fn vars ρ)
    let ts := subs.map (·.1)
    return (mkAppN (mkConst s.ctor) (#[n] ++ ts),
      mkAppN (mkConst s.thm) (#[n, ρ] ++ ts ++ ops ++ subs.map (·.2)))
  | many =>
    let thms := many.map fun (s, _) => s.thm
    refuse .internal m!"in {fn}, the realizations {thms} all match{indentD (← showRef e)}"

/-- The word of an `Int32` (`Int32.toBitVec`); a `BitVec 32` is its own word. -/
def word (e : Expr) : MetaM Expr := do
  return if ← withNewMCtxDepth (isDefEq (← inferType e) (mkConst ``Int32)) then
    mkApp (mkConst ``Int32.toBitVec) e else e

/-- The term `Body n` of a body and a proof of `b.denote ρ = e`. -/
partial def walkBody (fn : Name) (vars : List Expr) (e : Expr) : MetaM (Expr × Expr) := do
  let n := mkNatLit vars.length
  let ρ ← mkListLit bv32 (← vars.mapM fun x => word x)
  match e.consumeMData with
  | .letE x ty v b _ =>
    unless ← isBv32 ty do
      refuse .precondition m!"in {fn}, the let {x} has type{indentExpr ty}\nnot BitVec 32"
    let (vt, vh) ← walk fn vars ρ v
    withLocalDeclD x ty fun fv => do
      let (rt, rh) ← walkBody fn (fv :: vars) (b.instantiate1 fv)
      let s := mkStrLit x.eraseMacroScopes.toString
      return (mkAppN (mkConst ``Body.let_) #[n, s, vt, rt],
        mkAppN (mkConst ``let_cert) #[n, s, vt, rt, ρ, v, .lam x ty b .default, vh,
          ← mkLambdaFVars #[fv] rh])
  | e =>
    let (t, h) ← walk fn vars ρ e
    return (mkApp2 (mkConst ``Body.ret) n t, h)

/-! ## The law step -/

/-- `x ∘ (y ∘ z)` for `e = (x ∘ y) ∘ z`, with a proof `x ∘ (y ∘ z) = e` by the `Std.Associative`
witness found for the exact operation `∘` (its head, levels, types and instance). -/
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
  logInfo m!"hybrid_frontend: {fn}: reassociated with the witness {← showRef w}"
  let assoc ← mkAppOptM ``Std.Associative.assoc #[none, op, w, x, y, z]
  return (mkApp2 op x (mkApp2 op y z), ← mkEqSymm assoc)

/-! ## The command -/

syntax (name := hybridFrontend) "hybrid_frontend " ident " from " term (" reassociating")? : command

@[command_elab hybridFrontend]
def elabHybridFrontend : CommandElab := fun stx => do
  let name := (← getCurrNamespace) ++ stx[1].getId
  liftTermElabM do
    let spec ← instantiateMVars (← Term.elabTerm stx[3] none)
    Term.synthesizeSyntheticMVarsNoPostponing
    let spec ← instantiateMVars spec
    if spec.hasMVar || spec.hasFVar then
      refuse .precondition m!"the specification{indentExpr spec}\nis not closed"
    let .const f us := spec.getAppFn
      | refuse .capability m!"the specification{indentExpr spec}\nis not a constant applied"
    -- An instance argument of the specialization must be written (`@f … inst …`), not found
    -- by instance synthesis at this command.
    let s := stx[3]
    let written := if s.isOfKind ``Parser.Term.app && s[0].isOfKind ``Parser.Term.explicit
      then s[1].getArgs else #[]
    let info ← getFunInfo spec.getAppFn
    for i in [0:spec.getAppNumArgs] do
      if info.paramInfo[i]?.any (·.isInstImplicit) &&
          written[i]?.all (·.isOfKind ``Parser.Term.hole) then
        refuse .precondition m!"the instance argument {i} of {f}, {spec.getArg! i}, is not written \
          as a positional argument of @{f}"
    let ci ← getConstInfo f
    let some val := ci.value? (allowOpaque := false)
      | refuse .capability m!"{f} is not a definition with a value (opaque or partial)"
    let val := (val.instantiateLevelParams ci.levelParams us).beta spec.getAppArgs
    lambdaTelescope val fun xs body => do
      let (src, law?) ← if stx[4].isNone then pure (body, none) else do
        let (b', p) ← reassociate f body
        pure (b', some p)
      unless ← isBv32 (← inferType body) do
        refuse .precondition m!"the value of {f} is not written with its parameters, or its result is not BitVec 32"
      let mut names := #[]
      for x in xs do
        let xName := (← x.fvarId!.getUserName).eraseMacroScopes
        unless ← isBv32 (← inferType x) do
          refuse .precondition m!"the parameter {xName} of {f} has type{indentExpr (← inferType x)}\nnot BitVec 32"
        names := names.push (mkStrLit xName.toString)
      let (bodyT, cert) ← walkBody f xs.toList src
      let ρ ← mkListLit bv32 xs.toList
      let cert := match law? with
        | none => cert
        | some p => mkApp6 (mkConst ``Eq.trans [1]) bv32
            (mkApp3 (mkConst ``Body.denote) (mkNatLit xs.size) bodyT ρ) src body cert p
      let model := mkApp2 (mkConst ``Model.mk) (← mkListLit (mkConst ``String) names.toList) bodyT
      -- The statement: the fixed template `∀ xs, M.denote [xs] = spec xs`.
      let lhs := mkApp2 (mkConst ``Model.denote) (mkConst name) ρ
      let type ← mkForallFVars xs (mkApp3 (mkConst ``Eq [1]) bv32 lhs (mkAppN spec xs))
      let value ← mkLambdaFVars xs cert
      let env ← getEnv
      try
        addAndCompile <| .defnDecl {
          name, levelParams := [], type := mkConst ``Model, value := model
          hints := .regular 0, safety := .safe }
        addDecl <| .thmDecl { name := name ++ `denote_eq, levelParams := [], type, value }
      catch ex =>
        setEnv env
        throw ex

end LeanNativeFrontend
