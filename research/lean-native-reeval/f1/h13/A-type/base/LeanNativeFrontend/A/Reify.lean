import LeanNativeFrontend.A.Translate
import Evidentc.Transform.Refusal
import Lean.Elab.Command

/-!
# A: reading a model, with instance tags and a law step

`a_frontend M from spec [reassociating]` elaborates `spec` (a constant, possibly applied to type
and instance arguments) and adds `M : A.Model` and the theorem of the fixed template

```
theorem M.denote_eq : ∀ (x₁ … xₖ : BitVec 32), M.denote [x₁, …, xₖ] = spec x₁ … xₖ
```

with the proof `rfl`, as `model_frontend` does: the kernel checks the value of every node.

* **Operations.** A node becomes a constructor only if it is the body of a reference below
  (`rAdd` …) with its parameters replaced by operands: the head, its universe levels, its type
  arguments and its instance argument are compared by `Expr` identity (L1). The reference fixes
  the constructor and the instance tag. No match is refused (`capability`), naming the operation
  with every argument; two matches are refused (`internal`), naming both references.
* **Instance arguments of the specification.** Each must be equal (`Expr`) to a term that
  elaboration recorded in the info tree of the command, is not a metavariable, and has not
  counted for an earlier argument. The recorded term is **not** tied to the argument's syntax: a
  term written anywhere in the command (a type ascription, a subterm of another argument)
  counts, so a synthesized instance equal to it is accepted as written (`Models.lean`, t1, t2,
  t7). This is provenance (L4), read by this meta code, not checked by the kernel. Positional
  `@f inst` and named `(inst := …)` are treated alike.
* **Law step.** With `reassociating`, a result `(x + y) + z` on the reference `+` becomes
  `addAssoc`, with the `Std.Associative` witness that instance synthesis finds for that exact
  operation; without a witness it is refused (`evidence`).

On a kernel error the environment is restored (`addModel`), so a refusal or an error leaves no
declaration.
-/

namespace LeanNativeFrontend.A

/-! ## References: the standard notation, elaborated here, outside any section -/

def rXor (x y : BitVec 32) := x ^^^ y
def rAnd (x y : BitVec 32) := x &&& y
def rOr (x y : BitVec 32) := x ||| y
def rNot (x : BitVec 32) := ~~~x
def rAdd (x y : BitVec 32) := x + y
def rSub (x y : BitVec 32) := x - y
def rMul (x y : BitVec 32) := x * y
def rDiv (x y : BitVec 32) := x / y
def rRem (x y : BitVec 32) := x % y
def rShl (x : BitVec 32) (k : Nat) := x <<< k
def rShr (x : BitVec 32) (k : Nat) := x >>> k
def rRotl (x : BitVec 32) (k : Nat) := x.rotateLeft k
def rShlBy (x y : BitVec 32) := x <<< y
def rShrBy (x y : BitVec 32) := x >>> y
def rSelect (x y t f : BitVec 32) := if x < y then t else f
def rAddU (x y : UInt32) := x + y
def rAddI (x y : Int32) := x + y

namespace Reify

open Lean Meta Elab Command
open Evidentc.Transform (Refusal.Kind)

/-- A reference, the constructor it becomes, and its instance tag (if the constructor has one). -/
abbrev Ref := Name × Name × Option Name

def refs : List Ref :=
  [(``rXor, ``Exp.xor, ``Inst.std), (``rAnd, ``Exp.and, ``Inst.std), (``rOr, ``Exp.or, ``Inst.std),
   (``rNot, ``Exp.not, none), (``rAdd, ``Exp.add, ``Inst.std), (``rSub, ``Exp.sub, ``Inst.std),
   (``rMul, ``Exp.mul, ``Inst.std), (``rDiv, ``Exp.div, ``Inst.std), (``rRem, ``Exp.rem, ``Inst.std),
   (``rShl, ``Exp.shl, none), (``rShr, ``Exp.shr, none), (``rRotl, ``Exp.rotl, none),
   (``rShlBy, ``Exp.shlBy, none), (``rShrBy, ``Exp.shrBy, none), (``rSelect, ``Exp.select, none),
   (``rAddU, ``Exp.add, ``Inst.u32), (``rAddI, ``Exp.add, ``Inst.i32)]

def kindName : Refusal.Kind → String
  | .capability => "capability" | .precondition => "precondition"
  | .evidence => "evidence" | .internal => "internal"

def refuse {α : Type} (k : Refusal.Kind) (msg : MessageData) : MetaM α :=
  throwError m!"a_frontend [{kindName k}]: {msg}"

def showRef (e : Expr) : MetaM MessageData := do
  return m!"{← withOptions (pp.explicit.set · true) (ppExpr e)}"

def bv32 : Expr := mkApp (mkConst ``BitVec) (mkNatLit 32)

def isType (t c : Expr) : MetaM Bool := withNewMCtxDepth (isDefEq t c)

/-- `e` is `p` with each parameter `xs[i]` replaced by a term `σ[i]`; everything else is compared
by `Expr` identity (L1). -/
partial def matchRef (xs : Array Expr) (p e : Expr) (σ : Array (Option Expr)) :
    Option (Array (Option Expr)) :=
  match xs.findIdx? (· == p) with
  | some i => match σ[i]! with
    | none => some (σ.set! i (some e))
    | some e' => if e' == e then some σ else none
  | none => match p, e.consumeMData with
    | .app pf pa, .app ef ea => (matchRef xs pf ef σ).bind (matchRef xs pa ea ·)
    | p, e => if p == e then some σ else none

/-- The references whose body `e` is, each with its operands and their types. -/
def matching (table : List Ref) (e : Expr) : MetaM (List (Ref × Array (Expr × Expr))) :=
  table.filterMapM fun r => do
    let some v := (← getConstInfo r.1).value? | return none
    lambdaTelescope v fun xs body => do
      let some σ := matchRef xs body e (Array.replicate xs.size none) | return none
      return some (r, ← (σ.zip xs).mapM fun (o, x) => return (o.getD default, ← inferType x))

def closedNat (fn : Name) (k : Expr) : MetaM Expr := do
  let k ← instantiateMVars k
  if !k.hasFVar then if let some v ← (evalNat k).run then return mkNatLit v
  refuse .precondition m!"in {fn}, the amount{indentExpr k}\nis not a closed natural number"

/-- The term `Exp n` of `e`, with `vars` the variables in scope (index `0` first). -/
partial def reifyExp (table : List Ref) (fn : Name) (vars : List Expr) (e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  let n := mkNatLit vars.length
  let ty ← inferType e
  let isBv ← isType ty bv32
  unless isBv || (← isType ty (mkConst ``UInt32)) || (← isType ty (mkConst ``Int32)) do
    refuse .precondition m!"in {fn}, the term{indentExpr e}\nhas type{indentExpr ty}\nnot BitVec 32 or UInt32"
  if e.isFVar then
    let some i := vars.idxOf? e | refuse .precondition m!"in {fn}, the variable {e} is not in scope"
    let lt := mkApp4 (mkConst ``LT.lt [0]) (mkConst ``Nat) (mkConst ``instLTNat) (mkNatLit i) n
    return mkApp3 (mkConst ``Exp.var) n (mkNatLit i) (← mkDecideProof lt)
  if isBv && !e.hasFVar && (e.isAppOfArity ``OfNat.ofNat 3 || e.isAppOfArity ``BitVec.ofNat 2 ||
      e.isAppOfArity ``NatCast.natCast 3 || e.isAppOfArity ``Nat.cast 3) then
    return mkApp2 (mkConst ``Exp.lit) n e
  match ← matching table e with
  | [((_, c, t), ops)] =>
    let args ← ops.mapM fun (o, oTy) =>
      if oTy.isConstOf ``Nat then closedNat fn o else reifyExp table fn vars o
    return mkAppN (mkConst c) (#[n] ++ (t.map mkConst).toArray ++ args)
  | [] => refuse .capability m!"in {fn}, no constructor for{indentD (← showRef e)}"
  | many => refuse .internal m!"in {fn}, the references {many.map (·.1.1)} all match{indentD (← showRef e)}"

/-- The law step: `(x + y) + z` on the reference `+` as `addAssoc`, with the witness found for
that exact operation. -/
def reassoc (table : List Ref) (fn : Name) (vars : List Expr) (e : Expr) : MetaM Expr := do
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
  let [((``rAdd, _, some t), _)] ← matching table l
    | refuse .capability m!"in {fn}, no law-tagged constructor for the operation{indentD (← showRef op)}"
  logInfo m!"a_frontend: {fn}: reassociated with the witness {← showRef w}"
  let re := reifyExp table fn vars
  return mkAppN (mkConst ``Exp.addAssoc) #[mkNatLit vars.length, mkConst t, w, ← re x, ← re y, ← re z]

/-- The term `Body n` of a body: its `let` bindings, then its result. -/
partial def reifyBody (table : List Ref) (fn : Name) (law : Bool) (vars : List Expr) (e : Expr) :
    MetaM Expr := do
  match e.consumeMData with
  | .letE x ty v b _ =>
    unless ← isType ty bv32 do
      refuse .precondition m!"in {fn}, the let {x} has type{indentExpr ty}\nnot BitVec 32"
    let vE ← reifyExp table fn vars v
    withLocalDeclD x ty fun fv => do
      let rest ← reifyBody table fn law (fv :: vars) (b.instantiate1 fv)
      return mkAppN (mkConst ``Body.let_)
        #[mkNatLit vars.length, mkStrLit x.eraseMacroScopes.toString, vE, rest]
  | e =>
    let r ← if law then reassoc table fn vars e else reifyExp table fn vars e
    return mkApp2 (mkConst ``Body.ret) (mkNatLit vars.length) r

/-- L4: the terms that elaboration recorded for the command's syntax, except metavariables. -/
partial def written : InfoTree → Array Expr
  | .context _ t => written t
  | .node i cs => cs.foldl (· ++ written ·) <| match i with
    | .ofTermInfo ti => if ti.expr.isMVar then #[] else #[ti.expr]
    | _ => #[]
  | .hole _ => #[]

/-- Adds the model and its theorem, or nothing. Kernel checking is synchronous here
(`Elab.async` off): otherwise Lean commits a theorem before checking it, and a kernel error
would be logged later, out of reach of this `try`, with both declarations left. -/
def addModel (name : Name) (model type value : Expr) : MetaM Unit := do
  let env ← getEnv
  try
    withOptions (Elab.async.set · false) do
      addAndCompile <| .defnDecl {
        name, levelParams := [], type := mkConst ``Model, value := model
        hints := .regular 0, safety := .safe }
      addDecl <| .thmDecl { name := name ++ `denote_eq, levelParams := [], type, value }
  catch ex =>
    setEnv env
    throw ex

syntax (name := aFrontend) "a_frontend " ident " from " term (" reassociating")? : command

@[command_elab aFrontend]
def elabAFrontend : CommandElab := fun stx => do
  let name := (← getCurrNamespace) ++ stx[1].getId
  liftTermElabM do
    let spec ← Term.elabTerm stx[3] none
    Term.synthesizeSyntheticMVarsNoPostponing
    let spec ← instantiateMVars spec
    if spec.hasMVar || spec.hasFVar then
      refuse .precondition m!"the specification{indentExpr spec}\nis not closed"
    let .const f us := spec.getAppFn
      | refuse .capability m!"the specification{indentExpr spec}\nis not a constant applied"
    -- Each recorded term counts for one argument, from left to right.
    let mut terms ← ((← getInfoTrees).toArray.flatMap written).mapM instantiateMVars
    let info ← getFunInfo spec.getAppFn
    for i in [0:spec.getAppNumArgs] do
      match terms.findIdx? (· == spec.getArg! i) with
      | some j => terms := terms.eraseIdx! j
      | none => if info.paramInfo[i]?.any (·.isInstImplicit) then
        refuse .precondition m!"the instance argument {i} of {f}, {spec.getArg! i}, was not written: \
          elaboration recorded no term for it"
    let ci ← getConstInfo f
    let some val := ci.value? (allowOpaque := false)
      | refuse .capability m!"{f} is not a definition with a value (opaque or partial)"
    let val := (val.instantiateLevelParams ci.levelParams us).beta spec.getAppArgs
    lambdaTelescope val fun xs body => do
      -- The carrier: `BitVec 32`, or `UInt32` (the second template, through `UInt32.toBitVec`).
      let u ← isType (← inferType body) (mkConst ``UInt32)
      let i ← isType (← inferType body) (mkConst ``Int32)
      let carrier := if u then mkConst ``UInt32 else if i then mkConst ``Int32 else bv32
      unless ← isType (← inferType body) carrier do
        refuse .precondition m!"the value of {f} is not written with its parameters, or its result is not BitVec 32 or UInt32"
      let mut names := #[]
      for x in xs do
        let xName := (← x.fvarId!.getUserName).eraseMacroScopes
        unless ← isType (← inferType x) carrier do
          refuse .precondition m!"the parameter {xName} of {f} has type{indentExpr (← inferType x)}\nnot {carrier}"
        names := names.push (mkStrLit xName.toString)
      let bodyE ← reifyBody refs f (!stx[4].isNone) xs.toList body
      let model := mkApp2 (mkConst ``Model.mk) (← mkListLit (mkConst ``String) names.toList) bodyE
      -- The statement: `∀ xs, M.denote [xs] = spec xs`, or for `UInt32`
      -- `∀ xs, M.denote [xs.toBitVec] = (spec xs).toBitVec`.
      let word (e : Expr) := if u then mkApp (mkConst ``UInt32.toBitVec) e
        else if i then mkApp (mkConst ``Int32.toBitVec) e else e
      let lhs := mkApp2 (mkConst ``Model.denote) (mkConst name) (← mkListLit bv32 (xs.toList.map word))
      let rhs := word (mkAppN spec xs)
      let type ← mkForallFVars xs (← mkEq lhs rhs)
      addModel name model type (← mkLambdaFVars xs (← mkEqRefl rhs))

end Reify

end LeanNativeFrontend.A
