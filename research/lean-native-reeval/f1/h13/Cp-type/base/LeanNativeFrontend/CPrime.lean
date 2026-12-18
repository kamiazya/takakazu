import LeanNativeFrontend.Hybrid

/-!
# C′: the hybrid frontend with the instance rule of `PHASE3.md` 4.2

`cprime_frontend M from spec [reassociating]` is `hybrid_frontend` (`Hybrid.lean`, not edited)
with three changes:

- **Which instance arguments count as written (L4).** C's rule reads the surface syntax: an
  instance argument must be a positional argument of `@f …`. C′ reads the record of elaboration
  instead: the term returned by `Term.elabTerm` *before* its metavariables are instantiated. An
  argument of class type that elaboration had to fill (by instance synthesis, a default instance,
  unification or a hole) is a metavariable at its own position in that term. This is B's rule
  (`B/Walk.lean`), extended from instance-implicit binders to every binder of class type. It is
  meta code, never a kernel fact. Whether the written instance is the standard one is decided
  later by the walker (L1, `Shape.match?`), as in C.
- **The record is read only on forms with no known bypass** (review found two; completeness is
  not established). Some forms instantiate metavariables before they return (`haveI`, `letI`),
  so an unwritten instance is no longer a metavariable. The specification, after macro
  expansion, must therefore be `f` or `@f`, possibly applied to positional or named arguments,
  with no macro on the identifier `f`; other forms are refused as not identifiable (`checkForm`;
  read before expansion, a macro on `f` could hide a `haveI`). A class-typed parameter with a
  default value (`optParam`, `autoParam`) is refused: a default is not a metavariable either.
  The gate restricts the form only; whether an argument was written is read from the record (D3).
- **Declarations are added with `Elab.async` off**, inside `tryCatchRuntimeEx`, so that an error
  of `addDecl` is thrown here and the environment is restored (tested with a name clash; for a
  kernel type error this is expected from `Lean/AddDecl.lean`, not tested).

The walker, the registry, the law step and the statement template are C's, reused unchanged.
Refusals raised by them keep C's prefix `hybrid_frontend`; refusals of this command are
`cprime_frontend [<Refusal.Kind>]: …`.
-/

namespace LeanNativeFrontend.CPrime

open Lean Meta Elab Command
open Evidentc.Frontend
open Evidentc.Transform (Refusal.Kind)

def refuse {α : Type} (k : Refusal.Kind) (msg : MessageData) : MetaM α :=
  throwError m!"cprime_frontend [{kindName k}]: {msg}"

/-- The form gate: after macro expansion, `f` or `@f`, possibly applied to positional or named
arguments, where no macro applies to the identifier `f` (`expandMacros` leaves identifiers). -/
def checkForm (f : Name) (s : Syntax) : TermElabM Unit := do
  let s ← liftMacroM (expandMacros s)
  let (fn, args) := if s.isOfKind ``Parser.Term.app then (s[0], s[1].getArgs) else (s, #[])
  let head := if fn.isOfKind ``Parser.Term.explicit then fn[1] else fn
  let resolved ← if head.isIdent then (try resolveGlobalConst head catch _ => pure []) else pure []
  let headMacro := (← liftMacroM (expandMacro? head)).isSome
  unless resolved == [f] && !headMacro && args.all (!·.isOfKind ``Parser.Term.ellipsis) do
    refuse .precondition m!"the form of the specification of {f} cannot be identified: only {f} or \
      @{f}, possibly applied to positional or named arguments, is read"

/-- L4: refuse every argument of class type that elaboration filled, or that has a default value.
`raw` is the elaborated term before instantiation, `spec` the same term after it. -/
def checkWritten (f : Name) (raw spec : Expr) : MetaM Unit := do
  let raw := raw.consumeMData
  unless raw.getAppFn.isConstOf f && raw.getAppNumArgs == spec.getAppNumArgs do
    refuse .precondition m!"the elaborated specification{indentExpr spec}\ndoes not record its \
      arguments at their positions, so the provenance of its instance arguments is unknown"
  forallBoundedTelescope (← inferType spec.getAppFn) spec.getAppNumArgs fun xs _ => do
    for i in [0:xs.size] do
      let ty ← inferType xs[i]!
      if (← isClass? ty.consumeTypeAnnotations).isNone then continue
      if ty.isOptParam || ty.isAutoParam then
        refuse .precondition m!"the instance argument {i} of {f} has a default value, so whether \
          it was written cannot be identified"
      if (raw.getArg! i).consumeMData.isMVar then
        refuse .precondition m!"the instance argument {i} of {f}, {spec.getArg! i}, is not written"

syntax (name := cprimeFrontend) "cprime_frontend " ident " from " term (" reassociating")? : command

@[command_elab cprimeFrontend]
def elabCPrimeFrontend : CommandElab := fun stx => do
  let name := (← getCurrNamespace) ++ stx[1].getId
  liftTermElabM do
    let raw ← Term.elabTerm stx[3] none
    Term.synthesizeSyntheticMVarsNoPostponing
    let spec ← instantiateMVars raw
    let .const f us := spec.getAppFn
      | refuse .capability m!"the specification{indentExpr spec}\nis not a constant applied"
    checkForm f stx[3]
    -- Before the closedness check, so that an instance hole left open is named as such.
    checkWritten f raw spec
    if spec.hasMVar || spec.hasFVar then
      refuse .precondition m!"the specification{indentExpr spec}\nis not closed"
    let ci ← getConstInfo f
    let some val := ci.value? (allowOpaque := false)
      | refuse .capability m!"{f} is not a definition with a value (opaque or partial)"
    let val := (val.instantiateLevelParams ci.levelParams us).beta spec.getAppArgs
    lambdaTelescope val fun xs body => do
      let (src, law?) ← if stx[4].isNone then pure (body, none) else do
        let (b', p) ← reassociate f body
        pure (b', some p)
      let carrier ← inferType body
      unless (← isBv32 carrier) || (← withNewMCtxDepth (isDefEq carrier (mkConst ``Int32))) do
        refuse .precondition m!"the value of {f} is not written with its parameters, or its result is not BitVec 32 or Int32"
      let mut names := #[]
      for x in xs do
        let xName := (← x.fvarId!.getUserName).eraseMacroScopes
        unless ← withNewMCtxDepth (isDefEq (← inferType x) carrier) do
          refuse .precondition m!"the parameter {xName} of {f} has type{indentExpr (← inferType x)}\nnot {carrier}"
        names := names.push (mkStrLit xName.toString)
      let (bodyT, cert) ← walkBody f xs.toList src
      let ρ ← mkListLit bv32 (← xs.toList.mapM fun x => word x)
      let cert := match law? with
        | none => cert
        | some p => mkApp6 (mkConst ``Eq.trans [1]) bv32
            (mkApp3 (mkConst ``Body.denote) (mkNatLit xs.size) bodyT ρ) src body cert p
      let model := mkApp2 (mkConst ``Model.mk) (← mkListLit (mkConst ``String) names.toList) bodyT
      -- The statement: `∀ xs, M.denote [xs] = spec xs`, or `… = (spec xs).toBitVec` for `Int32`.
      let lhs := mkApp2 (mkConst ``Model.denote) (mkConst name) ρ
      let type ← mkForallFVars xs (mkApp3 (mkConst ``Eq [1]) bv32 lhs (← word (mkAppN spec xs)))
      let value ← mkLambdaFVars xs cert
      let env ← getEnv
      -- Synchronous: under `Elab.async` a kernel error is reported after the theorem was added.
      tryCatchRuntimeEx
        (withOptions (Elab.async.set · false) do
          addAndCompile <| .defnDecl {
            name, levelParams := [], type := mkConst ``Model, value := model
            hints := .regular 0, safety := .safe }
          addDecl <| .thmDecl { name := name ++ `denote_eq, levelParams := [], type, value })
        fun ex => do setEnv env; throw ex

end LeanNativeFrontend.CPrime
