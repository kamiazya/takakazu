import Evidentc.Frontend.Term
import Lean.Elab.Command

/-!
# Reading a model from an ordinary Lean definition

`model_frontend M from f` reads the Lean definition `f` and adds two declarations: the model
`M : Evidentc.Frontend.Model`, its typed representation, and the theorem `M.denote_eq`, that the
model's denotation equals `f` on every input:

```
theorem M.denote_eq : ∀ (x₁ … xₖ : BitVec 32), M.denote [x₁, …, xₖ] = f x₁ … xₖ
```

The theorem's proof is `rfl`, checked by the kernel when it is added, so the reader below is
not trusted: a reader that built the wrong term fails with a kernel error, which fails the
build. The command then leaves neither `M` nor `M.denote_eq` in the environment (the
environment from before `M` is restored), so no model is left without its theorem. Both
declarations get the range of the command, so the library's axiom inventory lists
`M.denote_eq`.
What the
theorem relates is the elaborated definition, not the intent of its author; a definition that
says something else than was meant is read as it is.

The fragment, as elaborated: the parameters all have type `BitVec 32`; the body is a sequence
of `let x : BitVec 32 := v` followed by an expression of type `BitVec 32` built from the
parameters and the earlier `let` names, literals (a closed `OfNat.ofNat`, `BitVec.ofNat` or
`Nat.cast`: the elaborator writes some numerals in a chain of operations as a cast), `^^^`, `&&&`, `|||`, `~~~`, `+`, `-`, `*`, `/`, `%`, `<<<` and `>>>` by a closed natural
number or by a `BitVec 32`, and `BitVec.rotateLeft` by a closed natural number. The names of
the parameters and of the `let` bindings are kept.

Everything else is refused with an error at the command that names the term or parameter and
says why: a parameter or a subterm of another type, a conditional, a call of another function
on a variable (not unfolded: unfolding would put a different operation in the IR than the one
written), a `let` inside an expression, a definition whose value is not written with its
parameters, a definition without a value (`opaque`, `partial`), and a definition with universe
parameters. Nothing is substituted for what is refused.

A literal is a closed term under `OfNat.ofNat`, `BitVec.ofNat` or `Nat.cast`. Its value is
read by reduction, never by running compiled code: `BitVec.toNat` of the term must reduce, by
`evalNat` or by `whnf` to a natural number literal `v` (as a closed shift amount does), and the
model holds the numeral `v : BitVec 32` in place of the term. A call of another function inside
a literal is accepted when it reduces: `BitVec.ofNat 32 (helper 4)` becomes the numeral of its
value, a constant, not an operation of the fragment. A literal that does not reduce, as one
that holds an `opaque` constant, is refused with an error that names it. Reduction uses the
logical definitions, so the numeral is the value that `denote_eq` is about even where a
constant inside the literal has another compiled value (`@[implemented_by]`, `opaque`), and the
kernel checks, in `denote_eq`, that the numeral equals the term it replaces. A literal that
`whnf` at the default transparency does not reduce is refused even when its value is correct,
as one that holds an `@[irreducible]` definition or a definition by well-founded recursion, and
a very large one such as `BitVec.ofNat 32 (2 ^ 100000)` fails with Lean's "maximum recursion
depth" error instead of the message that names it.
-/

namespace Evidentc.Frontend.Reify

open Lean Meta Elab Command

/-- `BitVec 32`. -/
def bv32 : Expr := mkApp (mkConst ``BitVec) (mkNatLit 32)

def isBv32 (t : Expr) : MetaM Bool := withNewMCtxDepth (isDefEq t bv32)

def isNat (t : Expr) : MetaM Bool := withNewMCtxDepth (isDefEq t (mkConst ``Nat))

/-- The fragment, for the errors. -/
def fragment : String :=
  "the fragment accepts parameters and earlier lets, literals, ^^^, &&&, |||, ~~~, +, -, *, /, %, " ++
  "<<< and >>> by a closed Nat or a BitVec 32, and BitVec.rotateLeft by a closed Nat, all of type BitVec 32"

/-- The value of a closed natural number, by `evalNat` or else by `whnf` to a raw literal: both
reduce the logical definitions, and neither runs compiled code. -/
def reduceNat? (k : Expr) : MetaM (Option Nat) := do
  if let some v ← (evalNat k).run then return some v
  return (← whnf k).rawNatLit?

/-- A closed natural number, as a literal. -/
def closedNat (fn : Name) (k : Expr) : MetaM Expr := do
  let k ← instantiateMVars k
  if k.hasFVar then
    throwError "model_frontend: in {fn}, the amount{indentExpr k}\nis not a closed natural number"
  match ← reduceNat? k with
  | some v => return mkNatLit v
  | none => throwError "model_frontend: in {fn}, the amount{indentExpr k}\ndoes not reduce to a natural number literal"

/-- A closed literal `e : BitVec 32`, as the numeral `(v : BitVec 32)` of its value `v`, the
form the elaborator gives a numeral. `v` is `BitVec.toNat e` reduced by `reduceNat?`. -/
def closedLit (fn : Name) (e : Expr) : MetaM Expr := do
  match ← reduceNat? (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 32) e) with
  | some v =>
    let v := mkRawNatLit v
    return mkApp3 (mkConst ``OfNat.ofNat [0]) bv32 v (mkApp2 (mkConst ``BitVec.instOfNat) (mkNatLit 32) v)
  | none => throwError "model_frontend: in {fn}, the literal{indentExpr e}\ndoes not reduce to a natural number literal"

/-- The binary operations of the fragment and the constructors they become. -/
def binOps : List (Name × Name) :=
  [(``HXor.hXor, ``Exp.xor), (``HAnd.hAnd, ``Exp.and), (``HOr.hOr, ``Exp.or),
   (``HAdd.hAdd, ``Exp.add), (``HSub.hSub, ``Exp.sub), (``HMul.hMul, ``Exp.mul),
   (``HDiv.hDiv, ``Exp.div), (``HMod.hMod, ``Exp.rem)]

/-- The term `Exp n` of an expression, with `vars` the variables in scope (index `0` first). -/
partial def reifyExp (fn : Name) (vars : List Expr) (e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  let n := mkNatLit vars.length
  let mk (c : Name) (args : Array Expr) : Expr := mkAppN (mkConst c) (#[n] ++ args)
  let ty ← inferType e
  unless ← isBv32 ty do
    throwError "model_frontend: in {fn}, the term{indentExpr e}\nhas type{indentExpr ty}\n{fragment}"
  if e.isFVar then
    match vars.idxOf? e with
    | some i =>
      let lt := mkApp4 (mkConst ``LT.lt [0]) (mkConst ``Nat) (mkConst ``instLTNat) (mkNatLit i) n
      return mk ``Exp.var #[mkNatLit i, ← mkDecideProof lt]
    | none => throwError "model_frontend: in {fn}, the variable {e} is not in scope"
  if e.isLet then
    throwError "model_frontend: in {fn}, a let inside an expression{indentExpr e}\nis not supported; bind it before the result"
  for (op, c) in binOps do
    if e.isAppOfArity op 6 then
      return mk c #[← reifyExp fn vars (e.getArg! 4), ← reifyExp fn vars (e.getArg! 5)]
  for (op, byNat, byBv) in [(``HShiftLeft.hShiftLeft, ``Exp.shl, ``Exp.shlBy),
      (``HShiftRight.hShiftRight, ``Exp.shr, ``Exp.shrBy)] do
    if e.isAppOfArity op 6 then
      let a ← reifyExp fn vars (e.getArg! 4)
      let amount := e.getArg! 5
      let amountTy ← inferType amount
      if ← isNat amountTy then return mk byNat #[a, ← closedNat fn amount]
      if ← isBv32 amountTy then return mk byBv #[a, ← reifyExp fn vars amount]
      throwError "model_frontend: in {fn}, the shift amount{indentExpr amount}\nhas type{indentExpr amountTy}\n{fragment}"
  if e.isAppOfArity ``Complement.complement 3 then
    return mk ``Exp.not #[← reifyExp fn vars (e.getArg! 2)]
  if e.isAppOfArity ``BitVec.rotateLeft 3 then
    return mk ``Exp.rotl #[← reifyExp fn vars (e.getArg! 1), ← closedNat fn (e.getArg! 2)]
  if !e.hasFVar && (e.isAppOfArity ``OfNat.ofNat 3 || e.isAppOfArity ``BitVec.ofNat 2 ||
      e.isAppOfArity ``NatCast.natCast 3 || e.isAppOfArity ``Nat.cast 3) then
    return mk ``Exp.lit #[← closedLit fn e]
  throwError "model_frontend: in {fn}, unsupported term{indentExpr e}\n{fragment}"

/-- The term `Body n` of a body: its `let` bindings, then its result. -/
partial def reifyBody (fn : Name) (vars : List Expr) (e : Expr) : MetaM Expr := do
  match e.consumeMData with
  | .letE x ty v b _ =>
    unless ← isBv32 ty do
      throwError "model_frontend: in {fn}, the let {x} has type{indentExpr ty}\n{fragment}"
    let vE ← reifyExp fn vars v
    withLocalDeclD x ty fun fv => do
      let rest ← reifyBody fn (fv :: vars) (b.instantiate1 fv)
      return mkAppN (mkConst ``Body.let_)
        #[mkNatLit vars.length, mkStrLit x.eraseMacroScopes.toString, vE, rest]
  | e => return mkApp2 (mkConst ``Body.ret) (mkNatLit vars.length) (← reifyExp fn vars e)

/-- `model_frontend M from f`: the model `M` read from the definition `f`, and the theorem
`M.denote_eq` that its denotation is `f`. -/
syntax (name := modelFrontend) "model_frontend " ident " from " ident : command

@[command_elab modelFrontend]
def elabModelFrontend : CommandElab := fun stx => do
  let target := stx[1].getId
  let name := (← getCurrNamespace) ++ target
  liftTermElabM do
    let fn ← realizeGlobalConstNoOverloadWithInfo stx[3]
    let ci ← getConstInfo fn
    unless ci.levelParams.isEmpty do
      throwError "model_frontend: {fn} has universe parameters"
    let some val := ci.value? (allowOpaque := false)
      | throwError "model_frontend: {fn} is not a definition with a value (opaque or partial)"
    lambdaTelescope val fun xs body => do
      let bodyTy ← inferType body
      unless ← isBv32 bodyTy do
        throwError "model_frontend: the value of {fn} is not written with its parameters, or its result{indentExpr bodyTy}\nis not BitVec 32"
      let mut names := #[]
      for x in xs do
        let xName := (← x.fvarId!.getUserName).eraseMacroScopes
        let xTy ← inferType x
        unless ← isBv32 xTy do
          throwError "model_frontend: the parameter {xName} of {fn} has type{indentExpr xTy}\nthe fragment accepts parameters of type BitVec 32 only"
        names := names.push (mkStrLit xName.toString)
      let bodyE ← reifyBody fn xs.toList body
      let model := mkApp2 (mkConst ``Model.mk) (← mkListLit (mkConst ``String) names.toList) bodyE
      -- Both declarations or neither: the kernel checks them synchronously (`Elab.async` off), so
      -- its error is thrown here, and the environment from before `M` is restored on any error,
      -- including a runtime one (heartbeats, recursion depth). The ranges are in the
      -- environment too, so a failed command leaves none.
      let env ← getEnv
      tryCatchRuntimeEx
        (withOptions (Elab.async.set · false) do
          for declName in [name, name ++ `denote_eq] do
            addDeclarationRangesFromSyntax declName stx stx[1]
          addAndCompile <| .defnDecl {
            name, levelParams := [], type := mkConst ``Model, value := model
            hints := .regular 0, safety := .safe }
          let lhs := mkApp2 (mkConst ``Model.denote) (mkConst name) (← mkListLit bv32 xs.toList)
          let rhs := mkAppN (mkConst fn) xs
          let type ← mkForallFVars xs (← mkEq lhs rhs)
          let value ← mkLambdaFVars xs (← mkEqRefl rhs)
          addDecl <| .thmDecl { name := name ++ `denote_eq, levelParams := [], type, value })
        fun e => do
          setEnv env
          throw e

end Evidentc.Frontend.Reify
