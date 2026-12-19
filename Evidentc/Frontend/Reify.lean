import Evidentc.Frontend.Term
import Evidentc.Transform.Refusal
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

Everything else is refused with an error that names the term or parameter and says why. No
position inside the definition is reported: an elaborated `Expr` carries no positions, and the
info trees of the definition's own command are not kept for a later command. When `f` is
declared in the file being elaborated and has a declaration range, the error is reported at the
name of `f` in its declaration (its `selectionRange`); otherwise (a definition of another
module, or one without a range) it is reported at the command. Each error has the fixed form

```
model_frontend [<kind>]: <what is refused, and why>
expected: <what the reader takes instead, or how to write it so that it is read>
<f> is defined at <module>:<line>:<column>
```

with `<kind>` a `Evidentc.Transform.Refusal.Kind`; the refused term, when there is one, is shown
by Lean's pretty printer. The `expected:` line is there for every refusal by the reader but a
variable it did not bind, and not for a refusal of the kernel or the compiler. The last line is the position of the name of `f`
in its declaration (the line from 1, the column from 0, as Lean's messages give them), or `no
declaration range is available for <f>` when it has none. For a model name that is taken, the
error is reported at the command and the last line is the position of the declaration that has
the name. The kinds:

| refusal | kind |
|---|---|
| a parameter, a `let`, a subterm, a result or a shift amount of another type than `BitVec 32` | `capability` |
| a value not written with its parameters (its result is then a function) | `capability` |
| a conditional, a call of another function, any other unsupported term | `capability` |
| a `let` inside an expression; a shift or rotation amount that is not closed | `capability` |
| universe parameters; no value (`opaque`, `partial`); an `unsafe` definition | `precondition` |
| the name `M` or `M.denote_eq` is taken | `precondition` |
| a shift or rotation amount, or a literal, that does not reduce | `precondition` |
| a variable that the reader did not bind; the kernel or the compiler rejects `M` or `M.denote_eq` | `internal` |

The fragment is what the reader realizes, so a term or a type outside it is a `capability`
refusal; a definition that the reader cannot read at all (no value, universe parameters,
`unsafe`), a name that is taken, or a closed term that does not reduce is outside the domain of
the reader (`precondition`). `internal` is a fault of the reader, the case of `Refusal.Kind`
where the pass's own declarations are inconsistent: a variable it meets without having bound
it, a model value that the kernel or the compiler rejects, or a theorem `M.denote_eq` that the
kernel rejects, which means that the model the reader built is not the definition (as for an
`Add` instance that subtracts, read as an addition). It is not `evidence`: that kind is for a
relation whose assurance or assumptions are below what is required, and here no relation was
established at all. A runtime error (heartbeats, recursion depth) and the kernel's own limits
(`(kernel) deterministic timeout`, excessive memory, deep recursion: Lean v4.36 throws them as
ordinary errors, so they are recognized by the kernel's message for each) are passed on as Lean
gives them, without a kind: they say that a resource ran out, not why the definition is
refused.

The refusals: a parameter or a subterm of another type, a conditional, a call of another
function on a variable (not unfolded: unfolding would put a different operation in the IR than
the one written), a `let` inside an expression, a definition whose value is not written with
its parameters, a definition without a value (`opaque`, `partial`), an `unsafe` definition, and a
definition with universe parameters. Nothing is substituted for what is refused.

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

open Evidentc.Transform

/-- The kind as the messages show it. -/
def kindName : Refusal.Kind → String
  | .capability => "capability"
  | .precondition => "precondition"
  | .evidence => "evidence"
  | .internal => "internal"

/-- The last line of a refusal: the position of the name of `decl` in its declaration (its
`selectionRange`), or that it has none. -/
def definedAt (decl : Name) : CoreM MessageData := do
  let some r ← findDeclarationRanges? decl | return m!"no declaration range is available for {decl}"
  let env ← getEnv
  let mod := match env.getModuleIdxFor? decl with
    | some i => env.header.moduleNames[i.toNat]!
    | none => env.mainModule
  return m!"{decl} is defined at {mod}:{r.selectionRange.pos.line}:{r.selectionRange.pos.column}"

/-- The range of the name of `decl` in its declaration, as a syntax to report at, when `decl`
is declared in the file being elaborated and has a declaration range; `none` otherwise (a
declaration of another module, or one without a range). -/
def nameRangeHere? (decl : Name) : CoreM (Option Syntax) := do
  if (← getEnv).getModuleIdxFor? decl |>.isSome then return none
  let some r ← findDeclarationRanges? decl | return none
  let fm ← getFileMap
  return some (Syntax.ofRange ⟨fm.ofPosition r.selectionRange.pos, fm.ofPosition r.selectionRange.endPos⟩)

/-- A refusal of kind `k` of the definition `fn`, in the fixed form of the module doc, with
the line `expected: …` when `expected` is given. The last line names where `decl` (by default
`fn`) is declared. The error is reported at the name of `fn` in its declaration when `fn` is
declared in this file with a range and `atDecl` holds, and at the command otherwise. -/
def refuse {α : Type} (k : Refusal.Kind) (fn : Name) (msg : MessageData)
    (expected : Option MessageData := none) (decl : Name := fn) (atDecl : Bool := true) :
    MetaM α := do
  let exp := match expected with
    | some x => m!"\nexpected: {x}"
    | none => m!""
  let text := m!"model_frontend [{kindName k}]: {msg}{exp}\n{← definedAt decl}"
  let ref? ← if atDecl then nameRangeHere? fn else pure none
  match ref? with
  | some ref => throwErrorAt ref text
  | none => throwError text

/-- The kernel's limits, as Lean v4.36 renders them: it throws them as ordinary errors. -/
def isKernelLimit (msg : MessageData) : MetaM Bool := do
  let opts ← getOptions
  let text ← msg.toString
  [Kernel.Exception.deterministicTimeout, .excessiveMemory, .deepRecursion].anyM fun k =>
    return text == (← (k.toMessageData opts).toString)

/-- `act`, with an error refused as of kind `k`; a runtime error and a kernel limit are passed
on as they are. -/
def refusing {α : Type} (k : Refusal.Kind) (fn : Name) (act : MetaM α) : MetaM α :=
  tryCatchRuntimeEx act fun e => do
    match e with
    | .error _ msg =>
      if e.isRuntime || (← isKernelLimit msg) then throw e else refuse k fn msg
    | .internal .. => throw e

/-- The value of a closed natural number, by `evalNat` or else by `whnf` to a raw literal: both
reduce the logical definitions, and neither runs compiled code. -/
def reduceNat? (k : Expr) : MetaM (Option Nat) := do
  if let some v ← (evalNat k).run then return some v
  return (← whnf k).rawNatLit?

/-- A closed natural number, as a literal. `shift` says that it is the amount of a shift, which
the fragment also takes as a `BitVec 32`. -/
def closedNat (fn : Name) (k : Expr) (shift : Bool) : MetaM Expr := do
  let k ← instantiateMVars k
  if k.hasFVar then
    refuse .capability fn m!"in {fn}, the amount{indentExpr k}\nis not a closed natural number"
      (if shift then
        m!"a natural number without parameters or lets in it, or an amount of type BitVec 32: `x <<< y` and `x >>> y` with `y : BitVec 32` are accepted, and `x <<< y` is `x <<< y.toNat`"
      else
        m!"a natural number without parameters or lets in it; the fragment has no rotation by an amount that is not closed")
  match ← reduceNat? k with
  | some v => return mkNatLit v
  | none =>
    refuse .precondition fn m!"in {fn}, the amount{indentExpr k}\ndoes not reduce to a natural number literal"
      m!"a closed natural number that reduces to a literal by evalNat or by whnf at the default transparency"

/-- A closed literal `e : BitVec 32`, as the numeral `(v : BitVec 32)` of its value `v`, the
form the elaborator gives a numeral. `v` is `BitVec.toNat e` reduced by `reduceNat?`. -/
def closedLit (fn : Name) (e : Expr) : MetaM Expr := do
  match ← reduceNat? (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 32) e) with
  | some v =>
    let v := mkRawNatLit v
    return mkApp3 (mkConst ``OfNat.ofNat [0]) bv32 v (mkApp2 (mkConst ``BitVec.instOfNat) (mkNatLit 32) v)
  | none =>
    refuse .precondition fn m!"in {fn}, the literal{indentExpr e}\ndoes not reduce to a natural number literal"
      m!"a literal whose BitVec.toNat reduces to a natural number literal by evalNat or by whnf at the default transparency"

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
    refuse .capability fn m!"in {fn}, the term{indentExpr e}\nhas type{indentExpr ty}\n{fragment}"
      m!"a term of type BitVec 32"
  if e.isFVar then
    match vars.idxOf? e with
    | some i =>
      let lt := mkApp4 (mkConst ``LT.lt [0]) (mkConst ``Nat) (mkConst ``instLTNat) (mkNatLit i) n
      return mk ``Exp.var #[mkNatLit i, ← mkDecideProof lt]
    | none => refuse .internal fn m!"in {fn}, the variable {e} is not in scope"
  if e.isLet then
    refuse .capability fn m!"in {fn}, a let inside an expression{indentExpr e}\nis not supported; bind it before the result"
      m!"the lets of the body before its result, as `let y := v; r`"
  for (op, c) in binOps do
    if e.isAppOfArity op 6 then
      return mk c #[← reifyExp fn vars (e.getArg! 4), ← reifyExp fn vars (e.getArg! 5)]
  for (op, byNat, byBv) in [(``HShiftLeft.hShiftLeft, ``Exp.shl, ``Exp.shlBy),
      (``HShiftRight.hShiftRight, ``Exp.shr, ``Exp.shrBy)] do
    if e.isAppOfArity op 6 then
      let a ← reifyExp fn vars (e.getArg! 4)
      let amount := e.getArg! 5
      let amountTy ← inferType amount
      if ← isNat amountTy then return mk byNat #[a, ← closedNat fn amount true]
      if ← isBv32 amountTy then return mk byBv #[a, ← reifyExp fn vars amount]
      refuse .capability fn m!"in {fn}, the shift amount{indentExpr amount}\nhas type{indentExpr amountTy}\n{fragment}"
        m!"a shift amount of type Nat (closed) or BitVec 32"
  if e.isAppOfArity ``Complement.complement 3 then
    return mk ``Exp.not #[← reifyExp fn vars (e.getArg! 2)]
  if e.isAppOfArity ``BitVec.rotateLeft 3 then
    return mk ``Exp.rotl #[← reifyExp fn vars (e.getArg! 1), ← closedNat fn (e.getArg! 2) false]
  if !e.hasFVar && (e.isAppOfArity ``OfNat.ofNat 3 || e.isAppOfArity ``BitVec.ofNat 2 ||
      e.isAppOfArity ``NatCast.natCast 3 || e.isAppOfArity ``Nat.cast 3) then
    return mk ``Exp.lit #[← closedLit fn e]
  refuse .capability fn m!"in {fn}, unsupported term{indentExpr e}\n{fragment}"
    m!"the term written with the operations of the fragment: a call of another function written out as its body, which is read as written; a conditional or a match has no form in the fragment"

/-- The term `Body n` of a body: its `let` bindings, then its result. -/
partial def reifyBody (fn : Name) (vars : List Expr) (e : Expr) : MetaM Expr := do
  match e.consumeMData with
  | .letE x ty v b _ =>
    unless ← isBv32 ty do
      refuse .capability fn m!"in {fn}, the let {x} has type{indentExpr ty}\n{fragment}"
        m!"a let of type BitVec 32"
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
      refuse .precondition fn m!"{fn} has universe parameters" m!"a definition without universe parameters"
    if ci.isUnsafe then
      refuse .precondition fn m!"{fn} is unsafe" m!"a definition that is not unsafe"
    let some val := ci.value? (allowOpaque := false)
      | refuse .precondition fn m!"{fn} is not a definition with a value (opaque or partial)"
          m!"a def with a value, not an opaque or a partial def"
    lambdaTelescope val fun xs body => do
      let bodyTy ← inferType body
      unless ← isBv32 bodyTy do
        refuse .capability fn m!"the value of {fn} is not written with its parameters, or its result{indentExpr bodyTy}\nis not BitVec 32"
          m!"a value `fun x₁ … xₖ => body` whose body has type BitVec 32"
      let mut names := #[]
      for x in xs do
        let xName := (← x.fvarId!.getUserName).eraseMacroScopes
        let xTy ← inferType x
        unless ← isBv32 xTy do
          refuse .capability fn m!"the parameter {xName} of {fn} has type{indentExpr xTy}\nthe fragment accepts parameters of type BitVec 32 only"
            m!"a parameter of type BitVec 32"
        names := names.push (mkStrLit xName.toString)
      let bodyE ← reifyBody fn xs.toList body
      let model := mkApp2 (mkConst ``Model.mk) (← mkListLit (mkConst ``String) names.toList) bodyE
      -- Both declarations or neither: the kernel checks them synchronously (`Elab.async` off), so
      -- its error is thrown here, and the environment from before `M` is restored on any error,
      -- including a runtime one (heartbeats, recursion depth). The ranges are in the
      -- environment too, so a failed command leaves none.
      let env ← getEnv
      for declName in [name, name ++ `denote_eq] do
        if env.contains declName then
          refuse .precondition fn m!"the name {declName} is already declared"
            m!"a model name M such that neither M nor M.denote_eq is declared; rename the model or remove the existing declaration"
            (decl := declName) (atDecl := false)
      tryCatchRuntimeEx
        (withOptions (Elab.async.set · false) do
          for declName in [name, name ++ `denote_eq] do
            addDeclarationRangesFromSyntax declName stx stx[1]
          refusing .internal fn <| addAndCompile <| .defnDecl {
            name, levelParams := [], type := mkConst ``Model, value := model
            hints := .regular 0, safety := .safe }
          let lhs := mkApp2 (mkConst ``Model.denote) (mkConst name) (← mkListLit bv32 xs.toList)
          let rhs := mkAppN (mkConst fn) xs
          let type ← mkForallFVars xs (← mkEq lhs rhs)
          let value ← mkLambdaFVars xs (← mkEqRefl rhs)
          refusing .internal fn <| addDecl <| .thmDecl { name := name ++ `denote_eq, levelParams := [], type, value })
        fun e => do
          setEnv env
          throw e

end Evidentc.Frontend.Reify
