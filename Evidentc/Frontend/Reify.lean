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
info trees of the definition's own command are not kept for a later command. The error is
reported at the name of `f` in its declaration (its `selectionRange`) when that range is the
name of `f` in the file being elaborated: `f` is declared in this file, the lines of the range
are in the file, the text at the range is the end of the name of `f` (with `«»` and a leading
`_root_.` left out), and no other declaration whose name has the same last component has the
range (a declaration of this file with the same `selectionRange`, or an imported one with the
same `range` and `selectionRange`). Otherwise (a definition of another module, one without a
range, one whose range was copied from another declaration whose name ends the same way, as
`A.same` to `B.same`) it is reported at the command. These checks do not show where the range
came from: a range made by hand, whose text happens to be the end of the name, can still put
the error elsewhere in this file, for example inside the body of another declaration; and an
unrelated imported declaration with the same last component and the same ranges, by chance,
moves the error to the command. Each error has the fixed form

```
model_frontend [<kind>]: <what is refused, and why>
expected: <what the reader takes instead, or how to write it so that it is read>
<f> is defined at <module>:<line>:<column>
refused by `model_frontend M from f` at <line>:<column>
```

with `<kind>` a `Evidentc.Transform.Refusal.Kind`; the refused term, when there is one, is shown
by Lean's pretty printer. The `expected:` line is there for every refusal by the reader but a
variable it did not bind, and not for a refusal of the kernel or the compiler. The line
`<f> is defined at` gives the position of the name of `f` in its declaration (the line from 1,
the column from 0, as Lean's messages give them); it says instead that no declaration range is
available for `f`, or, for a declaration of this file, that its range could not be confirmed
as its name in this file. The last line, which names the command and its position, is there only when the error is
reported at the name of `f`, so that the command is still known when several commands read
`f`. For a model name that is taken, the error is reported at the command and the line
`is defined at` gives the declaration that has the name. The kinds:

| refusal | kind |
|---|---|
| a parameter, a `let`, a subterm, a result or a shift amount of another type than `BitVec 32` | `capability` |
| a value not written with its parameters (its result is then a function) | `capability` |
| a conditional, a call of another function, any other unsupported term | `capability` |
| a `let` inside an expression; a shift or rotation amount that is not closed | `capability` |
| universe parameters; no value (`opaque`, `partial`); an `unsafe` definition | `precondition` |
| the name `M` or `M.denote_eq` is taken | `precondition` |
| a shift or rotation amount, or a literal, that does not reduce | `precondition` |
| a variable that the reader did not bind; the kernel or the compiler rejects the model `M` | `internal` |
| the kernel rejects `M.denote_eq` | `evidence` |

The fragment is what the reader realizes, so a term or a type outside it is a `capability`
refusal; a definition that the reader cannot read at all (no value, universe parameters,
`unsafe`), a name that is taken, or a closed term that does not reduce is outside the domain of
the reader (`precondition`). `internal` is a fault of the reader: a variable it meets without
having bound it, or a model value that the kernel or the compiler rejects; no definition that
elaborates is known to give either. A rejected `M.denote_eq` means that the model is not
supported by its theorem (`evidence`); the message names a known cause, an operation written
with an instance that is not the standard one. A runtime error (heartbeats, recursion depth) and
the kernel's own limits (`(kernel) deterministic timeout`, excessive memory, deep recursion: Lean
v4.36 throws them as ordinary errors, so they are recognized by the kernel's message for each)
are passed on as Lean gives them, without a kind: they say that a resource ran out, not why the
definition is refused.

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

/-- The range of the name of `decl` in the file being elaborated, from its declaration range:
`none` for a declaration of another module, for one without a range, and for one whose range
is not the name in this file (its lines are not in the file, the text at its
`selectionRange` is not the end of the name of `decl`, or another declaration whose name ends
the same way has the same range, as for a range copied from it). -/
def localNameRange? (decl : Name) : CoreM (Option Syntax.Range) := do
  if (← getEnv).getModuleIdxFor? decl |>.isSome then return none
  let some r ← findDeclarationRanges? decl | return none
  let fm ← getFileMap
  let s := r.selectionRange
  let last := fm.getLastLine
  unless 1 ≤ s.pos.line && s.pos.line ≤ last && s.endPos.line ≤ last do return none
  let b := fm.ofPosition s.pos
  let e := fm.ofPosition s.endPos
  let text := String.Pos.Raw.extract fm.source b e
  -- The name as written may have `«»` that it does not need, or `_root_.` in front.
  let plain (t : String) : String := String.ofList (t.toList.filter (· ∉ ['«', '»']))
  let text := plain (if text.startsWith "_root_." then text.drop 7 |>.toString else text)
  let full := plain decl.eraseMacroScopes.toString
  unless text != "" && (full == text || full.endsWith ("." ++ text)) do return none
  -- The text does not tell where the range came from: a range copied from another declaration
  -- whose name ends the same way (`A.same` to `B.same`) passes it. So the range is also refused
  -- when another declaration with the same last component has it: a declaration of this file
  -- with the same `selectionRange`, or an imported one with the same ranges (both `range` and
  -- `selectionRange`; its positions are in another file, so the selection alone would match
  -- by chance more often). This checks that no such declaration has the range, not where the
  -- range came from.
  if let .str _ lastName := decl.eraseMacroScopes then
    let env ← getEnv
    let others := env.constants.fold (init := #[]) fun acc c _ =>
      match c.eraseMacroScopes with
      | .str _ l => if l == lastName && c != decl then acc.push c else acc
      | _ => acc
    let same (a b : DeclarationRange) : Bool := a.pos == b.pos && a.endPos == b.endPos
    for c in others do
      if let some rc ← findDeclarationRanges? c then
        if same rc.selectionRange s &&
            ((env.getModuleIdxFor? c).isNone || same rc.range r.range) then
          return none
  else return none
  return some ⟨b, e⟩

/-- The last line of a refusal: the position of the name of `decl` in its declaration (its
`selectionRange`), or that it has none, or, for a declaration of this file, that its range
could not be confirmed as its name in this file. `local?`, when given, is `localNameRange? decl`,
already computed. -/
def definedAt (decl : Name) (local? : Option (Option Syntax.Range) := none) :
    CoreM MessageData := do
  let some r ← findDeclarationRanges? decl
    | return m!"no declaration range is available for {decl}"
  let env ← getEnv
  let mod ← match env.getModuleIdxFor? decl with
    | some i => pure env.header.moduleNames[i.toNat]!
    | none =>
      let range? ← match local? with
        | some x => pure x
        | none => localNameRange? decl
      if range?.isNone then
        return m!"the declaration range of {decl} could not be confirmed as its name in this file"
      pure env.mainModule
  return m!"{decl} is defined at {mod}:{r.selectionRange.pos.line}:{r.selectionRange.pos.column}"

/-- A refusal of kind `k` of the definition `fn`, in the fixed form of the module doc, with
the line `expected: …` when `expected` is given and the line `note` when it is given. The
last line names where `decl` (by default `fn`) is declared. The error is reported at the name
of `fn` in its declaration when `atDecl` holds and `localNameRange? fn` gives it, with one more
line that names the command and its position; it is reported at the command otherwise. -/
def refuse {α : Type} (k : Refusal.Kind) (fn : Name) (msg : MessageData)
    (expected : Option MessageData := none) (decl : Name := fn) (atDecl : Bool := true)
    (note : Option MessageData := none) : MetaM α := do
  let exp := match expected with
    | some x => m!"\nexpected: {x}"
    | none => m!""
  let nt := match note with
    | some x => m!"\n{x}"
    | none => m!""
  -- `localNameRange?` scans the environment, so it runs once for `fn`.
  let fnRange? ← if atDecl || decl == fn then localNameRange? fn else pure none
  let text := m!"model_frontend [{kindName k}]: {msg}{exp}{nt}\n{← definedAt decl
    (if decl == fn then some fnRange? else none)}"
  let range? := if atDecl then fnRange? else none
  match range? with
  | some range =>
    let cmd ← getRef
    let fm ← getFileMap
    let what := if cmd.getKind == `Evidentc.Frontend.Reify.modelFrontend then
        m!"`model_frontend {cmd[1]} from {cmd[3]}`"
      else m!"the command"
    let pos := match cmd.getPos? with
      | some p => let q := fm.toPosition p; m!" at {q.line}:{q.column}"
      | none => m!""
    throwErrorAt (Syntax.ofRange range) m!"{text}\nrefused by {what}{pos}"
  | none => throwError text

/-- The kernel's limits, as Lean v4.36 renders them: it throws them as ordinary errors. -/
def isKernelLimit (msg : MessageData) : MetaM Bool := do
  let opts ← getOptions
  let text ← msg.toString
  [Kernel.Exception.deterministicTimeout, .excessiveMemory, .deepRecursion].anyM fun k =>
    return text == (← (k.toMessageData opts).toString)

/-- `act`, with an error refused as of kind `k` (with the line `note` when it is given); a
runtime error and a kernel limit are passed on as they are. -/
def refusing {α : Type} (k : Refusal.Kind) (fn : Name) (act : MetaM α)
    (note : Option MessageData := none) : MetaM α :=
  tryCatchRuntimeEx act fun e => do
    match e with
    | .error _ msg =>
      if e.isRuntime || (← isKernelLimit msg) then throw e else refuse k fn msg (note := note)
    | .internal .. => throw e

/-- The value of a closed natural number, by `evalNat` or else by `whnf` to a raw literal: both
reduce the logical definitions, and neither runs compiled code. -/
def reduceNat? (k : Expr) : MetaM (Option Nat) := do
  if let some v ← (evalNat k).run then return some v
  return (← whnf k).rawNatLit?

/-- A closed natural number, as a literal. `shift` is the operator (`<<<` or `>>>`) when it is
the amount of a shift, which the fragment also takes as a `BitVec 32`, and `none` for the
amount of a rotation. -/
def closedNat (fn : Name) (k : Expr) (shift : Option String) : MetaM Expr := do
  let k ← instantiateMVars k
  if k.hasFVar then
    refuse .capability fn m!"in {fn}, the amount{indentExpr k}\nis not a closed natural number"
      (match shift with
        | some op =>
          m!"a natural number without parameters or lets in it, or an amount of type BitVec 32: " ++
            m!"`x {op} y` with `y : BitVec 32` is accepted, and is `x {op} y.toNat`"
        | none =>
          m!"a natural number without parameters or lets in it; the fragment has no rotation " ++
            m!"by an amount that is not closed")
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

/-- The operations of `BitVec` written as a call, and the notation of the fragment for each. -/
def callNotations : List (Name × String) :=
  [(``BitVec.not, "~~~x"), (``BitVec.xor, "x ^^^ y"), (``BitVec.and, "x &&& y"),
   (``BitVec.or, "x ||| y"), (``BitVec.add, "x + y"), (``BitVec.sub, "x - y"),
   (``BitVec.mul, "x * y"), (``BitVec.udiv, "x / y"), (``BitVec.umod, "x % y"),
   (``BitVec.shiftLeft, "x <<< k"), (``BitVec.ushiftRight, "x >>> k"), (``BitVec.neg, "0 - x"),
   (``Neg.neg, "0 - x")]

/-- The way out for an unsupported term `e`, by its head: the notation of the fragment for an
operation of `BitVec` written as a call; none for a conditional or a match; writing out the
body for a call of another function; and the fragment in general otherwise. -/
def unsupportedHint (e : Expr) : MetaM MessageData := do
  let general := m!"the term written with the operations of the fragment"
  let .const c _ := e.getAppFn | return general
  if let some (_, n) := callNotations.find? (·.1 == c) then
    return m!"the same operation written as `{n}`, the notation that the reader takes"
  if [``ite, ``dite, ``cond].contains c || (← isMatcher c) then
    return m!"no conditional or match: the fragment has no form that chooses between values"
  if (← getEnv).find? c |>.any (·.hasValue) then
    if (← getEnv).isProjectionFn c then
      return m!"{general}: write the call of {c} with an operation that the fragment takes"
    return m!"{general}; a call of {c} is not unfolded, so write out its body"
  return general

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
  for (op, opStr, byNat, byBv) in [(``HShiftLeft.hShiftLeft, "<<<", ``Exp.shl, ``Exp.shlBy),
      (``HShiftRight.hShiftRight, ">>>", ``Exp.shr, ``Exp.shrBy)] do
    if e.isAppOfArity op 6 then
      let a ← reifyExp fn vars (e.getArg! 4)
      let amount := e.getArg! 5
      let amountTy ← inferType amount
      if ← isNat amountTy then return mk byNat #[a, ← closedNat fn amount (some opStr)]
      if ← isBv32 amountTy then return mk byBv #[a, ← reifyExp fn vars amount]
      refuse .capability fn m!"in {fn}, the shift amount{indentExpr amount}\nhas type{indentExpr amountTy}\n{fragment}"
        m!"a shift amount of type Nat (closed) or BitVec 32"
  if e.isAppOfArity ``Complement.complement 3 then
    return mk ``Exp.not #[← reifyExp fn vars (e.getArg! 2)]
  if e.isAppOfArity ``BitVec.rotateLeft 3 then
    return mk ``Exp.rotl #[← reifyExp fn vars (e.getArg! 1), ← closedNat fn (e.getArg! 2) none]
  if !e.hasFVar && (e.isAppOfArity ``OfNat.ofNat 3 || e.isAppOfArity ``BitVec.ofNat 2 ||
      e.isAppOfArity ``NatCast.natCast 3 || e.isAppOfArity ``Nat.cast 3) then
    return mk ``Exp.lit #[← closedLit fn e]
  refuse .capability fn m!"in {fn}, unsupported term{indentExpr e}\n{fragment}"
    (← unsupportedHint e)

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
          let note := m!"a known cause: an operation written with an instance that is not the " ++
            m!"standard one of BitVec 32, which the reader takes for the standard operation"
          refusing .evidence fn (note := some note) <|
            addDecl <| .thmDecl { name := name ++ `denote_eq, levelParams := [], type, value })
        fun e => do
          setEnv env
          throw e

end Evidentc.Frontend.Reify
