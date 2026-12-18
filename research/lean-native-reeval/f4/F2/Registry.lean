import Lean
import F2.Base

/-!
# Mechanism R: attributes and an environment extension (the registry lives in the environment)

Three attributes record declaration names in one `SimplePersistentEnvExtension`. Each checks
the declaration's statement at registration and refuses with a `Refusal.Kind` (reused, P):

* `@[f2_realizes M]` on a theorem whose statement is `RealizesR M r t`: `M` must be the very
  constant given (name equality, not definitional equality), `r` a named realization. Records
  `(M, r, theorem)`.
* `@[f2_compat]` on a theorem `Compatible need r` with `need`, `r` named. Records
  `(need, r, theorem)`.
* `@[f2_plan]` on a definition `Candidate M need := ⟨r, t, rel, sound, compat⟩`: `rel` and
  `compat` must be theorems registered for `(M, r)` and `(need, r)`; a second plan for the same
  `(M, need)` is refused (`internal`). It reports the other registered candidates for
  `(M, need)`, sorted by name. `planFor` is what a consumer reads; it also refuses two plans
  that come from two imported modules (POST-HOC addition, see the report).

Every registration also refuses a declaration whose axioms go beyond `propext`,
`Classical.choice`, `Quot.sound` (`sorryAx`, a user axiom, `Lean.ofReduceBool`): `evidence`.
Only global registration is accepted (`local`/`scoped` are refused: `precondition`).
`autoSelect` is the automatic choice, for comparison: it accepts only a unique candidate.

The checks run in this module's meta code (trusted, not kernel-checked); the statements they
inspect were kernel-checked when the declarations were added.
-/

namespace F2.R

open Lean Meta

abbrev Kind := Evidentc.Transform.Refusal.Kind

inductive Entry where
  | rel (model real thm : Name)
  | compat (need real thm : Name)
  | plan (model need real decl : Name)
  deriving Inhabited, Repr, BEq

initialize registry : SimplePersistentEnvExtension Entry (Array Entry) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl (· ++ ·) #[] }

def kindName : Kind → String
  | .capability => "capability" | .precondition => "precondition"
  | .evidence => "evidence" | .internal => "internal"

def refuse {α : Type} (k : Kind) (msg : MessageData) : CoreM α :=
  throwError m!"refused ({kindName k}): {msg}"

def stdAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def checkAxioms (decl : Name) : CoreM Unit := do
  let axs ← collectAxioms decl
  let bad := axs.toList.filter (!stdAxioms.contains ·)
  unless bad.isEmpty do
    refuse .evidence m!"`{decl}` depends on {bad}, beyond {stdAxioms}"

def checkGlobal (decl : Name) : AttributeKind → CoreM Unit
  | .global => pure ()
  | _ => refuse .precondition m!"`{decl}`: only global registration is accepted"

/-- The head constant and arguments of a declaration's statement. -/
def statement (decl : Name) : CoreM (Name × Array Expr) := do
  let ty := (← getConstInfo decl).type.consumeMData
  match ty.getAppFn with
  | .const c _ => pure (c, ty.getAppArgs.map (·.consumeMData))
  | _ => refuse .precondition m!"the statement of `{decl}` is not an application of a constant"

def constOf (what : String) (decl : Name) (e : Expr) : CoreM Name :=
  match e.consumeMData.constName? with
  | some n => pure n
  | none => refuse .precondition m!"`{decl}`: the {what} must be a named declaration, not {e}"

def entries : CoreM (Array Entry) := return registry.getState (← getEnv)

def hasRel (m r t : Name) : CoreM Bool :=
  return (← entries).contains (.rel m r t)

def hasCompat (n r t : Name) : CoreM Bool :=
  return (← entries).contains (.compat n r t)

/-- The realizations with a registered relation to `m` and a registered compatibility with
`need`, sorted by name (independent of the order of registration and of imports). -/
def candidates (m need : Name) : CoreM (List Name) := do
  let es ← entries
  let rs := es.toList.filterMap fun | .rel m' r _ => if m' == m then some r else none | _ => none
  let ok := rs.filter fun r => es.any fun | .compat n r' _ => n == need && r' == r | _ => false
  return (ok.eraseDups.toArray.qsort (·.toString < ·.toString)).toList

/-- The registered plans for a model and need, as `(realization, plan declaration)`. -/
def plans (m need : Name) : CoreM (List (Name × Name)) := do
  return (← entries).toList.filterMap fun
    | .plan m' n' r d => if m' == m && n' == need then some (r, d) else none
    | _ => none

syntax (name := f2_realizes) "f2_realizes " ident : attr
syntax (name := f2_compat) "f2_compat" : attr
syntax (name := f2_plan) "f2_plan" : attr

initialize registerBuiltinAttribute {
  name := `f2_realizes
  descr := "F2: register a realization theorem `RealizesR M r t` for the model `M`"
  applicationTime := .afterTypeChecking
  add := fun decl stx kind => do
    checkGlobal decl kind
    let model ← Elab.realizeGlobalConstNoOverloadWithInfo stx[1]
    let (head, args) ← statement decl
    unless head == ``RealizesR && args.size == 5 do
      refuse .precondition m!"the statement of `{decl}` is not `RealizesR _ _ _`"
    unless args[2]!.isConstOf model do
      refuse .capability m!"`{decl}` relates its realization to `{args[2]!}`, not to `{model}`"
    let r ← constOf "realization" decl args[3]!
    checkAxioms decl
    modifyEnv (registry.addEntry · (.rel model r decl)) }

initialize registerBuiltinAttribute {
  name := `f2_compat
  descr := "F2: register a theorem `Compatible need r`"
  applicationTime := .afterTypeChecking
  add := fun decl _ kind => do
    checkGlobal decl kind
    let (head, args) ← statement decl
    unless head == ``Compatible && args.size == 5 do
      refuse .precondition m!"the statement of `{decl}` is not `Compatible _ _`"
    let need ← constOf "need" decl args[3]!
    let r ← constOf "realization" decl args[4]!
    checkAxioms decl
    modifyEnv (registry.addEntry · (.compat need r decl)) }

initialize registerBuiltinAttribute {
  name := `f2_plan
  descr := "F2: register the explicit choice of a realization for a model and a need"
  applicationTime := .afterTypeChecking
  add := fun decl _ kind => do
    checkGlobal decl kind
    let (head, args) ← statement decl
    unless head == ``Candidate && args.size == 3 do
      refuse .precondition m!"the type of `{decl}` is not `Candidate _ _`"
    let m ← constOf "model" decl args[1]!
    let need ← constOf "need" decl args[2]!
    let some v := (← getConstInfo decl).value? | refuse .precondition m!"`{decl}` has no value"
    let v ← MetaM.run' (whnf v)
    unless v.getAppFn.isConstOf ``Candidate.mk && v.getAppNumArgs == 8 do
      refuse .precondition m!"the value of `{decl}` is not `Candidate.mk …`"
    let vs := v.getAppArgs
    let r ← constOf "realization" decl vs[3]!
    let rel ← constOf "relation" decl vs[5]!
    let compat ← constOf "compatibility" decl vs[7]!
    unless ← hasRel m r rel do
      refuse .capability m!"`{rel}` is not registered as a relation of `{r}` to `{m}`"
    unless ← hasCompat need r compat do
      refuse .capability m!"`{compat}` is not registered as compatibility of `{r}` with `{need}`"
    let prior ← plans m need
    unless prior.isEmpty do
      refuse .internal m!"a plan for `{m}` and `{need}` is already registered: {prior.map (·.2)}"
    checkAxioms decl
    let others := (← candidates m need).filter (· != r)
    logInfo m!"plan `{decl}`: {m} for {need} uses {r}; other registered candidates: {others}"
    modifyEnv (registry.addEntry · (.plan m need r decl)) }

/-- Automatic choice, for comparison: the unique registered candidate, or a refusal. -/
def autoSelect (m need : Name) : CoreM String := do
  match ← candidates m need with
  | [r] => return s!"selected {r}"
  | [] => return s!"refused ({kindName .capability}): no registered candidate"
  | rs => return s!"refused ({kindName .precondition}): ambiguous, candidates {rs}"


/-- The plan a consumer reads: the unique registered plan, or a refusal. Plans registered in two
modules that are both imported are only detected here (`internal`). -/
def planFor (m need : Name) : CoreM String := do
  match ← plans m need with
  | [(r, d)] => return s!"plan {d} uses {r}"
  | [] => return s!"refused ({kindName .capability}): no plan"
  | ps => return s!"refused ({kindName .internal}): several plans {(ps.map (·.2.toString)).toArray.qsort (· < ·)}"

/-- The raw registration order (as the extension stores it), for the import-order control. -/
def rawOrder : CoreM (List String) := do
  return (← entries).toList.map fun
    | .rel m r _ => s!"rel {m.getString!}:{r.getString!}"
    | .compat n r _ => s!"compat {n.getString!}:{r.getString!}"
    | .plan m n r _ => s!"plan {m.getString!}/{n.getString!}:{r.getString!}"

end F2.R
