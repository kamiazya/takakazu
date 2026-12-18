import Lean
import F3.Base

/-!
# Mechanism R: attributes and an environment extension (copied from F2; F3 edits marked `F3:`)

Three attributes record declaration names in one `SimplePersistentEnvExtension`. Each checks
the declaration's statement at registration and refuses with a `Refusal.Kind` (reused, P):

* `@[f3_realizes M]` on a theorem whose statement is `Realizes M r rel`: `M` must be the very
  constant given (name equality, not definitional equality), `r` a named realization, and `rel`
  an application of a relation kind in `relKinds` (F3). Records `(M, r, theorem, rel)`.
* `@[f3_claim M]` (F3) on a theorem whose statement is a claim kind of `claimKinds`. Records
  `(kind, M, subject, theorem)`; `ClaimExact` is refused unless its carrier is exact (`exactCarriers`).
* `@[f3_compat]` on a theorem `Compatible need r` with `need`, `r` named. Records
  `(need, r, theorem)`.
* `@[f3_plan]` on a definition `Candidate M need := ⟨r, rel, relOk, sound, compat⟩`: `relOk` and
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

namespace F3.R

open Lean Meta

abbrev Kind := Evidentc.Transform.Refusal.Kind

inductive Entry where
  | rel (model real thm : Name) (relation : String)
  | compat (need real thm : Name)
  | plan (model need real decl : Name)
  /-- F3: a claim of kind `kind` about the procedure `subject`, for the model `model`. -/
  | claim (kind model subject thm : Name)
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

/-- F3: the relation kinds accepted in `Realizes`. -/
def relKinds : List Name := [``Rel.exact, ``Rel.within]
/-- F3: the claim kinds, with the evidence level each one carries. -/
def claimKinds : List (Name × String) :=
  [(``ClaimExact, "proof (every input)"), (``ClaimErrorOnSample, "kernel-decided on a finite sample"),
   (``ClaimBitsOnSample, "kernel-decided on a finite sample")]
/-- F3: the carriers on which `ClaimExact` (kind (i)) is accepted. POST HOC (review R1): `Rat`
only; v1 also accepted `Int` and `Nat`, which let a sampled check over `Fin 48 → Nat` pass as a
"proof". A sampled check over `Fin n → Rat` would still pass: the kind is read from the head. -/
def exactCarriers : List Name := [``Rat]

/-- F3, POST HOC (review R1): refuses a sample that reduces to `[]`. Nothing else about the
sample, the reference or the bound is checked or recorded. -/
def checkNonEmpty (decl : Name) (xs : Expr) : CoreM Unit := do
  let e ← MetaM.run' (whnf xs)
  if e.isAppOf ``List.nil then
    refuse .precondition m!"`{decl}`: the sample is empty"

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
  return (← entries).any fun | .rel m' r' t' _ => m' == m && r' == r && t' == t | _ => false

def hasCompat (n r t : Name) : CoreM Bool :=
  return (← entries).contains (.compat n r t)

/-- The realizations with a registered relation to `m` and a registered compatibility with
`need`, sorted by name (independent of the order of registration and of imports). -/
def candidates (m need : Name) : CoreM (List Name) := do
  let es ← entries
  let rs := es.toList.filterMap fun | .rel m' r _ _ => if m' == m then some r else none | _ => none
  let ok := rs.filter fun r => es.any fun | .compat n r' _ => n == need && r' == r | _ => false
  return (ok.eraseDups.toArray.qsort (·.toString < ·.toString)).toList

/-- The registered plans for a model and need, as `(realization, plan declaration)`. -/
def plans (m need : Name) : CoreM (List (Name × Name)) := do
  return (← entries).toList.filterMap fun
    | .plan m' n' r d => if m' == m && n' == need then some (r, d) else none
    | _ => none

syntax (name := f3_realizes) "f3_realizes " ident : attr
syntax (name := f3_compat) "f3_compat" : attr
syntax (name := f3_plan) "f3_plan" : attr
syntax (name := f3_claim) "f3_claim " ident : attr

initialize registerBuiltinAttribute {
  name := `f3_realizes
  descr := "F3: register a realization theorem `Realizes M r rel` for the model `M`"
  applicationTime := .afterTypeChecking
  add := fun decl stx kind => do
    checkGlobal decl kind
    let model ← Elab.realizeGlobalConstNoOverloadWithInfo stx[1]
    let (head, args) ← statement decl
    unless head == ``Realizes && args.size == 7 do
      refuse .precondition m!"the statement of `{decl}` is not `Realizes _ _ _`"
    unless args[4]!.isConstOf model do
      refuse .capability m!"`{decl}` relates its realization to `{args[4]!}`, not to `{model}`"
    let r ← constOf "realization" decl args[5]!
    let rel := args[6]!.consumeMData
    unless rel.getAppFn.isConst && relKinds.contains rel.getAppFn.constName! do
      refuse .precondition m!"`{decl}`: the relation `{rel}` is not one of {relKinds}"
    checkAxioms decl
    let relStr := toString (← MetaM.run' (ppExpr rel))
    modifyEnv (registry.addEntry · (.rel model r decl relStr)) }

initialize registerBuiltinAttribute {
  name := `f3_compat
  descr := "F3: register a theorem `Compatible need r`"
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
  name := `f3_plan
  descr := "F3: register the explicit choice of a realization for a model and a need"
  applicationTime := .afterTypeChecking
  add := fun decl _ kind => do
    checkGlobal decl kind
    let (head, args) ← statement decl
    unless head == ``Candidate && args.size == 5 do
      refuse .precondition m!"the type of `{decl}` is not `Candidate _ _`"
    let m ← constOf "model" decl args[3]!
    let need ← constOf "need" decl args[4]!
    let some v := (← getConstInfo decl).value? | refuse .precondition m!"`{decl}` has no value"
    let v ← MetaM.run' (whnf v)
    unless v.getAppFn.isConstOf ``Candidate.mk && v.getAppNumArgs == 10 do
      refuse .precondition m!"the value of `{decl}` is not `Candidate.mk …`"
    let vs := v.getAppArgs
    let r ← constOf "realization" decl vs[5]!
    let rel ← constOf "relation" decl vs[7]!
    let compat ← constOf "compatibility" decl vs[9]!
    unless ← hasRel m r rel do
      refuse .capability m!"`{rel}` is not registered as a relation of `{r}` to `{m}`"
    unless ← hasCompat need r compat do
      refuse .capability m!"`{compat}` is not registered as compatibility of `{r}` with `{need}`"
    let prior ← plans m need
    unless prior.isEmpty do
      refuse .internal m!"a plan for `{m}` and `{need}` is already registered: {prior.map (·.2)}"
    checkAxioms decl
    let others := (← candidates m need).filter (· != r)
    let relStr := (← entries).findSome? fun | .rel _ _ t s => if t == rel then some s else none | _ => none
    logInfo m!"plan `{decl}`: {m} for {need} uses {r} under {relStr.getD "?"}; other registered candidates: {others}"
    modifyEnv (registry.addEntry · (.plan m need r decl)) }

/-- F3: register a claim of one of `claimKinds` about a procedure. For `ClaimExact` and
`ClaimErrorOnSample` the model is read from the statement and must be `M`; `ClaimBitsOnSample`
does not mention a model, so `M` is recorded as given (not checked). -/
initialize registerBuiltinAttribute {
  name := `f3_claim
  descr := "F3: register a claim (exact, error on a sample, bits on a sample) for the model `M`"
  applicationTime := .afterTypeChecking
  add := fun decl stx kind => do
    checkGlobal decl kind
    let model ← Elab.realizeGlobalConstNoOverloadWithInfo stx[1]
    let (head, args) ← statement decl
    unless claimKinds.any (·.1 == head) do
      refuse .precondition m!"the statement of `{decl}` is not one of the claim kinds {claimKinds.map (·.1)}"
    let (mArg?, pArg) ← match head, args.size with
      | ``ClaimExact, 4 => do
        let carrier := args[1]!.consumeMData
        unless carrier.isConst && exactCarriers.contains carrier.constName! do
          refuse .capability m!"`{decl}` claims exact equality over `{carrier}`, which is not an exact carrier {exactCarriers}"
        pure (some args[2]!, args[3]!)
      | ``ClaimErrorOnSample, 4 => do checkNonEmpty decl args[2]!; pure (some args[0]!, args[1]!)
      | ``ClaimBitsOnSample, 2 => do checkNonEmpty decl args[1]!; pure (none, args[0]!)
      | _, _ => refuse .precondition m!"`{decl}`: unexpected arguments of `{head}`"
    if let some mArg := mArg? then
      unless mArg.isConstOf model do
        refuse .capability m!"`{decl}` is a claim about `{mArg}`, not about `{model}`"
    let subj ← constOf "procedure" decl pArg
    checkAxioms decl
    modifyEnv (registry.addEntry · (.claim head model subj decl)) }

/-- F3: the registered claims for a model, as `kind (evidence level): subject by theorem`, sorted. -/
def claimsFor (m : Name) : CoreM (List String) := do
  let cs := (← entries).toList.filterMap fun
    | .claim k m' p t => if m' == m then
        some s!"{k.getString!} ({((claimKinds.lookup k).getD "?")}): {p} by {t}" else none
    | _ => none
  return (cs.toArray.qsort (· < ·)).toList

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
    | .rel m r _ _ => s!"rel {m.getString!}:{r.getString!}"
    | .compat n r _ => s!"compat {n.getString!}:{r.getString!}"
    | .plan m n r _ => s!"plan {m.getString!}/{n.getString!}:{r.getString!}"
    | .claim k m p _ => s!"claim {k.getString!} {m.getString!}:{p.getString!}"

end F3.R
