import F2.Registry

/-!
# v2 mitigations (POST HOC, not pre-registered): the R registry with four fixes from the review

A separate registry (own extension, attributes `f2v2_*`) next to v1, which is unchanged. It reuses
v1's helpers (`refuse`, `statement`, `constOf`, `checkAxioms`, `checkGlobal`).

* **M1** (a second plan through a need alias): the duplicate check and `planFor` compare needs
  up to definitional equality (`isDefEq`, default transparency), not by name.
* **M2** (unbounded `t`): `@[f2v2_realizes M]` records the tolerance `t` of `RealizesR M r t`
  (a numeral); a need declares the tolerance it allows (`@[f2v2_need_tol k]`); a plan whose
  relation has `t > k` is refused (`capability`), a plan for a need without a tolerance is refused
  (`precondition`). A second tolerance for the same need, or a tolerance on a declaration that is
  not a `Need`, is refused at registration; two tolerances that meet only through imports are
  refused when read (`internal`) (re-review fix).
* **M3** (`implemented_by`): at registration, the closure of the realization's constants through
  definition values is scanned; a constant with `implemented_by` or `extern` is refused
  (`evidence`) unless a contract `∀ xs, c xs = impl xs` is registered (`@[f2v2_contract]`).
  Constants of the modules `Init`, `Std`, `Lean` are not scanned (core's implementations are
  trusted; stated limit).
* **M4** (modules never imported together): a plan belongs to the module that declares it (its
  Export). `planFor E M need` reads only the plans of `E`, so the answer depends on `E` alone, not
  on what else is imported. Two Exports may choose differently; that is then explicit, not
  detected as a conflict.
-/

namespace F2.V2

open Lean Meta F2.R

inductive VEntry where
  | rel (model real thm : Name) (tol : Nat)
  | compat (need real thm : Name)
  | needTol (need : Name) (tol : Nat)
  | contract (c thm : Name)
  | plan (exp model need real decl : Name)
  deriving Inhabited, Repr, BEq

initialize vregistry : SimplePersistentEnvExtension VEntry (Array VEntry) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl (· ++ ·) #[] }

def ventries : CoreM (Array VEntry) := return vregistry.getState (← getEnv)

def isCore (env : Environment) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | some i => [`Init, `Std, `Lean].any (·.isPrefixOf env.header.moduleNames[i.toNat]!)
  | none => false

/-- M3: constants with `implemented_by` or `extern` reachable from `root` through definition
values, outside the core modules. -/
partial def unsafeImpls (root : Name) : CoreM (List (Name × String)) := do
  let env ← getEnv
  let rec go (todo : List Name) (seen : NameSet) (acc : List (Name × String)) :
      List (Name × String) :=
    match todo with
    | [] => acc
    | c :: rest =>
      if seen.contains c || isCore env c then go rest seen acc else
      let seen := seen.insert c
      let acc := match Compiler.getImplementedBy? env c with
        | some i => (c, s!"implemented_by {i}") :: acc
        | none => if isExtern env c then (c, "extern") :: acc else acc
      let next := match env.find? c with
        | some (.defnInfo d) => d.value.getUsedConstants.toList
        | _ => []
      go (next ++ rest) seen acc
  return (go [root] {} []).reverse

def checkImpls (decl r : Name) : CoreM Unit := do
  let es ← ventries
  let bad := (← unsafeImpls r).filter fun (c, _) => !es.any fun | .contract c' _ => c' == c | _ => false
  unless bad.isEmpty do
    refuse .evidence m!"`{decl}`: `{r}` reaches {bad} with no registered contract"

/-- M1: the plans of the Export `ex` for `m` whose need is definitionally equal to `need`. -/
def plansFor (ex m need : Name) : MetaM (List Name) := do
  let mut out := []
  for e in ← ventries do
    if let .plan ex' m' n' _ d := e then
      if ex' == ex && m' == m && (← isDefEq (.const n' []) (.const need [])) then out := d :: out
  return out.reverse

/-- M2: the tolerances declared for `need` (up to definitional equality, as M1), sorted. Two or
more are refused by the readers, so the answer does not depend on which was imported first. -/
def needTols (need : Name) : MetaM (List Nat) := do
  let mut out := []
  for e in ← ventries do
    if let .needTol n k := e then
      if n == need || (← isDefEq (.const n []) (.const need [])) then out := k :: out
  return (out.toArray.qsort (· < ·)).toList

/-- M2: the unique tolerance of `need`, or why there is none. -/
def needTol? (need : Name) : MetaM (Except String Nat) := do
  match ← needTols need with
  | [k] => return .ok k
  | [] => return .error s!"refused ({kindName .precondition}): `{need}` declares no tolerance"
  | ks => return .error s!"refused ({kindName .internal}): `{need}` has several tolerances {ks}"

syntax (name := f2v2_realizes) "f2v2_realizes " ident : attr
syntax (name := f2v2_compat) "f2v2_compat" : attr
syntax (name := f2v2_need_tol) "f2v2_need_tol " num : attr
syntax (name := f2v2_contract) "f2v2_contract" : attr
syntax (name := f2v2_plan) "f2v2_plan" : attr

initialize registerBuiltinAttribute {
  name := `f2v2_realizes, descr := "F2 v2: `RealizesR M r t`, recording `t`"
  add := fun decl stx kind => do
    checkGlobal decl kind
    let model ← Elab.realizeGlobalConstNoOverloadWithInfo stx[1]
    let (head, args) ← statement decl
    unless head == ``RealizesR && args.size == 5 do
      refuse .precondition m!"the statement of `{decl}` is not `RealizesR _ _ _`"
    unless args[2]!.isConstOf model do
      refuse .capability m!"`{decl}` relates its realization to `{args[2]!}`, not to `{model}`"
    let r ← constOf "realization" decl args[3]!
    let some t ← MetaM.run' (evalNat args[4]!) |
      refuse .precondition m!"`{decl}`: the tolerance must be a numeral, not {args[4]!}"
    checkAxioms decl
    checkImpls decl r
    modifyEnv (vregistry.addEntry · (.rel model r decl t)) }

initialize registerBuiltinAttribute {
  name := `f2v2_compat, descr := "F2 v2: `Compatible need r`"
  add := fun decl _ kind => do
    checkGlobal decl kind
    let (head, args) ← statement decl
    unless head == ``Compatible && args.size == 5 do
      refuse .precondition m!"the statement of `{decl}` is not `Compatible _ _`"
    let need ← constOf "need" decl args[3]!
    let r ← constOf "realization" decl args[4]!
    checkAxioms decl
    modifyEnv (vregistry.addEntry · (.compat need r decl)) }

initialize registerBuiltinAttribute {
  name := `f2v2_need_tol, descr := "F2 v2: the tolerance (in model units) a need allows"
  add := fun decl stx kind => do
    checkGlobal decl kind
    let some k := stx[1].isNatLit? | refuse .precondition m!"`{decl}`: expected a numeral"
    unless (← getConstInfo decl).type.getAppFn.isConstOf ``Need do
      refuse .precondition m!"`{decl}` is not a `Need` (its type is {(← getConstInfo decl).type})"
    let prior ← MetaM.run' (needTols decl)
    unless prior.isEmpty do
      refuse .internal m!"`{decl}` (or a need equal to it) already has a tolerance: {prior}"
    modifyEnv (vregistry.addEntry · (.needTol decl k)) }

initialize registerBuiltinAttribute {
  name := `f2v2_contract, descr := "F2 v2: a contract `∀ xs, c xs = impl xs` for `implemented_by`"
  add := fun decl _ kind => do
    checkGlobal decl kind
    let ty := (← getConstInfo decl).type
    let some c ← MetaM.run' (forallTelescope ty fun _ body => do
      let some (_, lhs, rhs) := body.eq? | return none
      let some c := lhs.getAppFn.constName? | return none
      let some i := Compiler.getImplementedBy? (← getEnv) c | return none
      return if rhs.getAppFn.isConstOf i then some c else none) |
      refuse .precondition m!"`{decl}` is not `∀ xs, c xs = impl xs` for an `implemented_by` pair"
    checkAxioms decl
    modifyEnv (vregistry.addEntry · (.contract c decl)) }

initialize registerBuiltinAttribute {
  name := `f2v2_plan, descr := "F2 v2: the plan of this module (its Export) for a model and need"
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
    let es ← ventries
    let some t := es.findSome? (fun | .rel m' r' t' k => if m' == m && r' == r && t' == rel then some k
                                                     else none | _ => none) |
      refuse .capability m!"`{rel}` is not registered as a relation of `{r}` to `{m}`"
    unless es.contains (.compat need r compat) do
      refuse .capability m!"`{compat}` is not registered as compatibility of `{r}` with `{need}`"
    let k ← match ← MetaM.run' (needTol? need) with
      | .ok k => pure k
      | .error msg => throwError msg
    unless t ≤ k do
      refuse .capability m!"`{rel}` relates `{r}` to `{m}` within {t}; `{need}` allows {k}"
    let ex ← getMainModule
    let prior ← MetaM.run' (plansFor ex m need)
    unless prior.isEmpty do
      refuse .internal m!"Export `{ex}` already has a plan for `{m}` and a need equal to `{need}`: {prior}"
    checkAxioms decl
    checkImpls decl r
    logInfo m!"plan `{decl}` of Export `{ex}`: {m} for {need} uses {r} (within {t} ≤ {k})"
    modifyEnv (vregistry.addEntry · (.plan ex m need r decl)) }

/-- What a consumer reads: the unique plan of the Export `ex` for `m` and a need equal to `need`. -/
def planFor (ex m need : Name) : MetaM String := do
  match ← plansFor ex m need with
  | [d] => return s!"plan {d}"
  | [] => return s!"refused ({kindName .capability}): Export {ex} has no plan"
  | ds => return s!"refused ({kindName .internal}): several plans {ds}"

end F2.V2
