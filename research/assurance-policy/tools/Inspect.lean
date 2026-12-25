import Lean

/-!
# Inspection of the compiled environment (section 6 of the preregistration)

Run with `lake env lean --run tools/Inspect.lean <mode> …`:

* `axioms <module>…`: `#print axioms` on every theorem declared in the modules (private ones
  included); exit status 1 if any axiom is outside `propext`, `Classical.choice`, `Quot.sound`.
* `axiomsOf <module> <constant>`: the axioms of one constant, after importing the module.
* `deps <module> <constant> <target>`: whether `target` is among the constants that the value
  and type of `constant` use, transitively; exit status 1 if it is not.
* `refs <module>`: the reference check of the copied path: for each copied definition, the
  constants its value uses, transitively, descending only into constants of the trial
  (`AssurancePolicyTrial.*`); exit status 1 if a library counterpart of a copied definition is
  among them.
-/

open Lean

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The copied definitions (section 6), as names relative to `Evidentc.Realization`. -/
def copied : List Name :=
  [`Request.strict, `Policy.request, `Policy.lists, `Policy.shaped, `Policy.strict?,
   `Policy.allowOwn, `adoptedBy, `adoptedNames, `Plan.policyRequirements, `Plan.checkUnder,
   `Plan.check, `Offer.feasibleCandidate, `Offer.selectFrom, `Offer.selectUnder,
   `Offer.generateUnder]

/-- The library counterparts: the same names under `Evidentc.Realization` or
`Evidentc.Realization.Selection`. -/
def counterparts : List Name :=
  copied.map (`Evidentc.Realization ++ ·) ++ copied.map (`Evidentc.Realization.Selection ++ ·)

/-- The name a constant has in the source: private names without their prefix. -/
def userName (n : Name) : Name := (privateToUserName? n).getD n

def loadEnv (mods : List String) : IO Environment := do
  initSearchPath (← findSysroot)
  importModules (mods.map fun m => { module := m.toName }).toArray {} (trustLevel := 1024)

def axiomsOf (env : Environment) (n : Name) : IO (Array Name) := do
  let (r, _) ← (collectAxioms n : CoreM (Array Name)).toIO
    { fileName := "<inspect>", fileMap := default } { env }
  return r

def moduleOf (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!

/-- The value of a definition, a theorem or an opaque constant. (`ConstantInfo.value?` gives
none for a theorem.) -/
def valueOf : ConstantInfo → Option Expr
  | .defnInfo v => some v.value
  | .thmInfo v => some v.value
  | .opaqueInfo v => some v.value
  | _ => none

def used (ci : ConstantInfo) : List Name :=
  ci.type.getUsedConstants.toList ++ ((valueOf ci).map (·.getUsedConstants.toList)).getD []

/-- Every constant reachable from `n`, descending only where `descend` holds. -/
partial def closure (env : Environment) (descend : Name → Bool) (n : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := [n]
  while !todo.isEmpty do
    match todo with
    | [] => break
    | c :: rest =>
      todo := rest
      if seen.contains c then continue
      seen := seen.insert c
      if c == n || descend c then
        if let some ci := env.find? c then
          todo := used ci ++ todo
  return seen

def main (args : List String) : IO UInt32 := do
  match args with
  | "axioms" :: mods =>
    let env ← loadEnv mods
    let mut count := 0
    let mut bad := 0
    let names := env.constants.fold (init := #[]) fun acc n ci =>
      match ci, moduleOf env n with
      | .thmInfo _, some m => if mods.contains m.toString then acc.push (m, n) else acc
      | _, _ => acc
    let names := names.qsort fun a b => a.1.toString < b.1.toString ||
      (a.1 == b.1 && a.2.toString < b.2.toString)
    for (m, n) in names do
      let ax ← axiomsOf env n
      count := count + 1
      let outside := ax.filter (!allowed.contains ·)
      if !outside.isEmpty then bad := bad + 1
      IO.println s!"{m} {userName n}: {ax.toList}{if outside.isEmpty then "" else " OUTSIDE"}"
    IO.println s!"theorems: {count}; with an axiom outside propext, Classical.choice, Quot.sound: {bad}"
    return if bad == 0 then 0 else 1
  | ["axiomsOf", m, c] =>
    let env ← loadEnv [m]
    IO.println s!"{c}: {(← axiomsOf env c.toName).toList}"
    return 0
  | ["deps", m, c, t] =>
    let env ← loadEnv [m]
    let s := closure env (fun _ => true) c.toName
    let found := s.contains t.toName
    IO.println s!"{c} uses {t} (transitively): {found}; constants reached: {s.size}"
    return if found then 0 else 1
  | ["refs", m] =>
    let env ← loadEnv [m]
    let mut bad := 0
    for c in copied do
      -- The strict entry `Plan.check` is copied as `check` (section 6).
      let n := `AssurancePolicyTrial.Copy ++ (if c == `Plan.check then `check else c)
      if (env.find? n).isNone then
        IO.println s!"{n}: MISSING"
        bad := bad + 1
        continue
      let s := closure env (fun x => (`AssurancePolicyTrial).isPrefixOf x) n
      let hits := s.toList.filter fun x => counterparts.contains (userName x)
      if !hits.isEmpty then bad := bad + 1
      IO.println s!"{n}: {s.size} constants reached; library counterparts: {hits}"
    IO.println s!"{m}: reference check {if bad == 0 then "passes" else "FAILS"}"
    return if bad == 0 then 0 else 1
  | _ =>
    IO.eprintln "usage: Inspect axioms <module>… | axiomsOf <module> <constant> | deps <module> <constant> <target> | refs <module>"
    return 2
