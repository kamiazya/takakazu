/-
Trial 6's Lean meta instruments (PREREGISTRATION.md): the identity check IS with its three
negative controls, the closure check SC of the soundness rows with its two negative controls,
DP (descriptive) with its negative control, and (descriptive) the direct constants of the five
proofs against the forbidden list of the proof-style rule.

Usage (from the root of the trial package, where `OfferTrial.T6Scratch` is built):
  lake env lean --run mains/T6Meta.lean

It imports `OfferTrial.T6Scratch` (which imports `OfferTrial.T6` and the library) into a fresh
environment, as tool E does, and prints one line per check, beginning with `PASS `, `FAIL ` or
`INCOMPLETE ` for the rows and the controls, and `DP `, `SC-path ` or `FORBIDDEN-CHECK ` for what
is descriptive.
Written for Lean 4 v4.36.0 against core APIs only (`import Lean`).
-/
import Lean

open Lean Meta

/-- A name from dot-separated components, each taken as a string component. -/
def strName (s : String) : Name :=
  (s.splitOn ".").foldl (fun n c => Name.mkStr n c) Name.anonymous

def rz (s : String) : Name := strName ("Evidentc.Realization." ++ s)
def ot (s : String) : Name := strName ("OfferTrial." ++ s)

/-- The five theorems T_j of E′, with the statement Stmt_j that IS compares each with. -/
def five : List (String × Name × Name) := [
  ("T3x", rz "Candidate.excluded_of_own_unsatisfied", ot "Stmt3x"),
  ("T3m", rz "Candidate.assurance_met_of_satisfied", ot "Stmt3m"),
  ("T4a", rz "Candidate.unmet_own_first", ot "Stmt4a"),
  ("T4b", rz "Candidate.unmet_profile_last", ot "Stmt4b"),
  ("T8", rz "Candidate.own_met_of_exclusions_nil", ot "Stmt8")
]

/-- The negative controls of IS: each must be rejected. -/
def isControls : List (String × Name × Name) := [
  ("Stmt4a with <:+ against T4a", rz "Candidate.unmet_own_first", ot "ISneg_Stmt4a"),
  ("Stmt3x with {p} before {q} against T3x", rz "Candidate.excluded_of_own_unsatisfied",
    ot "ISneg_Stmt3x"),
  ("Stmt8 with (q) explicit against T8", rz "Candidate.own_met_of_exclusions_nil",
    ot "ISneg_Stmt8")
]

def ppWidth : Nat := 1000

def oneLine (s : String) : String :=
  " ".intercalate ((s.splitOn "\n").map fun l => (l.dropWhile Char.isWhitespace).toString)

def ppOneLine (e : Expr) : MetaM String := do
  return oneLine ((← ppExpr e).pretty ppWidth)

/-! ## IS -/

/-- `fun p c => Candidate.facts p c`. -/
def factsLam : Expr :=
  .lam `p (mkConst (strName "Evident.Verification.Assurance.Profile"))
    (.lam `c (mkConst (rz "Selection.Candidate"))
      (mkApp2 (mkConst (rz "Selection.Candidate.facts")) (.bvar 1) (.bvar 0)) .default)
    .default

/-- `Stmt_j (fun p c => Candidate.facts p c)`, with `Stmt_j` unfolded by `deltaExpand`
restricted to that one constant, then `headBeta` at every application of a lambda (the
abstracted `F`), then `instantiateMVars`. -/
def stmtAtFacts (stmt : Name) : MetaM Expr := do
  let e ← deltaExpand (mkApp (mkConst stmt) factsLam) (· == stmt)
  let e := e.replace fun x => if x.isApp && x.getAppFn.isLambda then some x.headBeta else none
  instantiateMVars e

/-- The binder information agrees at every `forallE` (and `lam`), walking both expressions in
lockstep, through the domains (the binders nested in hypotheses) and the bodies, and through
applications, metadata, `let` and projections. Where the shapes differ, `Expr.eqv` decides. -/
partial def binderInfoAgrees : Expr → Expr → Bool
  | a@(.forallE _ t1 b1 _), b@(.forallE _ t2 b2 _) =>
    a.binderInfo == b.binderInfo && binderInfoAgrees t1 t2 && binderInfoAgrees b1 b2
  | a@(.lam _ t1 b1 _), b@(.lam _ t2 b2 _) =>
    a.binderInfo == b.binderInfo && binderInfoAgrees t1 t2 && binderInfoAgrees b1 b2
  | .app f1 x1, .app f2 x2 => binderInfoAgrees f1 f2 && binderInfoAgrees x1 x2
  | .mdata _ e1, .mdata _ e2 => binderInfoAgrees e1 e2
  | .letE _ t1 v1 b1 _, .letE _ t2 v2 b2 _ =>
    binderInfoAgrees t1 t2 && binderInfoAgrees v1 v2 && binderInfoAgrees b1 b2
  | .proj _ _ e1, .proj _ _ e2 => binderInfoAgrees e1 e2
  | _, _ => true

/-- (types agree by `Expr.eqv`, binder information agrees). -/
def identity (thm stmt : Name) : MetaM (Bool × Bool × String × String) := do
  let t ← instantiateMVars (← getConstInfo thm).type
  let s ← stmtAtFacts stmt
  return (t.eqv s, binderInfoAgrees t s, ← ppOneLine t, ← ppOneLine s)

def runIS : MetaM Unit := do
  IO.println "== IS: the type of T_j against Stmt_j (fun p c => Candidate.facts p c)"
  for (label, thm, stmt) in five do
    let (eqv, bi, t, s) ← identity thm stmt
    IO.println s!"IS {label}: type of {thm}: {t}"
    IO.println s!"IS {label}: {stmt} at Candidate.facts: {s}"
    if eqv && bi then IO.println s!"PASS IS {label}: Expr.eqv and the binder information agree"
    else IO.println s!"FAIL IS {label}: Expr.eqv {eqv}, binder information {bi}"
  IO.println "== IS: negative controls (each must be rejected)"
  let mut ok := true
  for (label, thm, stmt) in isControls do
    let (eqv, bi, _, s) ← identity thm stmt
    IO.println s!"IS control {label}: {s}"
    if eqv && bi then
      ok := false
      IO.println s!"FAIL IS control {label}: accepted (Expr.eqv {eqv}, binder information {bi})"
    else IO.println s!"PASS IS control {label}: rejected (Expr.eqv {eqv}, binder information {bi})"
  if ok then IO.println "PASS IS negative controls: all three rejected"
  else IO.println "FAIL IS negative controls: IS is unfit"

/-! ## SC -/

/-- The value of a constant that has one (definition, theorem, opaque). -/
def valueOf : ConstantInfo → Option Expr
  | .defnInfo v => some v.value
  | .thmInfo v => some v.value
  | .opaqueInfo v => some v.value
  | _ => none

/-- Axioms, inductive types, constructors, recursors and quotient primitives: no value to
walk. -/
def isLeaf : ConstantInfo → Bool
  | .axiomInfo _ | .inductInfo _ | .ctorInfo _ | .recInfo _ | .quotInfo _ => true
  | _ => false

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient primitive"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

/-- The constants of a constant's type and of its value. -/
def constsOf (ci : ConstantInfo) : Array Name :=
  match valueOf ci with
  | some v => ci.type.getUsedConstants ++ v.getUsedConstants
  | none => ci.type.getUsedConstants

/-- What SC reports: COR, the five T_j, `Candidate.profile`, `Candidate.facts`, `sorryAx`. -/
def scFlagged : List Name :=
  [ot "COR"] ++ five.map (·.2.1) ++
    [rz "Selection.Candidate.profile", rz "Selection.Candidate.facts", `sorryAx]

partial def pathTo (parent : NameMap Name) (n : Name) (acc : List Name) : List Name :=
  match parent.find? n with
  | some p => pathTo parent p (p :: acc)
  | none => acc

structure SCOut where
  reached : Nat
  /-- Each flagged constant, whether it is a constant of step 1, and its path. -/
  flags : Array (Name × Bool × List Name)
  unfit : Array (Name × String)

/-- SC on one constant: step 1, the constants of its type and value; step 2, the transitive
walk through every theorem and definition reached (trial and library alike, generated and
auxiliary constants included), collecting the constants of each one's type and value. -/
def sc (start : Name) : MetaM SCOut := do
  let env ← getEnv
  let some ci := env.find? start
    | return { reached := 0, flags := #[], unfit := #[(start, "not in the environment")] }
  let step1 := constsOf ci
  let mut seen : NameSet := ({} : NameSet).insert start
  let mut parent : NameMap Name := {}
  let mut queue : Array Name := #[]
  for n in step1 do
    unless seen.contains n do
      seen := seen.insert n
      parent := parent.insert n start
      queue := queue.push n
  let mut flags : Array (Name × Bool × List Name) := #[]
  let mut unfit : Array (Name × String) := #[]
  let mut i := 0
  while i < queue.size do
    let n := queue[i]!
    i := i + 1
    if scFlagged.contains n then
      flags := flags.push (n, step1.contains n, pathTo parent n [n])
    match env.find? n with
    | none => unfit := unfit.push (n, "unknown to the environment")
    | some cn =>
      if isLeaf cn then
        pure ()
      else
        match valueOf cn with
        | none => unfit := unfit.push (n, s!"a {kindOf cn} whose value cannot be read")
        | some _ =>
          for m in constsOf cn do
            unless seen.contains m do
              seen := seen.insert m
              parent := parent.insert m n
              queue := queue.push m
  return { reached := queue.size, flags, unfit }

def printSC (label : String) (o : SCOut) : IO Unit := do
  for (n, s1, path) in o.flags do
    IO.println s!"SC-path {label}: {n} (step {if s1 then 1 else 2}): {" -> ".intercalate (path.map toString)}"
  for (n, why) in o.unfit do
    IO.println s!"SC-unfit {label}: {n}: {why}"
  IO.println s!"SC {label}: {o.reached} constants reached, {o.flags.size} flagged, {o.unfit.size} unfit"

def specRows : List String := ["Spec_T3x", "Spec_T3m", "Spec_T4a", "Spec_T4b", "Spec_T8"]

def runSC : MetaM Unit := do
  IO.println "== SC: negative controls (each must be flagged)"
  let d ← sc (ot "SCneg_direct")
  printSC "SCneg_direct" d
  let dOk := d.unfit.isEmpty && d.flags.any (·.2.1)
  if dOk then IO.println "PASS SC control direct: flagged at step 1"
  else IO.println "FAIL SC control direct: not flagged at step 1 (or unfit)"
  let t ← sc (ot "SCneg_trans")
  printSC "SCneg_trans" t
  let tOk := t.unfit.isEmpty && !t.flags.isEmpty && !t.flags.any (·.2.1)
  if tOk then IO.println "PASS SC control transitive: flagged through the walk of step 2 only"
  else IO.println "FAIL SC control transitive: not flagged through step 2 alone (or unfit)"
  let fit := dOk && tOk
  if fit then IO.println "PASS SC negative controls: both flagged"
  else IO.println "FAIL SC negative controls: SC is unfit (the five soundness rows are incomplete)"
  IO.println "== SC: the soundness rows"
  for r in specRows do
    let o ← sc (ot r)
    printSC r o
    if !fit then IO.println s!"INCOMPLETE SC {r}: SC is unfit"
    else if !o.unfit.isEmpty then IO.println s!"INCOMPLETE SC {r}: SC is unfit for this row"
    else if o.flags.isEmpty then IO.println s!"PASS SC {r}: nothing reported"
    else IO.println s!"FAIL SC {r}: a forbidden constant is reached (the row is falsified)"

/-! ## DP (descriptive) -/

def profileName : Name := rz "Selection.Candidate.profile"

/-- DP on one constant: the constants of its value; then, transitively, those of the value of
each theorem declared in `Evidentc/Realization/Select.lean` (not through definitions). Reports
every reached theorem, the start included, whose own proof term contains `Candidate.profile`. -/
def dp (start : Name) (select : NameSet) : MetaM (Array Name) := do
  let env ← getEnv
  let some ci := env.find? start | return #[]
  let mut reported : Array Name := #[]
  if let some v := valueOf ci then
    if v.getUsedConstants.contains profileName then reported := reported.push start
  let mut seen : NameSet := ({} : NameSet).insert start
  let mut queue : Array Name := #[]
  if let some v := valueOf ci then
    for n in v.getUsedConstants do
      unless seen.contains n do
        seen := seen.insert n
        queue := queue.push n
  let mut i := 0
  while i < queue.size do
    let n := queue[i]!
    i := i + 1
    if let some (.thmInfo v) := env.find? n then
      if v.value.getUsedConstants.contains profileName then reported := reported.push n
      if select.contains n then
        for m in v.value.getUsedConstants do
          unless seen.contains m do
            seen := seen.insert m
            queue := queue.push m
  return reported

def runDP : MetaM Unit := do
  IO.println "== DP (descriptive): theorems reached whose proof contains Candidate.profile"
  let env ← getEnv
  let header := env.header
  let mut select : NameSet := {}
  match header.moduleNames.findIdx? (· == strName "Evidentc.Realization.Select") with
  | some i => for n in header.moduleData[i]!.constNames do select := select.insert n
  | none => IO.println "DP: the module Evidentc.Realization.Select is not in the environment"
  for (label, thm, _) in five do
    let r ← dp thm select
    let others := r.filter (· != thm)
    IO.println s!"DP {label}: reported {r.toList}; {if others.isEmpty then "the proof-style rule is met (only T_j itself, or nothing)" else "OTHER CONSTANTS reported"}"
  let r ← dp (ot "DPneg_T4a") select
  let others := r.filter (· != ot "DPneg_T4a")
  IO.println s!"DP control DPneg_T4a: reported {r.toList}"
  if others.isEmpty then IO.println "DP control: NOT reported (DP's control fails; DP is descriptive)"
  else IO.println "DP control: reported, as it must be"

/-- The lemmas that the five proofs must not use (PREREGISTRATION.md, the proof-style rule). -/
def forbiddenLemmas : List Name :=
  ["Candidate.profile_eq", "Candidate.profile_of_own_nil", "Candidate.facts_of_own_nil",
    "Candidate.facts_claims_perm", "Candidate.excluded_of_no_own_claim_about",
    "Candidate.excluded_of_no_claim_about", "selectWith_chosen_supported"].map rz ++
    [`of_decide_eq_true, `Lean.ofReduceBool]

/-- A constant the proof-style rule forbids: a listed lemma, an equation of `Candidate.facts` or
`Candidate.profile` (a name under either), or a `match_` constant. -/
def forbidden (n : Name) : Bool :=
  forbiddenLemmas.contains n ||
  [rz "Selection.Candidate.facts", rz "Selection.Candidate.profile"].any
    (fun d => d != n && d.isPrefixOf n) ||
  n.components.any (fun c => c.toString.startsWith "match_")

/-- Descriptive: the constants used directly by the proofs of the five, against the forbidden
list. -/
def runForbidden : MetaM Unit := do
  IO.println "== the five proofs against the forbidden list (descriptive; direct constants only)"
  let env ← getEnv
  for (label, thm, _) in five do
    match env.find? thm with
    | none => IO.println s!"FORBIDDEN-CHECK {label}: {thm} is not in the environment"
    | some ci =>
      let used := (valueOf ci).map (·.getUsedConstants) |>.getD #[]
      let bad := used.filter forbidden
      IO.println s!"FORBIDDEN-CHECK {label}: {used.size} constants used; forbidden: {if bad.isEmpty then "none" else toString bad.toList}"

def runAll : MetaM Unit := do
  runIS
  runSC
  runDP
  runForbidden

def main (_ : List String) : IO UInt32 := do
  try
    initSearchPath (← findSysroot)
    let env ← importModules #[({ module := strName "OfferTrial.T6Scratch" } : Import)] {}
    let ctx : Core.Context := {
      fileName := "<t6meta>", fileMap := default, options := {}, maxHeartbeats := 0 }
    let st : Core.State := { env := env }
    let (_, _, _) ← runAll.toIO ctx st
    return 0
  catch e =>
    IO.eprintln s!"t6meta: {e}"
    return 1
