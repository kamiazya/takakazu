/-
Trial 7's Lean meta instruments (PREREGISTRATION.md, sections 6.4 and 7): the identity check IS
and the closure check SC. A port of trial 6's `mains/T6Meta.lean` (`8c213a9`), with the same IS
(`deltaExpand` restricted to the statement constants, then `headBeta` at each application of a
lambda, then `Expr.eqv` and the binder-information walk) and the same SC (step 1, the constants
of the start's type and value; step 2, the transitive walk through every constant with a value),
taking the rows as data instead of trial 6's fixed names. DP and the forbidden-lemma list of trial
6 are not ported (no row of trial 7 uses them).

Usage (from the root of the trial package):
  lake env lean --run mains/T7Meta.lean fixtures   -- at `main`, module OfferTrial.T7Fixtures
  lake env lean --run mains/T7Meta.lean rows       -- at F, module OfferTrial.T7Stmt (IS)
  lake env lean --run mains/T7Meta.lean spec ROW   -- at F, OfferTrial.SpecT.ROW and T7Fixtures (SC)

IS reads only `T7Stmt.lean` (the statements and the listed theorems), so no outcome row can stop
it. SC runs on one soundness row at a time (ROW: DU, DF, CC, PS or AE), so a row that does not
elaborate stops only its own check.

Prints one line per check, beginning with `PASS `, `FAIL ` or `INCOMPLETE `; `SC-path` and
`SC-unfit` lines are descriptive. Exits 0 when no line is `FAIL` or `INCOMPLETE`, 1 otherwise,
and 2 on a usage error. SC at F runs on the soundness rows of `SpecT/*.lean` that P3 wrote; the
others are open (p3/README.md, "Open").
Written for Lean 4 v4.36.0 against core APIs only (`import Lean`). Not elaborated when written.
-/
import Lean

-- TODO-P1c: set to 4 times the largest calibrated need, rounded up (DECISIONS.md item 6).
set_option maxRecDepth 8192
-- TODO-P1c: set to 4 times the largest calibrated need, rounded up (DECISIONS.md item 6).
set_option maxHeartbeats 400000

open Lean Meta

def strName (s : String) : Name :=
  (s.splitOn ".").foldl (fun n c => Name.mkStr n c) Name.anonymous

def rz (s : String) : Name := strName ("Evidentc.Realization." ++ s)
def t7 (s : String) : Name := strName ("Evidentc.Realization.Trial7." ++ s)
def fx (s : String) : Name := strName ("Trial7Fixtures." ++ s)
def asr (s : String) : Name := strName ("Evident.Verification.Assurance." ++ s)

/-- An IS row: a label, the listed theorem, the `IS_*` definition (a statement at F's own
functions), and the statement constants that `deltaExpand` unfolds. -/
structure ISRow where
  label : String
  thm : Name
  isDef : Name
  stmts : List Name

/-- The IS rows at F (one for each listed theorem a negation of `Neg/` is written against). -/
def rowsF : List ISRow := [
  ⟨"A1 decideFit_unknown", rz "decideFit_unknown", t7 "IS_DU", [t7 "StmtDU"]⟩,
  ⟨"A2 decideFit_fits_iff", rz "decideFit_fits_iff", t7 "IS_DF", [t7 "StmtDF"]⟩,
  ⟨"A3 coverCheck_covered", rz "coverCheck_covered", t7 "IS_CC", [t7 "StmtCC"]⟩,
  ⟨"A4 Offer.plan?_some_iff", rz "Offer.plan?_some_iff", t7 "IS_PS", [t7 "StmtPS"]⟩,
  ⟨"A5-A7 Offer.asks_link", rz "Offer.asks_link", t7 "IS_AL", [t7 "StmtAL"]⟩,
  ⟨"A5 Offer.asks_eq", rz "Offer.asks_eq", t7 "IS_AE", [t7 "StmtAE"]⟩,
  ⟨"A8 Offer.values_entry", rz "Offer.values_entry", t7 "IS_VE", [t7 "StmtVE"]⟩,
  ⟨"A9 siteCode_injective", rz "siteCode_injective", t7 "IS_SI", []⟩,
  ⟨"A10 CandidateId.encode_injective", rz "CandidateId.encode_injective", t7 "IS_EI", []⟩,
  ⟨"A11 KeyOrder.least_eq_some_iff", rz "KeyOrder.least_eq_some_iff", t7 "IS_LS", [t7 "StmtLS"]⟩,
  ⟨"A12 selectWith_duplicateKeys_iff", rz "selectWith_duplicateKeys_iff", t7 "IS_DK",
    [t7 "StmtDK"]⟩,
  ⟨"O6 FeasibleOffer.check_of_valid", rz "FeasibleOffer.check_of_valid", t7 "IS_CV",
    [t7 "StmtCV"]⟩,
  ⟨"O6 O8′ Offer.selectFeasible_ok", rz "Offer.selectFeasible_ok", t7 "IS_SF", [t7 "StmtSF"]⟩,
  ⟨"O7 Offer.generate_own_support", rz "Offer.generate_own_support", t7 "IS_GOS",
    [t7 "StmtGOS"]⟩
]

def thmFix : Name := asr "check_unmet_iff"

def isPositive : ISRow := ⟨"fixture", thmFix, fx "IS_fix", [fx "ISfix_Stmt"]⟩

/-- The negative controls of IS (section 6.4): each must be rejected. -/
def isControls : List ISRow := [
  ⟨"a changed relation (↔ to →)", thmFix, fx "IS_negRel", [fx "ISneg_Rel"]⟩,
  ⟨"a swapped binder order ({p} before {cs})", thmFix, fx "IS_negOrder", [fx "ISneg_Order"]⟩,
  ⟨"an explicit binder ((cs))", thmFix, fx "IS_negExplicit", [fx "ISneg_Explicit"]⟩
]

def ppWidth : Nat := 1000

def oneLine (s : String) : String :=
  " ".intercalate ((s.splitOn "\n").map fun l => (l.dropWhile Char.isWhitespace).toString)

def ppOneLine (e : Expr) : MetaM String := do
  return oneLine ((← ppExpr e).pretty ppWidth)

/-! ## IS -/

/-- The value of the `IS_*` definition, with the statement constants unfolded by `deltaExpand`
restricted to them, then `headBeta` at every application of a lambda, then
`instantiateMVars`. -/
def stmtAt (r : ISRow) : MetaM Expr := do
  let some (.defnInfo v) := (← getEnv).find? r.isDef
    | throwError "{r.isDef} is not a definition in the environment"
  let e ← deltaExpand v.value (r.stmts.contains ·)
  let e := e.replace fun x => if x.isApp && x.getAppFn.isLambda then some x.headBeta else none
  instantiateMVars e

/-- Trial 6's walk: the binder information agrees at every `forallE` and `lam`, in lockstep. -/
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
def identity (r : ISRow) : MetaM (Bool × Bool × String × String) := do
  let t ← instantiateMVars (← getConstInfo r.thm).type
  let s ← stmtAt r
  return (t.eqv s, binderInfoAgrees t s, ← ppOneLine t, ← ppOneLine s)

/-- IS on rows that must be accepted; returns the number of failures. -/
def runISAccept (rows : List ISRow) : MetaM Nat := do
  let mut fails := 0
  for r in rows do
    try
      let (eqv, bi, t, s) ← identity r
      IO.println s!"IS {r.label}: type of {r.thm}: {t}"
      IO.println s!"IS {r.label}: {r.isDef}: {s}"
      if eqv && bi then IO.println s!"PASS IS {r.label}: Expr.eqv and the binder information agree"
      else
        fails := fails + 1
        IO.println s!"FAIL IS {r.label}: Expr.eqv {eqv}, binder information {bi}"
    catch e =>
      fails := fails + 1
      IO.println s!"INCOMPLETE IS {r.label}: {← e.toMessageData.toString}"
  return fails

/-- IS on its negative controls; returns the number of controls accepted (each a failure). -/
def runISControls : MetaM Nat := do
  let mut fails := 0
  for r in isControls do
    try
      let (eqv, bi, _, s) ← identity r
      IO.println s!"IS control {r.label}: {s}"
      if eqv && bi then
        fails := fails + 1
        IO.println s!"FAIL IS control {r.label}: accepted (Expr.eqv {eqv}, binder information {bi})"
      else IO.println s!"PASS IS control {r.label}: rejected (Expr.eqv {eqv}, binder information {bi})"
    catch e =>
      fails := fails + 1
      IO.println s!"INCOMPLETE IS control {r.label}: {← e.toMessageData.toString}"
  return fails

/-! ## SC (trial 6's walk, with the flagged list as an argument) -/

def valueOf : ConstantInfo → Option Expr
  | .defnInfo v => some v.value
  | .thmInfo v => some v.value
  | .opaqueInfo v => some v.value
  | _ => none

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

def constsOf (ci : ConstantInfo) : Array Name :=
  match valueOf ci with
  | some v => ci.type.getUsedConstants ++ v.getUsedConstants
  | none => ci.type.getUsedConstants

partial def pathTo (parent : NameMap Name) (n : Name) (acc : List Name) : List Name :=
  match parent.find? n with
  | some p => pathTo parent p (p :: acc)
  | none => acc

structure SCOut where
  reached : Nat
  flags : Array (Name × Bool × List Name)
  unfit : Array (Name × String)

def sc (flagged : List Name) (start : Name) : MetaM SCOut := do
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
    if flagged.contains n then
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

def scFlaggedFix : List Name := [asr "check", asr "check_unmet_iff", `sorryAx]

/-- SC's self-test on the fixtures; returns the number of failures. -/
def runSCFixtures : MetaM Nat := do
  let mut fails := 0
  let c ← sc scFlaggedFix (fx "SCfix_clean")
  printSC "SCfix_clean" c
  if c.unfit.isEmpty && c.flags.isEmpty then IO.println "PASS SC fixture clean: nothing reported"
  else
    fails := fails + 1
    IO.println "FAIL SC fixture clean: reported (or unfit)"
  let d ← sc scFlaggedFix (fx "SCfix_direct")
  printSC "SCfix_direct" d
  if d.unfit.isEmpty && d.flags.any (·.2.1) then IO.println "PASS SC control direct: flagged at step 1"
  else
    fails := fails + 1
    IO.println "FAIL SC control direct: not flagged at step 1 (or unfit)"
  let t ← sc scFlaggedFix (fx "SCfix_trans")
  printSC "SCfix_trans" t
  if t.unfit.isEmpty && !t.flags.isEmpty && !t.flags.any (·.2.1) then
    IO.println "PASS SC control transitive: flagged through the walk of step 2 only"
  else
    fails := fails + 1
    IO.println "FAIL SC control transitive: not flagged through step 2 alone (or unfit)"
  return fails

def runFixtures : MetaM Nat := do
  IO.println "== IS self-test (fixture over main): must be accepted"
  let a ← runISAccept [isPositive]
  IO.println "== IS self-test: negative controls (each must be rejected)"
  let b ← runISControls
  IO.println "== SC self-test (fixtures over main)"
  let c ← runSCFixtures
  return a + b + c

/-- What SC reports for the soundness rows at F (section 6.2, B5): the functions of section 2
(its table, column "Declarations at F", without the types and the fields of the row "Realization
split and plan site"; a reading, p3/README.md), the listed theorems of that table, and `sorryAx`. -/
def scFlaggedF : List Name :=
  (["coverCheck", "decideFit", "Offer.plan?", "Offer.asks", "Offer.linkRequirement",
    "Offer.entryRequirement", "Offer.values", "errorBound", "siteCode", "CandidateId.encode",
    "CandidateId.order", "Offer.candidateId", "Selection.KeyOrder.least", "applyTie",
    "selectWith", "Offer.collect", "sortLabels", "Offer.toCandidate", "Offer.feasibleProfile",
    "Offer.feasible?", "FeasibleOffer.Valid", "Offer.selectFeasible", "Offer.reservedClaims",
    "Offer.missingObjective", "unrunRecord", "Offer.generate", "sortCollisions",
    "coverCheck_covered", "coverCheck_unknown", "coverCheck_notCovered", "decideFit_fits_iff",
    "decideFit_unknown", "Offer.plan?_some_iff", "Offer.plan?_none_of_proof", "Offer.asks_link",
    "Offer.asks_eq", "Offer.values_entry", "siteCode_injective", "CandidateId.encode_injective",
    "Encoding.model_injective", "Offer.candidateId_label", "Offer.code?_eq_of_candidateId",
    "KeyOrder.least_eq_some_iff", "applyTie_tieBroken", "selectWith_tieBroken",
    "selectWith_duplicateKeys_iff", "selectWith_perm", "Offer.collect_ok_iff",
    "Offer.collect_error_iff", "Offer.collect_error_mem", "Offer.collect_error_complete",
    "Offer.selectFeasible_ok", "FeasibleOffer.check_of_valid", "Offer.feasible?_ok",
    "Offer.selectFeasible_checks", "Offer.feasible_iff_check", "Offer.generate_own_support",
    "Offer.generate_ok", "Offer.generate_perm", "Offer.generate_collision",
    "Offer.generate_further"].map rz) ++ [`sorryAx]

/-- The soundness rows of `SpecT/*.lean`, by their module's name. -/
def specRows : List String := ["DU", "DF", "CC", "PS", "AE"]

/-- SC at F: first its two controls on the fixtures (built at F as well), then the row `row`. -/
def runSpec (row : String) : MetaM Nat := do
  IO.println "== SC controls (fixtures), in the same run"
  let ctl ← runSCFixtures
  let mut fails := ctl
  IO.println "== SC at F: the soundness row"
  for r in [s!"Spec_{row}"] do
    let o ← sc scFlaggedF (t7 r)
    printSC r o
    if ctl != 0 then
      fails := fails + 1
      IO.println s!"INCOMPLETE SC {r}: SC is unfit"
    else if !o.unfit.isEmpty then
      fails := fails + 1
      IO.println s!"INCOMPLETE SC {r}: SC is unfit for this row"
    else if o.flags.isEmpty then IO.println s!"PASS SC {r}: nothing reported"
    else
      fails := fails + 1
      IO.println s!"FAIL SC {r}: a reported constant is reached (the row is falsified)"
  return fails

def runRows : MetaM Nat := do
  IO.println "== IS at F: the type of each listed theorem against its statement at F's functions"
  runISAccept rowsF

def run (mode row : String) : MetaM Nat :=
  if mode == "fixtures" then runFixtures else if mode == "spec" then runSpec row else runRows

def main (args : List String) : IO UInt32 := do
  let (mode, row) := match args with
    | ["fixtures"] => ("fixtures", "")
    | ["rows"] => ("rows", "")
    | ["spec", r] => if specRows.contains r then ("spec", r) else ("", "")
    | _ => ("", "")
  if mode == "" then
    IO.eprintln "usage: lake env lean --run mains/T7Meta.lean fixtures|rows|spec DU|DF|CC|PS|AE"
    return 2
  let mods := if mode == "fixtures" then ["OfferTrial.T7Fixtures"]
    else if mode == "spec" then [s!"OfferTrial.SpecT.{row}", "OfferTrial.T7Fixtures"]
    else ["OfferTrial.T7Stmt"]
  try
    initSearchPath (← findSysroot)
    let env ← importModules (mods.toArray.map fun m => ({ module := strName m } : Import)) {}
    let ctx : Core.Context := {
      fileName := "<t7meta>", fileMap := default, options := {}, maxHeartbeats := 0 }
    let st : Core.State := { env := env }
    let (fails, _, _) ← (run mode row).toIO ctx st
    IO.println s!"T7Meta {mode}: {fails} failing or incomplete"
    return if fails == 0 then 0 else 1
  catch e =>
    IO.eprintln s!"t7meta: {e}"
    return 1
