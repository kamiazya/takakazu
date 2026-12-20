/-
Statement diff: prints one line per constant declared in the given modules
(full name, a tab, the type), and one extra line for each constant of a fixed
list (name, a tab, `value`, a tab, the value). Every expression is
pretty-printed with `pp.fullNames true`, `pp.all false`, width 1000, on one
line. The lines are sorted. If a constant of the fixed list is not in the
environment, the script prints nothing on standard output, names every missing
constant on standard error, and exits with status 1.

Usage (from the root of a Lake project that builds the modules):
  lake env lean --run /path/to/StmtDiff.lean Module.A Module.B ...

Written for Lean 4 v4.36.0 against core APIs only (`import Lean`).
-/
import Lean

open Lean Meta

/-- A name from dot-separated components, each taken as a string component. -/
def strName (s : String) : Name :=
  (s.splitOn ".").foldl (fun n c => Name.mkStr n c) Name.anonymous

/-- `Evidentc.Realization.<s>`. -/
def realizationName (s : String) : Name :=
  strName ("Evidentc.Realization." ++ s)

/-- `_private.Evidentc.Realization.Select.0.Evidentc.Realization.<s>`. -/
def privateName (s : String) : Name :=
  Name.append (Name.mkNum (strName "_private.Evidentc.Realization.Select") 0) (realizationName s)

/-- The constants whose value is printed, in the order of the specification. -/
def valueNames : List Name := [
  realizationName "Selection.Facts.value?",
  realizationName "Selection.retarget",
  realizationName "Selection.Candidate.profile",
  realizationName "Selection.Candidate.facts",
  realizationName "repeated",
  realizationName "ambiguities",
  realizationName "hardExclusions",
  realizationName "assuranceExclusions",
  realizationName "exclusions",
  privateName "survivors",
  realizationName "best",
  privateName "compareByObjectives",
  privateName "decideSurvivors",
  realizationName "keptBy",
  realizationName "applyTie",
  realizationName "sortByName",
  realizationName "sortNames",
  privateName "selectSorted",
  privateName "select",
  realizationName "selectWith",
  realizationName "bestCandidates",
  realizationName "AtLeastAsGood",
  realizationName "admitted"
]

/-- The value of a constant that has one (definition, theorem, opaque). -/
def valueOf : ConstantInfo → Option Expr
  | .defnInfo v => some v.value
  | .thmInfo v => some v.value
  | .opaqueInfo v => some v.value
  | _ => none

/-- Join the lines of a rendered format into one line: each line break and the
indentation after it become one space. -/
def oneLine (s : String) : String :=
  " ".intercalate ((s.splitOn "\n").map fun l => (l.dropWhile Char.isWhitespace).toString)

def ppWidth : Nat := 1000

def ppOneLine (e : Expr) : MetaM String := do
  let fmt ← ppExpr e
  return oneLine (fmt.pretty ppWidth)

def collect (declared : Array Name) : MetaM (Array String) := do
  let env ← getEnv
  let mut out : Array String := #[]
  for n in declared do
    let some ci := env.find? n
      | throwError "declared constant {n} has no entry in the environment"
    let ty ← ppOneLine ci.type
    out := out.push s!"{n}\t{ty}"
  for n in valueNames do
    let some ci := env.find? n
      | throwError "constant {n} not found"
    let v ← match valueOf ci with
      | some e => ppOneLine e
      | none => pure "<no value>"
    out := out.push s!"{n}\tvalue\t{v}"
  return out.qsort (fun a b => a < b)

def run (mods : Array Name) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules (mods.map fun m => ({ module := m } : Import)) {}
  -- Check the fixed list before printing anything.
  let missing := valueNames.filter fun n => !env.contains n
  unless missing.isEmpty do
    IO.eprintln s!"stmtdiff: not found in the environment: {missing}"
    return 1
  -- Constants declared in the given modules (not in their imports).
  let header := env.header
  let mut declared : Array Name := #[]
  for m in mods do
    match header.moduleNames.findIdx? (· == m) with
    | some i => declared := declared ++ header.moduleData[i]!.constNames
    | none =>
      IO.eprintln s!"stmtdiff: module {m} is not in the environment"
      return 1
  let opts : Options := ({} : Options)
    |>.setBool `pp.fullNames true
    |>.setBool `pp.all false
    |>.set `format.width ppWidth
  let ctx : Core.Context := {
    fileName := "<stmtdiff>", fileMap := default, options := opts, maxHeartbeats := 0 }
  let st : Core.State := { env := env }
  let (lines, _, _) ← (collect declared).toIO ctx st
  let text := lines.foldl (fun acc l => acc ++ l ++ "\n") ""
  IO.print text
  return 0

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "usage: lake env lean --run StmtDiff.lean Module ..."
    return 2
  try
    run (args.toArray.map String.toName)
  catch e =>
    IO.eprintln s!"stmtdiff: {e}"
    return 1
