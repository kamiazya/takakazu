import Governance
import Lean.Data.Json

/-!
# The assessment command

`lake exe assess [--summary] FILE` reads one JSON document (`-` for standard input) and
writes its report as canonical JSON on standard output (object keys sorted, no whitespace),
or, with `--summary`, as a few lines for a person. It reads nothing else and writes no file.

The input's `schema` decides what is asked:

- `takakazu.placement.assessment-request/1`: assess one result, at one revision, for one
  destination, from the evidence given, under the policy compiled into this command
  (`Governance.V3.policy`; the input never supplies a policy). The report has the schema
  `takakazu.placement.assessment/1`. With `approvals` and `authorizedActors`, it also says
  whether each approval is current for the assessment.
- `takakazu.placement.dependency-graph/1`: check the dependency closure of some roots
  against what a destination allows (`Governance.Closure.check`). The report has the
  schema `takakazu.placement.dependency-closure/1`.

Anything else fails closed: an unknown schema, an unknown field, a missing field, a value of
the wrong type or an unknown name exits with status 2 and a message on standard error.

Exit status: 0 when the result is eligible (or the closure is allowed); 1 for a valid
assessment with gaps (or a closure that reaches a forbidden package); 2 for invalid input,
an invalid outcome, an incomplete graph, or a failure of the checker.

What the reports mean is proven in `Governance.Spec`, `Governance.Properties` and
`Governance.Closure`; this file only reads and writes JSON.
-/

open Lean (Json)
open Governance
open Evident.Verification.Assurance (Status)

namespace Assess

def requestSchema := "takakazu.placement.assessment-request/1"
def assessmentSchema := "takakazu.placement.assessment/1"
def graphSchema := "takakazu.placement.dependency-graph/1"
def closureSchema := "takakazu.placement.dependency-closure/1"

abbrev Parse := Except String

/-! ## Reading -/

/-- The keys of a JSON object, failing on anything that is not one. -/
def keys (what : String) (j : Json) : Parse (List String) := do
  match j with
  | .obj kvs => pure (kvs.foldl (fun acc k _ => k :: acc) []).reverse
  | _ => throw s!"{what}: expected an object"

/-- Fail on a key that is not one of `allowed`, so that a misspelt or unsupported field is
never silently ignored. -/
def onlyKeys (what : String) (j : Json) (allowed : List String) : Parse Unit := do
  for k in ← keys what j do
    unless allowed.contains k do throw s!"{what}: unknown field `{k}`"

def field (what : String) (j : Json) (k : String) : Parse Json :=
  match j.getObjVal? k with
  | .ok v => pure v
  | .error _ => throw s!"{what}: missing field `{k}`"

/-- An optional field: absent and `null` are both `none`. -/
def optField (j : Json) (k : String) : Option Json :=
  match j.getObjVal? k with
  | .ok .null => none
  | .ok v => some v
  | .error _ => none

def str (what : String) : Json → Parse String
  | .str s => pure s
  | _ => throw s!"{what}: expected a string"

def nat (what : String) (j : Json) : Parse Nat :=
  match j.getNat? with
  | .ok n => pure n
  | .error _ => throw s!"{what}: expected a natural number"

def arr (what : String) : Json → Parse (List Json)
  | .arr a => pure a.toList
  | _ => throw s!"{what}: expected an array"

def strs (what : String) (j : Json) : Parse (List String) := do
  (← arr what j).mapM (str what)

def strField (what : String) (j : Json) (k : String) : Parse String := do
  str s!"{what}.{k}" (← field what j k)

def strsField (what : String) (j : Json) (k : String) : Parse (List String) := do
  strs s!"{what}.{k}" (← field what j k)

/-- Look a name up in a table of named values, failing closed on an unknown name. -/
def named {α} (what : String) (table : List (String × α)) (s : String) : Parse α :=
  match table.find? (·.1 == s) with
  | some (_, a) => pure a
  | none => throw s!"{what}: unknown value `{s}`"

def destinations : List (String × Destination) := Destination.all.map fun d => (d.id, d)

def statuses : List (String × Status) :=
  [("proven", .proven), ("tested", .tested), ("assumed", .assumed), ("unknown", .unknown),
    ("refuted", .refuted)]

def classes : List (String × EvidenceClass) :=
  [("mechanical", .mechanical), ("empirical", .empirical), ("attestation", .attestation)]

def directions : List (String × Direction) := [("supports", .supports), ("opposes", .opposes)]

def validations : List (String × Validation) :=
  [("validated", .validated), ("unverified", .unverified), ("invalid", .invalid)]

def decisions : List (String × Decision) := [("approve", .approve), ("reject", .reject)]

def revision (what : String) (j : Json) : Parse Revision := do
  onlyKeys what j ["commit", "digest"]
  let commit ← strField what j "commit"
  let digest ← (optField j "digest").mapM (str s!"{what}.digest")
  pure ⟨commit, digest⟩

def destination (what : String) (j : Json) (k : String) : Parse Destination := do
  named s!"{what}.{k}" destinations (← strField what j k)

def evidenceRef (j : Json) : Parse EvidenceRef := do
  let w := "evidence"
  onlyKeys w j ["id", "subject", "revision", "claim", "class", "direction", "status", "scope",
    "source", "validation", "assumptions"]
  let id ← strField w j "id"
  let w := s!"evidence {id}"
  pure {
    id
    subject := ⟨← strField w j "subject"⟩
    revision := ← revision s!"{w}.revision" (← field w j "revision")
    claim := ⟨← strField w j "claim"⟩
    evidenceClass := ← named s!"{w}.class" classes (← strField w j "class")
    direction := ← named s!"{w}.direction" directions (← strField w j "direction")
    status := ← named s!"{w}.status" statuses (← strField w j "status")
    scope := ← strField w j "scope"
    source := ← strField w j "source"
    validation := ← named s!"{w}.validation" validations (← strField w j "validation")
    assumptions := ← match optField j "assumptions" with
      | some a => strs s!"{w}.assumptions" a
      | none => pure [] }

def admissionRecord (j : Json) : Parse AdmissionRecord := do
  let w := "approval"
  onlyKeys w j ["result", "revision", "destination", "policyVersion", "policyDigest",
    "evidenceSnapshot", "actor", "decision", "reference"]
  let reference ← strField w j "reference"
  let w := s!"approval {reference}"
  pure {
    result := ⟨← strField w j "result"⟩
    revision := ← revision s!"{w}.revision" (← field w j "revision")
    destination := ← destination w j "destination"
    policyVersion := ← nat s!"{w}.policyVersion" (← field w j "policyVersion")
    policyDigest := ← strField w j "policyDigest"
    evidenceSnapshot := ← strField w j "evidenceSnapshot"
    actor := ← strField w j "actor"
    decision := ← named s!"{w}.decision" decisions (← strField w j "decision")
    reference }

/-- An assessment request, with the approvals to check against it and the actors that may
approve. -/
structure Input where
  request : Request
  approvals : List AdmissionRecord
  authorized : List String

def input (j : Json) : Parse Input := do
  let w := "request"
  onlyKeys w j ["schema", "result", "revision", "destination", "scope", "evidenceSnapshot",
    "evidence", "observations", "approvals", "authorizedActors"]
  let request : Request := {
    result := ⟨← strField w j "result"⟩
    revision := ← revision s!"{w}.revision" (← field w j "revision")
    destination := ← destination w j "destination"
    scope := ← strField w j "scope"
    evidenceSnapshot := ← strField w j "evidenceSnapshot"
    evidence := ← (← arr s!"{w}.evidence" (← field w j "evidence")).mapM evidenceRef
    observations := ← match optField j "observations" with
      | some o => strs s!"{w}.observations" o
      | none => pure [] }
  let approvals ← match optField j "approvals" with
    | some a => (← arr s!"{w}.approvals" a).mapM admissionRecord
    | none => pure []
  let authorized ← match optField j "authorizedActors" with
    | some a => strs s!"{w}.authorizedActors" a
    | none => pure []
  pure ⟨request, approvals, authorized⟩

/-- A dependency graph: the destination, the roots, and every package with what it
requires. -/
structure GraphInput where
  destination : Destination
  roots : List String
  graph : Closure.Graph

def graphInput (j : Json) : Parse GraphInput := do
  let w := "graph"
  onlyKeys w j ["schema", "destination", "roots", "packages"]
  let packages ← (← arr s!"{w}.packages" (← field w j "packages")).mapM fun p => do
    onlyKeys "package" p ["name", "requires"]
    let name ← strField "package" p "name"
    pure (name, ← strsField s!"package {name}" p "requires")
  pure ⟨← destination w j "destination", ← strsField w j "roots", ⟨packages⟩⟩

/-! ## Writing -/

def name {α} [BEq α] (table : List (String × α)) (a : α) : String :=
  (table.find? (·.2 == a)).map (·.1) |>.getD "?"

instance : BEq Destination := ⟨fun a b => decide (a = b)⟩

def reasonName : GapReason → String
  | .unknown => "unknown"
  | .insufficient => "insufficient"
  | .refuted => "refuted"
  | .conflicting => "conflicting"
  | .invalidEvidence => "invalid-evidence"

def outcomeName : Outcome → String
  | .invalid => "invalid"
  | .conflicting => "conflicting"
  | .refuted => "refuted"
  | .insufficient => "insufficient"
  | .eligible => "eligible"

def strArr (xs : List String) : Json := .arr (xs.map Json.str).toArray

def revisionJson (r : Revision) : Json :=
  Json.mkObj [("commit", r.commit), ("digest", match r.digest with
    | some d => Json.str d
    | none => .null)]

/-- The pairs of a list, in lexicographic order: a canonical order that does not depend on
the order of the input. -/
def sortPairs (xs : List (String × String)) : List (String × String) :=
  xs.mergeSort fun a b => a.1 < b.1 || (a.1 == b.1 && decide (a.2 ≤ b.2))

def assessmentJson (i : Input) : Json :=
  let q := i.request
  let P := V3.policy
  let a := q.assess P
  let criteria := (q.requirementsIn P).map fun r =>
    Json.mkObj [("criterion", r.criterion.name), ("state", match q.judge r with
      | none => "met"
      | some g => reasonName g)]
  let approvals := sortPairs (i.approvals.map fun rec =>
    (rec.reference, toString (rec.currentFor a (i.authorized.contains ·))))
  Json.mkObj [
    ("schema", assessmentSchema),
    ("result", a.result.name),
    ("revision", revisionJson a.revision),
    ("destination", a.destination.id),
    ("scope", q.scope),
    ("policy", Json.mkObj [("version", a.policy.version), ("digest", a.policy.digest)]),
    ("evidenceSnapshot", a.evidenceSnapshot),
    ("evidence", .arr ((sortPairs (q.evidence.map fun e => (e.id, e.source))).map
      fun (id, source) => Json.mkObj [("id", id), ("source", source)]).toArray),
    ("criteria", .arr criteria.toArray),
    ("gaps", .arr (a.gaps.map fun g => Json.mkObj [("criterion", g.criterion.name),
      ("reason", reasonName g.reason), ("evidence", strArr g.evidence)]).toArray),
    ("structural", strArr a.structural),
    ("observations", strArr a.observations),
    ("approvals", .arr (approvals.map fun (r, c) =>
      Json.mkObj [("reference", r), ("current", c == "true")]).toArray),
    ("outcome", outcomeName a.outcome)]

def assessmentSummary (i : Input) : String :=
  let q := i.request
  let a := q.assess V3.policy
  let head := s!"{a.result.name} at {a.revision.commit} → {a.destination.id}, " ++
    s!"policy {a.policy.version} ({a.policy.digest}): {outcomeName a.outcome}"
  let gaps := a.gaps.map fun g =>
    s!"  gap {g.criterion.name}: {reasonName g.reason}" ++
      (if g.evidence.isEmpty then "" else s!" ({", ".intercalate g.evidence})")
  let structural := a.structural.map (s!"  invalid input: {·}")
  let approvals := i.approvals.map fun rec =>
    s!"  approval {rec.reference}: " ++
      (if rec.currentFor a (i.authorized.contains ·) then "current" else "not current")
  "\n".intercalate (head :: structural ++ gaps ++ approvals)

/-- Canonical JSON: object keys in ascending order, no whitespace, so that the same report
is always the same bytes. -/
partial def canonical : Json → String
  | .obj kvs =>
    let fields := (kvs.foldl (fun acc k v => (k, v) :: acc) []).reverse
    "{" ++ ",".intercalate (fields.map fun (k, v) => (Json.str k).compress ++ ":" ++ canonical v)
      ++ "}"
  | .arr a => "[" ++ ",".intercalate (a.toList.map canonical) ++ "]"
  | j => j.compress

def exitOf : Outcome → UInt32
  | .eligible => 0
  | .invalid => 2
  | _ => 1

def verdictName : Closure.Verdict → String
  | .ok => "allowed"
  | .incomplete _ => "incomplete"
  | .forbidden _ => "forbidden"
  | .failure => "failure"

def verdictPackages : Closure.Verdict → List String
  | .incomplete xs => xs
  | .forbidden xs => xs
  | _ => []

def verdictExit : Closure.Verdict → UInt32
  | .ok => 0
  | .forbidden _ => 1
  | _ => 2

/-! ## The command -/

inductive Report where
  | assessment (i : Input)
  | closure (g : GraphInput) (allowed : List String)

def parse (text : String) : Parse Report := do
  let j ← match Json.parse text with
    | .ok j => pure j
    | .error e => throw s!"not JSON: {e}"
  let schema ← strField "input" j "schema"
  if schema == requestSchema then
    return .assessment (← input j)
  else if schema == graphSchema then
    let g ← graphInput j
    match Closure.allowedFor g.destination with
    | some allowed => return .closure g allowed
    | none => throw s!"the destination {g.destination.id} has no dependency-closure rule"
  else
    throw s!"unknown schema `{schema}`"

def run (summary : Bool) (text : String) : IO UInt32 := do
  match parse text with
  | .error e =>
    IO.eprintln s!"assess: {e}"
    return 2
  | .ok (.assessment i) =>
    IO.println (if summary then assessmentSummary i else canonical (assessmentJson i))
    return exitOf (i.request.outcome V3.policy)
  | .ok (.closure g allowed) =>
    let v := Closure.check g.graph g.roots allowed
    if summary then
      IO.println (s!"closure of {", ".intercalate g.roots} for {g.destination.id}: " ++
        s!"{verdictName v}" ++
        (if (verdictPackages v).isEmpty then "" else s!" ({", ".intercalate (verdictPackages v)})"))
    else
      IO.println <| canonical <| Json.mkObj [("schema", closureSchema), ("destination", g.destination.id),
        ("roots", strArr (Canon.canon g.roots)), ("verdict", verdictName v),
        ("packages", strArr (verdictPackages v))]
    return verdictExit v

end Assess

def usage := "usage: assess [--summary] FILE   (FILE `-` reads standard input)"

/-- The whole of standard input. -/
partial def readStdin (stdin : IO.FS.Stream) (acc : String) : IO String := do
  let line ← stdin.getLine
  if line.isEmpty then pure acc else readStdin stdin (acc ++ line)

def readInput (path : String) : IO String :=
  if path == "-" then do readStdin (← IO.getStdin) "" else IO.FS.readFile path

def main (args : List String) : IO UInt32 := do
  let (summary, rest) := match args with
    | "--summary" :: rest => (true, rest)
    | rest => (false, rest)
  match rest with
  | [path] =>
    match ← (readInput path).toBaseIO with
    | .ok text => Assess.run summary text
    | .error e =>
      IO.eprintln s!"assess: cannot read {path}: {e}"
      return 2
  | _ =>
    IO.eprintln usage
    return 2
