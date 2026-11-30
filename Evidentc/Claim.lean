import Evidentc.Json

/-!
# Claims, their manifest rendering, and the requirement checker

A claim is one property of a generator's output, with:

* an id, unique within a manifest;
* a status: proven, tested, assumed, unknown or refuted;
* evidence: for example a theorem name, or the program, platform and inputs of a test;
* a scope: what exactly is claimed, and where it stops.

The status is the generator's record of the evidence, not a guarantee. A generator lists
its claims and renders them into its manifest with `claimsJson`.

A requirement asks that a claim reach a level (`Level`): proven, or at least tested.
`runCheck` reads requirements as `claim=level,claim=level` and reports every one that
the claims do not meet.
-/

namespace Evidentc

inductive Status where
  | proven
  | tested
  | assumed
  | unknown
  | refuted
  deriving BEq, DecidableEq, Repr

/-- The status as written in manifests. -/
def Status.text : Status → String
  | .proven => "proven"
  | .tested => "tested"
  | .assumed => "assumed"
  | .unknown => "unknown"
  | .refuted => "refuted"

structure Claim where
  id : String
  status : Status
  evidence : String
  scope : String

/-- One claim as an inline JSON object with the keys `claim`, `status`, `evidence` and
`scope`, in this order. -/
def Claim.json (c : Claim) : String :=
  Json.inlineObject [("claim", Json.str c.id), ("status", Json.str c.status.text),
    ("evidence", Json.str c.evidence), ("scope", Json.str c.scope)]

/-- The claims as a multi-line JSON array at nesting depth `depth`, one claim per line. -/
def claimsJson (depth : Nat) (cs : List Claim) : String :=
  Json.arrayLines depth (cs.map Claim.json)

/-! ## Requirements -/

/-- A level that a requirement can ask for. Only proven and tested can be required:
the other statuses record that a property is not established. -/
inductive Level where
  | proven
  | tested
  deriving BEq, DecidableEq, Repr

def Level.text : Level → String
  | .proven => "proven"
  | .tested => "tested"

def Level.parse : String → Option Level
  | "proven" => some .proven
  | "tested" => some .tested
  | _ => none

/-- Whether a claim with status `s` meets level `l`: proven meets both levels, tested
meets only tested, and no other status meets any level. -/
def Level.satisfiedBy : Level → Status → Bool
  | .proven, s => s == .proven
  | .tested, s => s == .proven || s == .tested

theorem Level.satisfiedBy_proven (s : Status) : Level.proven.satisfiedBy s = true ↔ s = .proven := by
  cases s <;> decide

theorem Level.satisfiedBy_tested (s : Status) :
    Level.tested.satisfiedBy s = true ↔ s = .proven ∨ s = .tested := by
  cases s <;> decide

/-- The requirements in `spec` (`claim=level,claim=level`) that `claims` do not meet,
one message each, in the order of `spec`. An error for a malformed item or an unknown
level; nothing is reported for the items before it. -/
def unmetRequirements (claims : List Claim) (spec : String) : Except String (List String) := do
  let mut unmet : List String := []
  for item in spec.splitOn "," do
    match item.splitOn "=" with
    | [id, lvl] =>
      let some req := Level.parse lvl | throw s!"unknown level {lvl}"
      match claims.find? (·.id == id) with
      | none => unmet := unmet ++ [s!"{id}: no such claim"]
      | some c =>
        if !req.satisfiedBy c.status then
          unmet := unmet ++ [s!"{id}: required {req.text}, actual {c.status.text} ({c.scope})"]
    | _ => throw s!"bad requirement {item}"
  return unmet

/-- The `check` command of a generator: prints `requirements met` and returns 0, or
prints every unmet requirement to standard error and returns 1. A malformed `spec` is
thrown as an error. -/
def runCheck (claims : List Claim) (spec : String) : IO UInt32 := do
  let unmet ← IO.ofExcept (unmetRequirements claims spec)
  if unmet.isEmpty then
    IO.println "requirements met"; pure 0
  else
    IO.eprintln "requirements unmet:"
    for u in unmet do IO.eprintln s!"  {u}"
    pure 1

end Evidentc

open Evidentc in
#guard Claim.json ⟨"c", .unknown, "none", "a \"b\""⟩ =
  "{\"claim\": \"c\", \"status\": \"unknown\", \"evidence\": \"none\", \"scope\": \"a \\\"b\\\"\"}"
open Evidentc in
#guard unmetRequirements [⟨"a", .proven, "", "sa"⟩, ⟨"b", .refuted, "", "sb"⟩]
    "a=proven,b=tested,c=tested" matches
  .ok ["b: required tested, actual refuted (sb)", "c: no such claim"]
open Evidentc in
#guard unmetRequirements [] "a=assumed" matches .error "unknown level assumed"
