import Evidentc.Json
import EvidentStd.Assurance

/-!
# Claims, their manifest rendering, and the requirement checker

A claim is one property of a generator's output, with:

* an id, unique within a manifest;
* a status: proven, tested, assumed, unknown or refuted;
* evidence: for example a theorem name, or the program, platform and inputs of a test;
* a scope: what exactly is claimed, and where it stops.

The status is the generator's record of the evidence, not a guarantee. A generator lists
its claims and renders them into its manifest with `claimsJson`.

A claim about code whose bits depend on the build profile names the profile it holds for
(`ProfileClaim`). Rust's `f32::powi`, for instance, has a precision that the standard library
leaves unspecified, so a reference implementation that calls it has no fixed value: a
comparison with it is a property of one build profile, such as `release` or `debug`, and a
manifest lists one claim per profile, each with its own id and status.

The statuses, their order, how claims combine and the requirement check are the
assurance model of evident-std (`EvidentStd.Assurance`). `Status` is its type. A
manifest claim has no premises and no assumptions; `Claim.toStd` reads it as a claim of
that model.

A requirement asks that a claim reach a level (`Level`): proven, or at least tested.
`runCheck` reads requirements as `claim=level,claim=level`, checks them with
`EvidentStd.Assurance.check`, and reports every one that the claims do not meet.
-/

namespace Evidentc

/-- The status of a claim, as defined by evident-std. -/
abbrev Status := EvidentStd.Assurance.Status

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

/-- A manifest claim as a claim of the assurance model, with no premises and no
assumptions. -/
def Claim.toStd (c : Claim) : EvidentStd.Assurance.Claim :=
  { id := c.id, status := c.status, evidence := c.evidence, scope := c.scope,
    premises := [], assumptions := [] }

/-- One claim as an inline JSON object with the keys `claim`, `status`, `evidence` and
`scope`, in this order. -/
def Claim.json (c : Claim) : String :=
  Json.inlineObject [("claim", Json.str c.id), ("status", Json.str c.status.text),
    ("evidence", Json.str c.evidence), ("scope", Json.str c.scope)]

/-- A claim that holds for one build profile (for example `release` or `debug`) of the code
it is about, for code whose bits depend on the profile. The id is unique within the
manifest, as for every claim, so each profile has its own claim. -/
structure ProfileClaim extends Claim where
  profile : String

/-- One claim as an inline JSON object with the keys `claim`, `status`, `profile`, `evidence`
and `scope`, in this order. -/
def ProfileClaim.json (c : ProfileClaim) : String :=
  Json.inlineObject [("claim", Json.str c.id), ("status", Json.str c.status.text),
    ("profile", Json.str c.profile), ("evidence", Json.str c.evidence),
    ("scope", Json.str c.scope)]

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

/-- The status that a level requires. -/
def Level.toStatus : Level → Status
  | .proven => .proven
  | .tested => .tested

/-- Whether a claim with status `s` meets level `l`: `s` is at least as strong as the
level's status in the order of evident-std. -/
def Level.satisfiedBy (l : Level) (s : Status) : Bool :=
  l.toStatus.ble s

theorem Level.satisfiedBy_iff (l : Level) (s : Status) :
    l.satisfiedBy s = true ↔ l.toStatus ≤ s := Iff.rfl

theorem Level.toStatus_text (l : Level) : l.toStatus.text = l.text := by
  cases l <;> rfl

theorem Level.satisfiedBy_proven (s : Status) : Level.proven.satisfiedBy s = true ↔ s = .proven := by
  cases s <;> decide

theorem Level.satisfiedBy_tested (s : Status) :
    Level.tested.satisfiedBy s = true ↔ s = .proven ∨ s = .tested := by
  cases s <;> decide

/-- The profile written as `spec` (`claim=level,claim=level`), in its order. An error
for the first malformed item or unknown level. -/
def parseProfile (spec : String) : Except String EvidentStd.Assurance.Profile :=
  (spec.splitOn ",").mapM fun item =>
    match item.splitOn "=" with
    | [id, lvl] =>
      match Level.parse lvl with
      | some l => pure { claim := id, required := l.toStatus }
      | none => throw s!"unknown level {lvl}"
    | _ => throw s!"bad requirement {item}"

/-- The message for a requirement that `claims` do not meet. -/
def unmetMessage (claims : List Claim) (r : EvidentStd.Assurance.Requirement) : String :=
  match claims.find? (·.id == r.claim) with
  | none => s!"{r.claim}: no such claim"
  | some c =>
    s!"{r.claim}: required {Status.text r.required}, actual {c.status.text} ({c.scope})"

/-- The requirements in `spec` (`claim=level,claim=level`) that `claims` do not meet,
one message each, in the order of `spec`: the failing requirements of
`EvidentStd.Assurance.check`. An error for a malformed item or an unknown level;
nothing is reported then. -/
def unmetRequirements (claims : List Claim) (spec : String) : Except String (List String) := do
  let p ← parseProfile spec
  match EvidentStd.Assurance.check (claims.map Claim.toStd) p with
  | .met => pure []
  | .unmet f => pure (f.map (unmetMessage claims))

/-- `unmetRequirements` reports nothing exactly when every requirement of the parsed
profile is satisfied in the assurance model. -/
theorem unmetRequirements_eq_nil_iff {claims : List Claim} {spec : String}
    {p : EvidentStd.Assurance.Profile} (hp : parseProfile spec = .ok p) :
    unmetRequirements claims spec = .ok [] ↔
      ∀ r ∈ p, r.Satisfied (claims.map Claim.toStd) := by
  rw [← EvidentStd.Assurance.check_met_iff]
  simp only [unmetRequirements, hp, bind, Except.bind]
  cases h : EvidentStd.Assurance.check (claims.map Claim.toStd) p with
  | met => simp [pure, Except.pure]
  | unmet f =>
    have hne := (EvidentStd.Assurance.check_unmet_iff.1 h).2
    cases f with
    | nil => exact absurd rfl hne
    | cons _ _ => simp [pure, Except.pure]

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
-- One claim per build profile: the same comparison, met in one profile and refuted in the
-- other, renders with its profile, and the checker reads each by its own id.
open Evidentc in
private def profileClaimsExample : List ProfileClaim := [
  { id := "c_release", status := .tested, evidence := "e", scope := "sr", profile := "release" },
  { id := "c_debug", status := .refuted, evidence := "e", scope := "sd", profile := "debug" }]
open Evidentc in
#guard profileClaimsExample.map ProfileClaim.json = [
  "{\"claim\": \"c_release\", \"status\": \"tested\", \"profile\": \"release\", " ++
    "\"evidence\": \"e\", \"scope\": \"sr\"}",
  "{\"claim\": \"c_debug\", \"status\": \"refuted\", \"profile\": \"debug\", " ++
    "\"evidence\": \"e\", \"scope\": \"sd\"}"]
open Evidentc in
#guard unmetRequirements (profileClaimsExample.map ProfileClaim.toClaim)
    "c_release=tested,c_debug=tested" matches
  .ok ["c_debug: required tested, actual refuted (sd)"]
