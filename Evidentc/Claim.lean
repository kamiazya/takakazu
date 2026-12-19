import Evidentc.Json
import Evident.Verification.Assurance

/-!
# Claims, their manifest rendering, and the requirement checker

A claim is one property of a generator's output, with:

* an id, unique within a manifest;
* a status: proven, tested, assumed, unknown or refuted;
* evidence: for example a theorem name, or the program, platform and inputs of a test;
* a scope: what exactly is claimed, and where it stops.

The status is the generator's record of the evidence, not a guarantee. A generator lists
its claims and renders them into its manifest with `claimsJson`.

A claim about code whose bits depend on the build profile is a `BuildProfileClaim`: a claim
with the build profile it holds for, such as `release` or `debug`. Rust's `f32::powi`, for
instance, has a precision that the standard library leaves unspecified, and an optimised build
may evaluate `powi` of a constant at compile time in `f64` and round the result to `f32`, so a reference
implementation that calls it has no single value: a comparison with it is a property of one
build profile. Such a property is claimed once per build profile, each claim with its own id,
which ends with `_` and the build profile (`BuildProfileClaim.idNamesBuildProfile`), and its
own status, evidence and scope. Build-profile claims are listed in the manifest's `claims`
array with the other claims, with the extra key `build_profile`
(`claimsJsonWithBuildProfiles`), and the requirement checker reads them by id like every claim
(`withBuildProfiles`). A requirement therefore names the build profile it needs:
build-profile claims never meet or fail a requirement on any other id
(`satisfied_withBuildProfiles`), so a property that holds in one build profile does not meet a
requirement on the code in general. (A build profile is not a requirement profile, the list
of requirements below.)

The statuses, their order, how claims combine and the requirement check are the
assurance model of evident (`Evident.Verification.Assurance`). `Status` is its type. A
manifest claim has no premises and no assumptions; `Claim.toStd` reads it as a claim of
that model.

A requirement asks that a claim reach a level (`Level`): proven, or at least tested.
`runCheck` reads requirements as `claim=level,claim=level`, checks them with
`Evident.Verification.Assurance.check`, and reports every one that the claims do not meet.
-/

namespace Evidentc

/-- The status of a claim, as defined by evident. -/
abbrev Status := Evident.Verification.Assurance.Status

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
def Claim.toStd (c : Claim) : Evident.Verification.Assurance.Claim :=
  { id := c.id, status := c.status, evidence := c.evidence, scope := c.scope,
    premises := [], assumptions := [] }

/-- One claim as an inline JSON object with the keys `claim`, `status`, `evidence` and
`scope`, in this order. -/
def Claim.json (c : Claim) : String :=
  Json.inlineObject [("claim", Json.str c.id), ("status", Json.str c.status.text),
    ("evidence", Json.str c.evidence), ("scope", Json.str c.scope)]

/-- A claim that holds for one build profile (for example `release` or `debug`) of the code
it is about, for code whose bits depend on the build profile. Its id names the build profile
(`BuildProfileClaim.idNamesBuildProfile`), so each build profile has its own claim. -/
structure BuildProfileClaim extends Claim where
  buildProfile : String

/-- The id ends with `_` and the build profile, as in `matches_reference_release`. -/
def BuildProfileClaim.idNamesBuildProfile (c : BuildProfileClaim) : Bool :=
  c.id.endsWith ("_" ++ c.buildProfile)

/-- One claim as an inline JSON object with the keys `claim`, `status`, `build_profile`,
`evidence` and `scope`, in this order. -/
def BuildProfileClaim.json (c : BuildProfileClaim) : String :=
  Json.inlineObject [("claim", Json.str c.id), ("status", Json.str c.status.text),
    ("build_profile", Json.str c.buildProfile), ("evidence", Json.str c.evidence),
    ("scope", Json.str c.scope)]

/-- The claims as a multi-line JSON array at nesting depth `depth`, one claim per line. -/
def claimsJson (depth : Nat) (cs : List Claim) : String :=
  Json.arrayLines depth (cs.map Claim.json)

/-- The claims, then the build-profile claims, as one multi-line JSON array at nesting depth
`depth`, one claim per line. -/
def claimsJsonWithBuildProfiles (depth : Nat) (cs : List Claim) (ps : List BuildProfileClaim) :
    String :=
  Json.arrayLines depth (cs.map Claim.json ++ ps.map BuildProfileClaim.json)

/-- The claims and the build-profile claims, as the requirement checker reads them. -/
def withBuildProfiles (cs : List Claim) (ps : List BuildProfileClaim) : List Claim :=
  cs ++ ps.map BuildProfileClaim.toClaim

/-- Every id of the claims and the build-profile claims is used once, and every build-profile
claim has a non-empty build profile that its id names. The manifest functions do not check
it; by convention each generator checks its claims with it (`#guard`). The requirement checker
does not rest on it: it reads every claim with a requirement's id, which for well-formed
claims is the first (`satisfied_iff_satisfiedFirst_of_wellFormed`). -/
def claimsWellFormed (cs : List Claim) (ps : List BuildProfileClaim) : Bool :=
  decide ((withBuildProfiles cs ps).map (·.id)).Nodup &&
    ps.all (fun p => !p.buildProfile.isEmpty && p.idNamesBuildProfile)

/-- Build-profile claims change no requirement on an id that none of them has: such a requirement is
satisfied with them exactly when it is satisfied by the other claims alone. -/
theorem satisfied_withBuildProfiles {cs : List Claim} {ps : List BuildProfileClaim}
    {r : Evident.Verification.Assurance.Requirement} (h : ∀ p ∈ ps, p.id ≠ r.claim) :
    r.Satisfied ((withBuildProfiles cs ps).map Claim.toStd) ↔ r.Satisfied (cs.map Claim.toStd) := by
  have hno : ∀ c ∈ (ps.map BuildProfileClaim.toClaim).map Claim.toStd, c.id ≠ r.claim := by
    intro c hc
    simp only [List.map_map, List.mem_map, Function.comp_apply] at hc
    obtain ⟨p, hp, rfl⟩ := hc
    simpa [Claim.toStd] using h p hp
  simp only [Evident.Verification.Assurance.Requirement.Satisfied, withBuildProfiles, List.map_append,
    List.mem_append]
  constructor
  · rintro ⟨⟨c, hc | hc, hid⟩, hall⟩
    · exact ⟨⟨c, hc, hid⟩, fun d hd => hall d (.inl hd)⟩
    · exact absurd hid (hno c hc)
  · rintro ⟨⟨c, hc, hid⟩, hall⟩
    exact ⟨⟨c, .inl hc, hid⟩, fun d hd hdid =>
      hd.elim (fun hd => hall d hd hdid) fun hd => absurd hdid (hno d hd)⟩

/-- Compatibility: for claims whose ids are used once (`claimsWellFormed`), a requirement is
satisfied exactly when the first claim with its id reaches it. Reading every claim with the id
changes a verdict only for claims that repeat an id. -/
theorem satisfied_iff_satisfiedFirst_of_wellFormed {cs : List Claim} {ps : List BuildProfileClaim}
    {r : Evident.Verification.Assurance.Requirement} (h : claimsWellFormed cs ps = true) :
    r.Satisfied ((withBuildProfiles cs ps).map Claim.toStd) ↔
      r.SatisfiedFirst ((withBuildProfiles cs ps).map Claim.toStd) := by
  apply Evident.Verification.Assurance.Requirement.satisfied_iff_satisfiedFirst
  simp only [claimsWellFormed, Bool.and_eq_true, decide_eq_true_eq] at h
  simpa [List.map_map, Function.comp_def, Claim.toStd] using h.1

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
level's status in the order of evident. -/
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
def parseProfile (spec : String) : Except String Evident.Verification.Assurance.Profile :=
  (spec.splitOn ",").mapM fun item =>
    match item.splitOn "=" with
    | [id, lvl] =>
      match Level.parse lvl with
      | some l => pure { claim := id, required := l.toStatus }
      | none => throw s!"unknown level {lvl}"
    | _ => throw s!"bad requirement {item}"

/-- The message for a requirement that `claims` do not meet: it names the first claim with the
id that does not reach the requirement, since every claim with the id is read. It is meant for
an unmet requirement: for a met one it answers that there is no such claim. -/
def unmetMessage (claims : List Claim) (r : Evident.Verification.Assurance.Requirement) : String :=
  match claims.find? (fun c => c.id == r.claim && !r.required.ble c.status) with
  | none => s!"{r.claim}: no such claim"
  | some c =>
    s!"{r.claim}: required {Status.text r.required}, actual {c.status.text} ({c.scope})"

/-- The requirements in `spec` (`claim=level,claim=level`) that `claims` do not meet,
one message each, in the order of `spec`: the failing requirements of
`Evident.Verification.Assurance.check`. An error for a malformed item or an unknown level;
nothing is reported then. -/
def unmetRequirements (claims : List Claim) (spec : String) : Except String (List String) := do
  let p ← parseProfile spec
  match Evident.Verification.Assurance.check (claims.map Claim.toStd) p with
  | .met => pure []
  | .unmet f => pure (f.map (unmetMessage claims))

/-- `unmetRequirements` reports nothing exactly when every requirement of the parsed
profile is satisfied in the assurance model. -/
theorem unmetRequirements_eq_nil_iff {claims : List Claim} {spec : String}
    {p : Evident.Verification.Assurance.Profile} (hp : parseProfile spec = .ok p) :
    unmetRequirements claims spec = .ok [] ↔
      ∀ r ∈ p, r.Satisfied (claims.map Claim.toStd) := by
  rw [← Evident.Verification.Assurance.check_met_iff]
  simp only [unmetRequirements, hp, bind, Except.bind]
  cases h : Evident.Verification.Assurance.check (claims.map Claim.toStd) p with
  | met => simp [pure, Except.pure]
  | unmet f =>
    have hne := (Evident.Verification.Assurance.check_unmet_iff.1 h).2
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
-- Two claims with one id: every one is read, in either order, and the message names the one
-- that does not reach the requirement.
open Evidentc in
#guard unmetRequirements [⟨"a", .proven, "", "s1"⟩, ⟨"a", .refuted, "", "s2"⟩] "a=proven" matches
  .ok ["a: required proven, actual refuted (s2)"]
open Evidentc in
#guard unmetRequirements [⟨"a", .refuted, "", "s2"⟩, ⟨"a", .proven, "", "s1"⟩] "a=proven" matches
  .ok ["a: required proven, actual refuted (s2)"]
-- One claim per build profile: the same comparison, met in one profile and refuted in the
-- other, renders with its build profile, and the checker reads each by its own id. A
-- requirement that names no build profile finds no claim.
open Evidentc in
private def profileClaimsExample : List BuildProfileClaim := [
  { id := "c_release", status := .tested, evidence := "e", scope := "sr",
    buildProfile := "release" },
  { id := "c_debug", status := .refuted, evidence := "e", scope := "sd", buildProfile := "debug" }]
open Evidentc in
#guard profileClaimsExample.map BuildProfileClaim.json = [
  "{\"claim\": \"c_release\", \"status\": \"tested\", \"build_profile\": \"release\", " ++
    "\"evidence\": \"e\", \"scope\": \"sr\"}",
  "{\"claim\": \"c_debug\", \"status\": \"refuted\", \"build_profile\": \"debug\", " ++
    "\"evidence\": \"e\", \"scope\": \"sd\"}"]
open Evidentc in
#guard unmetRequirements (withBuildProfiles [⟨"a", .proven, "", "sa"⟩] profileClaimsExample)
    "a=proven,c_release=tested,c_debug=tested,c=tested" matches
  .ok ["c_debug: required tested, actual refuted (sd)", "c: no such claim"]
open Evidentc in
#guard claimsWellFormed [⟨"a", .proven, "", "sa"⟩] profileClaimsExample
open Evidentc in
#guard !claimsWellFormed [⟨"c_debug", .proven, "", "sa"⟩] profileClaimsExample
open Evidentc in
#guard !claimsWellFormed []
  [{ id := "c_release", status := .tested, evidence := "e", scope := "s", buildProfile := "debug" }]
