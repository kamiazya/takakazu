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

A requirement asks that a claim reach a level (`Level`): proven, or at least tested, and that
the claim carry no assumption that the requirement does not allow. `runCheck` reads
requirements as `claim=level,claim=level`, checks them with
`Evident.Verification.Assurance.checkAllowing`, and reports every one that the claims do not
meet.

A requirement may allow named assumptions: `claim=level/a+b` allows the assumptions `a` and
`b`, and `claim=level` allows none. The assumptions of a claim are not a member of the manifest
claim: a generator passes them as a table from claim ids to assumption names
(`Claim.toStdWith`, `runCheckWith`), and `runCheck` is `runCheckWith` with the table that gives
no claim an assumption. A claim with an assumption that the requirement does not allow fails
it, whatever its status, so `claim=level` never accepts a claim with assumptions. For manifest
claims without a table the verdict is the one of `Evident.Verification.Assurance.check`
(`unmetRequirements_eq_nil_iff`), and with any table a requirement written without `/` is met
only when the table gives no assumption to any claim with its id
(`unmetRequirementsWith_no_assumptions`). A manifest key for the assumptions of a claim is not
defined here: `Claim.json` writes none.

What the check with a table does not contain:

* the table is read as it is given, and an id that it does not list has no assumption. Removing
  a row of the table can therefore turn "unmet" into "met". There is no inventory of the rows of
  a table, as there is one for claims (`Evident.Verification.Assurance.checkComplete`);
* an assumption name is a string, compared exactly. Names have no canonical form: `a=proven/ x`
  allows the name ` x`, with its space, and not `x`;
* whether an allowed assumption holds.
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

/-- A manifest claim as a claim of the assurance model, with no premises and the assumptions
that the table `assume` gives for its id. -/
def Claim.toStdWith (assume : String → List String) (c : Claim) :
    Evident.Verification.Assurance.Claim :=
  { id := c.id, status := c.status, evidence := c.evidence, scope := c.scope,
    premises := [], assumptions := assume c.id }

/-- With the table that gives no claim an assumption, `Claim.toStdWith` is `Claim.toStd`. -/
theorem Claim.toStdWith_nil : Claim.toStdWith (fun _ => []) = Claim.toStd := rfl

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

/-- One requirement written as `claim=level` (no assumption allowed) or `claim=level/a+b` (the
assumptions `a` and `b` allowed: after the level a `/`, then the names separated by `+`). An
error for a malformed item, an unknown level or an empty assumption name. The level is read
first as in `parseProfile`, so an item that `parseProfile` reads is read the same
(`parseAllowingProfile_of_parseProfile`). -/
def parseAllowingRequirement (item : String) :
    Except String Evident.Verification.Assurance.AllowingRequirement :=
  match item.splitOn "=" with
  | [id, rhs] =>
    match Level.parse rhs with
    | some l => pure { claim := id, required := l.toStatus }
    | none =>
      match rhs.splitOn "/" with
      | [lvl, names] =>
        match Level.parse lvl with
        | some l =>
          if (names.splitOn "+").any (·.isEmpty) then throw s!"empty assumption name in {item}"
          else pure { claim := id, required := l.toStatus, allowed := names.splitOn "+" }
        | none => throw s!"unknown level {lvl}"
      | _ => throw s!"unknown level {rhs}"
  | _ => throw s!"bad requirement {item}"

/-- The profile written as `spec`, a list of requirements separated by `,`, each as
`parseAllowingRequirement` reads it, in its order. An error for the first item that is one. -/
def parseAllowingProfile (spec : String) :
    Except String Evident.Verification.Assurance.AllowingProfile :=
  (spec.splitOn ",").mapM parseAllowingRequirement

private theorem mapM_ok_map {α β γ ε : Type} {f : α → Except ε β} {g : α → Except ε γ}
    {k : β → γ} {P : β → Prop} (h : ∀ a b, f a = .ok b → g a = .ok (k b) ∧ P b) :
    ∀ (l : List α) (bs : List β), l.mapM f = .ok bs →
      l.mapM g = .ok (bs.map k) ∧ ∀ b ∈ bs, P b
  | [], bs, hl => by
    cases hl
    exact ⟨rfl, fun _ hb => nomatch hb⟩
  | a :: l, bs, hl => by
    rw [List.mapM_cons] at hl ⊢
    cases hfa : f a with
    | error e => simp [hfa, bind, Except.bind] at hl
    | ok b =>
      cases hfl : l.mapM f with
      | error e => simp [hfa, hfl, bind, Except.bind] at hl
      | ok bs' =>
        simp only [hfa, hfl, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hl
        subst hl
        obtain ⟨hg, hP⟩ := h a b hfa
        obtain ⟨hgl, hPl⟩ := mapM_ok_map h l bs' hfl
        refine ⟨by simp [hg, hgl, bind, Except.bind, pure, Except.pure], fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hP
        · exact hPl x hx

/-- A profile that `parseProfile` reads is read by `parseAllowingProfile` as the same
requirements, each allowing no assumption, and each of them requires `proven` or `tested`. -/
theorem parseAllowingProfile_of_parseProfile {spec : String}
    {p : Evident.Verification.Assurance.Profile} (hp : parseProfile spec = .ok p) :
    parseAllowingProfile spec = .ok (p.map fun r => { toRequirement := r }) ∧
      ∀ r ∈ p, r.required = .proven ∨ r.required = .tested := by
  unfold parseProfile at hp
  refine mapM_ok_map (g := parseAllowingRequirement) (k := fun r => { toRequirement := r })
    (P := fun r => r.required = .proven ∨ r.required = .tested) ?_ _ _ hp
  intro item r h
  unfold parseAllowingRequirement
  split at h
  · rename_i id lvl hsplit
    split at h
    · rename_i l hl
      cases h
      refine ⟨by simp [pure, Except.pure], ?_⟩
      cases l <;> simp [Level.toStatus]
    · cases h
  · cases h

/-- The message for a requirement that `claims`, with the assumptions of the table `assume`, do
not meet. Every claim with the id is read, and the claim that the message names does not depend
on where the claims with a status below the requirement stand among the others:

* when a claim with the id is below the required status, the message names the first such
  claim and its status, and then those of the assumptions that the table gives it which the
  requirement does not allow, if any (an `assumed` claim's own id is not repeated: its status
  says it);
* otherwise it names the first claim with the id that carries an assumption which the
  requirement does not allow, with those assumptions.

It is meant for an unmet requirement: for a met one it answers that there is no such claim. -/
def unmetMessageWith (assume : String → List String) (claims : List Claim)
    (r : Evident.Verification.Assurance.AllowingRequirement) : String :=
  let notAllowed (as : List String) : List String := as.filter (!r.allowed.contains ·)
  let under (as : List String) : String :=
    if as.isEmpty then "" else s!" under assumptions not allowed: {", ".intercalate as}"
  let text (c : Claim) (as : List String) : String :=
    s!"{r.claim}: required {Status.text r.required}, actual {c.status.text}{under as} ({c.scope})"
  match claims.find? (fun c => c.id == r.claim && !r.required.ble c.status) with
  | some c => text c (notAllowed (assume c.id))
  | none =>
    match claims.find? (fun c =>
      c.id == r.claim && !(notAllowed (c.toStdWith assume).carried).isEmpty) with
    | some c => text c (notAllowed (c.toStdWith assume).carried)
    | none => s!"{r.claim}: no such claim"

/-- The message for a requirement that `claims` do not reach: `unmetMessageWith` with the table
that gives no claim an assumption and a requirement that allows none. It names the first claim
with the id whose status is below the requirement. -/
def unmetMessage (claims : List Claim) (r : Evident.Verification.Assurance.Requirement) :
    String :=
  unmetMessageWith (fun _ => []) claims { toRequirement := r }

/-- The requirements in `spec` (`claim=level` or `claim=level/a+b`, separated by `,`) that
`claims`, with the assumptions of the table `assume`, do not meet, one message each, in the
order of `spec`: the failing requirements of `Evident.Verification.Assurance.checkAllowing`. An
error for a malformed item, an unknown level or an empty assumption name; nothing is reported
then. -/
def unmetRequirementsWith (assume : String → List String) (claims : List Claim)
    (spec : String) : Except String (List String) := do
  let p ← parseAllowingProfile spec
  let failing :=
    Evident.Verification.Assurance.checkAllowing (claims.map (Claim.toStdWith assume)) p
  pure (failing.map (unmetMessageWith assume claims))

/-- `unmetRequirementsWith` reports nothing exactly when every requirement of the parsed
profile is satisfied in the assurance model under its own allowed assumptions. -/
theorem unmetRequirementsWith_eq_nil_iff {assume : String → List String} {claims : List Claim}
    {spec : String} {p : Evident.Verification.Assurance.AllowingProfile}
    (hp : parseAllowingProfile spec = .ok p) :
    unmetRequirementsWith assume claims spec = .ok [] ↔
      ∀ r ∈ p, r.toRequirement.SatisfiedAllowing r.allowed
        (claims.map (Claim.toStdWith assume)) := by
  rw [← Evident.Verification.Assurance.checkAllowing_eq_nil_iff]
  simp [unmetRequirementsWith, hp, bind, Except.bind, pure, Except.pure]

/-- The requirements in `spec` that `claims` do not meet, one message each, in the order of
`spec`: `unmetRequirementsWith` with the table that gives no claim an assumption. A manifest
claim then carries an assumption only when it is `assumed` (its own id), and such a claim is
below `proven` and `tested`, so the verdict is that of `Evident.Verification.Assurance.check`
(`unmetRequirements_eq_nil_iff`). -/
def unmetRequirements (claims : List Claim) (spec : String) : Except String (List String) :=
  unmetRequirementsWith (fun _ => []) claims spec

/-- `unmetRequirements` reports nothing exactly when every requirement of the parsed
profile is satisfied in the assurance model. -/
theorem unmetRequirements_eq_nil_iff {claims : List Claim} {spec : String}
    {p : Evident.Verification.Assurance.Profile} (hp : parseProfile spec = .ok p) :
    unmetRequirements claims spec = .ok [] ↔
      ∀ r ∈ p, r.Satisfied (claims.map Claim.toStd) := by
  obtain ⟨hp', hfloor⟩ := parseAllowingProfile_of_parseProfile hp
  rw [unmetRequirements, unmetRequirementsWith_eq_nil_iff hp', Claim.toStdWith_nil]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall_congr' fun r => imp_congr_right fun hr => ?_
  apply Evident.Verification.Assurance.Requirement.satisfiedAllowing_iff_satisfied_of_floor
    (hfloor r hr)
  intro c hc _
  obtain ⟨d, _, rfl⟩ := List.mem_map.1 hc
  rfl

/-- Security, no acceptance of an assumption that a requirement does not name: when every
requirement of `spec` is written without `/` (`parseProfile` reads it) and the check with the
table `assume` reports nothing, the table gives no assumption to any claim with the id of a
requirement. Whatever the table, `claim=level` accepts no claim to which it gives one. -/
theorem unmetRequirementsWith_no_assumptions {assume : String → List String}
    {claims : List Claim} {spec : String} {p : Evident.Verification.Assurance.Profile}
    (hp : parseProfile spec = .ok p) (h : unmetRequirementsWith assume claims spec = .ok []) :
    ∀ r ∈ p, ∀ c ∈ claims, c.id = r.claim → assume c.id = [] := by
  intro r hr c hc hid
  have hs := (unmetRequirementsWith_eq_nil_iff (parseAllowingProfile_of_parseProfile hp).1).1 h
    { toRequirement := r } (List.mem_map_of_mem hr)
  refine List.eq_nil_iff_forall_not_mem.2 fun a ha => ?_
  have hmem := (hs.2 (c.toStdWith assume) (List.mem_map_of_mem hc) hid).2 a
    (List.mem_append_right _ ha)
  cases hmem

/-- What the `check` command prints for the messages `unmet` of the unmet requirements, and its
exit code: `requirements met` and 0 for none, and otherwise 1 with a heading and one indented
line for each. -/
def checkOutput (unmet : List String) : UInt32 × List String :=
  if unmet.isEmpty then (0, ["requirements met"])
  else (1, "requirements unmet:" :: unmet.map fun u => s!"  {u}")

/-- Prints the lines of `checkOutput`, to standard output when the exit code is 0 and to
standard error otherwise, and returns the exit code. -/
def printCheckOutput (unmet : List String) : IO UInt32 := do
  let (code, lines) := checkOutput unmet
  for l in lines do
    if code == 0 then IO.println l else IO.eprintln l
  pure code

/-- The `check` command of a generator whose claims have the assumptions of the table `assume`:
prints `requirements met` and returns 0, or prints every unmet requirement to standard error
and returns 1 (`checkOutput`). A malformed `spec` is thrown as an error. -/
def runCheckWith (assume : String → List String) (claims : List Claim) (spec : String) :
    IO UInt32 :=
  IO.ofExcept (unmetRequirementsWith assume claims spec) >>= printCheckOutput

/-- `runCheckWith` reports the messages of `unmetRequirementsWith` for the same table, claims
and requirements, and nothing else. -/
theorem runCheckWith_eq (assume : String → List String) (claims : List Claim) (spec : String) :
    runCheckWith assume claims spec =
      (IO.ofExcept (unmetRequirementsWith assume claims spec) >>= printCheckOutput) := rfl

/-- The `check` command of a generator: `runCheckWith` with the table that gives no claim an
assumption. -/
def runCheck (claims : List Claim) (spec : String) : IO UInt32 :=
  runCheckWith (fun _ => []) claims spec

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
-- Allowed assumptions. The table gives the claim `a` the assumption `x`.
open Evidentc in
private def assumeExample : String → List String := fun id => if id == "a" then ["x"] else []
-- A requirement that allows no assumption, or another one, refuses the proven claim; one that
-- allows `x` accepts it.
open Evidentc in
private def provenExample : List Claim := [⟨"a", .proven, "", "sa"⟩]
open Evidentc in
#guard unmetRequirementsWith assumeExample provenExample "a=proven" matches
  .ok ["a: required proven, actual proven under assumptions not allowed: x (sa)"]
open Evidentc in
#guard unmetRequirementsWith assumeExample provenExample "a=proven/x" matches .ok []
open Evidentc in
#guard unmetRequirementsWith assumeExample provenExample "a=proven/y" matches
  .ok ["a: required proven, actual proven under assumptions not allowed: x (sa)"]
open Evidentc in
#guard unmetRequirementsWith assumeExample provenExample "a=proven/x+y" matches .ok []
open Evidentc in
#guard unmetRequirementsWith (fun _ => ["x", "y", "z"]) provenExample "a=tested/y" matches
  .ok ["a: required tested, actual proven under assumptions not allowed: x, z (sa)"]
-- The id of the claim is not allowed unless the requirement names it: a table that gives the
-- claim its own id as an assumption is refused by a requirement that allows another name.
open Evidentc in
#guard unmetRequirementsWith (fun _ => ["a"]) provenExample "a=proven/x" matches
  .ok ["a: required proven, actual proven under assumptions not allowed: a (sa)"]
open Evidentc in
#guard unmetRequirementsWith (fun _ => ["a"]) provenExample "a=proven/a" matches .ok []
-- An `assumed` claim carries its own id; allowing that id does not make it reach `tested`.
open Evidentc in
#guard unmetRequirementsWith assumeExample [⟨"a", .assumed, "", "sa"⟩] "a=tested/a+x" matches
  .ok ["a: required tested, actual assumed (sa)"]
-- A refuted claim with the id still fails the requirement, and the message names it wherever it
-- stands, also when another claim with the id fails on an assumption only.
open Evidentc in
private def refutedLast : List Claim :=
  [⟨"a", .proven, "", "s1"⟩, ⟨"a", .refuted, "", "s2"⟩]
open Evidentc in
private def refutedFirst : List Claim :=
  [⟨"a", .refuted, "", "s2"⟩, ⟨"a", .proven, "", "s1"⟩]
open Evidentc in
#guard unmetRequirementsWith assumeExample refutedLast "a=proven/x" matches
  .ok ["a: required proven, actual refuted (s2)"]
open Evidentc in
#guard unmetRequirementsWith assumeExample refutedFirst "a=proven/x" matches
  .ok ["a: required proven, actual refuted (s2)"]
-- A claim that fails on its status and on an assumption: the status, then the assumption. The
-- proven claim with the same disallowed assumption is not named, in either order.
open Evidentc in
#guard unmetRequirementsWith assumeExample refutedLast "a=proven" matches
  .ok ["a: required proven, actual refuted under assumptions not allowed: x (s2)"]
open Evidentc in
#guard unmetRequirementsWith assumeExample refutedFirst "a=proven" matches
  .ok ["a: required proven, actual refuted under assumptions not allowed: x (s2)"]
open Evidentc in
#guard unmetRequirementsWith assumeExample [⟨"a", .assumed, "", "sa"⟩] "a=tested" matches
  .ok ["a: required tested, actual assumed under assumptions not allowed: x (sa)"]
-- What `parseAllowingProfile` reads, exactly.
open Evidentc in
private def parsesTo (spec : String)
    (expected : Evident.Verification.Assurance.AllowingProfile) : Bool :=
  match parseAllowingProfile spec with
  | .ok p => p == expected
  | .error _ => false
#guard parsesTo "a=proven/x+y" [{ claim := "a", required := .proven, allowed := ["x", "y"] }]
#guard parsesTo "a=tested" [{ claim := "a", required := .tested, allowed := [] }]
#guard parsesTo "a=tested/a,b=proven" [{ claim := "a", required := .tested, allowed := ["a"] },
  { claim := "b", required := .proven, allowed := [] }]
-- Names are compared exactly: a space is part of a name.
#guard parsesTo "a=proven/ x" [{ claim := "a", required := .proven, allowed := [" x"] }]
open Evidentc in
#guard unmetRequirementsWith assumeExample provenExample "a=proven/ x" matches
  .ok ["a: required proven, actual proven under assumptions not allowed: x (sa)"]
-- What the `check` command prints, and its exit code.
open Evidentc in
#guard checkOutput [] = (0, ["requirements met"])
open Evidentc in
#guard checkOutput ["m1", "m2"] = (1, ["requirements unmet:", "  m1", "  m2"])
-- Malformed requirements are errors, with or without a table.
open Evidentc in
#guard unmetRequirementsWith assumeExample [] "a=proven/" matches
  .error "empty assumption name in a=proven/"
open Evidentc in
#guard unmetRequirementsWith assumeExample [] "a=proven/x+" matches
  .error "empty assumption name in a=proven/x+"
open Evidentc in
#guard unmetRequirementsWith assumeExample [] "a=assumed/x" matches .error "unknown level assumed"
open Evidentc in
#guard unmetRequirementsWith assumeExample [] "a=proven/x/y" matches
  .error "unknown level proven/x/y"
open Evidentc in
#guard unmetRequirements [] "a=proven/" matches .error "empty assumption name in a=proven/"
-- Without a table the grammar is the same, and no claim has a named assumption: an allowed list
-- changes no verdict, and an `assumed` claim, which carries its own id, is below both levels.
open Evidentc in
#guard unmetRequirements [⟨"a", .proven, "", "sa"⟩] "a=proven/x" matches .ok []
open Evidentc in
#guard unmetRequirements [⟨"a", .assumed, "", "sa"⟩] "a=tested/a" matches
  .ok ["a: required tested, actual assumed (sa)"]
open Evidentc in
#guard unmetRequirements [⟨"a", .assumed, "", "sa"⟩] "a=tested" matches
  .ok ["a: required tested, actual assumed (sa)"]
-- On specs without `/`, `parseAllowingProfile` and `parseProfile` read the same requirements or
-- give the same error (proven for the specs that `parseProfile` reads:
-- `parseAllowingProfile_of_parseProfile`).
open Evidentc in
private def sameParse (spec : String) : Bool :=
  match parseProfile spec, parseAllowingProfile spec with
  | .ok p, .ok q => q == p.map fun r => { toRequirement := r }
  | .error e, .error e' => e == e'
  | _, _ => false
#guard ["a=proven", "a=proven,b=tested", "a=assumed", "a", "", "a=b=c", "a=proven,", "=tested",
  "a=proven,b=unknown,c"].all sameParse
#guard !sameParse "a=proven/x"
-- `unmetMessage`, the message without a table: the first claim below the requirement.
open Evidentc in
#guard unmetMessage
  [⟨"a", .proven, "", "s0"⟩, ⟨"a", .tested, "", "s1"⟩, ⟨"a", .unknown, "", "s2"⟩]
  ⟨"a", .proven⟩ = "a: required proven, actual tested (s1)"
open Evidentc in
#guard unmetMessage [⟨"b", .refuted, "", "s"⟩] ⟨"a", .proven⟩ = "a: no such claim"
