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

A claim of the assurance model may name a subject: what it is about, for example the model or
the code generated from it. A manifest claim has no such field. A generator that says what its
claims are about passes a table from claim ids to subjects (`Claim.toStdAbout`,
`unmetRequirementsAbout`, `runCheckAbout`); an id that the table maps to `none` has no subject,
and `Claim.toStd`, `unmetRequirements` and `runCheck` are the table that maps every id to
`none`. A requirement names a subject as `claim@subject=level`, and the pair of id and subject
is matched exactly: a requirement written `claim=level` reads only claims with no subject, so
it is not met by a claim to which the table gives a subject
(`unmetRequirementsAbout_no_subject`), and a requirement written `claim@subject=level` reads
only the claims about that subject. The subject is the text between the first `@` and the
`=`, compared as written; it cannot contain `=` or `,`. A claim id that contains `@` can
therefore not be required: `a@b=proven` is the id `a` about the subject `b`, and `@b=proven`
and `a@=proven` are errors. Nor can an id that contains `=` or `,`. `claimsWellFormed` rejects
such ids.

The table fails open in one direction. Removing the row of an id turns a requirement
`id@subject=level` from met to unmet, which is safe, but turns a requirement `id=level` from
unmet to met when the claim reaches the level: a claim that lost its subject is read as a
claim about nothing in particular. The check does not tell "this claim has no subject" from
"the table has no row for this claim", and it does not pin the table; both are assumptions of
a verdict on a requirement without `@` (a third state and a pin of the table are the subject
of issue #793). A requirement without `@` is parsed
as before (`parseRequirement_of_no_at`) and, with the table that maps every id to `none`,
gets the verdict of the reading by id alone (`satisfied_toStd_iff_satisfiedById`) and the same
message (`unmetMessageAbout_none`).

A claim of the assurance model may also state the range of inputs over which it holds, and a
requirement the range over which it asks (`Evident.Verification.Assurance.Domain`). A manifest
claim has no such field either, and the manifest is unchanged. A generator that states ranges
passes a second table, from claim ids to ranges, with the table of subjects
(`Claim.toStdOver`); an id that it maps to `none` states no range, which is not "every input".
There is no grammar for a range in a spec: every requirement that `parseProfile` reads asks
for no range (`parseProfile_domain`), so `unmetRequirements`, `unmetRequirementsAbout`,
`runCheck` and `runCheckAbout`, whose claims state no range, give the verdicts of the reading
by id and subject (`satisfied_toStdAbout_iff_satisfiedByKey`) and the same reports
(`unmetRequirementsAbout_eq_unmetProfileOver`). A requirement over a range is built in Lean, as
a value of the assurance model, and checked with `unmetProfileOver`, whose message for a
requirement that no claim covers says so (`unmetMessageOver`). The table of ranges fails as
the table of subjects does: a claim that lost its row is read as a claim with no stated
range, which stops meeting a requirement over a range (safe) and starts to count for a
requirement that asks for none.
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

/-- A manifest claim as a claim of the assurance model about the subject that the table
`subjectOf` gives its id, with no premises and no assumptions. An id that the table maps to
`none` has no subject. -/
def Claim.toStdAbout (subjectOf : String → Option String) (c : Claim) :
    Evident.Verification.Assurance.Claim :=
  { id := c.id, status := c.status, evidence := c.evidence, scope := c.scope,
    premises := [], assumptions := [], subject := subjectOf c.id }

/-- `Claim.toStd` is `Claim.toStdAbout` with the table that maps every id to `none`. -/
theorem Claim.toStdAbout_none (c : Claim) : c.toStdAbout (fun _ => none) = c.toStd := rfl

/-- A manifest claim as a claim of the assurance model about the subject that the table
`subjectOf` gives its id, over the range of inputs that the table `domainOf` gives its id,
with no premises and no assumptions. An id that `domainOf` maps to `none` states no range. -/
def Claim.toStdOver (subjectOf : String → Option String)
    (domainOf : String → Option Evident.Verification.Assurance.Domain) (c : Claim) :
    Evident.Verification.Assurance.Claim :=
  { id := c.id, status := c.status, evidence := c.evidence, scope := c.scope,
    premises := [], assumptions := [], subject := subjectOf c.id, domain := domainOf c.id }

/-- `Claim.toStdAbout` is `Claim.toStdOver` with the table that gives no id a range. -/
theorem Claim.toStdOver_none (subjectOf : String → Option String) (c : Claim) :
    c.toStdOver subjectOf (fun _ => none) = c.toStdAbout subjectOf := rfl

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

/-- Every id of the claims and the build-profile claims is used once, every build-profile
claim has a non-empty build profile that its id names, and no id contains `@`, `=` or `,`,
which a requirement (`claim@subject=level,claim=level`) cannot name in an id. The manifest
functions do not check
it; by convention each generator checks its claims with it (`#guard`). The requirement checker
does not rest on it: it reads every claim with a requirement's id, which for well-formed
claims is the first (`satisfied_iff_satisfiedFirst_of_wellFormed`). -/
def claimsWellFormed (cs : List Claim) (ps : List BuildProfileClaim) : Bool :=
  decide ((withBuildProfiles cs ps).map (·.id)).Nodup &&
    ps.all (fun p => !p.buildProfile.isEmpty && p.idNamesBuildProfile) &&
    (withBuildProfiles cs ps).all fun c =>
      !(c.id.contains '@' || c.id.contains '=' || c.id.contains ',')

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
  · rintro ⟨⟨c, hc | hc, hs⟩, hall, href⟩
    · exact ⟨⟨c, hc, hs⟩, fun d hd => hall d (.inl hd), fun d hd => href d (.inl hd)⟩
    · exact absurd hs.1.1 (hno c hc)
  · rintro ⟨⟨c, hc, hs⟩, hall, href⟩
    exact ⟨⟨c, .inl hc, hs⟩,
      fun d hd hds => hd.elim (fun hd => hall d hd hds) fun hd => absurd hds.1.1 (hno d hd),
      fun d hd hdr => hd.elim (fun hd => href d hd hdr) fun hd => absurd hdr.1.1 (hno d hd)⟩

/-- Compatibility: manifest claims read with no subject (`Claim.toStd`) satisfy a requirement
that names no subject and asks for no range exactly when they do under the reading by id
alone, the reading of the check before requirements could name a subject. Every requirement
read from a spec asks for no range (`parseProfile_domain`). -/
theorem satisfied_toStd_iff_satisfiedById {cs : List Claim}
    {r : Evident.Verification.Assurance.Requirement} (hr : r.subject = none)
    (hd : r.domain = none) :
    r.Satisfied (cs.map Claim.toStd) ↔ r.SatisfiedById (cs.map Claim.toStd) :=
  Evident.Verification.Assurance.Requirement.satisfied_iff_satisfiedById
    (fun c hc => by obtain ⟨d, _, rfl⟩ := List.mem_map.1 hc; rfl) hr
    (fun c hc => by obtain ⟨d, _, rfl⟩ := List.mem_map.1 hc; rfl) hd

/-- Compatibility: manifest claims read with the subjects of a table and no range
(`Claim.toStdAbout`) satisfy a requirement that asks for no range exactly when they do under
the reading by id and subject, the reading of the check before claims and requirements could
state a range. -/
theorem satisfied_toStdAbout_iff_satisfiedByKey {subjectOf : String → Option String}
    {cs : List Claim} {r : Evident.Verification.Assurance.Requirement} (hd : r.domain = none) :
    r.Satisfied (cs.map (Claim.toStdAbout subjectOf)) ↔
      r.SatisfiedByKey (cs.map (Claim.toStdAbout subjectOf)) :=
  Evident.Verification.Assurance.Requirement.satisfied_iff_satisfiedByKey
    (fun c hc => by obtain ⟨d, _, rfl⟩ := List.mem_map.1 hc; rfl) hd

/-- Compatibility: for claims whose ids are used once (`claimsWellFormed`), a requirement is
satisfied exactly when the first claim with its id reaches it. Reading every claim with the id
changes a verdict only for claims that repeat an id. -/
theorem satisfied_iff_satisfiedFirst_of_wellFormed {cs : List Claim} {ps : List BuildProfileClaim}
    {r : Evident.Verification.Assurance.Requirement} (h : claimsWellFormed cs ps = true) :
    r.Satisfied ((withBuildProfiles cs ps).map Claim.toStd) ↔
      r.SatisfiedFirst ((withBuildProfiles cs ps).map Claim.toStd) := by
  apply Evident.Verification.Assurance.Requirement.satisfied_iff_satisfiedFirst
  simp only [claimsWellFormed, Bool.and_eq_true, decide_eq_true_eq] at h
  simpa [List.map_map, Function.comp_def, Claim.toStd] using h.1.1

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

/-- The requirement written as `item` (`claim=level`), with no subject. An error for a
malformed item or an unknown level. -/
def parseRequirementPlain (item : String) :
    Except String Evident.Verification.Assurance.Requirement :=
  match item.splitOn "=" with
  | [id, lvl] =>
    match Level.parse lvl with
    | some l => pure { claim := id, required := l.toStatus }
    | none => throw s!"unknown level {lvl}"
  | _ => throw s!"bad requirement {item}"

/-- The requirement written as `item` when the text before its `=` has an `@`
(`claim@subject=level`): the id is the text before the first `@` and the subject the text
after it, which may contain further `@`. An error for an empty id or an empty subject. An
item with no `@` before the `=` is read by `parseRequirementPlain`. -/
def parseRequirementAbout (item : String) :
    Except String Evident.Verification.Assurance.Requirement :=
  match item.splitOn "=" with
  | [key, lvl] =>
    match key.splitOn "@" with
    | id :: s :: rest =>
      let subject := "@".intercalate (s :: rest)
      if id.isEmpty then throw s!"bad requirement {item}: no claim id before @"
      else if subject.isEmpty then throw s!"bad requirement {item}: no subject after @"
      else
        match Level.parse lvl with
        | some l => pure { claim := id, required := l.toStatus, subject := some subject }
        | none => throw s!"unknown level {lvl}"
    | _ => parseRequirementPlain item
  | _ => throw s!"bad requirement {item}"

/-- The requirement written as `item`: `claim=level`, with no subject, or
`claim@subject=level`. An item that contains no `@` is read by `parseRequirementPlain`
alone. -/
def parseRequirement (item : String) :
    Except String Evident.Verification.Assurance.Requirement :=
  if item.contains '@' then parseRequirementAbout item else parseRequirementPlain item

/-- An item with no `@` is parsed as an item was before requirements could name a subject. -/
theorem parseRequirement_of_no_at {item : String} (h : item.contains '@' = false) :
    parseRequirement item = parseRequirementPlain item := by
  simp [parseRequirement, h]

/-- An item with no `@` names no subject. -/
theorem parseRequirement_subject_of_no_at {item : String}
    {r : Evident.Verification.Assurance.Requirement} (hat : item.contains '@' = false)
    (h : parseRequirement item = .ok r) : r.subject = none := by
  rw [parseRequirement_of_no_at hat] at h
  unfold parseRequirementPlain at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h

/-- The profile written as `spec` (`claim=level,claim@subject=level`), in its order. An error
for the first malformed item or unknown level. -/
def parseProfile (spec : String) : Except String Evident.Verification.Assurance.Profile :=
  (spec.splitOn ",").mapM parseRequirement

private theorem exists_of_mem_mapM {α β : Type} {f : α → Except String β} :
    ∀ {l : List α} {p : List β}, l.mapM f = .ok p → ∀ a ∈ l, ∃ b ∈ p, f a = .ok b
  | [], _, _, _, ha => nomatch ha
  | x :: xs, p, h, a, ha => by
    rw [List.mapM_cons] at h
    cases hx : f x with
    | error e => simp [hx, bind, Except.bind] at h
    | ok b =>
      cases hxs : xs.mapM f with
      | error e => simp [hx, hxs, bind, Except.bind] at h
      | ok bs =>
        simp only [hx, hxs, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst h
        rcases List.mem_cons.1 ha with rfl | ha
        · exact ⟨b, List.mem_cons_self .., hx⟩
        · obtain ⟨b', hb', hfa⟩ := exists_of_mem_mapM hxs a ha
          exact ⟨b', List.mem_cons_of_mem _ hb', hfa⟩

/-- Every item of a spec that parses is parsed into a requirement of its profile. -/
theorem parseProfile_mem {spec item : String} {p : Evident.Verification.Assurance.Profile}
    (hp : parseProfile spec = .ok p) (hi : item ∈ spec.splitOn ",") :
    ∃ r ∈ p, parseRequirement item = .ok r :=
  exists_of_mem_mapM hp item hi

private theorem forall_of_mapM {α β : Type} {f : α → Except String β} {P : β → Prop}
    (hf : ∀ a b, f a = .ok b → P b) :
    ∀ {l : List α} {p : List β}, l.mapM f = .ok p → ∀ b ∈ p, P b
  | [], p, h, b, hb => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    cases hb
  | x :: xs, p, h, b, hb => by
    rw [List.mapM_cons] at h
    cases hx : f x with
    | error e => simp [hx, bind, Except.bind] at h
    | ok y =>
      cases hxs : xs.mapM f with
      | error e => simp [hx, hxs, bind, Except.bind] at h
      | ok ys =>
        simp only [hx, hxs, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst h
        rcases List.mem_cons.1 hb with rfl | hb
        · exact hf x b hx
        · exact forall_of_mapM hf hxs b hb

/-- A requirement written without `@` asks for no range. -/
theorem parseRequirementPlain_domain {item : String}
    {r : Evident.Verification.Assurance.Requirement} (h : parseRequirementPlain item = .ok r) :
    r.domain = none := by
  unfold parseRequirementPlain at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h

/-- There is no grammar for a range: a requirement read from an item asks for none. -/
theorem parseRequirement_domain {item : String}
    {r : Evident.Verification.Assurance.Requirement} (h : parseRequirement item = .ok r) :
    r.domain = none := by
  unfold parseRequirement at h
  split at h
  · unfold parseRequirementAbout at h
    split at h
    · split at h
      · dsimp only at h
        split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h; rfl
            · cases h
      · exact parseRequirementPlain_domain h
    · cases h
  · exact parseRequirementPlain_domain h

/-- There is no grammar for a range: every requirement of a profile read from a spec asks for
none. -/
theorem parseProfile_domain {spec : String} {p : Evident.Verification.Assurance.Profile}
    (hp : parseProfile spec = .ok p) : ∀ r ∈ p, r.domain = none :=
  forall_of_mapM (fun _ _ => parseRequirement_domain) hp

/-- The message for a requirement that `claims` do not meet: it names the first claim with the
id that does not reach the requirement, since every claim with the id is read. It is meant for
an unmet requirement: for a met one it answers that there is no such claim. It is the message
for claims and requirements with no subject (`unmetMessageAbout_none`). -/
def unmetMessage (claims : List Claim) (r : Evident.Verification.Assurance.Requirement) : String :=
  match claims.find? (fun c => c.id == r.claim && !r.required.ble c.status) with
  | none => s!"{r.claim}: no such claim"
  | some c =>
    s!"{r.claim}: required {Status.text r.required}, actual {c.status.text} ({c.scope})"

/-- The message for a requirement that `claims`, about the subjects of the table `subjectOf`,
do not meet. It names the first claim with the id and the subject that does not reach the
requirement. When no claim has the id and the subject but claims have the id, it says which
subject those are about (the table gives one subject per id), or `<none>` for no subject. It
is meant for an unmet requirement: for a met one it answers that there is no such claim. -/
def unmetMessageAbout (subjectOf : String → Option String) (claims : List Claim)
    (r : Evident.Verification.Assurance.Requirement) : String :=
  match claims.find? (fun c =>
    c.id == r.claim && subjectOf c.id == r.subject && !r.required.ble c.status) with
  | some c =>
    s!"{r.claim}: required {Status.text r.required}, actual {c.status.text} ({c.scope})"
  | none =>
    if claims.any (·.id == r.claim) && subjectOf r.claim != r.subject then
      let wanted := match r.subject with
        | none => "without a subject"
        | some s => s!"about {s}"
      s!"{r.claim}: required {Status.text r.required}, no claim {wanted} " ++
        s!"(claims exist about: {(subjectOf r.claim).getD "<none>"})"
    else s!"{r.claim}: no such claim"

/-- With no subject in the table or in the requirement, the message is `unmetMessage`. -/
theorem unmetMessageAbout_none (claims : List Claim)
    {r : Evident.Verification.Assurance.Requirement} (hr : r.subject = none) :
    unmetMessageAbout (fun _ => none) claims r = unmetMessage claims r := by
  simp only [unmetMessageAbout, unmetMessage, hr, beq_self_eq_true, Bool.and_true,
    bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ite_false]
  cases claims.find? (fun c => c.id == r.claim && !r.required.ble c.status) <;> rfl

/-- The requirements in `spec` (`claim=level,claim@subject=level`) that `claims`, about the
subjects of the table `subjectOf`, do not meet, one message each, in the order of `spec`: the
failing requirements of `Evident.Verification.Assurance.check`. An error for a malformed item
or an unknown level; nothing is reported then. -/
def unmetRequirementsAbout (subjectOf : String → Option String) (claims : List Claim)
    (spec : String) : Except String (List String) := do
  let p ← parseProfile spec
  match Evident.Verification.Assurance.check (claims.map (Claim.toStdAbout subjectOf)) p with
  | .met => pure []
  | .unmet f => pure (f.map (unmetMessageAbout subjectOf claims))

/-- The requirements in `spec` that `claims`, read with no subject, do not meet:
`unmetRequirementsAbout` with the table that maps every id to `none`. -/
def unmetRequirements (claims : List Claim) (spec : String) : Except String (List String) :=
  unmetRequirementsAbout (fun _ => none) claims spec

/-- `unmetRequirementsAbout` reports nothing exactly when every requirement of the parsed
profile is satisfied in the assurance model. -/
theorem unmetRequirementsAbout_eq_nil_iff {subjectOf : String → Option String}
    {claims : List Claim} {spec : String} {p : Evident.Verification.Assurance.Profile}
    (hp : parseProfile spec = .ok p) :
    unmetRequirementsAbout subjectOf claims spec = .ok [] ↔
      ∀ r ∈ p, r.Satisfied (claims.map (Claim.toStdAbout subjectOf)) := by
  rw [← Evident.Verification.Assurance.check_met_iff]
  simp only [unmetRequirementsAbout, hp, bind, Except.bind]
  cases h : Evident.Verification.Assurance.check (claims.map (Claim.toStdAbout subjectOf)) p with
  | met => simp [pure, Except.pure]
  | unmet f =>
    have hne := (Evident.Verification.Assurance.check_unmet_iff.1 h).2
    cases f with
    | nil => exact absurd rfl hne
    | cons _ _ => simp [pure, Except.pure]

/-- `unmetRequirements` reports nothing exactly when every requirement of the parsed
profile is satisfied in the assurance model. -/
theorem unmetRequirements_eq_nil_iff {claims : List Claim} {spec : String}
    {p : Evident.Verification.Assurance.Profile} (hp : parseProfile spec = .ok p) :
    unmetRequirements claims spec = .ok [] ↔
      ∀ r ∈ p, r.Satisfied (claims.map Claim.toStd) :=
  unmetRequirementsAbout_eq_nil_iff (subjectOf := fun _ => none) hp

/-- Security: a requirement that names no subject is not met by claims about a subject. When
nothing is reported, every item of `spec` with no `@` parses into a requirement whose id is
the id of a claim to which the table gives no subject; so when the table gives a subject to
every claim with the id of such an item, the item is reported as unmet, whatever the status of
those claims. -/
theorem unmetRequirementsAbout_no_subject {subjectOf : String → Option String}
    {claims : List Claim} {spec item : String}
    (h : unmetRequirementsAbout subjectOf claims spec = .ok [])
    (hi : item ∈ spec.splitOn ",") (hat : item.contains '@' = false) :
    ∃ r, parseRequirement item = .ok r ∧
      ∃ c ∈ claims, c.id = r.claim ∧ subjectOf c.id = none := by
  cases hp : parseProfile spec with
  | error e => simp [unmetRequirementsAbout, hp, bind, Except.bind] at h
  | ok p =>
    obtain ⟨r, hr, hparse⟩ := parseProfile_mem hp hi
    obtain ⟨⟨c', hc', ⟨hid, hsub⟩, _⟩, _⟩ :=
      (unmetRequirementsAbout_eq_nil_iff hp).1 h r hr
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
    exact ⟨r, hparse, c, hc, hid,
      hsub.trans (parseRequirement_subject_of_no_at hat hparse)⟩

/-- The message for a requirement that `claims`, about the subjects of the table `subjectOf`
and over the ranges of the table `domainOf`, do not meet. It names the first claim that fails
the requirement: a supporting claim (with the id and the subject, over a range that covers
the asked one) that does not reach it, or a refuted claim with the id and the subject whose
range is not provably elsewhere. When no claim supports the requirement but claims have its
id and its subject, it says that none covers the asked range. Otherwise it is
`unmetMessageAbout`. It is meant for an unmet requirement. -/
def unmetMessageOver (subjectOf : String → Option String)
    (domainOf : String → Option Evident.Verification.Assurance.Domain) (claims : List Claim)
    (r : Evident.Verification.Assurance.Requirement) : String :=
  let std := claims.map (Claim.toStdOver subjectOf domainOf)
  match std.find? (fun c => (r.supports c || r.refutes c) && !r.required.ble c.status) with
  | some c =>
    s!"{r.claim}: required {Status.text r.required}, actual {Status.text c.status} ({c.scope})"
  | none =>
    if std.any r.reads && !std.any r.supports then
      let wanted := match r.domain with
        | none => "no claim without a range"
        | some _ => "no claim over a range that covers the required one"
      s!"{r.claim}: required {Status.text r.required}, {wanted} " ++
        "(claims exist with this id and subject)"
    else unmetMessageAbout subjectOf claims r

/-- With no range in the table or in the requirement, the message is `unmetMessageAbout`. -/
theorem unmetMessageOver_none (subjectOf : String → Option String) (claims : List Claim)
    {r : Evident.Verification.Assurance.Requirement} (hr : r.domain = none) :
    unmetMessageOver subjectOf (fun _ => none) claims r =
      unmetMessageAbout subjectOf claims r := by
  have hsup : ∀ c : Claim, r.supports (c.toStdOver subjectOf fun _ => none) =
      r.reads (c.toStdOver subjectOf fun _ => none) := fun c => by
    simp [Evident.Verification.Assurance.Requirement.supports,
      Evident.Verification.Assurance.Requirement.covers, Claim.toStdOver, hr]
  have hp : (fun c : Claim =>
        (r.supports (c.toStdOver subjectOf fun _ => none) ||
          r.refutes (c.toStdOver subjectOf fun _ => none)) &&
          !r.required.ble (c.toStdOver subjectOf fun _ => none).status) =
      fun c => c.id == r.claim && subjectOf c.id == r.subject && !r.required.ble c.status := by
    funext c
    rw [hsup c]
    simp only [Evident.Verification.Assurance.Requirement.refutes,
      Evident.Verification.Assurance.Requirement.reads, Claim.toStdOver]
    cases (c.id == r.claim && subjectOf c.id == r.subject) <;> simp
  have hany : (claims.map (Claim.toStdOver subjectOf fun _ => none)).any r.supports =
      (claims.map (Claim.toStdOver subjectOf fun _ => none)).any r.reads := by
    simp only [List.any_map, Function.comp_def, hsup]
  simp only [unmetMessageOver, List.find?_map, Function.comp_def, hp, hany]
  unfold unmetMessageAbout
  cases claims.find?
      (fun c => c.id == r.claim && subjectOf c.id == r.subject && !r.required.ble c.status) with
  | some c => rfl
  | none => simp

/-- The requirements of the profile `p` that `claims`, about the subjects of the table
`subjectOf` and over the ranges of the table `domainOf`, do not meet, one message each, in
the order of `p`: the failing requirements of `Evident.Verification.Assurance.check`. The
profile is a value of the assurance model, since a spec cannot state a range. -/
def unmetProfileOver (subjectOf : String → Option String)
    (domainOf : String → Option Evident.Verification.Assurance.Domain) (claims : List Claim)
    (p : Evident.Verification.Assurance.Profile) : List String :=
  match Evident.Verification.Assurance.check
      (claims.map (Claim.toStdOver subjectOf domainOf)) p with
  | .met => []
  | .unmet f => f.map (unmetMessageOver subjectOf domainOf claims)

/-- `unmetProfileOver` reports nothing exactly when every requirement of the profile is
satisfied in the assurance model. -/
theorem unmetProfileOver_eq_nil_iff {subjectOf : String → Option String}
    {domainOf : String → Option Evident.Verification.Assurance.Domain} {claims : List Claim}
    {p : Evident.Verification.Assurance.Profile} :
    unmetProfileOver subjectOf domainOf claims p = [] ↔
      ∀ r ∈ p, r.Satisfied (claims.map (Claim.toStdOver subjectOf domainOf)) := by
  rw [← Evident.Verification.Assurance.check_met_iff]
  simp only [unmetProfileOver]
  cases h : Evident.Verification.Assurance.check
      (claims.map (Claim.toStdOver subjectOf domainOf)) p with
  | met => simp
  | unmet f =>
    have hne := (Evident.Verification.Assurance.check_unmet_iff.1 h).2
    cases f with
    | nil => exact absurd rfl hne
    | cons _ _ => simp

/-- Compatibility: the reports of a spec are those of its profile with no range in the table.
A spec states no range, so `unmetRequirementsAbout` reports what it did before claims and
requirements could state one. -/
theorem unmetRequirementsAbout_eq_unmetProfileOver {subjectOf : String → Option String}
    {claims : List Claim} {spec : String} {p : Evident.Verification.Assurance.Profile}
    (hp : parseProfile spec = .ok p) :
    unmetRequirementsAbout subjectOf claims spec =
      .ok (unmetProfileOver subjectOf (fun _ => none) claims p) := by
  have hmap : claims.map (Claim.toStdOver subjectOf fun _ => none) =
      claims.map (Claim.toStdAbout subjectOf) := rfl
  simp only [unmetRequirementsAbout, unmetProfileOver, hp, bind, Except.bind, hmap]
  cases h : Evident.Verification.Assurance.check (claims.map (Claim.toStdAbout subjectOf)) p with
  | met => rfl
  | unmet f =>
    have hf : ∀ r ∈ f, r.domain = none := fun r hr =>
      parseProfile_domain hp r ((Evident.Verification.Assurance.check_unmet_mem h r).1 hr).1
    simp only [pure, Except.pure]
    exact congrArg Except.ok (List.map_congr_left fun r hr =>
      (unmetMessageOver_none subjectOf claims (hf r hr)).symm)

/-- The `check` command of a generator whose claims are about the subjects of the table
`subjectOf`: prints `requirements met` and returns 0, or prints every unmet requirement to
standard error and returns 1. A malformed `spec` is thrown as an error. -/
def runCheckAbout (subjectOf : String → Option String) (claims : List Claim) (spec : String) :
    IO UInt32 := do
  let unmet ← IO.ofExcept (unmetRequirementsAbout subjectOf claims spec)
  if unmet.isEmpty then
    IO.println "requirements met"; pure 0
  else
    IO.eprintln "requirements unmet:"
    for u in unmet do IO.eprintln s!"  {u}"
    pure 1

/-- The `check` command of a generator whose claims have no subject: `runCheckAbout` with the
table that maps every id to `none`. -/
def runCheck (claims : List Claim) (spec : String) : IO UInt32 :=
  runCheckAbout (fun _ => none) claims spec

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
-- Without `@` and without a table, the reports and errors are the texts below, which are the
-- ones of the check before requirements could name a subject: met, unmet by status and no
-- such claim (above), a malformed item, an unknown level (above) and the empty spec.
open Evidentc in
#guard unmetRequirements [⟨"a", .proven, "", "sa"⟩] "a=proven" matches .ok []
open Evidentc in
#guard unmetRequirements [⟨"a", .tested, "", "sa"⟩] "a=proven,a=tested" matches
  .ok ["a: required proven, actual tested (sa)"]
open Evidentc in
#guard unmetRequirements [⟨"a", .proven, "", "sa"⟩] "b=proven" matches .ok ["b: no such claim"]
open Evidentc in
#guard unmetRequirements [⟨"a", .proven, "", "sa"⟩] "a" matches .error "bad requirement a"
open Evidentc in
#guard unmetRequirements [⟨"a", .proven, "", "sa"⟩] "a=proven=x" matches
  .error "bad requirement a=proven=x"
open Evidentc in
#guard unmetRequirements [⟨"a", .proven, "", "sa"⟩] "a=proven," matches .error "bad requirement "
open Evidentc in
#guard unmetRequirements [⟨"a", .proven, "", "sa"⟩] "" matches .error "bad requirement "
-- The grammar of a subject: the id is the text before the first `@`, the subject the text
-- after it; an empty id or subject is an error.
open Evidentc in
#guard parseProfile "a@rust=proven,b=tested" matches
  .ok [⟨"a", .proven, some "rust", none⟩, ⟨"b", .tested, none, none⟩]
open Evidentc in
#guard parseProfile "a@b@c=proven" matches .ok [⟨"a", .proven, some "b@c", none⟩]
open Evidentc in
#guard parseProfile "a@=proven" matches .error "bad requirement a@=proven: no subject after @"
open Evidentc in
#guard parseProfile "@rust=proven" matches
  .error "bad requirement @rust=proven: no claim id before @"
open Evidentc in
#guard parseProfile "a@rust=assumed" matches .error "unknown level assumed"
open Evidentc in
#guard parseProfile "a@rust" matches .error "bad requirement a@rust"
open Evidentc in
#guard parseProfile "a=proven@rust" matches .error "unknown level proven@rust"
-- Subjects are matched exactly. With the claim `stability` about the model: a requirement
-- about the generated code is unmet, a requirement that names no subject is unmet, and the
-- requirement about the model is met. A claim that the table gives no subject is read as
-- before, and is not about any subject.
open Evidentc in
private def subjectOfExample : String → Option String
  | "stability" => some "model"
  | _ => none
open Evidentc in
private def subjectClaimsExample : List Claim :=
  [⟨"stability", .proven, "", "ss"⟩, ⟨"a", .proven, "", "sa"⟩]
open Evidentc in
#guard unmetRequirementsAbout subjectOfExample subjectClaimsExample "stability@rust=proven" matches
  .ok ["stability: required proven, no claim about rust (claims exist about: model)"]
open Evidentc in
#guard unmetRequirementsAbout subjectOfExample subjectClaimsExample "stability=proven" matches
  .ok ["stability: required proven, no claim without a subject (claims exist about: model)"]
open Evidentc in
#guard unmetRequirementsAbout subjectOfExample subjectClaimsExample
  "stability@model=proven,a=proven" matches .ok []
open Evidentc in
#guard unmetRequirementsAbout subjectOfExample subjectClaimsExample
  "a@rust=proven,b@rust=proven" matches
  .ok ["a: required proven, no claim about rust (claims exist about: <none>)",
    "b: no such claim"]
open Evidentc in
#guard unmetRequirementsAbout subjectOfExample
  [⟨"stability", .tested, "", "ss"⟩] "stability@model=proven" matches
  .ok ["stability: required proven, actual tested (ss)"]
-- The message of a requirement about a subject names the level of the claim about that
-- subject; a claim with the id about another subject is not named as the one that falls
-- short, although it does not reach the level either.
open Evidentc in
#guard unmetRequirementsAbout (fun id => if id == "stability" then some "rust" else none)
  [⟨"stability", .tested, "", "ss"⟩] "stability@rust=proven" matches
  .ok ["stability: required proven, actual tested (ss)"]
open Evidentc in
#guard unmetRequirementsAbout (fun id => if id == "stability" then some "rust" else none)
  [⟨"stability", .tested, "", "ss"⟩] "stability=proven" matches
  .ok ["stability: required proven, no claim without a subject (claims exist about: rust)"]
-- Without a table the same claims have no subject: the requirement that names none is met,
-- and the requirement about the model is not.
open Evidentc in
#guard unmetRequirements subjectClaimsExample "stability=proven" matches .ok []
open Evidentc in
#guard unmetRequirements subjectClaimsExample "stability@model=proven" matches
  .ok ["stability: required proven, no claim about model (claims exist about: <none>)"]
-- Ranges. With the claim `bound` over 0 ≤ x ≤ 10 and the claim `a` with no range: a
-- requirement on `bound` over 2 ≤ x ≤ 5 is met; over 0 ≤ x ≤ 20, or with no range, it is
-- unmet, and the message says that no claim covers it; a requirement on `a` over a range is
-- unmet; a claim that is missing is reported as before.
open Evidentc in
private def rangeExample (lo hi : Int) : Evident.Verification.Assurance.Domain :=
  ⟨[("x", ⟨lo, hi⟩)]⟩
open Evidentc in
private def domainOfExample : String → Option Evident.Verification.Assurance.Domain
  | "bound" => some (rangeExample 0 10)
  | _ => none
open Evidentc in
private def rangeClaimsExample (s : Status) : List Claim :=
  [⟨"bound", s, "", "sb"⟩, ⟨"a", .proven, "", "sa"⟩]
open Evidentc in
#guard unmetProfileOver (fun _ => none) domainOfExample (rangeClaimsExample .proven)
  [⟨"bound", .proven, none, some (rangeExample 2 5)⟩, ⟨"a", .proven, none, none⟩] = []
open Evidentc in
#guard unmetProfileOver (fun _ => none) domainOfExample (rangeClaimsExample .proven)
  [⟨"bound", .proven, none, some (rangeExample 0 20)⟩, ⟨"bound", .proven, none, none⟩,
    ⟨"a", .proven, none, some (rangeExample 2 5)⟩,
    ⟨"c", .proven, none, some (rangeExample 2 5)⟩] =
  ["bound: required proven, no claim over a range that covers the required one " ++
      "(claims exist with this id and subject)",
    "bound: required proven, no claim without a range (claims exist with this id and subject)",
    "a: required proven, no claim over a range that covers the required one " ++
      "(claims exist with this id and subject)",
    "c: no such claim"]
-- A claim over a covering range that does not reach the level is named, and so is a refuted
-- claim whose range does not cover the required one but is not provably elsewhere; a refuted
-- claim provably elsewhere leaves "no claim covers".
open Evidentc in
#guard unmetProfileOver (fun _ => none) domainOfExample (rangeClaimsExample .tested)
  [⟨"bound", .proven, none, some (rangeExample 2 5)⟩] =
  ["bound: required proven, actual tested (sb)"]
open Evidentc in
#guard unmetProfileOver (fun _ => none) domainOfExample (rangeClaimsExample .refuted)
  [⟨"bound", .proven, none, some (rangeExample 5 20)⟩] =
  ["bound: required proven, actual refuted (sb)"]
open Evidentc in
#guard unmetProfileOver (fun _ => none) domainOfExample (rangeClaimsExample .refuted)
  [⟨"bound", .proven, none, some (rangeExample 11 20)⟩] =
  ["bound: required proven, no claim over a range that covers the required one " ++
    "(claims exist with this id and subject)"]
-- With no range in the table, the reports are those of the spec.
open Evidentc in
#guard (match unmetRequirementsAbout subjectOfExample subjectClaimsExample
    "stability@rust=proven,stability=proven,a=proven,b=tested" with
  | .ok l => l == unmetProfileOver subjectOfExample (fun _ => none) subjectClaimsExample
    [⟨"stability", .proven, some "rust", none⟩, ⟨"stability", .proven, none, none⟩,
      ⟨"a", .proven, none, none⟩, ⟨"b", .tested, none, none⟩] && l.length == 3
  | _ => false)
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
-- An id that a requirement cannot name is not well formed.
open Evidentc in
#guard !claimsWellFormed [⟨"a@rust", .proven, "", "sa"⟩] []
open Evidentc in
#guard !claimsWellFormed [⟨"a=b", .proven, "", "sa"⟩] []
open Evidentc in
#guard !claimsWellFormed [⟨"a,b", .proven, "", "sa"⟩] []
open Evidentc in
#guard !claimsWellFormed []
  [{ id := "c@_debug", status := .tested, evidence := "", scope := "", buildProfile := "debug" }]
open Evidentc in
#guard !claimsWellFormed []
  [{ id := "c_release", status := .tested, evidence := "e", scope := "s", buildProfile := "debug" }]
