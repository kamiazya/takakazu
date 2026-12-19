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
requirements as `claim=level,claim=level`, and reports every one that the claims do not meet.
There are two forms of the check, each with its own table, and they are not composed: the
check with a table of assumptions (`unmetRequirementsWith`, which reads every claim with no
subject), and the check with a table of subjects (`unmetRequirementsAbout`, which allows no
assumption). The grammar of an item is `claim=level`, `claim@subject=level`, and either
followed by `/a+b`; the first form of the check reads all of it and reports an item that names
a subject as unmet, and the second form refuses an item with `/`. No function here checks a
claim about a subject under an allowed assumption.

A requirement may allow named assumptions: `claim=level/a+b` allows the assumptions `a` and
`b`, and `claim=level` allows none. The level and the allowed assumptions are two independent
requirements: allowing a name never lowers the level
(`unmetRequirementsWith_level_reached`). The assumptions of a claim are not a member of the
manifest claim: a generator passes them as a table (`AssumptionTable`, `runCheckWith`) whose
entry for a claim id is one of three states: no assumption, these assumptions, or not known. A
requirement is met when a claim with its id exists and, for every claim with its id, the
assumptions are known, the level is reached, and every assumption the claim carries is
allowed (`unmetRequirementsWith_eq_nil_iff`). So:

* a claim whose assumptions are not known meets no requirement, whatever the requirement
  allows (`unmetRequirementsWith_ne_nil_of_unknown`);
* a table that knows less or names more never turns "unmet" into "met": an entry may be
  forgotten (known to not known) or grow (more assumptions named)
  (`unmetRequirementsWith_of_weakens`, `unmetRequirementsWith_of_forgets`);
* a claim with an assumption that the requirement does not allow fails it, whatever its
  status, and a requirement that allows none is met only by claims that the table states to
  rest on no assumption (`unmetRequirementsWith_no_assumptions_of_allowed_nil`,
  `unmetRequirementsWith_no_assumptions`);
* a manifest claim whose assumptions are not known has no reading as a claim of the assurance
  model (`Claim.toStdWith_eq_none_iff`): no function here turns "not known" into "none".

`runCheck` and `unmetRequirements` take no table. They are the check with the table that
answers "no assumption" for every id. Their verdict is the one of
`Evident.Verification.Assurance.check` (`unmetRequirements_eq_nil_iff`), the check of evident
that allows no assumption. For the levels that can be asked here it is also the verdict of the
level alone (`unmetRequirements_eq_nil_iff_satisfiedLevel`): a manifest claim read so carries an
assumption only when it is `assumed`, and such a claim is below both levels. A generator that
passes a table writes its own answer for the ids it does not list, and "not known" is the safe
one. A manifest key for the assumptions of a claim is not defined here: `Claim.json` writes
none.

What the check does not contain:

* without a table, whether a claim rests on an assumption. The manifest format has no field
  for assumptions, so the check without a table reads every manifest claim as naming none.
  This is a reading by design, and nothing establishes it: a generator whose claims rest on
  assumptions must use the form with a table (`runCheckWith`);
* whether the table is true. A table may state "no assumption" for a claim that rests on one,
  and the check then reads the claim as resting on none. A table is not pinned and has no
  inventory, as claims have one (`Evident.Verification.Assurance.checkComplete`): an entry
  replaced by another entry that knows more or names less is not detected;
* an assumption name is a string, compared exactly. Names have no canonical form: `a=proven/ x`
  allows the name ` x`, with its space, and not `x`. A name that a requirement allows is never
  empty and contains none of `,`, `+` and `/`, which the grammar reads as separators; a name of
  a table is not restricted, and one that contains `, ` makes a message ambiguous, since a
  message separates the names it lists with `, `;
* which claim a message names when several claims with one id fail a requirement in the same
  way: the first of them, so the claim named can depend on the order of the claims. The verdict
  does not;
* whether an allowed assumption holds.

A claim of the assurance model may name a subject: what it is about, for example the model or
the code generated from it. A manifest claim has no such field. A generator that says what its
claims are about passes a table from claim ids to subjects (`Claim.toStdAbout`,
`unmetRequirementsAbout`, `runCheckAbout`); an id that the table maps to `none` has no subject,
and `Claim.toStd` is the table that maps every id to `none`. The requirements are checked with
`Evident.Verification.Assurance.check`, which allows no assumption; a manifest claim read so
names none, and an `assumed` one is below both levels. A requirement names a subject as
`claim@subject=level`, and the pair of id and subject is matched exactly: a requirement written `claim=level` reads only claims with no subject, so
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
gets, for the levels that can be asked here, the verdict of the reading by id alone
(`satisfied_toStd_iff_satisfiedById`) and the same message (`unmetMessageAbout_none`).

A claim of the assurance model may also state the range of inputs over which it holds, and a
requirement the range over which it asks (`Evident.Verification.Assurance.Domain`). A manifest
claim has no such field either, and the manifest is unchanged. A generator that states ranges
passes a second table, from claim ids to ranges, with the table of subjects
(`Claim.toStdOver`); an id that it maps to `none` states no range, which is not "every input".
There is no grammar for a range in a spec: every requirement that `parseProfile` reads asks
for no range (`parseProfile_domain`), so `unmetRequirementsAbout` and `runCheckAbout`, whose
claims state no range, give the verdicts of the reading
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

/-- What a generator states about the assumptions of the claims, by claim id:

| entry | meaning |
| --- | --- |
| `some []` | the claim is stated to rest on no named assumption |
| `some as` | the claim rests on the assumptions named in `as` |
| `none` | not known: nothing is stated about the assumptions of the claim |

A claim whose entry is `none` meets no requirement (`unmetRequirementsWith_ne_nil_of_unknown`).
`none` is not `some []`: a table answers `some []` only for the claims that it states to rest
on no assumption. -/
abbrev AssumptionTable := String → Option (List String)

/-- `AssumptionTable.Forgets assume' assume`: the table `assume'` is `assume` with some entries
forgotten. Each entry of `assume'` is `none` or the entry of `assume`. -/
def AssumptionTable.Forgets (assume' assume : AssumptionTable) : Prop :=
  ∀ id, assume' id = none ∨ assume' id = assume id

/-- `AssumptionTable.Weakens assume' assume`: the table `assume'` says no more in favour of any
claim than `assume`. Each entry of `assume'` is `none`, or names every assumption that the
entry of `assume` names, and possibly more. -/
def AssumptionTable.Weakens (assume' assume : AssumptionTable) : Prop :=
  ∀ id, assume' id = none ∨
    ∃ as as', assume id = some as ∧ assume' id = some as' ∧ as ⊆ as'

/-- Forgetting entries is one way of weakening a table. -/
theorem AssumptionTable.Forgets.weakens {assume' assume : AssumptionTable}
    (h : AssumptionTable.Forgets assume' assume) : AssumptionTable.Weakens assume' assume :=
  fun id => by
    rcases h id with h | h
    · exact .inl h
    · cases hA : assume id with
      | none => exact .inl (h.trans hA)
      | some as => exact .inr ⟨as, as, rfl, h.trans hA, List.Subset.refl _⟩

/-- A manifest claim as a claim of the assurance model, with no premises and the assumptions
`as`, which the caller states. -/
def Claim.toStdAssuming (as : List String) (c : Claim) : Evident.Verification.Assurance.Claim :=
  { id := c.id, status := c.status, evidence := c.evidence, scope := c.scope,
    premises := [], assumptions := as }

/-- A manifest claim as a claim of the assurance model, with no premises and the assumptions
that the table `assume` gives for its id. There is none when the entry is `none`: a claim whose
assumptions are not known has no reading as a claim of the assurance model, in which an empty
list of assumptions says that the claim rests on none. -/
def Claim.toStdWith (assume : AssumptionTable) (c : Claim) :
    Option Evident.Verification.Assurance.Claim :=
  (assume c.id).map c.toStdAssuming

/-- With the table that states no assumption for every claim, `Claim.toStdWith` gives
`Claim.toStd`. -/
theorem Claim.toStdWith_nil (c : Claim) : c.toStdWith (fun _ => some []) = some c.toStd := rfl

/-- An unknown entry, and only an unknown entry, yields no claim of the assurance model. -/
theorem Claim.toStdWith_eq_none_iff {assume : AssumptionTable} {c : Claim} :
    c.toStdWith assume = none ↔ assume c.id = none := by
  simp [Claim.toStdWith]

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
for `proven` or `tested` that names no subject and asks for no range exactly when they do under
the reading by id alone, the reading of the check before requirements could name a subject.
Every requirement read from a spec asks for one of the two levels and for no range
(`parseProfile_required`, `parseProfile_domain`). The level is needed: the check allows no
assumption, that reading does not read assumptions, and an `assumed` manifest claim carries its
own id and is below both levels. -/
theorem satisfied_toStd_iff_satisfiedById {cs : List Claim}
    {r : Evident.Verification.Assurance.Requirement} (hr : r.subject = none)
    (hd : r.domain = none) (hreq : r.required = .proven ∨ r.required = .tested) :
    r.Satisfied (cs.map Claim.toStd) ↔ r.SatisfiedById (cs.map Claim.toStd) :=
  (Evident.Verification.Assurance.Requirement.satisfied_iff_satisfiedLevel_of_floor hreq
    fun c hc _ => by obtain ⟨d, _, rfl⟩ := List.mem_map.1 hc; rfl).trans
  (Evident.Verification.Assurance.Requirement.satisfiedLevel_iff_satisfiedById
    (fun c hc => by obtain ⟨d, _, rfl⟩ := List.mem_map.1 hc; rfl) hr
    (fun c hc => by obtain ⟨d, _, rfl⟩ := List.mem_map.1 hc; rfl) hd)

/-- Compatibility: manifest claims read with the subjects of a table and no range
(`Claim.toStdAbout`) satisfy a requirement for `proven` or `tested` that asks for no range
exactly when they do under the reading by id and subject, the reading of the check before
claims and requirements could state a range. The level is needed, as in
`satisfied_toStd_iff_satisfiedById`. -/
theorem satisfied_toStdAbout_iff_satisfiedByKey {subjectOf : String → Option String}
    {cs : List Claim} {r : Evident.Verification.Assurance.Requirement} (hd : r.domain = none)
    (hreq : r.required = .proven ∨ r.required = .tested) :
    r.Satisfied (cs.map (Claim.toStdAbout subjectOf)) ↔
      r.SatisfiedByKey (cs.map (Claim.toStdAbout subjectOf)) :=
  (Evident.Verification.Assurance.Requirement.satisfied_iff_satisfiedLevel_of_floor hreq
    fun c hc _ => by obtain ⟨d, _, rfl⟩ := List.mem_map.1 hc; rfl).trans
  (Evident.Verification.Assurance.Requirement.satisfiedLevel_iff_satisfiedByKey
    (fun c hc => by obtain ⟨d, _, rfl⟩ := List.mem_map.1 hc; rfl) hd)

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

/-- A requirement written without `@` asks for `proven` or `tested`. -/
theorem parseRequirementPlain_required {item : String}
    {r : Evident.Verification.Assurance.Requirement} (h : parseRequirementPlain item = .ok r) :
    r.required = .proven ∨ r.required = .tested := by
  unfold parseRequirementPlain at h
  split at h
  · split at h
    · rename_i l _
      cases h
      cases l <;> simp [Level.toStatus]
    · cases h
  · cases h

/-- A requirement read from an item asks for `proven` or `tested`. -/
theorem parseRequirement_required {item : String}
    {r : Evident.Verification.Assurance.Requirement} (h : parseRequirement item = .ok r) :
    r.required = .proven ∨ r.required = .tested := by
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
            · rename_i l _
              cases h
              cases l <;> simp [Level.toStatus]
            · cases h
      · exact parseRequirementPlain_required h
    · cases h
  · exact parseRequirementPlain_required h

/-- Every requirement of a profile read from a spec asks for `proven` or `tested`. -/
theorem parseProfile_required {spec : String} {p : Evident.Verification.Assurance.Profile}
    (hp : parseProfile spec = .ok p) : ∀ r ∈ p, r.required = .proven ∨ r.required = .tested :=
  forall_of_mapM (fun _ _ => parseRequirement_required) hp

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

/-- One requirement as `parseRequirement` reads it (`claim=level` or `claim@subject=level`, no
assumption allowed), or one followed by `/a+b` (the assumptions `a` and `b` allowed: after the
level a `/`, then the names separated by `+`). An error for a malformed item, an unknown level
or an empty assumption name. A name that is read contains none of `,`, `+` and `/`: a profile
is split at each `,`, the names at each `+`, and a second `/` is an error. The item is read
first as in `parseProfile`, so an item that `parseProfile` reads is read the same
(`parseAllowingProfile_of_parseProfile`). The check with a table of assumptions reads claims
with no subject, so it reports a requirement that names a subject as unmet. -/
def parseAllowingRequirement (item : String) :
    Except String Evident.Verification.Assurance.AllowingRequirement :=
  match parseRequirement item with
  | .ok r => pure { toRequirement := r }
  | .error e =>
    match item.splitOn "/" with
    | [head, names] =>
      match parseRequirement head with
      | .ok r =>
        if (names.splitOn "+").any (·.isEmpty) then throw s!"empty assumption name in {item}"
        else pure { toRequirement := r, allowed := names.splitOn "+" }
      | .error e' => throw e'
    | _ => throw e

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
  exact ⟨by simp [parseAllowingRequirement, h, pure, Except.pure], parseRequirement_required h⟩

/-- The message for a requirement that `claims`, with the assumptions of the table `assume`, do
not meet. A requirement that names a subject gets the message of `unmetMessageAbout` for
claims with no subject: the check with a table of assumptions reads no subject. For a
requirement that names none, every claim with the id is read, and the kind of failure that
the message reports does not depend on the order of the claims: a status below the
requirement before assumptions that are not known, before assumptions that are not allowed.
Among several claims that fail in the kind reported, the message names the first, so the claim named can depend on the order.

* when a claim with the id is below the required status, the message names the first such
  claim and its status, and then that its assumptions are not known (written `actual
  <status>; the assumptions of the claim are not known`: the status as in the message for a
  status alone, then a `;`, so that a status `unknown` is not read as the assumptions), or
  those of the assumptions that the table gives it which the requirement does not allow, if
  any (an `assumed` claim's own id is not repeated: its status says it);
* otherwise, when the assumptions of a claim with the id are not known, it names the first
  such claim and says so;
* otherwise it names the first claim with the id that carries an assumption which the
  requirement does not allow, with those assumptions.

It is meant for an unmet requirement: for a met one it answers that there is no such claim. -/
def unmetMessageWith (assume : AssumptionTable) (claims : List Claim)
    (r : Evident.Verification.Assurance.AllowingRequirement) : String :=
  let notAllowed (as : List String) : List String := as.filter (!r.allowed.contains ·)
  let under (as : List String) : String :=
    if as.isEmpty then "" else s!" under assumptions not allowed: {", ".intercalate as}"
  let required : String := s!"{r.claim}: required {Status.text r.required}"
  let notKnown : String := "assumptions of the claim are not known"
  let carriedNotAllowed (c : Claim) : List String :=
    match c.toStdWith assume with
    | some s => notAllowed s.carried
    | none => []
  if r.subject.isSome then unmetMessageAbout (fun _ => none) claims r.toRequirement else
  match claims.find? (fun c => c.id == r.claim && !r.required.ble c.status) with
  | some c =>
    match assume c.id with
    | none => s!"{required}, actual {c.status.text}; the {notKnown} ({c.scope})"
    | some as => s!"{required}, actual {c.status.text}{under (notAllowed as)} ({c.scope})"
  | none =>
    match claims.find? (fun c => c.id == r.claim && (assume c.id).isNone) with
    | some c => s!"{required}, {notKnown} ({c.scope})"
    | none =>
      match claims.find? (fun c => c.id == r.claim && !(carriedNotAllowed c).isEmpty) with
      | some c => s!"{required}, actual {c.status.text}{under (carriedNotAllowed c)} ({c.scope})"
      | none => s!"{r.claim}: no such claim"

/-- Whether `claims`, with the assumptions of the table `assume`, meet the requirement `r`:
every claim with the id `r.claim` has a reading as a claim of the assurance model
(`Claim.toStdWith`: its assumptions are known), and the claims that have one satisfy `r` under
its allowed assumptions (`Evident.Verification.Assurance.Requirement.holdsAllowing`). A claim
whose assumptions are not known is refused by the first condition, and is not among the claims
that the second reads. The first condition is redundant while a table is read by claim id: all
the claims with one id then share an entry, so with an unknown entry the second condition finds
no claim with the id. It is kept as a second guard. -/
def requirementMet (assume : AssumptionTable) (claims : List Claim)
    (r : Evident.Verification.Assurance.AllowingRequirement) : Bool :=
  (claims.all fun c => !(c.id == r.claim) || (c.toStdWith assume).isSome) &&
    r.toRequirement.holdsAllowing r.allowed (claims.filterMap (Claim.toStdWith assume))

/-- The claims of the assurance model that manifest claims have under a table: one for each
claim whose entry is known, with the assumptions of the entry. -/
theorem mem_filterMap_toStdWith {assume : AssumptionTable} {claims : List Claim}
    {s : Evident.Verification.Assurance.Claim} :
    s ∈ claims.filterMap (Claim.toStdWith assume) ↔
      ∃ c ∈ claims, ∃ as, assume c.id = some as ∧ c.toStdAssuming as = s := by
  simp [List.mem_filterMap, Claim.toStdWith]

theorem requirementMet_iff {assume : AssumptionTable} {claims : List Claim}
    {r : Evident.Verification.Assurance.AllowingRequirement} :
    requirementMet assume claims r = true ↔
      (∀ c ∈ claims, c.id = r.claim → (assume c.id).isSome = true) ∧
        r.toRequirement.SatisfiedAllowing r.allowed
          (claims.filterMap (Claim.toStdWith assume)) := by
  simp only [requirementMet, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', beq_eq_false_iff_ne, Claim.toStdWith, Option.isSome_map,
    Evident.Verification.Assurance.Requirement.holdsAllowing_iff]
  refine and_congr_left fun _ => forall_congr' fun c => imp_congr_right fun _ => ?_
  by_cases h : c.id = r.claim <;> simp [h]

private theorem supports_toStdAssuming {r : Evident.Verification.Assurance.Requirement}
    {c : Claim} {as : List String} :
    r.Supports (c.toStdAssuming as) ↔ c.id = r.claim ∧ r.subject = none ∧ r.domain = none := by
  constructor
  · rintro ⟨⟨hid, hs⟩, hcov⟩
    refine ⟨hid, hs.symm, ?_⟩
    cases hd : r.domain with
    | none => rfl
    | some D =>
      simp [Evident.Verification.Assurance.Requirement.covers, hd, Claim.toStdAssuming] at hcov
  · rintro ⟨hid, hs, hd⟩
    exact ⟨⟨hid, hs.symm⟩,
      by simp [Evident.Verification.Assurance.Requirement.covers, hd, Claim.toStdAssuming]⟩

/-- `requirementMet` in terms of the manifest claims: the requirement names no subject and
asks for no range (a manifest claim read with a table of assumptions has neither), a claim
with the id exists, and every claim with the id has a known entry, reaches the required status,
and carries, with the assumptions of its entry, no assumption that the requirement does not
allow. -/
theorem requirementMet_iff_claims {assume : AssumptionTable} {claims : List Claim}
    {r : Evident.Verification.Assurance.AllowingRequirement} :
    requirementMet assume claims r = true ↔
      r.subject = none ∧ r.domain = none ∧
      (∃ c ∈ claims, c.id = r.claim) ∧ ∀ c ∈ claims, c.id = r.claim →
        ∃ as, assume c.id = some as ∧ r.required ≤ c.status ∧
          ∀ a ∈ (c.toStdAssuming as).carried, a ∈ r.allowed := by
  rw [requirementMet_iff, Evident.Verification.Assurance.Requirement.satisfiedAllowing_iff]
  constructor
  · rintro ⟨hk, ⟨s, hs, hsup⟩, hall, _⟩
    obtain ⟨c0, hc0, as0, _, rfl⟩ := mem_filterMap_toStdWith.1 hs
    obtain ⟨hid0, hsb, hdom⟩ := supports_toStdAssuming.1 hsup
    refine ⟨hsb, hdom, ⟨c0, hc0, hid0⟩, fun c hc hid => ?_⟩
    cases hA : assume c.id with
    | none => simpa [hA] using hk c hc hid
    | some as =>
      exact ⟨as, rfl, hall _ (mem_filterMap_toStdWith.2 ⟨c, hc, as, hA, rfl⟩)
        (supports_toStdAssuming.2 ⟨hid, hsb, hdom⟩)⟩
  · rintro ⟨hsb, hdom, ⟨c0, hc0, hid0⟩, h⟩
    refine ⟨fun c hc hid => ?_, ?_, ?_, ?_⟩
    · obtain ⟨as, hA, _⟩ := h c hc hid
      simp [hA]
    · obtain ⟨as, hA, _⟩ := h c0 hc0 hid0
      exact ⟨_, mem_filterMap_toStdWith.2 ⟨c0, hc0, as, hA, rfl⟩,
        supports_toStdAssuming.2 ⟨hid0, hsb, hdom⟩⟩
    · intro s hs hsup
      obtain ⟨c, hc, as, hA, rfl⟩ := mem_filterMap_toStdWith.1 hs
      obtain ⟨as', hA', hle, hall⟩ := h c hc (supports_toStdAssuming.1 hsup).1
      rw [hA] at hA'
      cases hA'
      exact ⟨hle, hall⟩
    · intro s hs href
      obtain ⟨c, hc, as, hA, rfl⟩ := mem_filterMap_toStdWith.1 hs
      obtain ⟨as', _, hle, _⟩ := h c hc href.1.1
      exact hle

/-- A requirement that is met with a table is met with every table that the first weakens
(`AssumptionTable.Weakens`). -/
theorem requirementMet_of_weakens {assume' assume : AssumptionTable} {claims : List Claim}
    {r : Evident.Verification.Assurance.AllowingRequirement}
    (hw : AssumptionTable.Weakens assume' assume)
    (h : requirementMet assume' claims r = true) : requirementMet assume claims r = true := by
  rw [requirementMet_iff_claims] at h ⊢
  refine ⟨h.1, h.2.1, h.2.2.1, fun c hc hid => ?_⟩
  obtain ⟨as', hA', hle, hall⟩ := h.2.2.2 c hc hid
  rcases hw c.id with hn | ⟨as, as'', hA, hA'', hsub⟩
  · rw [hn] at hA'
    cases hA'
  · rw [hA''] at hA'
    cases hA'
    refine ⟨as, hA, hle, fun a ha => hall a ?_⟩
    simp only [Claim.toStdAssuming, Evident.Verification.Assurance.Claim.carried,
      List.mem_append] at ha ⊢
    exact ha.imp id fun h => hsub h

/-- The requirements in `spec` (`claim=level` or `claim=level/a+b`, separated by `,`) that
`claims`, with the assumptions of the table `assume`, do not meet (`requirementMet`), one
message each, in the order of `spec`. An error for a malformed item, an unknown level or an
empty assumption name; nothing is reported then. -/
def unmetRequirementsWith (assume : AssumptionTable) (claims : List Claim)
    (spec : String) : Except String (List String) := do
  let p ← parseAllowingProfile spec
  let failing := p.filter fun r => !requirementMet assume claims r
  pure (failing.map (unmetMessageWith assume claims))

/-- `unmetRequirementsWith` reports nothing exactly when the claims meet every requirement of
the parsed profile (`requirementMet`). -/
theorem unmetRequirementsWith_eq_nil_iff_met {assume : AssumptionTable} {claims : List Claim}
    {spec : String} {p : Evident.Verification.Assurance.AllowingProfile}
    (hp : parseAllowingProfile spec = .ok p) :
    unmetRequirementsWith assume claims spec = .ok [] ↔
      ∀ r ∈ p, requirementMet assume claims r = true := by
  simp [unmetRequirementsWith, hp, bind, Except.bind, pure, Except.pure,
    List.filter_eq_nil_iff]

/-- `unmetRequirementsWith` reports nothing exactly when, for every requirement of the parsed
profile, the table has an entry other than `none` for every claim with its id, and the claims
of the assurance model that the manifest claims have under the table (`Claim.toStdWith`)
satisfy it under its own allowed assumptions. -/
theorem unmetRequirementsWith_eq_nil_iff {assume : AssumptionTable} {claims : List Claim}
    {spec : String} {p : Evident.Verification.Assurance.AllowingProfile}
    (hp : parseAllowingProfile spec = .ok p) :
    unmetRequirementsWith assume claims spec = .ok [] ↔
      ∀ r ∈ p, (∀ c ∈ claims, c.id = r.claim → (assume c.id).isSome = true) ∧
        r.toRequirement.SatisfiedAllowing r.allowed
          (claims.filterMap (Claim.toStdWith assume)) := by
  rw [unmetRequirementsWith_eq_nil_iff_met hp]
  exact forall_congr' fun r => imp_congr_right fun _ => requirementMet_iff

/-- Security, no strengthening by loss or by naming more: weakening the table never turns
"unmet" into "met". If the check reports nothing with a table `assume'` that weakens `assume`
(`AssumptionTable.Weakens`: entries forgotten, or with more assumptions named), it reports
nothing with `assume`. -/
theorem unmetRequirementsWith_of_weakens {assume' assume : AssumptionTable}
    {claims : List Claim} {spec : String} (hw : AssumptionTable.Weakens assume' assume)
    (h : unmetRequirementsWith assume' claims spec = .ok []) :
    unmetRequirementsWith assume claims spec = .ok [] := by
  cases hp : parseAllowingProfile spec with
  | error e => simp [unmetRequirementsWith, hp, bind, Except.bind] at h
  | ok p =>
    rw [unmetRequirementsWith_eq_nil_iff_met hp] at h ⊢
    exact fun r hr => requirementMet_of_weakens hw (h r hr)

/-- Security, no strengthening by loss: forgetting entries of the table never turns "unmet"
into "met". If the check reports nothing with a table `assume'` that is `assume` with entries
forgotten (`AssumptionTable.Forgets`), it reports nothing with `assume`. -/
theorem unmetRequirementsWith_of_forgets {assume' assume : AssumptionTable}
    {claims : List Claim} {spec : String} (hf : AssumptionTable.Forgets assume' assume)
    (h : unmetRequirementsWith assume' claims spec = .ok []) :
    unmetRequirementsWith assume claims spec = .ok [] :=
  unmetRequirementsWith_of_weakens hf.weakens h

/-- Security, unknown is refused: when the table has no entry (`none`) for a claim with the id
of a requirement, the check reports that requirement, whatever it allows and whatever the
status of the claim. -/
theorem unmetRequirementsWith_ne_nil_of_unknown {assume : AssumptionTable}
    {claims : List Claim} {spec : String} {p : Evident.Verification.Assurance.AllowingProfile}
    {r : Evident.Verification.Assurance.AllowingRequirement} {c : Claim}
    (hp : parseAllowingProfile spec = .ok p) (hr : r ∈ p) (hc : c ∈ claims)
    (hid : c.id = r.claim) (hn : assume c.id = none) :
    unmetRequirementsWith assume claims spec ≠ .ok [] := fun h => by
  obtain ⟨as, hA, _⟩ :=
    (requirementMet_iff_claims.1
      ((unmetRequirementsWith_eq_nil_iff_met hp).1 h r hr)).2.2.2 c hc hid
  rw [hn] at hA
  cases hA

/-- Allowing assumptions does not lower the level: when the check reports nothing, every claim
with the id of a requirement reaches the required status, whatever the requirement allows. -/
theorem unmetRequirementsWith_level_reached {assume : AssumptionTable} {claims : List Claim}
    {spec : String} {p : Evident.Verification.Assurance.AllowingProfile}
    (hp : parseAllowingProfile spec = .ok p)
    (h : unmetRequirementsWith assume claims spec = .ok []) :
    ∀ r ∈ p, ∀ c ∈ claims, c.id = r.claim → r.required ≤ c.status := by
  intro r hr c hc hid
  obtain ⟨_, _, hle, _⟩ :=
    (requirementMet_iff_claims.1
      ((unmetRequirementsWith_eq_nil_iff_met hp).1 h r hr)).2.2.2 c hc hid
  exact hle

/-- Security, no acceptance of an assumption that a requirement does not name, for each
requirement: when the check reports nothing, a requirement of the profile that allows no
assumption is met only by claims that the table states to rest on none (`some []`), whatever
the other requirements of the profile allow. -/
theorem unmetRequirementsWith_no_assumptions_of_allowed_nil {assume : AssumptionTable}
    {claims : List Claim} {spec : String} {p : Evident.Verification.Assurance.AllowingProfile}
    (hp : parseAllowingProfile spec = .ok p)
    (h : unmetRequirementsWith assume claims spec = .ok []) :
    ∀ r ∈ p, r.allowed = [] → ∀ c ∈ claims, c.id = r.claim → assume c.id = some [] := by
  intro r hr hnil c hc hid
  obtain ⟨as, hA, _, hall⟩ :=
    (requirementMet_iff_claims.1
      ((unmetRequirementsWith_eq_nil_iff_met hp).1 h r hr)).2.2.2 c hc hid
  rw [hA]
  refine congrArg some (List.eq_nil_iff_forall_not_mem.2 fun a ha => ?_)
  have hmem := hall a (List.mem_append_right _ ha)
  rw [hnil] at hmem
  cases hmem

/-- The requirements in `spec` that `claims` do not meet, one message each, in the order of
`spec`, for manifest claims without a table of assumptions: `unmetRequirementsWith` with the
table that answers `some []` for every id. The manifest format has no field for assumptions, so
this check reads every manifest claim as naming none. That is a reading by design, and nothing
establishes it: a generator whose claims rest on assumptions passes a table to
`unmetRequirementsWith`, and writes its own answer for the ids it does not list, of which `none`
is the safe one. No assumption is allowed and none is read, so the verdict is that of
`Evident.Verification.Assurance.check`, which allows none (`unmetRequirements_eq_nil_iff`). A
manifest claim read so carries an assumption only when it is `assumed` (its own id), and such a
claim is below `proven` and `tested`, so the verdict is also that of the level alone
(`unmetRequirements_eq_nil_iff_satisfiedLevel`). -/
def unmetRequirements (claims : List Claim) (spec : String) : Except String (List String) :=
  unmetRequirementsWith (fun _ => some []) claims spec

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

/-- `unmetRequirements` reports nothing exactly when every requirement of the parsed profile
is satisfied in the assurance model. -/
theorem unmetRequirements_eq_nil_iff {claims : List Claim} {spec : String}
    {p : Evident.Verification.Assurance.Profile} (hp : parseProfile spec = .ok p) :
    unmetRequirements claims spec = .ok [] ↔
      ∀ r ∈ p, r.Satisfied (claims.map Claim.toStd) := by
  have hmap : claims.filterMap (Claim.toStdWith fun _ => some []) = claims.map Claim.toStd := by
    induction claims with
    | nil => rfl
    | cons c cs ih => simp [Claim.toStdWith_nil, ih]
  rw [unmetRequirements,
    unmetRequirementsWith_eq_nil_iff (parseAllowingProfile_of_parseProfile hp).1, hmap]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    Option.isSome_some, implies_true, true_and]
  exact forall_congr' fun _ => imp_congr_right fun _ =>
    Evident.Verification.Assurance.Requirement.satisfied_iff_satisfiedAllowing_nil.symm

/-- For manifest claims and a level that a requirement here can ask (`proven` or `tested`), the
check of evident, which allows no assumption, and the level alone are the same: a manifest claim
names no assumption, and an `assumed` one is below both levels. -/
theorem satisfied_toStd_iff_satisfiedLevel {claims : List Claim}
    {r : Evident.Verification.Assurance.Requirement}
    (hreq : r.required = .proven ∨ r.required = .tested) :
    r.Satisfied (claims.map Claim.toStd) ↔ r.SatisfiedLevel (claims.map Claim.toStd) :=
  Evident.Verification.Assurance.Requirement.satisfied_iff_satisfiedLevel_of_floor hreq
    fun c hc _ => by
      obtain ⟨d, _, rfl⟩ := List.mem_map.1 hc
      rfl

/-- `unmetRequirements` reports nothing exactly when every requirement of the parsed profile
reaches its level in the assurance model. With `unmetRequirements_eq_nil_iff`: for the profiles
that `parseProfile` reads, that the check of evident allows no assumption changes no verdict of
`unmetRequirements`. -/
theorem unmetRequirements_eq_nil_iff_satisfiedLevel {claims : List Claim} {spec : String}
    {p : Evident.Verification.Assurance.Profile} (hp : parseProfile spec = .ok p) :
    unmetRequirements claims spec = .ok [] ↔
      ∀ r ∈ p, r.SatisfiedLevel (claims.map Claim.toStd) := by
  rw [unmetRequirements_eq_nil_iff hp]
  exact forall_congr' fun r => imp_congr_right fun hr =>
    satisfied_toStd_iff_satisfiedLevel ((parseAllowingProfile_of_parseProfile hp).2 r hr)

/-- Security, no acceptance of an assumption that a requirement does not name: when every
requirement of `spec` is written without `/` (`parseProfile` reads it) and the check with the
table `assume` reports nothing, the table states, for every claim with the id of a requirement,
that it rests on no assumption (`some []`). Whatever the table, `claim=level` accepts no claim
to which it gives an assumption, and none whose assumptions it does not know. -/
theorem unmetRequirementsWith_no_assumptions {assume : AssumptionTable}
    {claims : List Claim} {spec : String} {p : Evident.Verification.Assurance.Profile}
    (hp : parseProfile spec = .ok p) (h : unmetRequirementsWith assume claims spec = .ok []) :
    ∀ r ∈ p, ∀ c ∈ claims, c.id = r.claim → assume c.id = some [] := fun r hr c hc hid =>
  unmetRequirementsWith_no_assumptions_of_allowed_nil
    (parseAllowingProfile_of_parseProfile hp).1 h { toRequirement := r }
    (List.mem_map_of_mem hr) rfl c hc hid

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
def runCheckWith (assume : AssumptionTable) (claims : List Claim) (spec : String) :
    IO UInt32 :=
  IO.ofExcept (unmetRequirementsWith assume claims spec) >>= printCheckOutput

/-- `runCheckWith` reports the messages of `unmetRequirementsWith` for the same table, claims
and requirements, and nothing else. -/
theorem runCheckWith_eq (assume : AssumptionTable) (claims : List Claim) (spec : String) :
    runCheckWith assume claims spec =
      (IO.ofExcept (unmetRequirementsWith assume claims spec) >>= printCheckOutput) := rfl

/-- The `check` command of a generator without a table of assumptions: the manifest claims read
as they are written, which state no assumption (`unmetRequirements`). It is `runCheckWith` with
the table that answers `some []` for every id. -/
def runCheck (claims : List Claim) (spec : String) : IO UInt32 :=
  runCheckWith (fun _ => some []) claims spec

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

/-- Compatibility: without a table of assumptions, the check with the table of subjects that
maps every id to `none` reports nothing exactly when `unmetRequirements` does, for a spec
that `parseProfile` reads (one that allows no assumption). -/
theorem unmetRequirementsAbout_none_eq_nil_iff {claims : List Claim} {spec : String}
    {p : Evident.Verification.Assurance.Profile} (hp : parseProfile spec = .ok p) :
    unmetRequirementsAbout (fun _ => none) claims spec = .ok [] ↔
      unmetRequirements claims spec = .ok [] := by
  rw [unmetRequirements_eq_nil_iff hp]
  exact unmetRequirementsAbout_eq_nil_iff (subjectOf := fun _ => none) hp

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
-- Allowed assumptions. The table gives the claim `a` the assumption `x`, and knows no other id.
open Evidentc in
private def assumeExample : AssumptionTable := fun id => if id == "a" then some ["x"] else none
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
#guard unmetRequirementsWith (fun _ => some ["x", "y", "z"]) provenExample "a=tested/y" matches
  .ok ["a: required tested, actual proven under assumptions not allowed: x, z (sa)"]
-- The id of the claim is not allowed unless the requirement names it: a table that gives the
-- claim its own id as an assumption is refused by a requirement that allows another name.
open Evidentc in
#guard unmetRequirementsWith (fun _ => some ["a"]) provenExample "a=proven/x" matches
  .ok ["a: required proven, actual proven under assumptions not allowed: a (sa)"]
open Evidentc in
#guard unmetRequirementsWith (fun _ => some ["a"]) provenExample "a=proven/a" matches .ok []
-- The three states of the table for one proven claim, against a requirement that allows no
-- assumption and one that allows `x`. Stated to rest on none: met, met.
open Evidentc in
#guard unmetRequirementsWith (fun _ => some []) provenExample "a=proven" matches .ok []
open Evidentc in
#guard unmetRequirementsWith (fun _ => some []) provenExample "a=proven/x" matches .ok []
-- Rests on `x`: unmet (not allowed) and met, as the first guards of this section show. Not
-- known: unmet whatever is allowed, with a message of its own.
open Evidentc in
#guard unmetRequirementsWith (fun _ => none) provenExample "a=proven" matches
  .ok ["a: required proven, assumptions of the claim are not known (sa)"]
open Evidentc in
#guard unmetRequirementsWith (fun _ => none) provenExample "a=proven/x" matches
  .ok ["a: required proven, assumptions of the claim are not known (sa)"]
-- A claim below the level whose assumptions are not known: the level, then "not known".
open Evidentc in
#guard unmetRequirementsWith (fun _ => none) [⟨"a", .tested, "", "sa"⟩] "a=proven/x" matches
  .ok ["a: required proven, actual tested; the assumptions of the claim are not known (sa)"]
-- The same with the status `unknown`: the status and the assumptions are told apart.
open Evidentc in
#guard unmetRequirementsWith (fun _ => none) [⟨"a", .unknown, "", "sa"⟩] "a=proven" matches
  .ok ["a: required proven, actual unknown; the assumptions of the claim are not known (sa)"]
-- The table is read by id, so two records with one id have one entry. With that entry not
-- known, the message names the record below the level in either order, and the first record
-- when both reach it.
open Evidentc in
#guard unmetRequirementsWith (fun _ => none)
    [⟨"a", .proven, "", "s1"⟩, ⟨"a", .tested, "", "s2"⟩] "a=proven" matches
  .ok ["a: required proven, actual tested; the assumptions of the claim are not known (s2)"]
open Evidentc in
#guard unmetRequirementsWith (fun _ => none)
    [⟨"a", .tested, "", "s2"⟩, ⟨"a", .proven, "", "s1"⟩] "a=proven" matches
  .ok ["a: required proven, actual tested; the assumptions of the claim are not known (s2)"]
open Evidentc in
#guard unmetRequirementsWith (fun _ => none)
    [⟨"a", .proven, "", "s1"⟩, ⟨"a", .proven, "", "s2"⟩] "a=tested/x" matches
  .ok ["a: required tested, assumptions of the claim are not known (s1)"]
-- An entry for another id does not stand for a missing one: `b` is not known to `assumeExample`.
open Evidentc in
#guard unmetRequirementsWith assumeExample
    [⟨"a", .proven, "", "sa"⟩, ⟨"b", .proven, "", "sb"⟩] "a=proven/x,b=tested" matches
  .ok ["b: required tested, assumptions of the claim are not known (sb)"]
-- A claim whose assumptions are not known has no reading as a claim of the assurance model, so
-- the library's check cannot be given it as a claim without assumptions.
open Evidentc in
#guard (provenExample.map (Claim.toStdWith fun _ => none)).all Option.isNone
open Evidentc in
#guard (provenExample.filterMap (Claim.toStdWith fun _ => none)).isEmpty
open Evidentc in
#guard Evident.Verification.Assurance.checkAllowing
  (provenExample.filterMap (Claim.toStdWith fun _ => none))
  [{ claim := "a", required := .proven }] = [{ claim := "a", required := .proven }]
open Evidentc in
#guard (provenExample.map (Claim.toStdWith assumeExample)).map (·.map (·.assumptions)) =
  [some ["x"]]
-- Two claims with one id that both fail on the level: the message names the first, so the claim
-- named depends on the order, and the verdict (one requirement unmet) does not.
open Evidentc in
#guard unmetRequirementsWith assumeExample
    [⟨"a", .tested, "", "s1"⟩, ⟨"a", .unknown, "", "s2"⟩] "a=proven/x" matches
  .ok ["a: required proven, actual tested (s1)"]
open Evidentc in
#guard unmetRequirementsWith assumeExample
    [⟨"a", .unknown, "", "s2"⟩, ⟨"a", .tested, "", "s1"⟩] "a=proven/x" matches
  .ok ["a: required proven, actual unknown (s2)"]
-- A table that names more is weaker: with `x` and `y` named, a requirement that allows `x` is
-- unmet, and it is met with `x` alone.
open Evidentc in
#guard unmetRequirementsWith (fun _ => some ["x", "y"]) provenExample "a=proven/x" matches
  .ok ["a: required proven, actual proven under assumptions not allowed: y (sa)"]
-- In a profile with a requirement that allows `x` and one that allows nothing, each is read
-- with its own list.
open Evidentc in
#guard unmetRequirementsWith (fun _ => some ["x"])
    [⟨"a", .proven, "", "sa"⟩, ⟨"b", .proven, "", "sb"⟩] "a=proven/x,b=proven" matches
  .ok ["b: required proven, actual proven under assumptions not allowed: x (sb)"]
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
#guard unmetRequirementsWith assumeExample [] "a=proven/x++y" matches
  .error "empty assumption name in a=proven/x++y"
-- A `,` ends the requirement, so no allowed name contains one: the rest is read as an item.
open Evidentc in
#guard unmetRequirementsWith assumeExample [] "a=proven/x,y" matches .error "bad requirement y"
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
  ⟨"a", .proven, none, none⟩ = "a: required proven, actual tested (s1)"
open Evidentc in
#guard unmetMessage [⟨"b", .refuted, "", "s"⟩] ⟨"a", .proven, none, none⟩ = "a: no such claim"
-- An item may name a subject and allow assumptions. The check with a table of assumptions
-- reads claims with no subject, so it reports a requirement that names a subject as unmet,
-- with the message of the check with a table of subjects; the check with a table of subjects
-- refuses an item with `/`.
open Evidentc in
#guard parseAllowingProfile "a@gpu=proven/h+k,b=tested" matches
  .ok [⟨⟨"a", .proven, some "gpu", none⟩, ["h", "k"]⟩, ⟨⟨"b", .tested, none, none⟩, []⟩]
open Evidentc in
#guard unmetRequirementsWith (fun _ => some ["h"]) [⟨"a", .proven, "", "s"⟩]
    "a=proven/h,a@gpu=proven/h" matches
  .ok ["a: required proven, no claim about gpu (claims exist about: <none>)"]
open Evidentc in
#guard unmetRequirements [⟨"a", .proven, "", "s"⟩] "a@gpu=proven" matches
  .ok ["a: required proven, no claim about gpu (claims exist about: <none>)"]
open Evidentc in
#guard unmetRequirementsAbout (fun _ => some "gpu") [⟨"a", .proven, "", "s"⟩]
    "a@gpu=proven/h" matches .error "unknown level proven/h"
