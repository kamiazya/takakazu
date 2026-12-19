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
requirements as `claim=level,claim=level`, checks each as
`Evident.Verification.Assurance.Requirement.SatisfiedAllowing` reads it, and reports every one
that the claims do not meet.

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
* `Claim.toStdWith` gives no claim of the assurance model for a manifest claim whose entry in
  the table is "not known", and only for such a claim (`Claim.toStdWith_eq_none_iff`). This is
  a statement about `Claim.toStdWith` alone: the path without a table, described next, reads
  every manifest claim as naming no assumption.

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
error for a malformed item, an unknown level or an empty assumption name. A name that is read
contains none of `,`, `+` and `/`: a profile is split at each `,`, the names at each `+`, and a
second `/` after the level is an error. The level is read first as in `parseProfile`, so an
item that `parseProfile` reads is read the same (`parseAllowingProfile_of_parseProfile`). -/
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
not meet. Every claim with the id is read, and the kind of failure that the message reports
does not depend on the order of the claims: a status below the requirement before assumptions
that are not known, before assumptions that are not allowed. Among several claims that fail in
the kind reported, the message names the first, so the claim named can depend on the order.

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

/-- The message for a requirement that `claims` do not reach: `unmetMessageWith` with the table
that states no assumption for every claim and a requirement that allows none. It names the
first claim with the id whose status is below the requirement. -/
def unmetMessage (claims : List Claim) (r : Evident.Verification.Assurance.Requirement) :
    String :=
  unmetMessageWith (fun _ => some []) claims { toRequirement := r }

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

/-- `requirementMet` in terms of the manifest claims: a claim with the id exists, and every
claim with the id has a known entry, reaches the required status, and carries, with the
assumptions of its entry, no assumption that the requirement does not allow. -/
theorem requirementMet_iff_claims {assume : AssumptionTable} {claims : List Claim}
    {r : Evident.Verification.Assurance.AllowingRequirement} :
    requirementMet assume claims r = true ↔
      (∃ c ∈ claims, c.id = r.claim) ∧ ∀ c ∈ claims, c.id = r.claim →
        ∃ as, assume c.id = some as ∧ r.required ≤ c.status ∧
          ∀ a ∈ (c.toStdAssuming as).carried, a ∈ r.allowed := by
  rw [requirementMet_iff, Evident.Verification.Assurance.Requirement.satisfiedAllowing_iff]
  constructor
  · rintro ⟨hk, ⟨s, hs, hsid⟩, hall⟩
    obtain ⟨c0, hc0, as0, _, rfl⟩ := mem_filterMap_toStdWith.1 hs
    refine ⟨⟨c0, hc0, hsid⟩, fun c hc hid => ?_⟩
    cases hA : assume c.id with
    | none => simpa [hA] using hk c hc hid
    | some as =>
      exact ⟨as, rfl, hall _ (mem_filterMap_toStdWith.2 ⟨c, hc, as, hA, rfl⟩) hid⟩
  · rintro ⟨⟨c0, hc0, hid0⟩, h⟩
    refine ⟨fun c hc hid => ?_, ?_, ?_⟩
    · obtain ⟨as, hA, _⟩ := h c hc hid
      simp [hA]
    · obtain ⟨as, hA, _⟩ := h c0 hc0 hid0
      exact ⟨_, mem_filterMap_toStdWith.2 ⟨c0, hc0, as, hA, rfl⟩, hid0⟩
    · intro s hs hsid
      obtain ⟨c, hc, as, hA, rfl⟩ := mem_filterMap_toStdWith.1 hs
      obtain ⟨as', hA', hle, hall⟩ := h c hc hsid
      rw [hA] at hA'
      cases hA'
      exact ⟨hle, hall⟩

/-- A requirement that is met with a table is met with every table that the first weakens
(`AssumptionTable.Weakens`). -/
theorem requirementMet_of_weakens {assume' assume : AssumptionTable} {claims : List Claim}
    {r : Evident.Verification.Assurance.AllowingRequirement}
    (hw : AssumptionTable.Weakens assume' assume)
    (h : requirementMet assume' claims r = true) : requirementMet assume claims r = true := by
  rw [requirementMet_iff_claims] at h ⊢
  refine ⟨h.1, fun c hc hid => ?_⟩
  obtain ⟨as', hA', hle, hall⟩ := h.2 c hc hid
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
    (requirementMet_iff_claims.1 ((unmetRequirementsWith_eq_nil_iff_met hp).1 h r hr)).2 c hc hid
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
    (requirementMet_iff_claims.1 ((unmetRequirementsWith_eq_nil_iff_met hp).1 h r hr)).2 c hc hid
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
    (requirementMet_iff_claims.1 ((unmetRequirementsWith_eq_nil_iff_met hp).1 h r hr)).2 c hc hid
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

/-- `unmetRequirements` reports nothing exactly when every requirement of the parsed
profile is satisfied in the assurance model. -/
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
  ⟨"a", .proven⟩ = "a: required proven, actual tested (s1)"
open Evidentc in
#guard unmetMessage [⟨"b", .refuted, "", "s"⟩] ⟨"a", .proven⟩ = "a: no such claim"
