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
manifest claim has no premises, no assumptions and no range of inputs; `Claim.toStd` reads it
as a claim of that model. The other direction, `Claim.ofStd`, never writes a claim with a status
that a reader of the status alone would take for more than the claim states: a `proven` or
`tested` claim that rests on named assumptions, is about a subject or is over a range is written
`unknown` (`Claim.ofStd_established`), an `assumed` claim about a subject or over a range is
written `unknown` too (`Claim.ofStd_status_of_narrowed`), and no claim is written above
`Claim.flatStatus` (`Claim.ofStd_status_le_flatStatus`). Every other `assumed` claim, and every
`refuted` claim, keeps its status, and the names of its assumptions are lost; a check that needs
them reads the generator's table of assumptions (`AssumptionTable`, `runCheckWith`).

A requirement asks that a claim reach a level (`Level`): proven, or at least tested, and that
the claim carry no assumption that the requirement does not allow. `runCheck` reads
requirements as `claim=level,claim=level`, checks each as
`Evident.Verification.Assurance.Requirement.SatisfiedAllowing` reads it, and reports every one
that the claims do not meet.

One check reads all of it, `unmetRequirementsWithAbout` (`runCheckWithAbout`), from two tables
that a generator passes: what each claim is about (a subject), and what each claim rests on
(its assumptions). A requirement is written `claim@subject=level/a+b`: the id, then optionally
`@` and the subject, the level, then optionally `/` and the allowed assumptions separated by
`+`. The checks with one table or none are that check with the other table constant:
`unmetRequirementsWith` (no claim has a subject), `unmetRequirementsAbout` (every claim is read
as naming no assumption) and `unmetRequirements` (both).

A claim of the assurance model may name a subject: what it is about, for example the model or
the code generated from it. A manifest claim has no such field. A generator that says what its
claims are about passes a table from claim ids to subjects (`Claim.toStdWithAbout`,
`Claim.toStdAbout`, `runCheckWithAbout`, `runCheckAbout`); an id that the table maps to `none`
has no subject, and `Claim.toStd`, `unmetRequirements` and `runCheck` are the table that maps
every id to `none`. A requirement names a subject as `claim@subject=level`, and the pair of id
and subject is matched exactly: a requirement written `claim=level` reads only claims with no
subject, so it is not met by a claim to which the table gives a subject
(`unmetRequirementsWithAbout_no_subject`), and a requirement written `claim@subject=level`
reads only the claims about that subject, so it is not met by a claim about another subject or
about none (`unmetRequirementsWithAbout_ne_nil_of_subject_ne`). The subject is the text between
the first `@` and the `=`, compared as written; it cannot contain `=` or `,`. A claim id that
contains `@` can therefore not be required: `a@b=proven` is the id `a` about the subject `b`,
and `@b=proven` and `a@=proven` are errors. Nor can an id that contains `=` or `,`.
`claimsWellFormed` rejects such ids.

The table of subjects fails open in one direction. Removing the row of an id turns a
requirement `id@subject=level` from met to unmet, which is safe, but turns a requirement
`id=level` from unmet to met when the claim reaches the level: a claim that lost its subject is
read as a claim about nothing in particular. The check does not tell "this claim has no
subject" from "the table has no row for this claim", and it does not pin the table; both are
assumptions of a verdict on a requirement without `@` (a third state and a pin of the table are
the subject of issue #793). A requirement without `@` names no subject
(`parseRequirement_of_no_at`, `parseAllowingRequirement_subject_of_no_at`) and, with the table
that maps every id to `none`, reaches its level exactly when it does under the reading by id
alone (`satisfiedLevel_toStd_iff_satisfiedById`), which is its verdict for the levels that can
be asked here (`satisfied_toStd_iff_satisfiedById`), with the same message
(`unmetMessageAbout_none`).

A claim of the assurance model may also state the range of inputs over which it holds, and a
requirement the range over which it asks (`Evident.Verification.Assurance.Domain`). A manifest
claim has no such field, and the manifest is unchanged. A generator that states ranges passes
a third table, from claim ids to ranges (`DomainTable`, `Claim.toStdWithAboutOver`); an id
that it maps to `none` states no range, which is not "every input". There is no grammar for a
range in a spec: every requirement read from a spec asks for none
(`parseAllowingProfile_domain`). The checks of a spec are the check of the parsed profile with
the table that gives no id a range, and they report what they did before claims and
requirements could state a range (`unmetRequirementsWithAbout_eq`). A requirement over a range
is built in Lean, as a value of the assurance model, and checked with `unmetProfileOver`,
which reads the three tables (`requirementMetOver_iff`). How ranges are read is the rule of
the assurance model (`Evident.Verification.Assurance.Requirement.SatisfiedWith`): a claim
supports a requirement when its range covers the asked one, and a refuted claim fails it
unless its range is provably elsewhere. A range is compared only when it is well-formed
(`Evident.Verification.Assurance.Domain.wellFormed`: no variable constrained twice, no empty
interval): an entry of the table of ranges that is not makes every requirement on a claim with
that entry unmet, as a requirement that asks for such a range is, with a message that says
which range it is (`requirementMetOver_eq_false_of_illFormed`,
`requirementMetOver_eq_false_of_illFormed_requirement`, `unmetMessageOver`). The claim of the
assurance model states the range that the table writes (`Claim.toStdWithAboutOver_domain`). A
claim whose assumptions are not known still meets no
requirement, whatever its range. The table of ranges is not pinned, and it fails open in one
direction, as the table of subjects does: a claim that lost its row is read as a claim with no
stated range, which stops meeting a requirement over a range (safe) and starts to count for a
requirement that asks for none. With a table of ranges, what is proven for `unmetProfileOver`
is `requirementMetOver_iff`, `unmetProfileOver_eq_nil_iff`, and that weakening the table of
assumptions never turns "unmet" into "met" (`requirementMetOver_of_weakens`,
`unmetProfileOver_of_weakens`, `unmetProfileOver_of_forgets`); the other theorems below about
`unmetRequirementsWithAbout` are not stated for it.

A requirement may allow named assumptions: `claim=level/a+b` allows the assumptions `a` and
`b`, and `claim=level` allows none. The level and the allowed assumptions are two independent
requirements: allowing a name never lowers the level
(`unmetRequirementsWithAbout_level_reached`). The assumptions of a claim are not a member of
the manifest claim: a generator passes them as a table (`AssumptionTable`, `runCheckWith`,
`runCheckWithAbout`) whose entry for a claim id is one of three states: no assumption, these
assumptions, or not known. A requirement is met when a claim with its id and its subject
exists and, for every such claim, the assumptions are known, the level is reached, and every
assumption the claim carries is allowed (`unmetRequirementsWithAbout_eq_nil_iff`,
`requirementMetAbout_iff_claims`). So, for a requirement about a subject as for one that names
none (each theorem below has the form without a table of subjects under the same name without
`About`):

* a claim whose assumptions are not known meets no requirement that reads it, whatever the
  requirement allows (`unmetRequirementsWithAbout_ne_nil_of_unknown`);
* a table that knows less or names more never turns "unmet" into "met": an entry may be
  forgotten (known to not known) or grow (more assumptions named)
  (`unmetRequirementsWithAbout_of_weakens`, `unmetRequirementsWithAbout_of_forgets`);
* a claim with an assumption that the requirement does not allow fails it, whatever its
  status, and a requirement that allows none is met only by claims that the table states to
  rest on no assumption (`unmetRequirementsWithAbout_no_assumptions_of_allowed_nil`,
  `unmetRequirementsWith_no_assumptions`);
* `Claim.toStdWithAbout` gives no claim of the assurance model for a manifest claim whose entry
  in the table of assumptions is "not known", and only for such a claim
  (`Claim.toStdWithAbout_eq_none_iff`, `Claim.toStdWith_eq_none_iff`), and the claim it gives
  has the assumptions of the entry and the subject of the other table together
  (`mem_filterMap_toStdWithAbout`). This is a statement about the conversions with a table of
  assumptions alone: the paths without one, described next, read every manifest claim as naming
  no assumption.

`runCheck` and `unmetRequirements` take no table, and `runCheckAbout` and
`unmetRequirementsAbout` take no table of assumptions. They are the check with the table that
answers "no assumption" for every id. For a spec written without `/`, their verdict is the one
of `Evident.Verification.Assurance.check` (`unmetRequirements_eq_nil_iff`,
`unmetRequirementsAbout_eq_nil_iff`), the check of evident that allows no assumption. For the
levels that can be asked here it is also the verdict of the level alone
(`unmetRequirements_eq_nil_iff_satisfiedLevel`): a manifest claim read so carries an
assumption only when it is `assumed`, and such a claim is below both levels. A generator that
passes a table writes its own answer for the ids it does not list, and "not known" is the safe
one. A manifest key for the assumptions of a claim is not defined here: `Claim.json` writes
none.

What the check does not contain:

* without a table of assumptions, whether a claim rests on an assumption. The manifest format
  has no field for assumptions, so the checks without that table (`runCheck`, `runCheckAbout`)
  read every manifest claim as naming none. This is a reading by design, and nothing
  establishes it: a generator whose claims rest on assumptions must use the form with a table
  (`runCheckWith`, or `runCheckWithAbout` when its claims also have subjects);
* whether the table is true. A table may state "no assumption" for a claim that rests on one,
  and the check then reads the claim as resting on none. The check pins no table: a unit can
  pin its assumption table with `scripts/claims-pin.py --table`, and nothing pins a table of
  subjects or of ranges, whose answers the manifest does not carry. A table has no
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
* whether an allowed assumption holds;
* that the parser of requirements with allowed assumptions reads an item without `@` as it did
  before requirements could name a subject. For an item without `/` this is proven
  (`parseAllowingProfile_of_parseProfile`, `parseRequirement_of_no_at`); for an item with `/`
  it is checked on examples (the `#guard`s at the end of this file).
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
`none` has no subject. The claim is read as naming no assumption, as `Claim.toStd` reads it:
a reading by design, and nothing establishes it. A generator whose claims rest on assumptions
uses the form with a table, `Claim.toStdWithAbout`, of which this is the case of the table
that answers `some []` for every id (`Claim.toStdWithAbout_nil`). -/
def Claim.toStdAbout (subjectOf : String → Option String) (c : Claim) :
    Evident.Verification.Assurance.Claim :=
  { id := c.id, status := c.status, evidence := c.evidence, scope := c.scope,
    premises := [], assumptions := [], subject := subjectOf c.id }

/-- `Claim.toStd` is `Claim.toStdAbout` with the table that maps every id to `none`. -/
theorem Claim.toStdAbout_none (c : Claim) : c.toStdAbout (fun _ => none) = c.toStd := rfl

/-- Whether a claim of `status` about the subject `subject` and over the range `domain` would read
as a claim about more than it states once written without them: a `proven`, `tested` or
`assumed` claim that has a subject or a range. -/
def Claim.ofStdNarrowed (status : Status) (subject : Option String)
    (domain : Option Evident.Verification.Assurance.Domain) : Bool :=
  (status == .proven || status == .tested || status == .assumed) &&
    (subject.isSome || domain.isSome)

/-- A claim of the assurance model as a manifest claim. A manifest claim has no field for
assumptions, premises, a subject or a range, so none of them is written, and a status written
without them must not read as more than the claim states.

* A `proven` or `tested` claim that names an assumption is written `unknown`
  (`Claim.ofStd_status_of_assumptions`): written with its status, a statement that holds under
  those assumptions would read as an unconditional one to every reader of the status. Its scope
  says which assumptions it rested on and why it is not written with its status. `unknown` and
  not `assumed` is written because `assumed`, read back, names the claim itself as the
  assumption, which is not what the claim rests on; `unknown` is at most the single status that
  evident reads from a claim with assumptions (`Claim.flatStatus`), so nothing is written above
  it (`Claim.ofStd_status_le_flatStatus`). A `refuted` claim that names assumptions stays
  `refuted`, as `Claim.flatStatus` keeps it (`Claim.ofStd_refuted`): `unknown` would raise it.
* A `proven`, `tested` or `assumed` claim about a subject, or over a range of inputs, is written
  `unknown` (`Claim.ofStd_status_of_narrowed`): without them it would read as a claim about
  every subject and every input, and could meet a requirement that it does not support (for an
  `assumed` claim, a requirement at level `assumed` about no subject or no range that allows the
  claim's own id). Its scope says so. A `refuted` claim keeps its status, as a refutation read
  more widely refuses more, not less.
* An `assumed` claim with no subject and no range keeps its status, which already reads as not
  established to every reader of the status, but the names of the assumptions it rests on are
  lost: read back (`Claim.toStd`), it carries its own id only. A check that needs those names
  must read the generator's table of assumptions (`AssumptionTable`, `runCheckWith`), not the
  manifest.

Every other claim is written with its id, status, evidence and scope
(`Claim.ofStd_of_assumptions_eq_nil`, `Claim.ofStd_toStd`); a claim written `proven` or `tested`
had that status and no assumption, subject or range (`Claim.ofStd_established`); a claim written
`assumed` was `assumed` and had no subject or range (`Claim.ofStd_assumed`); and no claim is
written above its own status (`Claim.ofStd_status_le`).

What a claim written `unknown` loses still widens what it meets at the two lowest levels: read
back, it carries no subject, no range and no name, so it meets a requirement for `unknown` or
`refuted` about no subject, allowing no name, which the claim itself may not meet. Evidentc's
requirement levels (`proven`, at least `tested`) are above both, so no check of a manifest
reaches this. -/
def Claim.ofStd (c : Evident.Verification.Assurance.Claim) : Claim :=
  if (c.status = .proven ∨ c.status = .tested) ∧ c.assumptions ≠ [] then
    ⟨c.id, .unknown, c.evidence,
      c.scope ++ s!" [written as unknown, not {Status.text c.status}: " ++
        "it rests on the assumptions " ++ ", ".intercalate c.assumptions ++
        ", and a manifest claim has no field for assumptions]"⟩
  else if Claim.ofStdNarrowed c.status c.subject c.domain then
    ⟨c.id, .unknown, c.evidence,
      c.scope ++ s!" [written as unknown, not {Status.text c.status}: it is " ++
        (match c.subject with | some s => s!"about the subject {s}" | none => "") ++
        (if c.subject.isSome && c.domain.isSome then " and " else "") ++
        (if c.domain.isSome then "over a range of inputs" else "") ++
        ", and a manifest claim has no field for a subject or a range]"⟩
  else
    ⟨c.id, c.status, c.evidence, c.scope⟩

/-- A `proven`, `tested` or `assumed` claim about a subject or over a range is written
`unknown`. -/
theorem Claim.ofStd_status_of_narrowed {c : Evident.Verification.Assurance.Claim}
    (hs : c.status = .proven ∨ c.status = .tested ∨ c.status = .assumed)
    (h : c.subject ≠ none ∨ c.domain ≠ none) :
    (Claim.ofStd c).status = .unknown := by
  have hn : Claim.ofStdNarrowed c.status c.subject c.domain = true := by
    rcases hs with hs | hs | hs <;> rcases h with h | h <;>
      simp [Claim.ofStdNarrowed, hs, Option.isSome_iff_ne_none.2 h]
  by_cases ha : (c.status = .proven ∨ c.status = .tested) ∧ c.assumptions ≠ []
  · rw [Claim.ofStd, ite_eq_left_of_eq_true _ _ (eq_true ha)]
  · rw [Claim.ofStd, ite_eq_right_of_eq_false _ _ (eq_false ha),
      ite_eq_left_of_eq_true _ _ (eq_true hn)]

/-- A claim written `proven` or `tested` had that status, names no assumption, and has no
subject and no range. -/
theorem Claim.ofStd_established {c : Evident.Verification.Assurance.Claim}
    (h : (Claim.ofStd c).status = .proven ∨ (Claim.ofStd c).status = .tested) :
    c.status = (Claim.ofStd c).status ∧ c.assumptions = [] ∧ c.subject = none ∧
      c.domain = none := by
  by_cases ha : (c.status = .proven ∨ c.status = .tested) ∧ c.assumptions ≠ []
  · rw [Claim.ofStd, ite_eq_left_of_eq_true _ _ (eq_true ha)] at h
    simp at h
  · by_cases hn : Claim.ofStdNarrowed c.status c.subject c.domain = true
    · rw [Claim.ofStd, ite_eq_right_of_eq_false _ _ (eq_false ha),
        ite_eq_left_of_eq_true _ _ (eq_true hn)] at h
      simp at h
    · have he : Claim.ofStd c = ⟨c.id, c.status, c.evidence, c.scope⟩ := by
        rw [Claim.ofStd, ite_eq_right_of_eq_false _ _ (eq_false ha),
          ite_eq_right_of_eq_false _ _ (eq_false hn)]
      rw [he] at h ⊢
      have hs : c.status = .proven ∨ c.status = .tested := h
      refine ⟨rfl, ?_, ?_⟩
      · rcases hs with hs | hs <;> simpa [hs] using ha
      · rcases hs with hs | hs <;> simpa [Claim.ofStdNarrowed, hs] using hn

/-- A claim written `assumed` was `assumed`, and has no subject and no range. -/
theorem Claim.ofStd_assumed {c : Evident.Verification.Assurance.Claim}
    (h : (Claim.ofStd c).status = .assumed) :
    c.status = .assumed ∧ c.subject = none ∧ c.domain = none := by
  by_cases ha : (c.status = .proven ∨ c.status = .tested) ∧ c.assumptions ≠ []
  · rw [Claim.ofStd, ite_eq_left_of_eq_true _ _ (eq_true ha)] at h
    simp at h
  · by_cases hn : Claim.ofStdNarrowed c.status c.subject c.domain = true
    · rw [Claim.ofStd, ite_eq_right_of_eq_false _ _ (eq_false ha),
        ite_eq_left_of_eq_true _ _ (eq_true hn)] at h
      simp at h
    · rw [Claim.ofStd, ite_eq_right_of_eq_false _ _ (eq_false ha),
        ite_eq_right_of_eq_false _ _ (eq_false hn)] at h
      have hs : c.status = .assumed := h
      refine ⟨hs, ?_⟩
      simpa [Claim.ofStdNarrowed, hs] using hn

/-- A claim that carries an assumption (`Claim.carried`: it is `assumed`, or names an
assumption) is written neither `proven` nor `tested`: never with a status that a reader of the
status alone takes for an unconditional guarantee. -/
theorem Claim.ofStd_status_ne_of_carried {c : Evident.Verification.Assurance.Claim}
    (h : c.carried ≠ []) :
    (Claim.ofStd c).status ≠ .proven ∧ (Claim.ofStd c).status ≠ .tested := by
  have key : ¬ ((Claim.ofStd c).status = .proven ∨ (Claim.ofStd c).status = .tested) :=
    fun ho => by
      obtain ⟨hs, ha, -, -⟩ := Claim.ofStd_established ho
      refine h (Evident.Verification.Assurance.Claim.carried_eq_nil_iff.2 ⟨?_, ha⟩)
      rw [hs]
      rcases ho with ho | ho <;> rw [ho] <;> decide
  exact ⟨fun e => key (.inl e), fun e => key (.inr e)⟩

/-- A `proven` or `tested` claim that names an assumption is written `unknown`. -/
theorem Claim.ofStd_status_of_assumptions {c : Evident.Verification.Assurance.Claim}
    (hs : c.status = .proven ∨ c.status = .tested) (ha : c.assumptions ≠ []) :
    (Claim.ofStd c).status = .unknown := by
  rw [Claim.ofStd, ite_eq_left_of_eq_true _ _ (eq_true ⟨hs, ha⟩)]

/-- A claim that is not `proven` or `tested`, or that names no assumption, and that is not
`proven`, `tested` or `assumed`, or has no subject and no range, is written with its id, status,
evidence and scope, as the conversion that dropped the assumptions, the subject and the range
wrote it. -/
theorem Claim.ofStd_of_assumptions_eq_nil {c : Evident.Verification.Assurance.Claim}
    (h : (c.status ≠ .proven ∧ c.status ≠ .tested) ∨ c.assumptions = [])
    (hn : (c.status ≠ .proven ∧ c.status ≠ .tested ∧ c.status ≠ .assumed) ∨
      (c.subject = none ∧ c.domain = none)) :
    Claim.ofStd c = ⟨c.id, c.status, c.evidence, c.scope⟩ := by
  have : ¬ ((c.status = .proven ∨ c.status = .tested) ∧ c.assumptions ≠ []) := by
    rcases h with ⟨hp, ht⟩ | h
    · simp [hp, ht]
    · simp [h]
  have hn' : Claim.ofStdNarrowed c.status c.subject c.domain = false := by
    rcases hn with ⟨hp, ht, hm⟩ | ⟨hs, hd⟩
    · simp [Claim.ofStdNarrowed, hp, ht, hm]
    · simp [Claim.ofStdNarrowed, hs, hd]
  simp only [Claim.ofStd, this, ite_false, hn', Bool.false_eq_true]

/-- In particular a claim that carries nothing and has no subject and no range is written
unchanged. -/
theorem Claim.ofStd_of_carried_eq_nil {c : Evident.Verification.Assurance.Claim}
    (h : c.carried = []) (hs : c.subject = none) (hd : c.domain = none) :
    Claim.ofStd c = ⟨c.id, c.status, c.evidence, c.scope⟩ :=
  Claim.ofStd_of_assumptions_eq_nil
    (.inr (Evident.Verification.Assurance.Claim.carried_eq_nil_iff.1 h).2) (.inr ⟨hs, hd⟩)

/-- A `refuted` claim is written `refuted`, whatever it rests on and whatever its subject and
range: written wider, a refutation refuses more, not less. -/
theorem Claim.ofStd_refuted {c : Evident.Verification.Assurance.Claim}
    (h : c.status = .refuted) : Claim.ofStd c = ⟨c.id, .refuted, c.evidence, c.scope⟩ := by
  have hn : c.status ≠ .proven ∧ c.status ≠ .tested ∧ c.status ≠ .assumed := by rw [h]; decide
  rw [Claim.ofStd_of_assumptions_eq_nil (.inl ⟨hn.1, hn.2.1⟩) (.inl hn), h]

/-- `Claim.ofStd` writes no claim above its own status: it keeps the status or writes
`unknown` for a `proven`, `tested` or `assumed` claim. -/
theorem Claim.ofStd_status_le (c : Evident.Verification.Assurance.Claim) :
    (Claim.ofStd c).status ≤ c.status := by
  by_cases ha : (c.status = .proven ∨ c.status = .tested) ∧ c.assumptions ≠ []
  · rw [Claim.ofStd, ite_eq_left_of_eq_true _ _ (eq_true ha)]
    show Evident.Verification.Assurance.Status.unknown ≤ _
    rcases ha.1 with hs | hs <;> rw [hs] <;> decide
  · by_cases hn : Claim.ofStdNarrowed c.status c.subject c.domain = true
    · rw [Claim.ofStd, ite_eq_right_of_eq_false _ _ (eq_false ha),
        ite_eq_left_of_eq_true _ _ (eq_true hn)]
      have hs : (c.status = .proven ∨ c.status = .tested) ∨ c.status = .assumed := by
        simp only [Claim.ofStdNarrowed, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hn
        exact hn.1
      show Evident.Verification.Assurance.Status.unknown ≤ _
      rcases hs with (hs | hs) | hs <;> rw [hs] <;> decide
    · rw [Claim.ofStd, ite_eq_right_of_eq_false _ _ (eq_false ha),
        ite_eq_right_of_eq_false _ _ (eq_false hn)]
      show c.status ≤ c.status
      cases c.status <;> decide

/-- `Claim.ofStd` writes no claim above the single status that evident reads from it
(`Claim.flatStatus`, the status met with `assumed` when the claim carries an assumption). -/
theorem Claim.ofStd_status_le_flatStatus (c : Evident.Verification.Assurance.Claim) :
    (Claim.ofStd c).status ≤ c.flatStatus := by
  unfold Evident.Verification.Assurance.Claim.flatStatus
  by_cases ha : (c.status = .proven ∨ c.status = .tested) ∧ c.assumptions ≠ []
  · rw [Claim.ofStd, ite_eq_left_of_eq_true _ _ (eq_true ha)]
    show Evident.Verification.Assurance.Status.unknown ≤ _
    split
    · rcases ha.1 with hs | hs <;> rw [hs] <;> decide
    · rcases ha.1 with hs | hs <;> rw [hs] <;> decide
  · by_cases hn : Claim.ofStdNarrowed c.status c.subject c.domain = true
    · rw [Claim.ofStd, ite_eq_right_of_eq_false _ _ (eq_false ha),
        ite_eq_left_of_eq_true _ _ (eq_true hn)]
      have hs : (c.status = .proven ∨ c.status = .tested) ∨ c.status = .assumed := by
        simp only [Claim.ofStdNarrowed, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hn
        exact hn.1
      show Evident.Verification.Assurance.Status.unknown ≤ _
      split
      · rcases hs with (hs | hs) | hs <;> rw [hs] <;> decide
      · rcases hs with (hs | hs) | hs <;> rw [hs] <;> decide
    · rw [Claim.ofStd, ite_eq_right_of_eq_false _ _ (eq_false ha),
        ite_eq_right_of_eq_false _ _ (eq_false hn)]
      show c.status ≤ _
      split
      · cases c.status <;> decide
      · rename_i hc
        have hs : ¬ (c.status = .proven ∨ c.status = .tested) := fun hs =>
          ha ⟨hs, fun hnil => hc
            (Evident.Verification.Assurance.Claim.carried_eq_nil_iff.2
              ⟨by rcases hs with hs | hs <;> rw [hs] <;> decide, hnil⟩)⟩
        revert hs
        cases c.status <;> decide

/-- A manifest claim read as a claim of the assurance model and written back is itself. -/
theorem Claim.ofStd_toStd (c : Claim) : Claim.ofStd c.toStd = c :=
  Claim.ofStd_of_assumptions_eq_nil (.inr rfl) (.inr ⟨rfl, rfl⟩)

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

/-- What a generator states about the range of inputs of the claims, by claim id: `some D` for
a claim that holds over the range `D`, and `none` for a claim that states no range, which is
not "every input" (`Evident.Verification.Assurance.Requirement.covers`). -/
abbrev DomainTable := String → Option Evident.Verification.Assurance.Domain

/-- A manifest claim as a claim of the assurance model, with no premises, the assumptions `as`,
the subject `subject` and the range of inputs `domain`, all of which the caller states. -/
def Claim.toStdAssumingAboutOver (as : List String) (subject : Option String)
    (domain : Option Evident.Verification.Assurance.Domain) (c : Claim) :
    Evident.Verification.Assurance.Claim :=
  { id := c.id, status := c.status, evidence := c.evidence, scope := c.scope,
    premises := [], assumptions := as, subject := subject, domain := domain }

/-- A manifest claim as a claim of the assurance model, with no premises, the assumptions `as`
and the subject `subject`, both of which the caller states, and no range:
`Claim.toStdAssumingAboutOver` with no range. -/
def Claim.toStdAssumingAbout (as : List String) (subject : Option String) (c : Claim) :
    Evident.Verification.Assurance.Claim :=
  c.toStdAssumingAboutOver as subject none

/-- A manifest claim as a claim of the assurance model, with no premises, the assumptions that
the table `assume` gives for its id, the subject that the table `subjectOf` gives for its id
and the range that the table `domainOf` gives for its id. This is the one conversion that
reads the three tables, and the others are cases of it (`Claim.toStdWithAboutOver_none`,
`Claim.toStdWithAbout_none`, `Claim.toStdWithAbout_nil`). There is no claim when the entry of
`assume` is `none`, whatever the subject and the range
(`Claim.toStdWithAboutOver_eq_none_iff`). -/
def Claim.toStdWithAboutOver (assume : AssumptionTable) (subjectOf : String → Option String)
    (domainOf : DomainTable) (c : Claim) : Option Evident.Verification.Assurance.Claim :=
  (assume c.id).map fun as => c.toStdAssumingAboutOver as (subjectOf c.id) (domainOf c.id)

/-- An unknown entry of the table of assumptions, and only an unknown entry, yields no claim of
the assurance model, whatever the tables of subjects and of ranges say. -/
theorem Claim.toStdWithAboutOver_eq_none_iff {assume : AssumptionTable}
    {subjectOf : String → Option String} {domainOf : DomainTable} {c : Claim} :
    c.toStdWithAboutOver assume subjectOf domainOf = none ↔ assume c.id = none := by
  simp [Claim.toStdWithAboutOver]

/-- The claim of the assurance model that `Claim.toStdWithAboutOver` gives states the range of
the table `domainOf` for its id, as the table writes it, and no other: `none` for an id that
the table gives no range. -/
theorem Claim.toStdWithAboutOver_domain {assume : AssumptionTable}
    {subjectOf : String → Option String} {domainOf : DomainTable} {c : Claim}
    {s : Evident.Verification.Assurance.Claim}
    (h : c.toStdWithAboutOver assume subjectOf domainOf = some s) : s.domain = domainOf c.id := by
  simp only [Claim.toStdWithAboutOver, Option.map_eq_some_iff] at h
  obtain ⟨as, _, rfl⟩ := h
  rfl

/-- A manifest claim as a claim of the assurance model, with no premises, the assumptions that
the table `assume` gives for its id and the subject that the table `subjectOf` gives for its
id, and no range: `Claim.toStdWithAboutOver` with the table that gives no id a range. There is
no claim when the entry of `assume` is `none`, whatever the subject: a claim whose assumptions
are not known has no reading as a claim of the assurance model
(`Claim.toStdWithAbout_eq_none_iff`). The subject never replaces the assumptions: the claim it
gives has both (`mem_filterMap_toStdWithAbout`). -/
def Claim.toStdWithAbout (assume : AssumptionTable) (subjectOf : String → Option String)
    (c : Claim) : Option Evident.Verification.Assurance.Claim :=
  c.toStdWithAboutOver assume subjectOf (fun _ => none)

/-- `Claim.toStdWithAbout` is `Claim.toStdWithAboutOver` with the table that gives no id a
range. -/
theorem Claim.toStdWithAboutOver_none (assume : AssumptionTable)
    (subjectOf : String → Option String) (c : Claim) :
    c.toStdWithAboutOver assume subjectOf (fun _ => none) = c.toStdWithAbout assume subjectOf :=
  rfl

/-- With the table that maps every id to no subject, `Claim.toStdWithAbout` is
`Claim.toStdWith`. -/
theorem Claim.toStdWithAbout_none (assume : AssumptionTable) (c : Claim) :
    c.toStdWithAbout assume (fun _ => none) = c.toStdWith assume := rfl

/-- With the table that states no assumption for every claim, `Claim.toStdWithAbout` gives
`Claim.toStdAbout`. -/
theorem Claim.toStdWithAbout_nil (subjectOf : String → Option String) (c : Claim) :
    c.toStdWithAbout (fun _ => some []) subjectOf = some (c.toStdAbout subjectOf) := rfl

/-- An unknown entry of the table of assumptions, and only an unknown entry, yields no claim of
the assurance model, whatever the table of subjects says. -/
theorem Claim.toStdWithAbout_eq_none_iff {assume : AssumptionTable}
    {subjectOf : String → Option String} {c : Claim} :
    c.toStdWithAbout assume subjectOf = none ↔ assume c.id = none :=
  Claim.toStdWithAboutOver_eq_none_iff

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
  simp only [withBuildProfiles, List.map_append]
  have hpair : ∀ x x' : Evident.Verification.Assurance.Claim, x = x' →
      x.id = x'.id ∧ x.subject = x'.subject ∧ x.domain = x'.domain := fun _ _ h => by
    subst h
    exact ⟨rfl, rfl, rfl⟩
  constructor
  · exact Evident.Verification.Assurance.Requirement.SatisfiedWith.of_paired (R := Eq)
      (fun x hx hrx => (List.mem_append.1 hx).elim (fun h => ⟨x, h, rfl⟩)
        fun h => absurd hrx.1 (hno x h))
      (fun x hx _ => ⟨x, List.mem_append_left _ hx, rfl⟩) hpair
      (fun _ _ h _ hg => h ▸ hg) (fun _ _ h hs => h ▸ hs)
  · exact Evident.Verification.Assurance.Requirement.SatisfiedWith.of_paired (R := Eq)
      (fun x hx _ => ⟨x, List.mem_append_left _ hx, rfl⟩)
      (fun x hx hrx => (List.mem_append.1 hx).elim (fun h => ⟨x, h, rfl⟩)
        fun h => absurd hrx.1 (hno x h)) hpair
      (fun _ _ h _ hg => h ▸ hg) (fun _ _ h hs => h ▸ hs)

/-- Compatibility: manifest claims read with no subject (`Claim.toStd`) reach the level of a
requirement that names no subject and asks for no range exactly when they do under the reading
by id alone, the reading of the level before requirements could name a subject. Every
requirement read from a spec asks for no range (`parseAllowingProfile_domain`). -/
theorem satisfiedLevel_toStd_iff_satisfiedById {cs : List Claim}
    {r : Evident.Verification.Assurance.Requirement} (hr : r.subject = none)
    (hd : r.domain = none) :
    r.SatisfiedLevel (cs.map Claim.toStd) ↔ r.SatisfiedById (cs.map Claim.toStd) :=
  Evident.Verification.Assurance.Requirement.satisfiedLevel_iff_satisfiedById
    (fun c hc => by obtain ⟨d, _, rfl⟩ := List.mem_map.1 hc; rfl) hr
    (fun c hc => by obtain ⟨d, _, rfl⟩ := List.mem_map.1 hc; rfl) hd

/-- Compatibility, for a level that a requirement here can ask (`proven` or `tested`): manifest
claims read with no subject (`Claim.toStd`) satisfy a requirement that names no subject and
asks for no range exactly when they do under the reading by id alone. The hypothesis on the
level is needed: that reading does not read assumptions, the check allows none, and an
`assumed` manifest claim carries its own id, so it reaches the level `assumed` and does not
satisfy a requirement for it. -/
theorem satisfied_toStd_iff_satisfiedById {cs : List Claim}
    {r : Evident.Verification.Assurance.Requirement} (hr : r.subject = none)
    (hd : r.domain = none) (hreq : r.required = .proven ∨ r.required = .tested) :
    r.Satisfied (cs.map Claim.toStd) ↔ r.SatisfiedById (cs.map Claim.toStd) :=
  (Evident.Verification.Assurance.Requirement.satisfied_iff_satisfiedLevel_of_floor hreq
    fun c hc _ => by obtain ⟨d, _, rfl⟩ := List.mem_map.1 hc; rfl).trans
    (satisfiedLevel_toStd_iff_satisfiedById hr hd)

/-- Compatibility: for claims whose ids are used once (`claimsWellFormed`), a requirement is
satisfied exactly when the first claim with its id reaches it. Reading every claim with the id
changes a verdict only for claims that repeat an id. -/
theorem satisfied_iff_satisfiedFirst_of_wellFormed {cs : List Claim} {ps : List BuildProfileClaim}
    {r : Evident.Verification.Assurance.Requirement} (h : claimsWellFormed cs ps = true) :
    r.Satisfied ((withBuildProfiles cs ps).map Claim.toStd) ↔
      r.SatisfiedFirst ((withBuildProfiles cs ps).map Claim.toStd) := by
  refine (Evident.Verification.Assurance.Requirement.satisfied_iff_satisfiedFirst ?_).trans
    ⟨And.left, fun hf => ⟨hf, hf.wellRanged_of_no_domain fun c hc => by
      obtain ⟨d, _, rfl⟩ := List.mem_map.1 hc
      rfl⟩⟩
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

/-- The id and the subject that `key` names, the text of the requirement `item` before its `=`.
When `key` has an `@` (`claim@subject`), the id is the text before the first `@` and the
subject the text after it, which may contain further `@`; an error for an empty id or an empty
subject. A `key` with no `@` is the id, with no subject. Both grammars of a requirement, with
and without allowed assumptions, read a key with it. -/
def parseKey (item key : String) : Except String (String × Option String) :=
  match key.splitOn "@" with
  | id :: s :: rest =>
    let subject := "@".intercalate (s :: rest)
    if id.isEmpty then throw s!"bad requirement {item}: no claim id before @"
    else if subject.isEmpty then throw s!"bad requirement {item}: no subject after @"
    else pure (id, some subject)
  | _ => pure (key, none)

/-- The requirement written as `item` when it has an `@`: the key before its `=` is read by
`parseKey` (`claim@subject=level`, or `claim=level` when the `@` is not before the `=`), and
then the level. -/
def parseRequirementAbout (item : String) :
    Except String Evident.Verification.Assurance.Requirement :=
  match item.splitOn "=" with
  | [key, lvl] =>
    match parseKey item key with
    | .ok (id, subject) =>
      match Level.parse lvl with
      | some l => pure { claim := id, required := l.toStatus, subject := subject }
      | none => throw s!"unknown level {lvl}"
    | .error e => throw e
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

/-- One requirement written as `claim=level` or `claim@subject=level` (no assumption allowed),
or with `/a+b` after the level (the assumptions `a` and `b` allowed: a `/`, then the names
separated by `+`), as in `claim@subject=level/a+b`. An error for a malformed item, an unknown
level or an empty assumption name. A name that is read contains none of `,`, `+` and `/`: a
profile is split at each `,`, the names at each `+`, and a second `/` after the level is an
error.

An item whose text after the `=` is not a level, a `/` and names is read by `parseRequirement`,
so an item that `parseProfile` reads is read the same, with its subject
(`parseAllowingProfile_of_parseProfile`), and gives the same error otherwise. With names, the
key before the `=` is read by `parseKey`, as `parseRequirement` reads it, when the item has an
`@`; an item with no `@` names no subject
(`parseAllowingRequirement_subject_of_no_at`). -/
def parseAllowingRequirement (item : String) :
    Except String Evident.Verification.Assurance.AllowingRequirement :=
  match item.splitOn "=" with
  | [key, rhs] =>
    match Level.parse rhs, rhs.splitOn "/" with
    | none, [lvl, names] =>
      match (if item.contains '@' then parseKey item key else pure (key, none)) with
      | .ok (id, subject) =>
        match Level.parse lvl with
        | some l =>
          if (names.splitOn "+").any (·.isEmpty) then throw s!"empty assumption name in {item}"
          else pure { claim := id, required := l.toStatus, subject := subject,
                      allowed := names.splitOn "+" }
        | none => throw s!"unknown level {lvl}"
      | .error e => throw e
    | _, _ =>
      match parseRequirement item with
      | .ok r => pure { toRequirement := r }
      | .error e => throw e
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

/-- An item that `parseRequirement` reads has one `=`, and a level after it, which is the level
of the requirement read. -/
theorem parseRequirement_ok {item : String} {r : Evident.Verification.Assurance.Requirement}
    (h : parseRequirement item = .ok r) :
    ∃ key lvl l, item.splitOn "=" = [key, lvl] ∧ Level.parse lvl = some l ∧
      r.required = l.toStatus := by
  unfold parseRequirement at h
  split at h
  · unfold parseRequirementAbout at h
    split at h
    · rename_i key lvl hsplit
      split at h
      · split at h
        · rename_i l hl
          cases h
          exact ⟨key, lvl, l, hsplit, hl, rfl⟩
        · cases h
      · cases h
    · cases h
  · unfold parseRequirementPlain at h
    split at h
    · rename_i key lvl hsplit
      split at h
      · rename_i l hl
        cases h
        exact ⟨key, lvl, l, hsplit, hl, rfl⟩
      · cases h
    · cases h

/-- A profile that `parseProfile` reads is read by `parseAllowingProfile` as the same
requirements, with their subjects, each allowing no assumption, and each of them requires
`proven` or `tested`. -/
theorem parseAllowingProfile_of_parseProfile {spec : String}
    {p : Evident.Verification.Assurance.Profile} (hp : parseProfile spec = .ok p) :
    parseAllowingProfile spec = .ok (p.map fun r => { toRequirement := r }) ∧
      ∀ r ∈ p, r.required = .proven ∨ r.required = .tested := by
  unfold parseProfile at hp
  refine mapM_ok_map (g := parseAllowingRequirement) (k := fun r => { toRequirement := r })
    (P := fun r => r.required = .proven ∨ r.required = .tested) ?_ _ _ hp
  intro item r h
  obtain ⟨key, lvl, l, hsplit, hl, hreq⟩ := parseRequirement_ok h
  refine ⟨?_, by rw [hreq]; cases l <;> simp [Level.toStatus]⟩
  unfold parseAllowingRequirement
  simp only [hsplit]
  split
  · rename_i hnone _
    rw [hl] at hnone
    cases hnone
  · simp [h, pure, Except.pure]

/-- An item with no `@` names no subject, with or without allowed assumptions. -/
theorem parseAllowingRequirement_subject_of_no_at {item : String}
    {r : Evident.Verification.Assurance.AllowingRequirement} (hat : item.contains '@' = false)
    (h : parseAllowingRequirement item = .ok r) : r.subject = none := by
  unfold parseAllowingRequirement at h
  split at h
  · split at h
    · simp only [hat, Bool.false_eq_true, ite_false, pure, Except.pure] at h
      split at h
      · split at h
        · cases h
        · cases h
          rfl
      · cases h
    · split at h
      · rename_i r' hr'
        cases h
        exact parseRequirement_subject_of_no_at hat hr'
      · cases h
  · cases h

/-- Every item of a spec that parses is parsed into a requirement of its profile. -/
theorem parseAllowingProfile_mem {spec item : String}
    {p : Evident.Verification.Assurance.AllowingProfile}
    (hp : parseAllowingProfile spec = .ok p) (hi : item ∈ spec.splitOn ",") :
    ∃ r ∈ p, parseAllowingRequirement item = .ok r :=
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
      · split at h
        · cases h; rfl
        · cases h
      · cases h
    · cases h
  · exact parseRequirementPlain_domain h

/-- There is no grammar for a range: a requirement read from an item, with or without allowed
assumptions, asks for none. -/
theorem parseAllowingRequirement_domain {item : String}
    {r : Evident.Verification.Assurance.AllowingRequirement}
    (h : parseAllowingRequirement item = .ok r) : r.domain = none := by
  unfold parseAllowingRequirement at h
  split at h
  · split at h
    · split at h
      · split at h
        · split at h
          · cases h
          · cases h; rfl
        · cases h
      · cases h
    · split at h
      · rename_i r' hr'
        cases h
        exact parseRequirement_domain hr'
      · cases h
  · cases h

/-- There is no grammar for a range: every requirement of a profile read from a spec asks for
none. -/
theorem parseAllowingProfile_domain {spec : String}
    {p : Evident.Verification.Assurance.AllowingProfile}
    (hp : parseAllowingProfile spec = .ok p) : ∀ r ∈ p, r.domain = none :=
  forall_of_mapM (fun _ _ => parseAllowingRequirement_domain) hp

/-- The message for a requirement that `claims`, with the assumptions of the table `assume` and
about the subjects of the table `subjectOf`, do not meet. Every claim that the requirement
reads (with its id and its subject) is read, and the kind of failure that the message reports
does not depend on the order of the claims: a status below the requirement before assumptions
that are not known, before assumptions that are not allowed. Among several claims that fail in
the kind reported, the message names the first, so the claim named can depend on the order.

* when a claim that the requirement reads is below the required status, the message names the
  first such claim and its status, and then that its assumptions are not known (written
  `actual <status>; the assumptions of the claim are not known`: the status as in the message
  for a status alone, then a `;`, so that a status `unknown` is not read as the assumptions),
  or those of the assumptions that the table gives it which the requirement does not allow, if
  any (an `assumed` claim's own id is not repeated: its status says it);
* otherwise, when the assumptions of a claim that the requirement reads are not known, it names
  the first such claim and says so;
* otherwise, when a claim that the requirement reads carries an assumption which the
  requirement does not allow, it names the first such claim, with those assumptions;
* otherwise, when no claim has the id and the subject but claims have the id, it says which
  subject those are about (the table gives one subject per id), or `<none>` for no subject.

It is meant for an unmet requirement: for a met one it answers that there is no such claim. -/
def unmetMessageWithAbout (assume : AssumptionTable) (subjectOf : String → Option String)
    (claims : List Claim) (r : Evident.Verification.Assurance.AllowingRequirement) : String :=
  let notAllowed (as : List String) : List String := as.filter (!r.allowed.contains ·)
  let under (as : List String) : String :=
    if as.isEmpty then "" else s!" under assumptions not allowed: {", ".intercalate as}"
  let required : String := s!"{r.claim}: required {Status.text r.required}"
  let notKnown : String := "assumptions of the claim are not known"
  let reads (c : Claim) : Bool := c.id == r.claim && subjectOf c.id == r.subject
  let carriedNotAllowed (c : Claim) : List String :=
    match c.toStdWithAbout assume subjectOf with
    | some s => notAllowed s.carried
    | none => []
  match claims.find? (fun c => reads c && !r.required.ble c.status) with
  | some c =>
    match assume c.id with
    | none => s!"{required}, actual {c.status.text}; the {notKnown} ({c.scope})"
    | some as => s!"{required}, actual {c.status.text}{under (notAllowed as)} ({c.scope})"
  | none =>
    match claims.find? (fun c => reads c && (assume c.id).isNone) with
    | some c => s!"{required}, {notKnown} ({c.scope})"
    | none =>
      match claims.find? (fun c => reads c && !(carriedNotAllowed c).isEmpty) with
      | some c => s!"{required}, actual {c.status.text}{under (carriedNotAllowed c)} ({c.scope})"
      | none =>
        if claims.any (·.id == r.claim) && subjectOf r.claim != r.subject then
          let wanted := match r.subject with
            | none => "without a subject"
            | some s => s!"about {s}"
          s!"{required}, no claim {wanted} " ++
            s!"(claims exist about: {(subjectOf r.claim).getD "<none>"})"
        else s!"{r.claim}: no such claim"

/-- The message for a requirement that `claims`, with the assumptions of the table `assume`, do
not meet: `unmetMessageWithAbout` with the table that maps every id to no subject. -/
def unmetMessageWith (assume : AssumptionTable) (claims : List Claim)
    (r : Evident.Verification.Assurance.AllowingRequirement) : String :=
  unmetMessageWithAbout assume (fun _ => none) claims r

/-- The message for a requirement that `claims`, about the subjects of the table `subjectOf`,
do not meet: `unmetMessageWithAbout` with the table that states no assumption for every claim
and a requirement that allows none. -/
def unmetMessageAbout (subjectOf : String → Option String) (claims : List Claim)
    (r : Evident.Verification.Assurance.Requirement) : String :=
  unmetMessageWithAbout (fun _ => some []) subjectOf claims { toRequirement := r }

/-- The message for a requirement that `claims` do not reach: `unmetMessageWith` with the table
that states no assumption for every claim and a requirement that allows none. It names the
first claim with the id whose status is below the requirement. -/
def unmetMessage (claims : List Claim) (r : Evident.Verification.Assurance.Requirement) :
    String :=
  unmetMessageWith (fun _ => some []) claims { toRequirement := r }

/-- With no subject in the table, the message is `unmetMessage`. -/
theorem unmetMessageAbout_none (claims : List Claim)
    (r : Evident.Verification.Assurance.Requirement) :
    unmetMessageAbout (fun _ => none) claims r = unmetMessage claims r := rfl

/-- The message for a requirement that `claims`, with the assumptions of the table `assume`,
about the subjects of the table `subjectOf` and over the ranges of the table `domainOf`, do not
meet. The tables give one subject and one range for each id, so the claims that the
requirement reads share one range. When a range that the requirement compares is not
well-formed (`Evident.Verification.Assurance.Requirement.WellRanged`: the reason
`Evident.Verification.Assurance.Refusal.illFormedRange` of the assurance model), the message
says which: the range that the requirement asks for, or the range that the table gives a claim
with its id and its subject. Otherwise, when the range of the claims does not cover the range
that the requirement asks for, the message names the first refuted claim whose range is not
provably elsewhere, if the requirement does not ask for `refuted`, and otherwise says that no
claim covers the asked range. When it covers, the message is `unmetMessageWithAbout`. It is
meant for an unmet requirement. -/
def unmetMessageOver (assume : AssumptionTable) (subjectOf : String → Option String)
    (domainOf : DomainTable) (claims : List Claim)
    (r : Evident.Verification.Assurance.AllowingRequirement) : String :=
  let std := claims.map fun c => c.toStdAssumingAboutOver [] (subjectOf c.id) (domainOf c.id)
  if !r.wellRanged std then
    let whose : String :=
      if Evident.Verification.Assurance.Domain.wellFormedOpt r.domain then
        "the range of a claim with this id and subject"
      else "the required range"
    s!"{r.claim}: required {Status.text r.required}, {whose} is not well-formed " ++
      "(a variable constrained twice, or an empty interval)"
  else if std.any r.reads && !std.any r.supports then
    let required : String := s!"{r.claim}: required {Status.text r.required}"
    match std.find? (fun c => r.refutes c && !r.required.ble c.status) with
    | some c =>
      s!"{required}, actual refuted over a range not known to be elsewhere ({c.scope})"
    | none =>
      let wanted := match r.domain with
        | none => "no claim without a range"
        | some _ => "no claim over a range that covers the required one"
      s!"{required}, {wanted} (claims exist with this id and subject)"
  else unmetMessageWithAbout assume subjectOf claims r

/-- With no range in the table or in the requirement, the message is
`unmetMessageWithAbout`. -/
theorem unmetMessageOver_none (assume : AssumptionTable) (subjectOf : String → Option String)
    (claims : List Claim) {r : Evident.Verification.Assurance.AllowingRequirement}
    (hr : r.domain = none) :
    unmetMessageOver assume subjectOf (fun _ => none) claims r =
      unmetMessageWithAbout assume subjectOf claims r := by
  have hsup : ∀ c : Claim,
      r.supports (c.toStdAssumingAboutOver [] (subjectOf c.id) none) =
        r.reads (c.toStdAssumingAboutOver [] (subjectOf c.id) none) := fun c => by
    simp [Evident.Verification.Assurance.Requirement.supports,
      Evident.Verification.Assurance.Requirement.covers, Claim.toStdAssumingAboutOver, hr]
  have hwr : r.wellRanged
      (claims.map fun c => c.toStdAssumingAboutOver [] (subjectOf c.id) none) = true :=
    (Evident.Verification.Assurance.Requirement.wellRanged_iff _ _).2
      (Evident.Verification.Assurance.Requirement.wellRanged_of_no_domain (fun c hc _ => by
        obtain ⟨d, _, rfl⟩ := List.mem_map.1 hc
        rfl) hr)
  simp [unmetMessageOver, List.any_map, Function.comp_def, hsup, hwr]

/-- Whether `claims`, with the assumptions of the table `assume`, about the subjects of the
table `subjectOf` and over the ranges of the table `domainOf`, meet the requirement `r`: every
claim that `r` reads (with the id `r.claim` and the subject `r.subject`) has a reading as a
claim of the assurance model (`Claim.toStdWithAboutOver`: its assumptions are known), and the
claims that have one satisfy `r` under its allowed assumptions
(`Evident.Verification.Assurance.Requirement.holdsAllowing`). A claim whose assumptions are not
known is refused by the first condition, whatever its range, and is not among the claims that
the second reads. The first condition is redundant while the tables are read by claim id: all
the claims with one id then share an entry, so with an unknown entry the second condition finds
no claim to read. It is kept as a second guard. This is the one check that reads the three
tables; the checks with fewer tables are cases of it. -/
def requirementMetOver (assume : AssumptionTable) (subjectOf : String → Option String)
    (domainOf : DomainTable) (claims : List Claim)
    (r : Evident.Verification.Assurance.AllowingRequirement) : Bool :=
  (claims.all fun c =>
      !(c.id == r.claim && subjectOf c.id == r.subject) ||
        (c.toStdWithAboutOver assume subjectOf domainOf).isSome) &&
    r.toRequirement.holdsAllowing r.allowed
      (claims.filterMap (Claim.toStdWithAboutOver assume subjectOf domainOf))

/-- `requirementMetOver` in the assurance model: the table of assumptions has an entry other
than `none` for every claim that the requirement reads, and the claims of the assurance model
that the manifest claims have under the three tables satisfy it under its allowed assumptions
(`Evident.Verification.Assurance.Requirement.SatisfiedAllowing`, which reads the ranges). -/
theorem requirementMetOver_iff {assume : AssumptionTable} {subjectOf : String → Option String}
    {domainOf : DomainTable} {claims : List Claim}
    {r : Evident.Verification.Assurance.AllowingRequirement} :
    requirementMetOver assume subjectOf domainOf claims r = true ↔
      (∀ c ∈ claims, c.id = r.claim → subjectOf c.id = r.subject →
          (assume c.id).isSome = true) ∧
        r.toRequirement.SatisfiedAllowing r.allowed
          (claims.filterMap (Claim.toStdWithAboutOver assume subjectOf domainOf)) := by
  simp only [requirementMetOver, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', Claim.toStdWithAboutOver, Option.isSome_map,
    Evident.Verification.Assurance.Requirement.holdsAllowing_iff]
  refine and_congr_left fun _ => forall_congr' fun c => imp_congr_right fun _ => ?_
  constructor
  · intro h h1 h2
    rcases h with h | h
    · rw [h2, h1] at h
      simp at h
    · exact h
  · intro h
    by_cases h1 : c.id = r.claim
    · by_cases h2 : subjectOf c.id = r.subject
      · exact .inr (h h1 h2)
      · exact .inl (by simp [h2])
    · exact .inl (by simp [h1])

/-- The requirements of the profile `p` that `claims`, with the assumptions of the table
`assume`, about the subjects of the table `subjectOf` and over the ranges of the table
`domainOf`, do not meet (`requirementMetOver`), one message each (`unmetMessageOver`), in the
order of `p`. The profile is a value of the assurance model: a spec has no grammar for a range,
so a requirement over a range is built in Lean. This is the one check, and the checks of a spec
are cases of it (`unmetRequirementsWithAbout`). -/
def unmetProfileOver (assume : AssumptionTable) (subjectOf : String → Option String)
    (domainOf : DomainTable) (claims : List Claim)
    (p : Evident.Verification.Assurance.AllowingProfile) : List String :=
  (p.filter fun r => !requirementMetOver assume subjectOf domainOf claims r).map
    (unmetMessageOver assume subjectOf domainOf claims)

/-- `unmetProfileOver` reports nothing exactly when the claims meet every requirement of the
profile (`requirementMetOver`). -/
theorem unmetProfileOver_eq_nil_iff {assume : AssumptionTable}
    {subjectOf : String → Option String} {domainOf : DomainTable} {claims : List Claim}
    {p : Evident.Verification.Assurance.AllowingProfile} :
    unmetProfileOver assume subjectOf domainOf claims p = [] ↔
      ∀ r ∈ p, requirementMetOver assume subjectOf domainOf claims r = true := by
  simp [unmetProfileOver, List.filter_eq_nil_iff]

/-- The claims of the assurance model that manifest claims have under the three tables: one for
each claim whose entry of assumptions is known, with the assumptions of that entry, the subject
and the range of the other tables. -/
theorem mem_filterMap_toStdWithAboutOver {assume : AssumptionTable}
    {subjectOf : String → Option String} {domainOf : DomainTable} {claims : List Claim}
    {s : Evident.Verification.Assurance.Claim} :
    s ∈ claims.filterMap (Claim.toStdWithAboutOver assume subjectOf domainOf) ↔
      ∃ c ∈ claims, ∃ as, assume c.id = some as ∧
        c.toStdAssumingAboutOver as (subjectOf c.id) (domainOf c.id) = s := by
  simp [List.mem_filterMap, Claim.toStdWithAboutOver]

/-- Security, a range that cannot be compared is refused: when the table of ranges gives a
claim that the requirement reads (with its id and its subject) a range that is not well-formed
(`Evident.Verification.Assurance.Domain.wellFormed`: a variable constrained twice, or an empty
interval), the requirement is not met, whatever the statuses, the assumptions and the range
that it asks for. -/
theorem requirementMetOver_eq_false_of_illFormed {assume : AssumptionTable}
    {subjectOf : String → Option String} {domainOf : DomainTable} {claims : List Claim}
    {r : Evident.Verification.Assurance.AllowingRequirement} {c : Claim} (hc : c ∈ claims)
    (hid : c.id = r.claim) (hsb : subjectOf c.id = r.subject)
    (hwf : Evident.Verification.Assurance.Domain.wellFormedOpt (domainOf c.id) = false) :
    requirementMetOver assume subjectOf domainOf claims r = false := by
  refine Bool.eq_false_iff.2 fun h => ?_
  obtain ⟨hk, hs⟩ := requirementMetOver_iff.1 h
  cases hA : assume c.id with
  | none => simpa [hA] using hk c hc hid hsb
  | some as =>
    have hw := (Evident.Verification.Assurance.Requirement.SatisfiedWith.wellRanged hs).2 _
      (mem_filterMap_toStdWithAboutOver.2 ⟨c, hc, as, hA, rfl⟩) ⟨hid, hsb⟩
    exact Bool.false_ne_true (hwf.symm.trans hw)

/-- Security: a requirement that asks for a range that is not well-formed is not met, whatever
the claims and the tables. -/
theorem requirementMetOver_eq_false_of_illFormed_requirement {assume : AssumptionTable}
    {subjectOf : String → Option String} {domainOf : DomainTable} {claims : List Claim}
    {r : Evident.Verification.Assurance.AllowingRequirement}
    (hwf : Evident.Verification.Assurance.Domain.wellFormedOpt r.domain = false) :
    requirementMetOver assume subjectOf domainOf claims r = false :=
  Bool.eq_false_iff.2 fun h =>
    Evident.Verification.Assurance.Requirement.not_satisfiedWith_of_illFormed hwf
      (requirementMetOver_iff.1 h).2

/-- A requirement that is met with a table of assumptions is met with every table that the
first weakens (`AssumptionTable.Weakens`), whatever the subjects and the ranges. The form
without a table of ranges is `requirementMetAbout_of_weakens`. -/
theorem requirementMetOver_of_weakens {assume' assume : AssumptionTable}
    {subjectOf : String → Option String} {domainOf : DomainTable} {claims : List Claim}
    {r : Evident.Verification.Assurance.AllowingRequirement}
    (hw : AssumptionTable.Weakens assume' assume)
    (h : requirementMetOver assume' subjectOf domainOf claims r = true) :
    requirementMetOver assume subjectOf domainOf claims r = true := by
  rw [requirementMetOver_iff] at h ⊢
  obtain ⟨hk, hs⟩ := h
  have hboth : ∀ c ∈ claims, c.id = r.claim → subjectOf c.id = r.subject →
      ∃ as as', assume c.id = some as ∧ assume' c.id = some as' ∧ as ⊆ as' :=
    fun c hc hid hsb => by
      rcases hw c.id with hn | h
      · have hsome := hk c hc hid hsb
        rw [hn] at hsome
        cases hsome
      · exact h
  refine ⟨fun c hc hid hsb => ?_, ?_⟩
  · obtain ⟨as, _, hA, _⟩ := hboth c hc hid hsb
    simp [hA]
  · refine Evident.Verification.Assurance.Requirement.SatisfiedWith.of_paired
      (R := fun x x' => ∃ c : Claim, ∃ as as' : List String, as ⊆ as' ∧
        x = c.toStdAssumingAboutOver as' (subjectOf c.id) (domainOf c.id) ∧
        x' = c.toStdAssumingAboutOver as (subjectOf c.id) (domainOf c.id))
      (fun x hx hrx => ?_) (fun x' hx' hrx' => ?_) (fun x x' hR => ?_)
      (fun x x' hR _ hg => ?_) (fun x x' hR hst => ?_) hs
    · obtain ⟨c, hc, as', hA', rfl⟩ := mem_filterMap_toStdWithAboutOver.1 hx
      obtain ⟨as, as'', hA, hA'', hsub⟩ := hboth c hc hrx.1 hrx.2
      obtain rfl : as' = as'' := Option.some.inj (hA'.symm.trans hA'')
      exact ⟨_, mem_filterMap_toStdWithAboutOver.2 ⟨c, hc, as, hA, rfl⟩, c, as, _, hsub,
        rfl, rfl⟩
    · obtain ⟨c, hc, as, hA, rfl⟩ := mem_filterMap_toStdWithAboutOver.1 hx'
      obtain ⟨as0, as', hA0, hA', hsub⟩ := hboth c hc hrx'.1 hrx'.2
      obtain rfl : as = as0 := Option.some.inj (hA.symm.trans hA0)
      exact ⟨_, mem_filterMap_toStdWithAboutOver.2 ⟨c, hc, as', hA', rfl⟩, c, _, as', hsub,
        rfl, rfl⟩
    · obtain ⟨c, as, as', _, rfl, rfl⟩ := hR
      exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨c, as, as', hsub, rfl, rfl⟩ := hR
      refine ⟨hg.1, fun a ha => hg.2 a ?_⟩
      simp only [Claim.toStdAssumingAboutOver, Evident.Verification.Assurance.Claim.carried,
        List.mem_append] at ha ⊢
      exact ha.imp id fun h => hsub h
    · obtain ⟨c, as, as', _, rfl, rfl⟩ := hR
      exact hst

/-- Security, no strengthening by loss or by naming more, with ranges: weakening the table of
assumptions never turns "unmet" into "met", whatever the subjects and the ranges. If the check
of a profile reports nothing with a table `assume'` that weakens `assume`
(`AssumptionTable.Weakens`: entries forgotten, or with more assumptions named), it reports
nothing with `assume`. The form for a spec is `unmetRequirementsWithAbout_of_weakens`. -/
theorem unmetProfileOver_of_weakens {assume' assume : AssumptionTable}
    {subjectOf : String → Option String} {domainOf : DomainTable} {claims : List Claim}
    {p : Evident.Verification.Assurance.AllowingProfile}
    (hw : AssumptionTable.Weakens assume' assume)
    (h : unmetProfileOver assume' subjectOf domainOf claims p = []) :
    unmetProfileOver assume subjectOf domainOf claims p = [] := by
  rw [unmetProfileOver_eq_nil_iff] at h ⊢
  exact fun r hr => requirementMetOver_of_weakens hw (h r hr)

/-- Security, no strengthening by loss, with ranges: forgetting entries of the table of
assumptions never turns "unmet" into "met", whatever the subjects and the ranges. -/
theorem unmetProfileOver_of_forgets {assume' assume : AssumptionTable}
    {subjectOf : String → Option String} {domainOf : DomainTable} {claims : List Claim}
    {p : Evident.Verification.Assurance.AllowingProfile}
    (hf : AssumptionTable.Forgets assume' assume)
    (h : unmetProfileOver assume' subjectOf domainOf claims p = []) :
    unmetProfileOver assume subjectOf domainOf claims p = [] :=
  unmetProfileOver_of_weakens hf.weakens h

/-- Whether `claims`, with the assumptions of the table `assume` and about the subjects of the
table `subjectOf`, meet the requirement `r`: `requirementMetOver` with the table that gives no
id a range. A requirement that asks for a range is then not met
(`requirementMetAbout_domain`). -/
def requirementMetAbout (assume : AssumptionTable) (subjectOf : String → Option String)
    (claims : List Claim) (r : Evident.Verification.Assurance.AllowingRequirement) : Bool :=
  requirementMetOver assume subjectOf (fun _ => none) claims r

/-- The claims of the assurance model that manifest claims have under the two tables: one for
each claim whose entry of assumptions is known, with the assumptions of that entry and the
subject of the other table. A subject never stands for "no assumption". -/
theorem mem_filterMap_toStdWithAbout {assume : AssumptionTable}
    {subjectOf : String → Option String} {claims : List Claim}
    {s : Evident.Verification.Assurance.Claim} :
    s ∈ claims.filterMap (Claim.toStdWithAbout assume subjectOf) ↔
      ∃ c ∈ claims, ∃ as, assume c.id = some as ∧
        c.toStdAssumingAbout as (subjectOf c.id) = s := by
  simp [List.mem_filterMap, Claim.toStdWithAbout, Claim.toStdWithAboutOver,
    Claim.toStdAssumingAbout]

theorem requirementMetAbout_iff {assume : AssumptionTable} {subjectOf : String → Option String}
    {claims : List Claim} {r : Evident.Verification.Assurance.AllowingRequirement} :
    requirementMetAbout assume subjectOf claims r = true ↔
      (∀ c ∈ claims, c.id = r.claim → subjectOf c.id = r.subject →
          (assume c.id).isSome = true) ∧
        r.toRequirement.SatisfiedAllowing r.allowed
          (claims.filterMap (Claim.toStdWithAbout assume subjectOf)) :=
  requirementMetOver_iff

/-- Without a table of ranges, a requirement that is met asks for no range: no manifest claim
states one, and a claim with no range does not cover a requirement that asks for one. Every
requirement read from a spec asks for none (`parseAllowingProfile_domain`). -/
theorem requirementMetAbout_domain {assume : AssumptionTable}
    {subjectOf : String → Option String} {claims : List Claim}
    {r : Evident.Verification.Assurance.AllowingRequirement}
    (h : requirementMetAbout assume subjectOf claims r = true) : r.domain = none := by
  obtain ⟨_, ⟨s, hs, ⟨_, hcov⟩, _⟩, _⟩ := requirementMetAbout_iff.1 h
  obtain ⟨c, _, as, _, rfl⟩ := mem_filterMap_toStdWithAbout.1 hs
  cases hd : r.domain with
  | none => rfl
  | some D =>
    simp [Evident.Verification.Assurance.Requirement.covers, hd, Claim.toStdAssumingAbout,
      Claim.toStdAssumingAboutOver] at hcov

/-- `requirementMetAbout` in terms of the manifest claims, for a requirement that asks for no
range: a claim with the id and the subject exists, and every claim with the id and the subject
has a known entry of assumptions, reaches the required status, and carries, with the
assumptions of its entry, no assumption that the requirement does not allow. A requirement
that asks for a range is not met without a table of ranges
(`requirementMetAbout_domain`). -/
theorem requirementMetAbout_iff_claims {assume : AssumptionTable}
    {subjectOf : String → Option String} {claims : List Claim}
    {r : Evident.Verification.Assurance.AllowingRequirement} (hd : r.domain = none) :
    requirementMetAbout assume subjectOf claims r = true ↔
      (∃ c ∈ claims, c.id = r.claim ∧ subjectOf c.id = r.subject) ∧
        ∀ c ∈ claims, c.id = r.claim → subjectOf c.id = r.subject →
          ∃ as, assume c.id = some as ∧ r.required ≤ c.status ∧
            ∀ a ∈ (c.toStdAssuming as).carried, a ∈ r.allowed := by
  rw [requirementMetAbout_iff,
    Evident.Verification.Assurance.Requirement.satisfiedAllowing_iff_satisfiedByKey
      (fun s hs => by obtain ⟨c, _, as, _, rfl⟩ := mem_filterMap_toStdWithAbout.1 hs; rfl) hd]
  constructor
  · rintro ⟨hk, ⟨s, hs, hsr⟩, hall⟩
    obtain ⟨c0, hc0, as0, _, rfl⟩ := mem_filterMap_toStdWithAbout.1 hs
    refine ⟨⟨c0, hc0, hsr⟩, fun c hc hid hsb => ?_⟩
    cases hA : assume c.id with
    | none => simpa [hA] using hk c hc hid hsb
    | some as =>
      exact ⟨as, rfl,
        hall _ (mem_filterMap_toStdWithAbout.2 ⟨c, hc, as, hA, rfl⟩) ⟨hid, hsb⟩⟩
  · rintro ⟨⟨c0, hc0, hid0, hsb0⟩, h⟩
    refine ⟨fun c hc hid hsb => ?_, ?_, ?_⟩
    · obtain ⟨as, hA, _⟩ := h c hc hid hsb
      simp [hA]
    · obtain ⟨as, hA, _⟩ := h c0 hc0 hid0 hsb0
      exact ⟨_, mem_filterMap_toStdWithAbout.2 ⟨c0, hc0, as, hA, rfl⟩, hid0, hsb0⟩
    · intro s hs hsr
      obtain ⟨c, hc, as, hA, rfl⟩ := mem_filterMap_toStdWithAbout.1 hs
      obtain ⟨as', hA', hle, hall⟩ := h c hc hsr.1 hsr.2
      rw [hA] at hA'
      cases hA'
      exact ⟨hle, hall⟩

/-- A requirement that is met with a table of assumptions is met with every table that the
first weakens (`AssumptionTable.Weakens`), whatever the subjects. -/
theorem requirementMetAbout_of_weakens {assume' assume : AssumptionTable}
    {subjectOf : String → Option String} {claims : List Claim}
    {r : Evident.Verification.Assurance.AllowingRequirement}
    (hw : AssumptionTable.Weakens assume' assume)
    (h : requirementMetAbout assume' subjectOf claims r = true) :
    requirementMetAbout assume subjectOf claims r = true := by
  have hd := requirementMetAbout_domain h
  rw [requirementMetAbout_iff_claims hd] at h ⊢
  refine ⟨h.1, fun c hc hid hsb => ?_⟩
  obtain ⟨as', hA', hle, hall⟩ := h.2 c hc hid hsb
  rcases hw c.id with hn | ⟨as, as'', hA, hA'', hsub⟩
  · rw [hn] at hA'
    cases hA'
  · rw [hA''] at hA'
    cases hA'
    refine ⟨as, hA, hle, fun a ha => hall a ?_⟩
    simp only [Claim.toStdAssuming, Evident.Verification.Assurance.Claim.carried,
      List.mem_append] at ha ⊢
    exact ha.imp id fun h => hsub h

/-- Whether `claims`, with the assumptions of the table `assume`, meet the requirement `r`:
`requirementMetAbout` with the table that maps every id to no subject. A requirement about a
subject is then not met (`requirementMet_subject`). -/
def requirementMet (assume : AssumptionTable) (claims : List Claim)
    (r : Evident.Verification.Assurance.AllowingRequirement) : Bool :=
  requirementMetAbout assume (fun _ => none) claims r

/-- The claims of the assurance model that manifest claims have under a table: one for each
claim whose entry is known, with the assumptions of the entry. -/
theorem mem_filterMap_toStdWith {assume : AssumptionTable} {claims : List Claim}
    {s : Evident.Verification.Assurance.Claim} :
    s ∈ claims.filterMap (Claim.toStdWith assume) ↔
      ∃ c ∈ claims, ∃ as, assume c.id = some as ∧ c.toStdAssuming as = s := by
  simp [List.mem_filterMap, Claim.toStdWith]

/-- Without a table of subjects, a requirement that is met names no subject. -/
theorem requirementMet_subject {assume : AssumptionTable} {claims : List Claim}
    {r : Evident.Verification.Assurance.AllowingRequirement}
    (h : requirementMet assume claims r = true) : r.subject = none := by
  obtain ⟨⟨_, _, _, hsb⟩, _⟩ :=
    (requirementMetAbout_iff_claims (requirementMetAbout_domain h)).1 h
  exact hsb.symm

/-- `requirementMet` in terms of the manifest claims, for a requirement that names no subject
and asks for no range: a claim with the id exists, and every claim with the id has a known
entry, reaches the required status, and carries, with the assumptions of its entry, no
assumption that the requirement does not allow. A requirement that names a subject is not met
without a table of subjects (`requirementMet_subject`), and one that asks for a range is not
met without a table of ranges (`requirementMetAbout_domain`); the form with subjects is
`requirementMetAbout_iff_claims`. -/
theorem requirementMet_iff_claims {assume : AssumptionTable} {claims : List Claim}
    {r : Evident.Verification.Assurance.AllowingRequirement} (hr : r.subject = none)
    (hd : r.domain = none) :
    requirementMet assume claims r = true ↔
      (∃ c ∈ claims, c.id = r.claim) ∧ ∀ c ∈ claims, c.id = r.claim →
        ∃ as, assume c.id = some as ∧ r.required ≤ c.status ∧
          ∀ a ∈ (c.toStdAssuming as).carried, a ∈ r.allowed := by
  rw [requirementMet, requirementMetAbout_iff_claims hd]
  simp [hr]

theorem requirementMet_iff {assume : AssumptionTable} {claims : List Claim}
    {r : Evident.Verification.Assurance.AllowingRequirement} :
    requirementMet assume claims r = true ↔
      (∀ c ∈ claims, c.id = r.claim → (assume c.id).isSome = true) ∧
        r.toRequirement.SatisfiedAllowing r.allowed
          (claims.filterMap (Claim.toStdWith assume)) := by
  rw [requirementMet, requirementMetAbout_iff]
  refine and_congr_left fun hs => ?_
  have hr : none = r.subject := by
    obtain ⟨s, hs', ⟨⟨_, hsb⟩, _⟩, _⟩ := hs.1
    obtain ⟨c, _, as, _, rfl⟩ := mem_filterMap_toStdWith.1 hs'
    exact hsb
  exact forall_congr' fun c => imp_congr_right fun _ => imp_congr_right fun _ =>
    ⟨fun h => h hr, fun h _ => h⟩

/-- A requirement that is met with a table is met with every table that the first weakens
(`AssumptionTable.Weakens`). -/
theorem requirementMet_of_weakens {assume' assume : AssumptionTable} {claims : List Claim}
    {r : Evident.Verification.Assurance.AllowingRequirement}
    (hw : AssumptionTable.Weakens assume' assume)
    (h : requirementMet assume' claims r = true) : requirementMet assume claims r = true :=
  requirementMetAbout_of_weakens hw h

/-- The requirements in `spec` (`claim=level`, `claim@subject=level`, `claim=level/a+b` or
`claim@subject=level/a+b`, separated by `,`) that `claims`, with the assumptions of the table
`assume` and about the subjects of the table `subjectOf`, do not meet (`requirementMetAbout`),
one message each, in the order of `spec`. An error for a malformed item, an unknown level or an
empty assumption name; nothing is reported then. It is the check of the parsed profile with
the table that gives no id a range (`unmetProfileOver`), and it reports what it did before
claims and requirements could state a range (`unmetRequirementsWithAbout_eq`). The checks of a
spec with one table or none are cases of it (`unmetRequirementsWith`,
`unmetRequirementsAbout`, `unmetRequirements`). -/
def unmetRequirementsWithAbout (assume : AssumptionTable) (subjectOf : String → Option String)
    (claims : List Claim) (spec : String) : Except String (List String) := do
  let p ← parseAllowingProfile spec
  pure (unmetProfileOver assume subjectOf (fun _ => none) claims p)

/-- Compatibility: a spec states no range, so the check filters its requirements by
`requirementMetAbout` and words each report with `unmetMessageWithAbout`, as it did before
claims and requirements could state a range. -/
theorem unmetRequirementsWithAbout_eq (assume : AssumptionTable)
    (subjectOf : String → Option String) (claims : List Claim) (spec : String) :
    unmetRequirementsWithAbout assume subjectOf claims spec =
      (parseAllowingProfile spec).map fun p =>
        (p.filter fun r => !requirementMetAbout assume subjectOf claims r).map
          (unmetMessageWithAbout assume subjectOf claims) := by
  unfold unmetRequirementsWithAbout
  cases hp : parseAllowingProfile spec with
  | error e => rfl
  | ok p =>
    simp only [bind, Except.bind, pure, Except.pure, Except.map, unmetProfileOver]
    exact congrArg Except.ok (List.map_congr_left fun r hr =>
      unmetMessageOver_none assume subjectOf claims
        (parseAllowingProfile_domain hp r (List.mem_filter.1 hr).1))

/-- `unmetRequirementsWithAbout` reports nothing exactly when the claims meet every requirement
of the parsed profile (`requirementMetAbout`). -/
theorem unmetRequirementsWithAbout_eq_nil_iff_met {assume : AssumptionTable}
    {subjectOf : String → Option String} {claims : List Claim}
    {spec : String} {p : Evident.Verification.Assurance.AllowingProfile}
    (hp : parseAllowingProfile spec = .ok p) :
    unmetRequirementsWithAbout assume subjectOf claims spec = .ok [] ↔
      ∀ r ∈ p, requirementMetAbout assume subjectOf claims r = true := by
  simp [unmetRequirementsWithAbout, unmetProfileOver, requirementMetAbout, hp, bind,
    Except.bind, pure, Except.pure, List.filter_eq_nil_iff]

/-- `unmetRequirementsWithAbout` reports nothing exactly when, for every requirement of the
parsed profile, the table of assumptions has an entry other than `none` for every claim that
the requirement reads, and the claims of the assurance model that the manifest claims have
under the two tables (`Claim.toStdWithAbout`) satisfy it under its own allowed assumptions. -/
theorem unmetRequirementsWithAbout_eq_nil_iff {assume : AssumptionTable}
    {subjectOf : String → Option String} {claims : List Claim}
    {spec : String} {p : Evident.Verification.Assurance.AllowingProfile}
    (hp : parseAllowingProfile spec = .ok p) :
    unmetRequirementsWithAbout assume subjectOf claims spec = .ok [] ↔
      ∀ r ∈ p, (∀ c ∈ claims, c.id = r.claim → subjectOf c.id = r.subject →
          (assume c.id).isSome = true) ∧
        r.toRequirement.SatisfiedAllowing r.allowed
          (claims.filterMap (Claim.toStdWithAbout assume subjectOf)) := by
  rw [unmetRequirementsWithAbout_eq_nil_iff_met hp]
  exact forall_congr' fun r => imp_congr_right fun _ => requirementMetAbout_iff

/-- Security, no strengthening by loss or by naming more: weakening the table of assumptions
never turns "unmet" into "met", whatever the subjects. If the check reports nothing with a
table `assume'` that weakens `assume` (`AssumptionTable.Weakens`: entries forgotten, or with
more assumptions named), it reports nothing with `assume`. -/
theorem unmetRequirementsWithAbout_of_weakens {assume' assume : AssumptionTable}
    {subjectOf : String → Option String} {claims : List Claim} {spec : String}
    (hw : AssumptionTable.Weakens assume' assume)
    (h : unmetRequirementsWithAbout assume' subjectOf claims spec = .ok []) :
    unmetRequirementsWithAbout assume subjectOf claims spec = .ok [] := by
  cases hp : parseAllowingProfile spec with
  | error e => simp [unmetRequirementsWithAbout, hp, bind, Except.bind] at h
  | ok p =>
    rw [unmetRequirementsWithAbout_eq_nil_iff_met hp] at h ⊢
    exact fun r hr => requirementMetAbout_of_weakens hw (h r hr)

/-- Security, no strengthening by loss: forgetting entries of the table of assumptions never
turns "unmet" into "met", whatever the subjects. -/
theorem unmetRequirementsWithAbout_of_forgets {assume' assume : AssumptionTable}
    {subjectOf : String → Option String} {claims : List Claim} {spec : String}
    (hf : AssumptionTable.Forgets assume' assume)
    (h : unmetRequirementsWithAbout assume' subjectOf claims spec = .ok []) :
    unmetRequirementsWithAbout assume subjectOf claims spec = .ok [] :=
  unmetRequirementsWithAbout_of_weakens hf.weakens h

/-- Security, unknown is refused, also for a requirement about a subject: when the table of
assumptions has no entry (`none`) for a claim that a requirement reads (with its id and its
subject), the check reports that requirement, whatever it allows and whatever the status of the
claim. A subject does not stand for "no assumption". -/
theorem unmetRequirementsWithAbout_ne_nil_of_unknown {assume : AssumptionTable}
    {subjectOf : String → Option String} {claims : List Claim} {spec : String}
    {p : Evident.Verification.Assurance.AllowingProfile}
    {r : Evident.Verification.Assurance.AllowingRequirement} {c : Claim}
    (hp : parseAllowingProfile spec = .ok p) (hr : r ∈ p) (hc : c ∈ claims)
    (hid : c.id = r.claim) (hsb : subjectOf c.id = r.subject) (hn : assume c.id = none) :
    unmetRequirementsWithAbout assume subjectOf claims spec ≠ .ok [] := fun h => by
  obtain ⟨as, hA, _⟩ :=
    ((requirementMetAbout_iff_claims (parseAllowingProfile_domain hp r hr)).1
      ((unmetRequirementsWithAbout_eq_nil_iff_met hp).1 h r hr)).2 c hc hid hsb
  rw [hn] at hA
  cases hA

/-- Security, subjects are matched exactly whatever the table of assumptions and whatever is
allowed: when the table of subjects gives every claim with the id of a requirement a subject
other than the one the requirement names (or a subject when it names none, or none when it
names one), the check reports that requirement. -/
theorem unmetRequirementsWithAbout_ne_nil_of_subject_ne {assume : AssumptionTable}
    {subjectOf : String → Option String} {claims : List Claim} {spec : String}
    {p : Evident.Verification.Assurance.AllowingProfile}
    {r : Evident.Verification.Assurance.AllowingRequirement}
    (hp : parseAllowingProfile spec = .ok p) (hr : r ∈ p)
    (hne : ∀ c ∈ claims, c.id = r.claim → subjectOf c.id ≠ r.subject) :
    unmetRequirementsWithAbout assume subjectOf claims spec ≠ .ok [] := fun h => by
  obtain ⟨⟨c, hc, hid, hsb⟩, _⟩ :=
    (requirementMetAbout_iff_claims (parseAllowingProfile_domain hp r hr)).1
      ((unmetRequirementsWithAbout_eq_nil_iff_met hp).1 h r hr)
  exact hne c hc hid hsb

/-- Allowing assumptions does not lower the level: when the check reports nothing, every claim
that a requirement reads reaches the required status, whatever the requirement allows. -/
theorem unmetRequirementsWithAbout_level_reached {assume : AssumptionTable}
    {subjectOf : String → Option String} {claims : List Claim}
    {spec : String} {p : Evident.Verification.Assurance.AllowingProfile}
    (hp : parseAllowingProfile spec = .ok p)
    (h : unmetRequirementsWithAbout assume subjectOf claims spec = .ok []) :
    ∀ r ∈ p, ∀ c ∈ claims, c.id = r.claim → subjectOf c.id = r.subject →
      r.required ≤ c.status := by
  intro r hr c hc hid hsb
  obtain ⟨_, _, hle, _⟩ :=
    ((requirementMetAbout_iff_claims (parseAllowingProfile_domain hp r hr)).1
      ((unmetRequirementsWithAbout_eq_nil_iff_met hp).1 h r hr)).2 c hc hid hsb
  exact hle

/-- Security, no acceptance of an assumption that a requirement does not name, for each
requirement and also about a subject: when the check reports nothing, a requirement of the
profile that allows no assumption is met only by claims that the table states to rest on none
(`some []`), whatever the other requirements of the profile allow. -/
theorem unmetRequirementsWithAbout_no_assumptions_of_allowed_nil {assume : AssumptionTable}
    {subjectOf : String → Option String} {claims : List Claim} {spec : String}
    {p : Evident.Verification.Assurance.AllowingProfile}
    (hp : parseAllowingProfile spec = .ok p)
    (h : unmetRequirementsWithAbout assume subjectOf claims spec = .ok []) :
    ∀ r ∈ p, r.allowed = [] → ∀ c ∈ claims, c.id = r.claim →
      subjectOf c.id = r.subject → assume c.id = some [] := by
  intro r hr hnil c hc hid hsb
  obtain ⟨as, hA, _, hall⟩ :=
    ((requirementMetAbout_iff_claims (parseAllowingProfile_domain hp r hr)).1
      ((unmetRequirementsWithAbout_eq_nil_iff_met hp).1 h r hr)).2 c hc hid hsb
  rw [hA]
  refine congrArg some (List.eq_nil_iff_forall_not_mem.2 fun a ha => ?_)
  have hmem := hall a (List.mem_append_right _ ha)
  rw [hnil] at hmem
  cases hmem

/-- Security: a requirement that names no subject is not met by claims about a subject,
whatever the table of assumptions and whatever it allows. When nothing is reported, every item
of `spec` with no `@` parses into a requirement whose id is the id of a claim to which the
table gives no subject; so when the table gives a subject to every claim with the id of such an
item, the item is reported as unmet, whatever the status of those claims. -/
theorem unmetRequirementsWithAbout_no_subject {assume : AssumptionTable}
    {subjectOf : String → Option String} {claims : List Claim} {spec item : String}
    (h : unmetRequirementsWithAbout assume subjectOf claims spec = .ok [])
    (hi : item ∈ spec.splitOn ",") (hat : item.contains '@' = false) :
    ∃ r, parseAllowingRequirement item = .ok r ∧
      ∃ c ∈ claims, c.id = r.claim ∧ subjectOf c.id = none := by
  cases hp : parseAllowingProfile spec with
  | error e => simp [unmetRequirementsWithAbout, hp, bind, Except.bind] at h
  | ok p =>
    obtain ⟨r, hr, hparse⟩ := parseAllowingProfile_mem hp hi
    obtain ⟨⟨c, hc, hid, hsb⟩, _⟩ :=
      (requirementMetAbout_iff_claims (parseAllowingProfile_domain hp r hr)).1
        ((unmetRequirementsWithAbout_eq_nil_iff_met hp).1 h r hr)
    exact ⟨r, hparse, c, hc, hid,
      hsb.trans (parseAllowingRequirement_subject_of_no_at hat hparse)⟩

/-- The requirements in `spec` that `claims`, with the assumptions of the table `assume`, do not
meet, one message each, in the order of `spec`: `unmetRequirementsWithAbout` with the table
that maps every id to no subject. A requirement about a subject is then reported as unmet. -/
def unmetRequirementsWith (assume : AssumptionTable) (claims : List Claim)
    (spec : String) : Except String (List String) :=
  unmetRequirementsWithAbout assume (fun _ => none) claims spec

/-- `unmetRequirementsWith` reports nothing exactly when the claims meet every requirement of
the parsed profile (`requirementMet`). -/
theorem unmetRequirementsWith_eq_nil_iff_met {assume : AssumptionTable} {claims : List Claim}
    {spec : String} {p : Evident.Verification.Assurance.AllowingProfile}
    (hp : parseAllowingProfile spec = .ok p) :
    unmetRequirementsWith assume claims spec = .ok [] ↔
      ∀ r ∈ p, requirementMet assume claims r = true :=
  unmetRequirementsWithAbout_eq_nil_iff_met hp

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
    unmetRequirementsWith assume claims spec = .ok [] :=
  unmetRequirementsWithAbout_of_weakens hw h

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
  have hm := (unmetRequirementsWith_eq_nil_iff_met hp).1 h r hr
  obtain ⟨as, hA, _⟩ :=
    ((requirementMet_iff_claims (requirementMet_subject hm)
      (requirementMetAbout_domain hm)).1 hm).2 c hc hid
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
  have hm := (unmetRequirementsWith_eq_nil_iff_met hp).1 h r hr
  obtain ⟨_, _, hle, _⟩ :=
    ((requirementMet_iff_claims (requirementMet_subject hm)
      (requirementMetAbout_domain hm)).1 hm).2 c hc hid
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
  have hm := (unmetRequirementsWith_eq_nil_iff_met hp).1 h r hr
  obtain ⟨as, hA, _, hall⟩ :=
    ((requirementMet_iff_claims (requirementMet_subject hm)
      (requirementMetAbout_domain hm)).1 hm).2 c hc hid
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

/-- The requirements in `spec` that `claims`, about the subjects of the table `subjectOf`, do
not meet, one message each, in the order of `spec`, for manifest claims without a table of
assumptions: `unmetRequirementsWithAbout` with the table that answers `some []` for every id.
As for `unmetRequirements`, reading every manifest claim as naming no assumption is a reading
by design, and nothing establishes it: a generator whose claims rest on assumptions uses the
form with a table, `unmetRequirementsWithAbout`. For the requirements written without `/`, the
verdict is that of `Evident.Verification.Assurance.check` (`unmetRequirementsAbout_eq_nil_iff`). -/
def unmetRequirementsAbout (subjectOf : String → Option String) (claims : List Claim)
    (spec : String) : Except String (List String) :=
  unmetRequirementsWithAbout (fun _ => some []) subjectOf claims spec

/-- Without a table of subjects, `unmetRequirementsAbout` is `unmetRequirements`. -/
theorem unmetRequirementsAbout_none (claims : List Claim) (spec : String) :
    unmetRequirementsAbout (fun _ => none) claims spec = unmetRequirements claims spec := rfl

/-- `unmetRequirementsAbout` reports nothing exactly when every requirement of the parsed
profile is satisfied in the assurance model. -/
theorem unmetRequirementsAbout_eq_nil_iff {subjectOf : String → Option String}
    {claims : List Claim} {spec : String} {p : Evident.Verification.Assurance.Profile}
    (hp : parseProfile spec = .ok p) :
    unmetRequirementsAbout subjectOf claims spec = .ok [] ↔
      ∀ r ∈ p, r.Satisfied (claims.map (Claim.toStdAbout subjectOf)) := by
  have hmap : claims.filterMap (Claim.toStdWithAbout (fun _ => some []) subjectOf) =
      claims.map (Claim.toStdAbout subjectOf) := by
    induction claims with
    | nil => rfl
    | cons c cs ih => simp [Claim.toStdWithAbout_nil, ih]
  rw [unmetRequirementsAbout,
    unmetRequirementsWithAbout_eq_nil_iff (parseAllowingProfile_of_parseProfile hp).1, hmap]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    Option.isSome_some, implies_true, true_and]
  exact forall_congr' fun _ => imp_congr_right fun _ =>
    Evident.Verification.Assurance.Requirement.satisfied_iff_satisfiedAllowing_nil.symm

/-- `unmetRequirements` reports nothing exactly when every requirement of the parsed
profile is satisfied in the assurance model. -/
theorem unmetRequirements_eq_nil_iff {claims : List Claim} {spec : String}
    {p : Evident.Verification.Assurance.Profile} (hp : parseProfile spec = .ok p) :
    unmetRequirements claims spec = .ok [] ↔
      ∀ r ∈ p, r.Satisfied (claims.map Claim.toStd) :=
  unmetRequirementsAbout_eq_nil_iff (subjectOf := fun _ => none) hp

/-- Security: a requirement that names no subject is not met by claims about a subject
(`unmetRequirementsWithAbout_no_subject` for the table that states no assumption). -/
theorem unmetRequirementsAbout_no_subject {subjectOf : String → Option String}
    {claims : List Claim} {spec item : String}
    (h : unmetRequirementsAbout subjectOf claims spec = .ok [])
    (hi : item ∈ spec.splitOn ",") (hat : item.contains '@' = false) :
    ∃ r, parseAllowingRequirement item = .ok r ∧
      ∃ c ∈ claims, c.id = r.claim ∧ subjectOf c.id = none :=
  unmetRequirementsWithAbout_no_subject h hi hat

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

/-- The `check` command of a generator whose claims have the assumptions of the table `assume`
and are about the subjects of the table `subjectOf`: prints `requirements met` and returns 0,
or prints every unmet requirement to standard error and returns 1 (`checkOutput`). A malformed
`spec` is thrown as an error. The other `check` commands are cases of this one. -/
def runCheckWithAbout (assume : AssumptionTable) (subjectOf : String → Option String)
    (claims : List Claim) (spec : String) : IO UInt32 :=
  IO.ofExcept (unmetRequirementsWithAbout assume subjectOf claims spec) >>= printCheckOutput

/-- `runCheckWithAbout` reports the messages of `unmetRequirementsWithAbout` for the same
tables, claims and requirements, and nothing else. -/
theorem runCheckWithAbout_eq (assume : AssumptionTable) (subjectOf : String → Option String)
    (claims : List Claim) (spec : String) :
    runCheckWithAbout assume subjectOf claims spec =
      (IO.ofExcept (unmetRequirementsWithAbout assume subjectOf claims spec) >>=
        printCheckOutput) := rfl

/-- The `check` command of a generator whose claims have the assumptions of the table `assume`
and no subject: `runCheckWithAbout` with the table that maps every id to no subject. -/
def runCheckWith (assume : AssumptionTable) (claims : List Claim) (spec : String) :
    IO UInt32 :=
  runCheckWithAbout assume (fun _ => none) claims spec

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

/-- The `check` command of a generator whose claims are about the subjects of the table
`subjectOf`, without a table of assumptions: `runCheckWithAbout` with the table that answers
`some []` for every id (`unmetRequirementsAbout`; a reading by design, as there). -/
def runCheckAbout (subjectOf : String → Option String) (claims : List Claim) (spec : String) :
    IO UInt32 :=
  runCheckWithAbout (fun _ => some []) subjectOf claims spec

/-- `runCheckAbout` reports the messages of `unmetRequirementsAbout` for the same table, claims
and requirements, and nothing else. -/
theorem runCheckAbout_eq (subjectOf : String → Option String) (claims : List Claim)
    (spec : String) :
    runCheckAbout subjectOf claims spec =
      (IO.ofExcept (unmetRequirementsAbout subjectOf claims spec) >>= printCheckOutput) := rfl

/-- Without a table of subjects, `runCheckAbout` is `runCheck`. -/
theorem runCheckAbout_none (claims : List Claim) (spec : String) :
    runCheckAbout (fun _ => none) claims spec = runCheck claims spec := rfl

/-- A name that a line of a printed assumption table can hold: not empty, and without `+`
(which separates the names), a tab (which separates the fields) and a line break. -/
def AssumptionTable.plainName (s : String) : Bool :=
  s != "" && s.toList.all fun c => c != '+' && c != '\t' && c != '\n' && c != '\r'

/-- The names of an entry, separated by `+`. -/
def AssumptionTable.joinNames : List String → String
  | [] => ""
  | [a] => a
  | a :: b :: r => a ++ "+" ++ joinNames (b :: r)

/-- An entry of an assumption table as text: `unknown` for `none`, `none` for `some []`, and
`names<TAB>a+b` for `some ["a", "b"]`, in the order of the list. -/
def AssumptionTable.entryText : Option (List String) → String
  | none => "unknown"
  | some [] => "none"
  | some (a :: as) => "names\t" ++ joinNames (a :: as)

/-- The line of a printed assumption table for the claim id `id` with the entry `entry`:
`<id><TAB><entry text>` and a line break. An error for an id that is empty or has a tab or a
line break, and for an entry with a name that is not `AssumptionTable.plainName`: such a line
could be read in two ways. -/
def AssumptionTable.line (id : String) (entry : Option (List String)) : Except String String :=
  if id == "" || id.toList.any (fun c => c == '\t' || c == '\n' || c == '\r') then
    .error s!"assumption table: the claim id {id.quote} is empty or has a tab or a line break"
  else if (entry.getD []).all plainName then .ok (id ++ "\t" ++ entryText entry ++ "\n")
  else .error s!"assumption table: an assumption of {id} is empty or has a +, a tab or a line break"

/-- The assumption table `assume` printed for the ids of `claims`, one line per id
(`AssumptionTable.line`), in the order of `claims`; an id that occurs more than once is printed
once, at its first occurrence. This is the format that `scripts/claims-pin.py verify --table`
reads, so that a unit can pin the entries of its table in a committed file. Without it a table
is a function that nothing prints: an entry rewritten from "not known" to "no assumption"
changes no file that a check compares. The line of an id determines its entry
(`AssumptionTable.line_injective`). Only the entries for the ids of `claims` are printed;
nothing is said about the answer of the table for another id. The script rejects more lines
than this function refuses: an id or a name that is `-`, and a name that occurs twice in one
entry, are printed as they are, and the script rejects such a line. The script compares the
names of an entry as a set: it sorts them before it writes them to the pin, so the order in
which an entry lists its names is not compared. -/
def assumptionTableLines (assume : AssumptionTable) (claims : List Claim) : Except String String :=
  String.join <$> (claims.map (·.id)).eraseDups.mapM fun id => AssumptionTable.line id (assume id)

private theorem sep_unique {c : Char} : ∀ {a a' r r' : List Char}, c ∉ a → c ∉ a' →
    a ++ c :: r = a' ++ c :: r' → a = a' ∧ r = r'
  | [], [], _, _, _, _, h => by simpa using h
  | [], x :: a', _, _, _, h', h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) h'
  | x :: a, [], _, _, h', _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) h'
  | x :: a, y :: a', _, _, ha, ha', h => by
    simp only [List.cons_append, List.cons.injEq] at h
    have := sep_unique (fun m => ha (List.mem_cons_of_mem _ m))
      (fun m => ha' (List.mem_cons_of_mem _ m)) h.2
    exact ⟨by rw [h.1, this.1], this.2⟩

private theorem plainName_ne {s : String} (h : AssumptionTable.plainName s = true) :
    s.toList ≠ [] ∧ '+' ∉ s.toList := by
  simp only [AssumptionTable.plainName, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at h
  exact ⟨fun e => h.1 (String.toList_eq_nil_iff.mp e), fun m => (h.2 _ m).1.1.1 rfl⟩

/-- Two lists of plain names with the same joined text are the same list. -/
theorem AssumptionTable.joinNames_injective : ∀ {l l' : List String},
    l.all plainName = true → l'.all plainName = true → joinNames l = joinNames l' → l = l'
  | [], [], _, _, _ => rfl
  | [], [a], _, h', h => by
    simp only [List.all_cons, List.all_nil, Bool.and_true] at h'
    exact absurd (String.toList_eq_nil_iff.mpr h.symm) (plainName_ne h').1
  | [a], [], h', _, h => by
    simp only [List.all_cons, List.all_nil, Bool.and_true] at h'
    exact absurd (String.toList_eq_nil_iff.mpr h) (plainName_ne h').1
  | [], a :: b :: r, _, _, h | a :: b :: r, [], _, _, h => by
    have := congrArg String.toList h
    simp [joinNames] at this
  | [a], [a'], _, _, h => by simpa [joinNames] using h
  | [a], a' :: b :: r, h1, _, h => by
    simp only [List.all_cons, List.all_nil, Bool.and_true] at h1
    have := congrArg String.toList h
    simp only [joinNames, String.toList_append] at this
    exact absurd (this ▸ by simp) (plainName_ne h1).2
  | a' :: b :: r, [a], _, h1, h => by
    simp only [List.all_cons, List.all_nil, Bool.and_true] at h1
    have := congrArg String.toList h
    simp only [joinNames, String.toList_append] at this
    exact absurd (this ▸ by simp) (plainName_ne h1).2
  | a :: b :: r, a' :: b' :: r', h1, h1', h => by
    rw [List.all_cons, Bool.and_eq_true] at h1 h1'
    have := congrArg String.toList h
    simp only [joinNames, String.toList_append, List.append_assoc] at this
    have := sep_unique (plainName_ne h1.1).2 (plainName_ne h1'.1).2 this
    rw [String.toList_inj.mp this.1, joinNames_injective h1.2 h1'.2 (String.toList_inj.mp this.2)]

/-- The line that is printed for an id determines the entry: two entries with the same line
for the same id are equal, as lists (the order of the names included). So no two different
entries of a table print the same line. -/
theorem AssumptionTable.line_injective {id l : String} {e e' : Option (List String)}
    (h : line id e = .ok l) (h' : line id e' = .ok l) : e = e' := by
  unfold line at h h'
  split at h
  · cases h
  split at h'
  · cases h'
  split at h
  case isFalse => cases h
  split at h'
  case isFalse => cases h'
  rename_i p p'
  cases h
  have h' := Except.ok.inj h'
  rw [String.append_left_inj, String.append_right_inj] at h'
  have t := congrArg String.toList h'
  match e, e' with
  | none, none => rfl
  | some [], some [] => rfl
  | none, some [] | some [], none => simp [entryText] at h'
  | none, some (_ :: _) | some (_ :: _), none | some [], some (_ :: _) | some (_ :: _), some [] =>
    simp [entryText] at t
  | some (a :: as), some (b :: bs) =>
    simp only [entryText, String.append_right_inj] at h'
    exact congrArg some (joinNames_injective p p' h'.symm)

/-- A claim id or a subject that a printed subject table, range table or line of requirements
can hold: not empty, not `-` (which stands for none), and without a tab or a line break. This is
what `scripts/claims-pin.py` accepts, so that the printers refuse every value it rejects. -/
def SubjectTable.plain (s : String) : Bool :=
  s != "" && s != "-" && s.toList.all fun c => c != '\t' && c != '\n' && c != '\r'

/-- An entry of a subject table as text: `none` for `none`, and `subject<TAB>s` for `some s`. -/
def SubjectTable.entryText : Option String → String
  | none => "none"
  | some s => "subject\t" ++ s

/-- The line of a printed subject table for the claim id `id` with the subject `subject`:
`<id><TAB><entry text>` and a line break. An error for an id or a subject that is not
`SubjectTable.plain`. -/
def SubjectTable.line (id : String) (subject : Option String) : Except String String :=
  if !plain id then
    .error s!"subject table: the claim id {id.quote} is empty, - or has a tab or a line break"
  else if (subject.map plain).getD true then .ok (id ++ "\t" ++ entryText subject ++ "\n")
  else .error s!"subject table: the subject of {id} is empty, - or has a tab or a line break"

/-- The subject table `subjectOf` (the table that `runCheckWithAbout`, `requirementMetOver` and
`unmetProfileOver` read) printed for the ids of `claims`, one line per id
(`SubjectTable.line`), in the order of `claims`, an id that occurs more than once printed once.
This is the format that `scripts/claims-pin.py verify --subjects` reads, so that a unit can pin
the subjects that its check reads: the manifest has no field for them, and without this a
subject changed in the table changes no file that a check compares. The line of an id
determines its entry (`SubjectTable.line_injective`). As for `assumptionTableLines`, only the
ids of `claims` are printed; unlike `assumptionTableLines`, this function refuses every id and
subject that the script rejects. -/
def subjectTableLines (subjectOf : String → Option String) (claims : List Claim) :
    Except String String :=
  String.join <$> (claims.map (·.id)).eraseDups.mapM fun id => SubjectTable.line id (subjectOf id)

/-- The line that is printed for an id determines the subject. -/
theorem SubjectTable.line_injective {id l : String} {s s' : Option String}
    (h : line id s = .ok l) (h' : line id s' = .ok l) : s = s' := by
  unfold line at h h'
  split at h
  · cases h
  split at h'
  · cases h'
  split at h
  case isFalse => cases h
  split at h'
  case isFalse => cases h'
  cases h
  have h' := Except.ok.inj h'
  rw [String.append_left_inj, String.append_right_inj] at h'
  match s, s' with
  | none, none => rfl
  | some a, some b =>
    simp only [entryText, String.append_right_inj] at h'
    exact congrArg some h'.symm
  | none, some _ | some _, none =>
    have t := congrArg String.toList h'
    simp [entryText] at t

/-- A variable name that the JSON text of a range holds without an escape: not empty, not `-`
(which `scripts/claims-pin.py` rejects), and without `"`, `\` and a control character (below
U+0020), which JSON would escape. -/
def DomainTable.plainVar (s : String) : Bool :=
  s != "" && s != "-" && s.toList.all fun c => c != '"' && c != '\\' && decide (0x20 ≤ c.toNat)

/-- One constraint of a range as JSON, `{"hi":<hi>,"lo":<lo>,"var":"<name>"}`: the keys sorted,
no space, the integers in decimal. For a name that is `DomainTable.plainVar` this is the
canonical JSON that `scripts/claims-pin.py` writes for the same object. -/
def DomainTable.constraintJson (p : String × Evident.Verification.Assurance.Interval) : String :=
  "{\"hi\":" ++ toString p.2.hi ++ ",\"lo\":" ++ toString p.2.lo ++ ",\"var\":\"" ++ p.1 ++ "\"}"

/-- The constraints as JSON, separated by `,`. -/
def DomainTable.joinJson : List (String × Evident.Verification.Assurance.Interval) → String
  | [] => ""
  | [a] => constraintJson a
  | a :: b :: r => constraintJson a ++ "," ++ joinJson (b :: r)

/-- A range as a JSON array of its constraints, in their order: `[]` for the range of every
input. -/
def DomainTable.json (d : Evident.Verification.Assurance.Domain) : String :=
  "[" ++ joinJson d.constraints ++ "]"

/-- An entry of a range table as text: `none` for `none`, and `range<TAB><json>` for a range. -/
def DomainTable.entryText : Option Evident.Verification.Assurance.Domain → String
  | none => "none"
  | some d => "range\t" ++ json d

/-- The line of a printed range table for the claim id `id` with the range `domain`:
`<id><TAB><entry text>` and a line break. An error for an id that is not `SubjectTable.plain`,
and for a range with a variable that is not `DomainTable.plainVar`. -/
def DomainTable.line (id : String) (domain : Option Evident.Verification.Assurance.Domain) :
    Except String String :=
  if !SubjectTable.plain id then
    .error s!"range table: the claim id {id.quote} is empty, - or has a tab or a line break"
  else if (domain.map fun d => d.constraints.all (plainVar ·.1)).getD true then
    .ok (id ++ "\t" ++ entryText domain ++ "\n")
  else .error s!"range table: a variable of the range of {id} is empty or has a \", a \\ or a control character"

/-- The range table `domainOf` (`DomainTable`, which `requirementMetOver` and
`unmetProfileOver` read) printed for the ids of `claims`, one line per id (`DomainTable.line`),
in the order of `claims`, an id that occurs more than once printed once. This is the format
that `scripts/claims-pin.py verify --domains` reads. The line of an id determines its range,
the order of its constraints included (`DomainTable.line_injective`); two ranges that hold for
the same inputs but list their constraints differently print different lines. Only the ids of
`claims` are printed. -/
def domainTableLines (domainOf : DomainTable) (claims : List Claim) : Except String String :=
  String.join <$> (claims.map (·.id)).eraseDups.mapM fun id => DomainTable.line id (domainOf id)

private theorem int_chars (i : Int) : ∀ c ∈ (toString i).toList, c = '-' ∨ c.isDigit = true := by
  intro c hc
  change c ∈ i.repr.toList at hc
  cases i with
  | ofNat m =>
    simp only [Int.repr, Nat.toList_repr] at hc
    exact .inr (Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc)
  | negSucc m =>
    simp only [Int.repr, String.toList_append, Nat.toList_repr, List.mem_append] at hc
    rcases hc with hc | hc
    · left; simpa using hc
    · exact .inr (Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc)

private theorem nat_repr_injective {m n : Nat} (h : Nat.repr m = Nat.repr n) : m = n := by
  have := congrArg String.toList h
  rw [Nat.toList_repr, Nat.toList_repr] at this
  have := congrArg (fun l => Nat.ofDigitChars 10 l 0) this
  simpa using this

/-- The decimal text of an integer determines it. -/
private theorem int_toString_injective {i j : Int} (h : toString i = toString j) : i = j := by
  change i.repr = j.repr at h
  have hd : ∀ m : Nat, ∀ t, (Nat.repr m).toList ≠ '-' :: t := by
    intro m t e
    have : '-' ∈ (Nat.repr m).toList := by rw [e]; exact List.mem_cons_self
    rw [Nat.toList_repr] at this
    have := Nat.isDigit_of_mem_toDigits (by decide) (by decide) this
    exact absurd this (by decide)
  cases i <;> cases j <;> simp only [Int.repr] at h
  · rw [nat_repr_injective h]
  · have := congrArg String.toList h
    simp only [String.toList_append] at this
    exact absurd this (hd _ _)
  · have := congrArg String.toList h
    simp only [String.toList_append] at this
    exact absurd this.symm (hd _ _)
  · rw [String.append_right_inj] at h
    have := nat_repr_injective h
    simp only [Nat.succ.injEq] at this
    rw [this]

private theorem no_comma (i : Int) : ',' ∉ (toString i).toList := fun h => by
  rcases int_chars i _ h with e | e <;> revert e <;> decide

private theorem plainVar_no_quote {s : String} (h : DomainTable.plainVar s = true) :
    '"' ∉ s.toList := fun m => by
  simp only [DomainTable.plainVar, Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 _ m
  simp at this

/-- The JSON text of a constraint, followed by anything, determines the constraint and what
follows. -/
private theorem constraintJson_append {p p' : String × Evident.Verification.Assurance.Interval}
    {r r' : List Char} (hp : DomainTable.plainVar p.1 = true)
    (hp' : DomainTable.plainVar p'.1 = true)
    (h : (DomainTable.constraintJson p).toList ++ r =
      (DomainTable.constraintJson p').toList ++ r') : p = p' ∧ r = r' := by
  obtain ⟨v, ⟨lo, hi⟩⟩ := p
  obtain ⟨v', ⟨lo', hi'⟩⟩ := p'
  simp only [DomainTable.constraintJson, String.toList_append, List.append_assoc] at h
  simp only [show ("{\"hi\":" : String).toList = ['{', '"', 'h', 'i', '"', ':'] by decide,
    show (",\"lo\":" : String).toList = [',', '"', 'l', 'o', '"', ':'] by decide,
    show (",\"var\":\"" : String).toList = [',', '"', 'v', 'a', 'r', '"', ':', '"'] by decide,
    show ("\"}" : String).toList = ['"', '}'] by decide,
    List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
  obtain ⟨e1, h⟩ := sep_unique (no_comma _) (no_comma _) h
  simp only [List.cons.injEq, true_and] at h
  obtain ⟨e2, h⟩ := sep_unique (no_comma _) (no_comma _) h
  simp only [List.cons.injEq, true_and] at h
  obtain ⟨e3, h⟩ := sep_unique (plainVar_no_quote hp) (plainVar_no_quote hp') h
  simp only [List.cons.injEq, true_and] at h
  refine ⟨?_, h⟩
  have ev : v = v' := String.toList_inj.mp e3
  rw [ev, int_toString_injective (String.toList_inj.mp e1),
    int_toString_injective (String.toList_inj.mp e2)]

private theorem joinJson_head (a : String × Evident.Verification.Assurance.Interval)
    (l : List (String × Evident.Verification.Assurance.Interval)) :
    ∃ t, (DomainTable.joinJson (a :: l)).toList = '{' :: t := by
  have : ∃ t, (DomainTable.constraintJson a).toList = '{' :: t := by
    simp only [DomainTable.constraintJson, String.toList_append, List.append_assoc,
      show ("{\"hi\":" : String).toList = ['{', '"', 'h', 'i', '"', ':'] by decide,
      List.cons_append]
    exact ⟨_, rfl⟩
  obtain ⟨t, ht⟩ := this
  cases l with
  | nil => exact ⟨t, ht⟩
  | cons b r =>
    simp only [DomainTable.joinJson, String.toList_append, ht, List.cons_append]
    exact ⟨_, rfl⟩

/-- Two lists of constraints whose variables are `DomainTable.plainVar` and whose JSON texts,
each followed by `]`, are equal, are the same list. -/
theorem DomainTable.joinJson_injective :
    ∀ {l l' : List (String × Evident.Verification.Assurance.Interval)},
    l.all (plainVar ·.1) = true → l'.all (plainVar ·.1) = true →
    (joinJson l).toList ++ [']'] = (joinJson l').toList ++ [']'] → l = l'
  | [], [], _, _, _ => rfl
  | [], a :: l, _, _, h | a :: l, [], _, _, h => by
    obtain ⟨t, ht⟩ := joinJson_head a l
    simp [joinJson, ht] at h
  | [a], [a'], h1, h1', h => by
    simp only [List.all_cons, List.all_nil, Bool.and_true] at h1 h1'
    simp only [joinJson] at h
    rw [(constraintJson_append h1 h1' h).1]
  | [a], a' :: b' :: r', h1, h1', h => by
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h1 h1'
    simp only [joinJson, String.toList_append, List.append_assoc] at h
    have := (constraintJson_append h1 h1'.1 h).2
    simp at this
  | a' :: b' :: r', [a], h1', h1, h => by
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h1 h1'
    simp only [joinJson, String.toList_append, List.append_assoc] at h
    have := (constraintJson_append h1'.1 h1 h).2
    simp at this
  | a :: b :: r, a' :: b' :: r', h1, h1', h => by
    rw [List.all_cons, Bool.and_eq_true] at h1 h1'
    simp only [joinJson, String.toList_append, List.append_assoc] at h
    obtain ⟨e, h⟩ := constraintJson_append h1.1 h1'.1 h
    simp only [show ("," : String).toList = [','] by decide, List.cons_append, List.nil_append,
      List.cons.injEq, true_and] at h
    rw [e, joinJson_injective h1.2 h1'.2 h]

/-- The JSON text of a range whose variables are `DomainTable.plainVar` determines the range,
the order of its constraints included. -/
theorem DomainTable.json_injective {d d' : Evident.Verification.Assurance.Domain}
    (hd : d.constraints.all (plainVar ·.1) = true) (hd' : d'.constraints.all (plainVar ·.1) = true)
    (h : json d = json d') : d = d' := by
  have t := congrArg String.toList h
  simp only [json, String.toList_append,
    show ("[" : String).toList = ['['] by decide, show ("]" : String).toList = [']'] by decide,
    List.cons_append, List.nil_append, List.cons.injEq, true_and] at t
  cases d
  cases d'
  exact congrArg _ (joinJson_injective hd hd' t)

/-- The line that is printed for an id determines the range: two entries with the same line
for the same id are equal, the order of the constraints included. -/
theorem DomainTable.line_injective {id l : String}
    {e e' : Option Evident.Verification.Assurance.Domain}
    (h : line id e = .ok l) (h' : line id e' = .ok l) : e = e' := by
  unfold line at h h'
  split at h
  · cases h
  split at h'
  · cases h'
  split at h
  case isFalse => cases h
  split at h'
  case isFalse => cases h'
  rename_i p p'
  cases h
  have h' := Except.ok.inj h'
  rw [String.append_left_inj, String.append_right_inj] at h'
  match e, e' with
  | none, none => rfl
  | some d, some d' =>
    simp only [entryText, String.append_right_inj] at h'
    simp only [Option.map_some, Option.getD_some] at p p'
    exact congrArg some (json_injective p' p h').symm
  | none, some _ | some _, none =>
    have t := congrArg String.toList h'
    simp [entryText] at t

/-- The subject of a requirement in its line: `-` for none. -/
def RequirementLine.subjectText : Option String → String
  | none => "-"
  | some s => s

/-- The range of a requirement in its line: `-` for none, `DomainTable.json` otherwise. -/
def RequirementLine.domainText : Option Evident.Verification.Assurance.Domain → String
  | none => "-"
  | some d => DomainTable.json d

/-- The assumptions a requirement allows in its line: `-` for none, the names joined by `+` in
their order otherwise. -/
def RequirementLine.allowedText : List String → String
  | [] => "-"
  | a :: l => AssumptionTable.joinNames (a :: l)

/-- A requirement's line without its line break. -/
def RequirementLine.body (r : Evident.Verification.Assurance.AllowingRequirement) : String :=
  "claim=" ++ r.claim ++ "\trequired=" ++ Status.text r.required ++ "\tsubject=" ++
    subjectText r.subject ++ "\tdomain=" ++ domainText r.domain ++ "\tallowed=" ++
    allowedText r.allowed

/-- The requirements that `requirementLine` prints: an id and a subject that are
`SubjectTable.plain`, a range whose variables are `DomainTable.plainVar`, and allowed names that
are `AssumptionTable.plainName`, not `-`, and each given once. This is what
`scripts/claims-pin.py` accepts. -/
def RequirementLine.wellFormed (r : Evident.Verification.Assurance.AllowingRequirement) : Bool :=
  SubjectTable.plain r.claim && (r.subject.map SubjectTable.plain).getD true &&
    (r.domain.map fun d => d.constraints.all (DomainTable.plainVar ·.1)).getD true &&
    r.allowed.all (fun a => AssumptionTable.plainName a && a != "-") && decide r.allowed.Nodup

/-- A requirement as one line, `claim=<id><TAB>required=<status><TAB>subject=<s><TAB>
domain=<json><TAB>allowed=<a>+<b>` and a line break (`RequirementLine.body`), with `-` for no
subject, no range (`DomainTable.json` otherwise) and no allowed assumption; the names allowed in
their order. This is the format that `scripts/claims-pin.py verify --requires` reads, so that a
unit can pin the requirements its check asks: which claim id, subject and range each one reads,
and what it allows. An error for a requirement that is not `RequirementLine.wellFormed`, which
is every requirement whose line the script rejects; the line of a requirement that is
determines it (`requirementLine_injective`). -/
def requirementLine (r : Evident.Verification.Assurance.AllowingRequirement) :
    Except String String :=
  if !SubjectTable.plain r.claim then
    .error s!"requirements: the claim id {r.claim.quote} is empty, - or has a tab or a line break"
  else if !(r.subject.map SubjectTable.plain).getD true then
    .error s!"requirements: the subject of a requirement on {r.claim} is empty, - or has a tab or a line break"
  else if !(r.domain.map fun d => d.constraints.all (DomainTable.plainVar ·.1)).getD true then
    .error s!"requirements: a variable of the range of a requirement on {r.claim} is empty, - or has a \", a \\ or a control character"
  else if !r.allowed.all (fun a => AssumptionTable.plainName a && a != "-") then
    .error s!"requirements: an assumption allowed by a requirement on {r.claim} is empty, - or has a +, a tab or a line break"
  else if !decide r.allowed.Nodup then
    .error s!"requirements: an assumption allowed by a requirement on {r.claim} is given twice"
  else .ok (RequirementLine.body r ++ "\n")

/-- The requirements of the profile `p`, one line each (`requirementLine`), in the order of `p`.
A unit prints the profile that its check runs (`parseAllowingProfile` of the same spec). An
error for the empty profile, whose text the script rejects, and for the first requirement that
`requirementLine` refuses. The text determines the profile (`requirementLines_injective`). -/
def requirementLines (p : Evident.Verification.Assurance.AllowingProfile) :
    Except String String :=
  if p.isEmpty then .error "requirements: the profile has no requirement"
  else String.join <$> p.mapM requirementLine

/-- A text without a tab and without a line break. -/
private def sepFree (s : String) : Bool := s.toList.all fun c => c != '\t' && c != '\n'

private theorem sepFree_append (a b : String) : sepFree (a ++ b) = (sepFree a && sepFree b) := by
  simp only [sepFree, String.toList_append, List.all_append]

private theorem not_mem_of_sepFree {s : String} (h : sepFree s = true) :
    '\t' ∉ s.toList ∧ '\n' ∉ s.toList := by
  simp only [sepFree, List.all_eq_true] at h
  exact ⟨fun m => by simpa using h _ m, fun m => by simpa using h _ m⟩

private theorem sepFree_plain {s : String} (h : SubjectTable.plain s = true) : sepFree s = true := by
  simp only [SubjectTable.plain, Bool.and_eq_true, List.all_eq_true] at h
  simp only [sepFree, List.all_eq_true]
  intro c hc
  have := h.2 c hc
  simp only [bne_iff_ne, ne_eq, Bool.and_eq_true] at this ⊢
  exact ⟨this.1.1, this.1.2⟩

private theorem sepFree_plainName {s : String} (h : AssumptionTable.plainName s = true) :
    sepFree s = true := by
  simp only [AssumptionTable.plainName, Bool.and_eq_true, List.all_eq_true] at h
  simp only [sepFree, List.all_eq_true]
  intro c hc
  have := h.2 c hc
  simp only [bne_iff_ne, ne_eq, Bool.and_eq_true] at this ⊢
  exact ⟨this.1.1.2, this.1.2⟩

private theorem sepFree_int (i : Int) : sepFree (toString i) = true := by
  simp only [sepFree, List.all_eq_true]
  intro c hc
  rcases int_chars i c hc with e | e
  · subst e; decide
  · simp only [bne_iff_ne, ne_eq, Bool.and_eq_true]
    exact ⟨fun h => by subst h; revert e; decide, fun h => by subst h; revert e; decide⟩

private theorem sepFree_plainVar {s : String} (h : DomainTable.plainVar s = true) :
    sepFree s = true := by
  simp only [DomainTable.plainVar, Bool.and_eq_true, List.all_eq_true] at h
  simp only [sepFree, List.all_eq_true]
  intro c hc
  have := (h.2 c hc).2
  simp only [bne_iff_ne, ne_eq, Bool.and_eq_true]
  exact ⟨fun e => by subst e; revert this; decide, fun e => by subst e; revert this; decide⟩

private theorem sepFree_joinJson :
    ∀ {l : List (String × Evident.Verification.Assurance.Interval)},
    l.all (DomainTable.plainVar ·.1) = true → sepFree (DomainTable.joinJson l) = true
  | [], _ => by decide
  | [a], h => by
    simp only [List.all_cons, List.all_nil, Bool.and_true] at h
    simp only [DomainTable.joinJson, DomainTable.constraintJson, sepFree_append, sepFree_int,
      sepFree_plainVar h]
    decide
  | a :: b :: r, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    simp only [DomainTable.joinJson, DomainTable.constraintJson, sepFree_append, sepFree_int,
      sepFree_plainVar h.1, sepFree_joinJson h.2]
    decide

private theorem sepFree_joinNames : ∀ {l : List String},
    l.all AssumptionTable.plainName = true → sepFree (AssumptionTable.joinNames l) = true
  | [], _ => by decide
  | [a], h => by
    simp only [List.all_cons, List.all_nil, Bool.and_true] at h
    exact sepFree_plainName h
  | a :: b :: r, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    simp only [AssumptionTable.joinNames, sepFree_append, sepFree_plainName h.1,
      sepFree_joinNames h.2]
    decide

private theorem status_text_injective {s s' : Status} (h : Status.text s = Status.text s') :
    s = s' := by
  cases s <;> cases s' <;> first | rfl | exact absurd h (by decide)

private theorem sepFree_status (s : Status) : sepFree (Status.text s) = true := by
  cases s <;> decide

/-- What `RequirementLine.wellFormed` gives, field by field. -/
private theorem wellFormed_parts {r : Evident.Verification.Assurance.AllowingRequirement}
    (h : RequirementLine.wellFormed r = true) :
    SubjectTable.plain r.claim = true ∧ (r.subject.map SubjectTable.plain).getD true = true ∧
      (r.domain.map fun d => d.constraints.all (DomainTable.plainVar ·.1)).getD true = true ∧
      r.allowed.all (fun a => AssumptionTable.plainName a && a != "-") = true ∧
      r.allowed.Nodup := by
  simp only [RequirementLine.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private theorem sepFree_subjectText {s : Option String}
    (h : (s.map SubjectTable.plain).getD true = true) :
    sepFree (RequirementLine.subjectText s) = true := by
  cases s with
  | none => decide
  | some s => exact sepFree_plain h

private theorem sepFree_domainText {d : Option Evident.Verification.Assurance.Domain}
    (h : (d.map fun d => d.constraints.all (DomainTable.plainVar ·.1)).getD true = true) :
    sepFree (RequirementLine.domainText d) = true := by
  cases d with
  | none => decide
  | some d =>
    simp only [RequirementLine.domainText, DomainTable.json, sepFree_append,
      sepFree_joinJson h]
    decide

private theorem allowed_plainName {l : List String}
    (h : l.all (fun a => AssumptionTable.plainName a && a != "-") = true) :
    l.all AssumptionTable.plainName = true :=
  List.all_eq_true.2 fun x m => by
    have := List.all_eq_true.1 h x m
    simp only [Bool.and_eq_true] at this
    exact this.1

private theorem sepFree_allowedText {l : List String}
    (h : l.all (fun a => AssumptionTable.plainName a && a != "-") = true) :
    sepFree (RequirementLine.allowedText l) = true := by
  cases l with
  | nil => decide
  | cons a l => exact sepFree_joinNames (allowed_plainName h)

private theorem subjectText_injective {s s' : Option String}
    (h : (s.map SubjectTable.plain).getD true = true)
    (h' : (s'.map SubjectTable.plain).getD true = true)
    (e : RequirementLine.subjectText s = RequirementLine.subjectText s') : s = s' := by
  match s, s' with
  | none, none => rfl
  | some a, some b => exact congrArg some e
  | none, some b =>
    simp only [RequirementLine.subjectText] at e
    subst e
    revert h'
    decide
  | some a, none =>
    simp only [RequirementLine.subjectText] at e
    subst e
    revert h
    decide

private theorem domainText_injective {d d' : Option Evident.Verification.Assurance.Domain}
    (h : (d.map fun d => d.constraints.all (DomainTable.plainVar ·.1)).getD true = true)
    (h' : (d'.map fun d => d.constraints.all (DomainTable.plainVar ·.1)).getD true = true)
    (e : RequirementLine.domainText d = RequirementLine.domainText d') : d = d' := by
  match d, d' with
  | none, none => rfl
  | some a, some b => exact congrArg some (DomainTable.json_injective h h' e)
  | none, some _ | some _, none =>
    have t := congrArg String.toList e
    simp [RequirementLine.domainText, DomainTable.json] at t

private theorem joinNames_ne_dash {a : String} {l : List String}
    (h : (a :: l).all (fun a => AssumptionTable.plainName a && a != "-") = true) :
    AssumptionTable.joinNames (a :: l) ≠ "-" := by
  intro e
  rw [List.all_cons, Bool.and_eq_true, Bool.and_eq_true] at h
  cases l with
  | nil =>
    simp only [AssumptionTable.joinNames] at e
    subst e
    exact absurd h.1.2 (by decide)
  | cons b r =>
    have t := congrArg (fun s => s.toList.length) e
    have hp := (plainName_ne h.1.1).1
    simp only [AssumptionTable.joinNames, String.toList_append, List.length_append] at t
    have := List.length_pos_iff.2 hp
    simp at t
    omega

private theorem allowedText_injective {l l' : List String}
    (h : l.all (fun a => AssumptionTable.plainName a && a != "-") = true)
    (h' : l'.all (fun a => AssumptionTable.plainName a && a != "-") = true)
    (e : RequirementLine.allowedText l = RequirementLine.allowedText l') : l = l' := by
  match l, l' with
  | [], [] => rfl
  | [], a :: l => exact absurd e.symm (joinNames_ne_dash h')
  | a :: l, [] => exact absurd e (joinNames_ne_dash h)
  | a :: l, a' :: l' =>
    exact AssumptionTable.joinNames_injective (allowed_plainName h) (allowed_plainName h') e

/-- The body of the line of a well-formed requirement determines the requirement. -/
theorem RequirementLine.body_injective {r r' : Evident.Verification.Assurance.AllowingRequirement}
    (h : wellFormed r = true) (h' : wellFormed r' = true) (e : body r = body r') : r = r' := by
  obtain ⟨hc, hs, hd, ha, -⟩ := wellFormed_parts h
  obtain ⟨hc', hs', hd', ha', -⟩ := wellFormed_parts h'
  obtain ⟨⟨c, q, s, d⟩, a⟩ := r
  obtain ⟨⟨c', q', s', d'⟩, a'⟩ := r'
  have t := congrArg String.toList e
  simp only [body, String.toList_append, List.append_assoc,
    show ("claim=" : String).toList = ['c', 'l', 'a', 'i', 'm', '='] by decide,
    show ("\trequired=" : String).toList =
      ['\t', 'r', 'e', 'q', 'u', 'i', 'r', 'e', 'd', '='] by decide,
    show ("\tsubject=" : String).toList = ['\t', 's', 'u', 'b', 'j', 'e', 'c', 't', '='] by decide,
    show ("\tdomain=" : String).toList = ['\t', 'd', 'o', 'm', 'a', 'i', 'n', '='] by decide,
    show ("\tallowed=" : String).toList =
      ['\t', 'a', 'l', 'l', 'o', 'w', 'e', 'd', '='] by decide,
    List.cons_append, List.nil_append, List.cons.injEq, true_and] at t
  obtain ⟨e1, t⟩ := sep_unique (not_mem_of_sepFree (sepFree_plain hc)).1
    (not_mem_of_sepFree (sepFree_plain hc')).1 t
  simp only [List.cons.injEq, true_and] at t
  obtain ⟨e2, t⟩ := sep_unique (not_mem_of_sepFree (sepFree_status q)).1
    (not_mem_of_sepFree (sepFree_status q')).1 t
  simp only [List.cons.injEq, true_and] at t
  obtain ⟨e3, t⟩ := sep_unique (not_mem_of_sepFree (sepFree_subjectText hs)).1
    (not_mem_of_sepFree (sepFree_subjectText hs')).1 t
  simp only [List.cons.injEq, true_and] at t
  obtain ⟨e4, t⟩ := sep_unique (not_mem_of_sepFree (sepFree_domainText hd)).1
    (not_mem_of_sepFree (sepFree_domainText hd')).1 t
  simp only [List.cons.injEq, true_and] at t
  have ec : c = c' := String.toList_inj.mp e1
  have eq : q = q' := status_text_injective (String.toList_inj.mp e2)
  have es : s = s' := subjectText_injective hs hs' (String.toList_inj.mp e3)
  have ed : d = d' := domainText_injective hd hd' (String.toList_inj.mp e4)
  have ea : a = a' := allowedText_injective ha ha' (String.toList_inj.mp t)
  subst ec eq es ed ea
  rfl

private theorem requirementLine_ok {r : Evident.Verification.Assurance.AllowingRequirement}
    {l : String} (h : requirementLine r = .ok l) :
    RequirementLine.wellFormed r = true ∧ l = RequirementLine.body r ++ "\n" := by
  unfold requirementLine at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  cases h
  refine ⟨?_, rfl⟩
  simp_all [RequirementLine.wellFormed]

/-- The line of a requirement determines it. -/
theorem requirementLine_injective {r r' : Evident.Verification.Assurance.AllowingRequirement}
    {l : String} (h : requirementLine r = .ok l) (h' : requirementLine r' = .ok l) : r = r' := by
  obtain ⟨w, rfl⟩ := requirementLine_ok h
  obtain ⟨w', e⟩ := requirementLine_ok h'
  rw [String.append_left_inj] at e
  exact RequirementLine.body_injective w w' e

private theorem not_mem_of_sepFree_body {r : Evident.Verification.Assurance.AllowingRequirement}
    (w : RequirementLine.wellFormed r = true) : '\n' ∉ (RequirementLine.body r).toList := by
  obtain ⟨hc, hs, hd, ha, -⟩ := wellFormed_parts w
  intro m
  simp only [RequirementLine.body, String.toList_append, List.mem_append] at m
  rcases m with ((((((((m | m) | m) | m) | m) | m) | m) | m) | m) | m
  all_goals first
    | exact (not_mem_of_sepFree (sepFree_plain hc)).2 m
    | exact (not_mem_of_sepFree (sepFree_status _)).2 m
    | exact (not_mem_of_sepFree (sepFree_subjectText hs)).2 m
    | exact (not_mem_of_sepFree (sepFree_domainText hd)).2 m
    | exact (not_mem_of_sepFree (sepFree_allowedText ha)).2 m
    | (revert m; decide)

private theorem lines_append_injective {r r' : Evident.Verification.Assurance.AllowingRequirement}
    {x x' : String} (w : RequirementLine.wellFormed r = true)
    (w' : RequirementLine.wellFormed r' = true)
    (e : RequirementLine.body r ++ "\n" ++ x = RequirementLine.body r' ++ "\n" ++ x') :
    r = r' ∧ x = x' := by
  have t := congrArg String.toList e
  simp only [String.toList_append, List.append_assoc,
    show ("\n" : String).toList = ['\n'] by decide, List.cons_append, List.nil_append] at t
  obtain ⟨e1, e2⟩ := sep_unique (not_mem_of_sepFree_body w) (not_mem_of_sepFree_body w') t
  exact ⟨RequirementLine.body_injective w w' (String.toList_inj.mp e1), String.toList_inj.mp e2⟩

private theorem mapM_requirementLine :
    ∀ {p : Evident.Verification.Assurance.AllowingProfile} {ls : List String},
    p.mapM requirementLine = .ok ls →
      ls = p.map (fun r => RequirementLine.body r ++ "\n") ∧
        ∀ r ∈ p, RequirementLine.wellFormed r = true
  | [], ls, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp
  | x :: xs, ls, h => by
    rw [List.mapM_cons] at h
    cases hx : requirementLine x with
    | error e => simp [hx, bind, Except.bind] at h
    | ok b =>
      cases hxs : xs.mapM requirementLine with
      | error e => simp [hx, hxs, bind, Except.bind] at h
      | ok bs =>
        simp only [hx, hxs, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst h
        obtain ⟨w, rfl⟩ := requirementLine_ok hx
        obtain ⟨e, ws⟩ := mapM_requirementLine hxs
        refine ⟨by simp [e], fun r hr => ?_⟩
        rcases List.mem_cons.1 hr with rfl | hr
        · exact w
        · exact ws r hr

private theorem joinLines_injective :
    ∀ {p p' : Evident.Verification.Assurance.AllowingProfile},
    (∀ r ∈ p, RequirementLine.wellFormed r = true) →
    (∀ r ∈ p', RequirementLine.wellFormed r = true) →
    (String.join (p.map fun r => RequirementLine.body r ++ "\n")).toList =
      (String.join (p'.map fun r => RequirementLine.body r ++ "\n")).toList → p = p'
  | [], [], _, _, _ => rfl
  | [], r :: p, _, _, e | r :: p, [], _, _, e => by
    simp [String.join_cons, String.toList_append] at e
  | r :: p, r' :: p', w, w', e => by
    have e := String.toList_inj.mp e
    rw [List.map_cons, List.map_cons, String.join_cons, String.join_cons] at e
    have := lines_append_injective (w r List.mem_cons_self) (w' r' List.mem_cons_self) e
    rw [this.1, joinLines_injective (fun x m => w x (List.mem_cons_of_mem _ m))
      (fun x m => w' x (List.mem_cons_of_mem _ m)) (congrArg String.toList this.2)]

/-- The text of a profile determines the profile, the order of its requirements included. -/
theorem requirementLines_injective {p p' : Evident.Verification.Assurance.AllowingProfile}
    {l : String} (h : requirementLines p = .ok l) (h' : requirementLines p' = .ok l) : p = p' := by
  unfold requirementLines at h h'
  split at h
  · cases h
  split at h'
  · cases h'
  cases hm : p.mapM requirementLine with
  | error e => simp [hm, Functor.map, Except.map] at h
  | ok ls =>
    cases hm' : p'.mapM requirementLine with
    | error e => simp [hm', Functor.map, Except.map] at h'
    | ok ls' =>
      simp only [hm, hm', Functor.map, Except.map, Except.ok.injEq] at h h'
      obtain ⟨e, w⟩ := mapM_requirementLine hm
      obtain ⟨e', w'⟩ := mapM_requirementLine hm'
      subst e e'
      exact joinLines_injective w w' (congrArg String.toList (h.trans h'.symm))


/-! There is no printer for an inventory (`Evident.Verification.Assurance.Inventory`,
`ClaimInventory`): an inventory is a function, with no list of the ids it counts, and the
expected number of records of each id is meant to be a value that does not come from the code
that issues the claims. A unit writes it by hand, as a committed file that
`scripts/claims-pin.py verify --expect` reads. -/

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
-- The check with both tables. The claim `stability` is about the model and rests on `x`.
open Evidentc in
private def assumeStability : AssumptionTable :=
  fun id => if id == "stability" then some ["x"] else none
-- The conversion keeps the assumptions when a subject is present.
open Evidentc in
#guard (subjectClaimsExample.map (Claim.toStdWithAbout assumeStability subjectOfExample)).map
    (·.map fun s => (s.subject, s.assumptions)) = [some (some "model", ["x"]), none]
#guard parsesTo "a@m=proven/x+y"
  [{ claim := "a", required := .proven, subject := some "m", allowed := ["x", "y"] }]
#guard parsesTo "a@m=tested" [{ claim := "a", required := .tested, subject := some "m" }]
-- A requirement about the subject that allows nothing, or another name, refuses the claim; one
-- that allows `x` accepts it; no list of allowed names makes another subject, or none, match.
open Evidentc in
#guard unmetRequirementsWithAbout assumeStability subjectOfExample subjectClaimsExample
    "stability@model=proven" matches
  .ok ["stability: required proven, actual proven under assumptions not allowed: x (ss)"]
open Evidentc in
#guard unmetRequirementsWithAbout assumeStability subjectOfExample subjectClaimsExample
    "stability@model=proven/y" matches
  .ok ["stability: required proven, actual proven under assumptions not allowed: x (ss)"]
open Evidentc in
#guard unmetRequirementsWithAbout assumeStability subjectOfExample subjectClaimsExample
    "stability@model=proven/x" matches .ok []
open Evidentc in
#guard unmetRequirementsWithAbout assumeStability subjectOfExample subjectClaimsExample
    "stability@rust=proven/x,stability=proven/x" matches
  .ok ["stability: required proven, no claim about rust (claims exist about: model)",
    "stability: required proven, no claim without a subject (claims exist about: model)"]
-- Assumptions that are not known are refused for a requirement about a subject too, whatever
-- it allows; the claim `a` has no entry in `assumeStability`.
open Evidentc in
#guard unmetRequirementsWithAbout (fun _ => none) subjectOfExample subjectClaimsExample
    "stability@model=proven/x" matches
  .ok ["stability: required proven, assumptions of the claim are not known (ss)"]
open Evidentc in
#guard unmetRequirementsWithAbout assumeStability subjectOfExample subjectClaimsExample
    "stability@model=tested/x,a=tested" matches
  .ok ["a: required tested, assumptions of the claim are not known (sa)"]
-- The level comes first, then the assumptions, as without a subject.
open Evidentc in
#guard unmetRequirementsWithAbout assumeStability subjectOfExample
    [⟨"stability", .tested, "", "ss"⟩] "stability@model=proven" matches
  .ok ["stability: required proven, actual tested under assumptions not allowed: x (ss)"]
-- Without a table of assumptions, an allowed list changes no verdict about a subject.
open Evidentc in
#guard unmetRequirementsAbout subjectOfExample subjectClaimsExample
    "stability@model=proven/x" matches .ok []
-- A malformed subject is the same error with an allowed list.
open Evidentc in
#guard unmetRequirementsAbout subjectOfExample [] "a@=proven/x" matches
  .error "bad requirement a@=proven/x: no subject after @"
open Evidentc in
#guard unmetRequirementsAbout subjectOfExample [] "@m=proven/x" matches
  .error "bad requirement @m=proven/x: no claim id before @"
-- Ranges, from a table. The claim `bound` holds over 0 ≤ x ≤ 10 and rests on `x`; the claim
-- `a` states no range. A requirement on `bound` over 2 ≤ x ≤ 5 that allows `x` is met. Over
-- 0 ≤ x ≤ 20, or with no range, it is unmet, and the message says that no claim covers it. A
-- requirement on `a` over a range is unmet, and a missing claim is reported as before.
open Evidentc in
private def rangeExample (lo hi : Int) : Evident.Verification.Assurance.Domain :=
  ⟨[("x", ⟨lo, hi⟩)]⟩
open Evidentc in
private def domainOfExample : DomainTable
  | "bound" => some (rangeExample 0 10)
  | _ => none
open Evidentc in
private def assumeBound : AssumptionTable :=
  fun id => if id == "bound" then some ["x"] else some []
open Evidentc in
private def rangeClaimsExample (s : Status) : List Claim :=
  [⟨"bound", s, "", "sb"⟩, ⟨"a", .proven, "", "sa"⟩]
open Evidentc in
private def over (id : String) (lo hi : Int) (allowed : List String) :
    Evident.Verification.Assurance.AllowingRequirement :=
  { claim := id, required := .proven, domain := some (rangeExample lo hi), allowed := allowed }
open Evidentc in
#guard unmetProfileOver assumeBound (fun _ => none) domainOfExample (rangeClaimsExample .proven)
  [over "bound" 2 5 ["x"], { claim := "a", required := .proven }] = []
open Evidentc in
#guard unmetProfileOver assumeBound (fun _ => none) domainOfExample (rangeClaimsExample .proven)
  [over "bound" 0 20 ["x"], { claim := "bound", required := .proven, allowed := ["x"] },
    over "a" 2 5 [], over "c" 2 5 []] =
  ["bound: required proven, no claim over a range that covers the required one " ++
      "(claims exist with this id and subject)",
    "bound: required proven, no claim without a range (claims exist with this id and subject)",
    "a: required proven, no claim over a range that covers the required one " ++
      "(claims exist with this id and subject)",
    "c: no such claim"]
-- Over a covered range, the level and the allowed assumptions are read as without ranges: an
-- assumption that is not allowed, a status below the level and an unknown entry of the table of
-- assumptions each fail the requirement, with the message of the check without ranges.
open Evidentc in
#guard unmetProfileOver assumeBound (fun _ => none) domainOfExample (rangeClaimsExample .proven)
  [over "bound" 2 5 []] =
  ["bound: required proven, actual proven under assumptions not allowed: x (sb)"]
open Evidentc in
#guard unmetProfileOver assumeBound (fun _ => none) domainOfExample (rangeClaimsExample .tested)
  [over "bound" 2 5 ["x"]] = ["bound: required proven, actual tested (sb)"]
open Evidentc in
#guard unmetProfileOver (fun _ => none) (fun _ => none) domainOfExample
  (rangeClaimsExample .proven) [over "bound" 2 5 ["x"]] =
  ["bound: required proven, assumptions of the claim are not known (sb)"]
-- A refuted claim whose range does not cover the required one and is not provably elsewhere
-- fails the requirement and is named; one that is provably elsewhere is not a refutation of
-- it, and the requirement is unmet because no claim covers its range.
open Evidentc in
#guard unmetProfileOver assumeBound (fun _ => none) domainOfExample (rangeClaimsExample .refuted)
  [over "bound" 5 20 ["x"]] =
  ["bound: required proven, actual refuted over a range not known to be elsewhere (sb)"]
open Evidentc in
#guard unmetProfileOver assumeBound (fun _ => none) domainOfExample (rangeClaimsExample .refuted)
  [over "bound" 11 20 ["x"]] =
  ["bound: required proven, no claim over a range that covers the required one " ++
    "(claims exist with this id and subject)"]
-- A spec states no range: with a table of ranges, its requirement on `bound` is unmet, and
-- with none the check of the profile is the check of the spec.
open Evidentc in
#guard unmetProfileOver assumeBound (fun _ => none) domainOfExample (rangeClaimsExample .proven)
  [{ claim := "bound", required := .proven, allowed := ["x"] }] =
  ["bound: required proven, no claim without a range (claims exist with this id and subject)"]
open Evidentc in
#guard unmetRequirementsWithAbout assumeBound (fun _ => none) (rangeClaimsExample .proven)
  "bound=proven/x,bound=proven,c=tested" matches
  .ok ["bound: required proven, actual proven under assumptions not allowed: x (sb)",
    "c: no such claim"]
-- A range that is not well-formed is refused, with a message that says which range it is. The
-- table gives `bound` a range that constrains `x` twice, or an empty one: each requirement on
-- `bound` is unmet, also the one that the range would cover, and a requirement on `a`, whose
-- entry is well-formed, is not affected. A requirement that asks for such a range is unmet too.
open Evidentc in
private def domainOfTwice : DomainTable
  | "bound" => some ⟨[("x", ⟨0, 10⟩), ("x", ⟨0, 20⟩)]⟩
  | _ => none
open Evidentc in
private def domainOfEmpty : DomainTable
  | "bound" => some (rangeExample 10 0)
  | _ => none
open Evidentc in
#guard [domainOfTwice, domainOfEmpty].all fun domainOf =>
  unmetProfileOver assumeBound (fun _ => none) domainOf (rangeClaimsExample .proven)
    [over "bound" 2 5 ["x"], { claim := "a", required := .proven }] =
  ["bound: required proven, the range of a claim with this id and subject is not well-formed " ++
    "(a variable constrained twice, or an empty interval)"]
open Evidentc in
#guard unmetProfileOver assumeBound (fun _ => none) domainOfExample (rangeClaimsExample .proven)
  [over "bound" 5 2 ["x"], over "bound" 2 5 ["x"]] =
  ["bound: required proven, the required range is not well-formed " ++
    "(a variable constrained twice, or an empty interval)"]
-- The claim of the assurance model states the range that the table writes.
open Evidentc in
#guard ((rangeClaimsExample .proven).filterMap
  (Claim.toStdWithAboutOver assumeBound (fun _ => none) domainOfTwice)).map (·.domain) =
  [some ⟨[("x", ⟨0, 10⟩), ("x", ⟨0, 20⟩)]⟩, none]
-- The printed assumption table: the three entries, an id that occurs twice printed once, and
-- the names and ids that are refused.
open Evidentc in
#guard assumptionTableLines
    (fun id => if id == "a" then some [] else if id == "b" then none else some ["x", "y"])
    [⟨"a", .proven, "", ""⟩, ⟨"b", .tested, "", ""⟩, ⟨"c", .assumed, "", ""⟩,
      ⟨"a", .refuted, "", ""⟩] matches
  .ok "a\tnone\nb\tunknown\nc\tnames\tx+y\n"
open Evidentc in
#guard ["x+y", "", "x\ty", "x\ny"].all fun name =>
  assumptionTableLines (fun _ => some ["x", name]) [⟨"a", .proven, "", ""⟩] matches .error _
open Evidentc in
#guard ["", "a\tb", "a\nb"].all fun id =>
  assumptionTableLines (fun _ => some []) [⟨id, .proven, "", ""⟩] matches .error _
-- The printed subject table: a subject and none, an id that occurs twice printed once, and the
-- subjects and ids that are refused.
open Evidentc in
#guard subjectTableLines subjectOfExample
    [⟨"stability", .proven, "", ""⟩, ⟨"a", .tested, "", ""⟩, ⟨"stability", .refuted, "", ""⟩]
  matches .ok "stability\tsubject\tmodel\na\tnone\n"
open Evidentc in
#guard ["", "-", "x\ty", "x\ny", "x\ry"].all fun s =>
  subjectTableLines (fun _ => some s) [⟨"a", .proven, "", ""⟩] matches .error _
open Evidentc in
#guard ["", "-", "a\tb", "a\nb", "a\rb"].all fun id =>
  (subjectTableLines (fun _ => none) [⟨id, .proven, "", ""⟩] matches .error _) &&
  (domainTableLines (fun _ => none) [⟨id, .proven, "", ""⟩] matches .error _)
-- The printed range table: a range as canonical JSON (sorted keys, no space, negative bounds
-- with `-`), no range, the range of every input, and the variables that are refused.
open Evidentc in
#guard domainTableLines domainOfExample (rangeClaimsExample .proven) matches
  .ok "bound\trange\t[{\"hi\":10,\"lo\":0,\"var\":\"x\"}]\na\tnone\n"
open Evidentc in
#guard domainTableLines (fun _ => some ⟨[("x", ⟨-3, -1⟩), ("y", ⟨0, 0⟩)]⟩)
    [⟨"a", .proven, "", ""⟩] matches
  .ok "a\trange\t[{\"hi\":-1,\"lo\":-3,\"var\":\"x\"},{\"hi\":0,\"lo\":0,\"var\":\"y\"}]\n"
open Evidentc in
#guard domainTableLines (fun _ => some ⟨[]⟩) [⟨"a", .proven, "", ""⟩] matches .ok "a\trange\t[]\n"
open Evidentc in
#guard ["", "-", "x\"y", "x\\y", "x\ty", "x\x01y"].all fun v =>
  domainTableLines (fun _ => some ⟨[(v, ⟨0, 1⟩)]⟩) [⟨"a", .proven, "", ""⟩] matches .error _
-- The printed requirements: an id, a subject, allowed names in their order, a range, and the
-- values that are refused.
open Evidentc in
#guard (parseAllowingProfile "a@rust=proven/y+x,b=tested" >>= requirementLines) matches
  .ok "claim=a\trequired=proven\tsubject=rust\tdomain=-\tallowed=y+x\nclaim=b\trequired=tested\tsubject=-\tdomain=-\tallowed=-\n"
open Evidentc in
#guard requirementLines [over "bound" 2 5 ["x"]] matches
  .ok "claim=bound\trequired=proven\tsubject=-\tdomain=[{\"hi\":5,\"lo\":2,\"var\":\"x\"}]\tallowed=x\n"
open Evidentc in
#guard [{ claim := "-", required := .proven : Evident.Verification.Assurance.AllowingRequirement },
    { claim := "a", required := .proven, subject := some "-" },
    { claim := "a", required := .proven, allowed := ["-"] },
    { claim := "a", required := .proven, allowed := ["x+y"] },
    { claim := "a", required := .proven, allowed := ["x", "y", "x"] },
    { claim := "a\rb", required := .proven },
    { claim := "a", required := .proven, subject := some "s\rt" },
    { claim := "a", required := .proven, domain := some ⟨[("-", ⟨0, 1⟩)]⟩ },
    { claim := "a", required := .proven, domain := some ⟨[("x\"", ⟨0, 1⟩)]⟩ }].all fun r =>
  requirementLines [r] matches .error _
-- The empty profile is refused, as the script rejects a file with no requirement.
open Evidentc in
#guard requirementLines [] matches .error _
-- A spec with an assumption allowed twice parses, and its line is refused.
open Evidentc in
#guard (parseAllowingProfile "a=proven/x+x" >>= requirementLines) matches .error _
-- A proven claim that rests on a named assumption is written `unknown`, with the names in its
-- scope, and meets no requirement read from the manifest; without the assumption it is written
-- unchanged, and an `assumed` or `refuted` claim keeps its status.
open Evidentc in
#guard Claim.json (Claim.ofStd ⟨"b", .refuted, "T", "s", [], ["x"], none, none⟩) =
  Claim.json ⟨"b", .refuted, "T", "s"⟩
-- A conclusion derived under assumptions from a refuted premise and an assumed one is refuted
-- and carries the name of the assumed premise; it is written `refuted`.
open Evidentc in
#guard ((Evident.Verification.Assurance.deriveFromUnder
    [⟨"p", .refuted, "e", "s", [], [], none, none⟩, ⟨"a", .assumed, "e", "s", [], [], none, none⟩]
    "c" "e" "s" ["p", "a"]).map fun c => (c.assumptions, (Claim.ofStd c).status)) =
  some (["a"], .refuted)
open Evidentc in
#guard Claim.json (Claim.ofStd ⟨"b", .proven, "T", "s", [], ["x", "y"], none, none⟩) =
  "{\"claim\": \"b\", \"status\": \"unknown\", \"evidence\": \"T\", \"scope\": \"s [written as " ++
    "unknown, not proven: it rests on the assumptions x, y, and a manifest claim has no field " ++
    "for assumptions]\"}"
open Evidentc in
#guard (Claim.ofStd ⟨"b", .tested, "T", "s", [], ["x"], none, none⟩).status == .unknown
open Evidentc in
#guard unmetRequirements [Claim.ofStd ⟨"b", .proven, "T", "s", [], ["x"], none, none⟩]
    "b=tested" matches .ok [_]
open Evidentc in
#guard Claim.json (Claim.ofStd ⟨"b", .proven, "T", "s", ["p"], [], none, none⟩) =
  Claim.json ⟨"b", .proven, "T", "s"⟩
open Evidentc in
#guard Claim.json (Claim.ofStd ⟨"b", .assumed, "T", "s", [], ["x"], none, none⟩) =
  Claim.json ⟨"b", .assumed, "T", "s"⟩
-- A proven, tested or assumed claim about a subject or over a range is written `unknown`, and
-- meets no requirement read from the manifest; a refuted one keeps its status.
open Evidentc in
#guard Claim.json (Claim.ofStd ⟨"b", .proven, "T", "s", [], [], some "m", none⟩) =
  "{\"claim\": \"b\", \"status\": \"unknown\", \"evidence\": \"T\", \"scope\": \"s [written as " ++
    "unknown, not proven: it is about the subject m, and a manifest claim has no field for a " ++
    "subject or a range]\"}"
open Evidentc in
#guard (Claim.ofStd ⟨"b", .tested, "T", "s", [], [], none, some ⟨[("x", ⟨0, 10⟩)]⟩⟩).scope =
  "s [written as unknown, not tested: it is over a range of inputs, and a manifest claim has " ++
    "no field for a subject or a range]"
open Evidentc in
#guard (Claim.ofStd ⟨"b", .proven, "T", "s", [], [], some "m", some ⟨[("x", ⟨0, 10⟩)]⟩⟩).scope =
  "s [written as unknown, not proven: it is about the subject m and over a range of inputs, " ++
    "and a manifest claim has no field for a subject or a range]"
open Evidentc in
#guard unmetRequirements [Claim.ofStd ⟨"b", .proven, "T", "s", [], [], some "m", none⟩]
    "b=tested" matches .ok [_]
open Evidentc in
#guard Claim.json (Claim.ofStd ⟨"b", .refuted, "T", "s", [], [], some "m", some ⟨[]⟩⟩) =
  Claim.json ⟨"b", .refuted, "T", "s"⟩
open Evidentc in
#guard Claim.json (Claim.ofStd ⟨"b", .assumed, "T", "s", [], [], some "m", some ⟨[]⟩⟩) =
  "{\"claim\": \"b\", \"status\": \"unknown\", \"evidence\": \"T\", \"scope\": \"s [written as " ++
    "unknown, not assumed: it is about the subject m and over a range of inputs, and a manifest " ++
    "claim has no field for a subject or a range]\"}"
-- Read back, an assumed claim about a subject or over a range meets no requirement at level
-- `assumed` about no subject and no range that it does not meet itself; with neither it is
-- written unchanged, and a refuted one stays refuted.
open Evidentc in
#guard
  let r : Evident.Verification.Assurance.Requirement := ⟨"x", .assumed, none, none⟩
  [(⟨"x", .assumed, "e", "sc", [], [], some "s", none⟩ : Evident.Verification.Assurance.Claim),
    ⟨"x", .assumed, "e", "sc", [], [], none, some ⟨[("v", ⟨0, 1⟩)]⟩⟩,
    ⟨"x", .assumed, "e", "sc", [], ["h"], some "s", none⟩,
    ⟨"x", .assumed, "e", "sc", [], [], some "s", some ⟨[("v", ⟨0, 1⟩)]⟩⟩,
    ⟨"x", .proven, "e", "sc", [], [], some "s", none⟩].all fun c =>
      !r.holdsAllowing ["x"] [c] && !r.holdsAllowing ["x"] [(Claim.ofStd c).toStd] &&
        (Claim.ofStd c).status == .unknown
-- The case that stays: an assumed claim with neither a subject nor a range loses the names of
-- its assumptions, so read back it meets a requirement that allows its own id and not them.
open Evidentc in
#guard
  let r : Evident.Verification.Assurance.Requirement := ⟨"x", .assumed, none, none⟩
  let c : Evident.Verification.Assurance.Claim := ⟨"x", .assumed, "e", "sc", [], ["h"], none, none⟩
  !r.holdsAllowing ["x"] [c] && r.holdsAllowing ["x"] [(Claim.ofStd c).toStd]
open Evidentc in
#guard [(⟨"x", .refuted, "e", "sc", [], [], some "s", none⟩ :
      Evident.Verification.Assurance.Claim),
    ⟨"x", .refuted, "e", "sc", [], [], none, some ⟨[("v", ⟨0, 1⟩)]⟩⟩].all fun c =>
  (Claim.ofStd c).status == .refuted
open Evidentc in
#guard Claim.json (Claim.ofStd ⟨"b", .assumed, "T", "s", [], [], none, none⟩) =
  Claim.json ⟨"b", .assumed, "T", "s"⟩
open Evidentc in
#guard (Evident.Verification.Assurance.Requirement.mk "x" .assumed none none).holdsAllowing ["x"]
  [(Claim.ofStd ⟨"x", .assumed, "e", "sc", [], [], none, none⟩).toStd]
