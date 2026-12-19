-- SPDX-License-Identifier: MIT OR Apache-2.0

/-!
# Assurance: claims, their statuses, and requirement profiles

A claim is one property of a generated artifact, with a status that records the evidence
for it. A user rarely needs one claim: they need a conclusion built from several claims,
and they need to know whether a set of claims meets their requirements. This module
defines:

* `Status`, the statuses, and the precedence `a ≤ b` ("`b` is at least as strong as
  `a`"), a partial order that is not total (`Status.not_total`);
* `Claim`, a claim with the keys of its premises and its named assumptions;
* `combineStatus`, `combineAssumptions` and `derive`, the conclusion of a step from
  premise claims;
* `Requirement`, `Profile` and `check`, the check of a set of claims against a profile; a
  claim and a requirement may name a subject (what the claim is about, for example a model or
  the code generated from it), and a requirement reads the claims with its id and its
  subject (`Requirement.Reads`). The check is strict: a requirement states a level, and
  `check` allows no assumption, so a claim that carries one (`Claim.carried`: a named
  assumption, or its own id when it is `assumed`) meets no requirement under it (the section
  "The level and the allowed assumptions" below);
* `ClaimInventory` and `checkComplete`, the same check against the issuer's count of the
  records for each id and subject, which detects a removed record (the section "Completeness
  against an inventory" below);
* `Support` and `Conclusion`, a conclusion with several independent supports (a proof
  under named assumptions, a test on a stated range), `deriveSupports`, and
  `SupportRequirement` and `checkSupports`, the check of conclusions against a profile
  (the section "Supports" below, with its own list of theorems), and `checkSupportsComplete`,
  that check against an inventory of supports;
* `Requirement.SatisfiedAllowing`, `AllowingRequirement` and `checkAllowing`, the check of
  claims against requirements that each state which assumptions a claim may carry (the section
  "Requirements with allowed assumptions" below, with its own list of theorems), and
  `Requirement.refusals`, the reasons why a requirement is not met, which tell a level that is
  not reached from an assumption that is not allowed.

## The level and the allowed assumptions

A requirement asks two independent things of every claim that it reads (the claims with its id
and its subject, `Requirement.Reads`): that its status reach a level, and that it carry no
assumption outside a list that the requirement allows. `check` allows none; `checkAllowing`
allows exactly the names that each requirement lists. Asking for the level `assumed` allows no
assumption: under `check`, a claim whose status is `assumed` carries its own id, so it meets no
requirement, one for `assumed`, `unknown` or `refuted` included
(`Requirement.not_satisfied_of_assumed`).

The table below is computed (the `#guard`s on `tableRow` at the end of this file). A row is one
claim with the id `x` and no subject, read by a requirement on `x` that names no subject: its
status, and whether it names the assumption `h`. The table is the same for a claim and a
requirement about one subject (a `#guard` there). A column is the level required. Each cell has
four marks, for the allowed lists `[]` (the plain `check`), `[h]`, `[x]` and `[h, x]` in this
order: `+` met, `-` not met.

| claim `x`            | `proven` | `tested` | `assumed` | `unknown` | `refuted` |
| -------------------- | -------- | -------- | --------- | --------- | --------- |
| `proven`, no name    | `++++`   | `++++`   | `++++`    | `++++`    | `++++`    |
| `proven`, names `h`  | `-+-+`   | `-+-+`   | `-+-+`    | `-+-+`    | `-+-+`    |
| `tested`, no name    | `----`   | `++++`   | `----`    | `++++`    | `++++`    |
| `tested`, names `h`  | `----`   | `-+-+`   | `----`    | `-+-+`    | `-+-+`    |
| `assumed`, no name   | `----`   | `----`   | `--++`    | `--++`    | `--++`    |
| `assumed`, names `h` | `----`   | `----`   | `---+`    | `---+`    | `---+`    |
| `unknown`, no name   | `----`   | `----`   | `----`    | `++++`    | `++++`    |
| `unknown`, names `h` | `----`   | `----`   | `----`    | `-+-+`    | `-+-+`    |
| `refuted`, no name   | `----`   | `----`   | `----`    | `----`    | `++++`    |
| `refuted`, names `h` | `----`   | `----`   | `----`    | `----`    | `-+-+`    |

The last two columns follow from the order of the levels, which has `refuted` at the bottom, and
they can surprise. Under the plain `check`, a requirement of the level `refuted` is met by every
claim that carries nothing, a `refuted` claim that names no assumption included: it asks for no
evidence. A requirement of the level `unknown` is met by the `proven`, `tested` and `unknown`
claims that name no assumption. An `assumed` claim meets neither: it carries its own id.

Three readings of the table:

* *level `assumed`, allowed `[x]`* is how a named assumption is accepted. The claim
  `rust_f32_is_ieee_binary32`, taken from a language reference, has the status `assumed`; the
  requirement that accepts it names it: level `assumed`, allowed `[rust_f32_is_ieee_binary32]`;
* *level `proven`, allowed `[h]`* is a proof that rests on `h`: an error bound proven under the
  assumption `rust_f32_is_ieee_binary32` meets "`proven`, allowing
  `rust_f32_is_ieee_binary32`", and does not meet "`proven`" alone;
* *level `assumed`, nothing allowed* accepts only what needs no assumption: a `proven` claim
  that names none. It does not accept an `assumed` claim.

The level alone, without the assumptions, is `Requirement.SatisfiedLevel`. No check uses it; it
states what `check` adds to it (`Requirement.Satisfied.satisfiedLevel`) and when the two agree
(`Requirement.satisfied_iff_satisfiedLevel`).

Migration from a `check` that compared statuses only. These uses change verdict, from met to
unmet: a requirement for the level `assumed`, `unknown` or `refuted` that an `assumed` claim
met (an `assumed` claim now meets no level under `check`), and a requirement, at any level, met
by a claim that names assumptions. Each is written with `checkAllowing`, naming what is
accepted. The theorem `Requirement.SatisfiedAllowing.satisfied` is removed, since it is false
for the strict `Requirement.Satisfied`; its replacement is
`Requirement.SatisfiedAllowing.satisfiedLevel`. The constructor `Strengthened.cons` gained a
hypothesis: the stronger claim carries no assumption that the weaker did not. `Strengthened` is
therefore a smaller relation than before, and a monotonicity theorem stated with it, `check_mono`
or a user's own, now assumes that as well: it no longer covers a pair in which a claim gains an
assumption. Both `Strengthened.cons` and `StrengthenedPlain.cons` also ask that the two claims
name the same subject.

What is proven, by theorem:

* the precedence is a partial order and not total: `Status.le_refl`, `Status.le_trans`,
  `Status.le_antisymm`, `Status.not_total`;
* a conclusion is never stronger than any premise, and it is the strongest status with
  that property: `combineStatus_le`, `le_combineStatus`;
* a conclusion carries every assumption of its premises, and the id of every `assumed`
  premise: `combineAssumptions_superset`, `combineAssumptions_assumed`;
* a refuted premise makes the conclusion refuted: `combineStatus_refuted`;
* the check is sound and complete: `check_met_iff`, `check_unmet_iff`;
* the check allows no assumption: a claim that a requirement reads and that is `assumed`, or
  that names an assumption, fails it whatever the level required
  (`Requirement.not_satisfied_of_assumed`, `Requirement.not_satisfied_of_assumptions`); it is
  `checkAllowing` with nothing allowed (`Requirement.satisfied_iff_satisfiedAllowing_nil`,
  `checkAllowing_nil`, `check_met_iff_checkAllowing_nil`), so what it accepts is accepted under
  every allowed list (`Requirement.Satisfied.satisfiedAllowing`); it is at most as permissive as
  the level alone (`Requirement.Satisfied.satisfiedLevel`), and the same when no claim that the
  requirement reads carries an assumption (`Requirement.satisfied_iff_satisfiedLevel`);
* strengthening evidence never turns "met" into "unmet": `check_mono`, `checkAllowing_mono`,
  where a stronger claim has the same id and subject, a status at least as strong, and carries
  no assumption that the weaker did not (`Strengthened`). The plain check needs less: only of a
  claim that carries nothing, that what replaces it carries nothing and is at least as strong
  (`StrengthenedPlain`, `check_mono_plain`; implied by `Strengthened`: `Strengthened.plain`).
  It is not enough for `checkAllowing` (an `example` at the end of this file). Each relation
  pairs claims of the same id and subject position by position. For one claim replaced by one
  of the same id, the conditions of `Strengthened` are necessary, the same subject included
  (`Strengthened.of_satisfiedAllowing_imp`); for one claim replaced by one of the same id and
  subject, the condition of `StrengthenedPlain` is necessary
  (`StrengthenedPlain.of_satisfied_imp`). That is all that is proven of
  their minimality. `StrengthenedPlain` is not the weakest relation on lists under which the
  plain check is monotone: the check is monotone on pairs of lists that it does not relate
  (`StrengthenedPlain.not_of_satisfied_imp`,
  `StrengthenedPlain.not_of_satisfied_imp_of_id_ne`,
  `StrengthenedPlain.not_of_satisfied_imp_of_subject_ne`); whether `Strengthened` is the
  weakest for `checkAllowing` is not stated here;
* a requirement reads every claim with its id and its subject, so the verdict does not depend
  on the order of the claims (`Requirement.satisfied_perm`, `check_perm`) and a refuted claim
  that it reads fails the requirement (`Requirement.not_satisfied_of_refuted`); this is at
  most as permissive as reading the first such claim
  (`Requirement.Satisfied.satisfiedFirst`), and the same when ids are pairwise distinct
  (`Requirement.satisfied_iff_satisfiedFirst`);
* the subject is matched exactly: a requirement that names a subject is not satisfied by
  claims about other subjects or about none (`Requirement.not_satisfied_of_no_claim_about`),
  a requirement that names no subject is not satisfied by claims that name one
  (`Requirement.not_satisfied_of_only_claims_about`), and a claim that a requirement does
  not read, refuted or not, does not change its verdict
  (`Requirement.satisfied_cons_of_not_reads`, `Requirement.satisfied_cons_of_subject_ne`);
  when no claim and no requirement names a subject, the level is reached exactly when it is
  under the reading by id alone (`Requirement.satisfiedLevel_iff_satisfiedById`), and the
  verdict is that one when no claim that the requirement reads carries an assumption
  (`Requirement.satisfied_iff_satisfiedById`);
* the check against an inventory is sound and complete (`checkComplete_met_iff`,
  `checkSupportsComplete_eq_nil_iff`), and against an inventory that the full records match,
  removing claims or supports never turns "unmet" into "met"
  (`Requirement.SatisfiedComplete.of_sublist`, `checkComplete_of_sublist`,
  `SupportRequirement.SatisfiedComplete.of_sublist`);
* a requirement read with its allowed assumptions is at most as permissive as its level alone
  (`Requirement.SatisfiedAllowing.satisfiedLevel`), and a claim that it reads and that carries
  an assumption outside the list fails it whatever its status
  (`Requirement.not_satisfiedAllowing_of_not_allowed`);
* a requirement has no reason of refusal exactly when it is met
  (`Requirement.refusals_eq_nil_iff`, `Requirement.refusals_nil_eq_nil_iff`), the reasons
  do not depend on the order of the claims, up to their own order (`Requirement.refusals_perm`),
  and each reason is reported exactly when it applies (`Requirement.noClaim_mem_refusals`,
  `Requirement.level_mem_refusals`, `Requirement.assumptions_mem_refusals`): a level that is
  not reached is reported also when the assumptions of that claim are not allowed;
* the check against an inventory does not depend on the order of the claims
  (`checkComplete_perm`), and the check with allowed assumptions has an inventory form
  (`checkAllowingComplete`) under which removing claims never turns "unmet" into "met"
  (`Requirement.SatisfiedAllowingComplete.of_sublist`, `checkAllowingComplete_of_sublist`).

What is not proven, and is false without an inventory: that removing claims never turns
"unmet" into "met" (`Requirement.satisfied_of_refutation_deleted`).

Security propositions (threats and the propositions that rule them out inside the model):

* *Silent weakening of a requirement.* `check` takes the profile as data and has no
  default: each requirement is compared with its own `required` status
  (`Requirement.Satisfied`), and every requirement that is not satisfied is reported
  (`check_unmet_of_not_satisfied`). A conclusion with a premise below a required status
  is itself below it (`no_silent_weakening`), so it cannot meet that requirement.
* *A guarantee accepted without its conditions.* `check` accepts no claim that carries an
  assumption (`Requirement.not_satisfied_of_assumed`,
  `Requirement.not_satisfied_of_assumptions`); an assumption is accepted only by a requirement
  that names it (`Requirement.not_satisfiedAllowing_of_not_allowed`).
* *An assumption disappearing on the way to a conclusion.* `combineAssumptions_superset`
  and `combineAssumptions_assumed`.
* *A refuted premise hidden behind a conclusion.* `combineStatus_refuted`.
* *A refuted claim hidden behind another claim with the same id.*
  `Requirement.not_satisfied_of_refuted`, `Requirement.satisfied_perm`.
* *A requirement met by a claim about something else.* A proof about a model does not meet a
  requirement on the code generated from it, and a requirement that names no subject is not
  met by a claim about some subject: `Requirement.not_satisfied_of_no_claim_about`,
  `Requirement.not_satisfied_of_only_claims_about`.
* *A refuted claim or support removed from the records.* Detected only against an inventory
  that the issuer issued with the records: `Requirement.SatisfiedComplete.of_sublist`,
  `SupportRequirement.SatisfiedComplete.of_sublist`.

What the model does not contain: whether a claim's evidence is what its status says
(that a theorem exists, that a test ran) is outside it, and so is the meaning of a
claim's scope. A tested claim's range is text in its scope and is not combined. The integrity
of an inventory (that it was not changed together with the records) is outside it too. A
conclusion is still read as the first with its id: that the ids of conclusions are unique is
a convention that the check of supports does not verify, so with two conclusions under one id
the verdict depends on their order, and removing the first can turn "unmet" into "met" even
against an inventory. `Conclusion.deriveFrom` also looks a premise up as the first conclusion
with its id. `deriveFrom` and `deriveFromAbout` read every claim with the key of a premise,
but only the claims they are given: there is no inventory for a derivation, so removing the
refuted record of two records under one key turns a refuted conclusion into a proven one
(`deriveFromAbout_refutation_deleted`), and a premise that is not named, or not passed to
`derive` at all, is not missed. An inventory counts records: a refuted record replaced by a
copy of another record keeps the count. `check`, `checkComplete` and `checkAllowing` read the
assumptions of the claims they are given, and a `Claim` has no way to say that its assumptions
are not known: `assumptions = []` reads as "rests on no named assumption", so a claim built
with an assumption left out is read as resting on none, and no inventory counts assumptions.
This is the one way left to have `check` accept a conditional guarantee: to state the claim
without its condition. A caller that may not know the assumptions of a claim keeps that state
outside `Claim` and refuses such a claim before this check, as evidentc's requirement checker
does: there, forgetting what is known about a claim never turns "unmet" into "met". What
remains there too is a caller that states "no assumption" falsely. An assumption is a name, a
string compared exactly with the names a requirement allows; names have no canonical form. No
check decides whether an allowed assumption holds, and none reads a conclusion that rests on a
tested claim and on an assumed claim together as anything but `unknown`. The reasons of refusal
(`Requirement.refusals`) are per claim: they do not say which claim each reason is about.

A subject is a label with equality: the model does not interpret it, and two subjects that
are spelled differently are different. There is no claim "about every subject": a refuted
claim fails the requirements with its id and its subject and no other (a deliberate limit), so
a refutation of a property of a model does not fail a requirement on that property of the
generated code, and a requirement on each subject has to be written. Evidence about a subject
is not reused implicitly by a derivation: `deriveFrom` reads only claims that name no subject
(`deriveFrom_filter_no_subject`), and a conclusion of `derive`, which names none, is at most
`unknown` when a premise names one (`derive_status_le_unknown`). The explicit forms
`deriveAbout` and `deriveFromAbout` state the subject of the conclusion and name each premise
by its id and subject; that such a transfer is justified (for example, that the generated code
realizes the model) is outside the model and must itself be a premise. A conclusion records
its premises as text, `id` or `id@subject` (`Claim.key`), which is ambiguous for an id that
contains `@`. Conclusions with supports, supports and requirements on supports are keyed by
id only: they carry no subject, and their inventory (`Inventory`) is by id. A claim about a
subject therefore becomes a support that is at most `unknown` (`Claim.support`,
`Claim.support_status_le_unknown`), so that a requirement on supports for more than `unknown`,
which names no subject, is not met by evidence about one; a claim with no subject becomes a
support with its own status (`Claim.support_of_no_subject`). The checks of claims
(`check`, `checkAllowing` and their inventory forms) do not go through `Claim.support`: they
read the status of the claim itself, for the claims with the subject of the requirement.

The namespace is `Evident.Verification.Assurance`, the name of this module, so that its names
(`Claim`, `check`) do not collide with a model's own when `Evident` is opened. The entry module
`Evident.Assurance` exports the main ones under shorter names.
-/

namespace Evident.Verification.Assurance

/-- The status of a claim: the generator's record of the evidence, not a guarantee.

* `proven`: a theorem in the model proves it;
* `tested`: checked on finitely many inputs, or for an external implementation;
* `assumed`: relies on a documented specification or tool behaviour;
* `unknown`: not established;
* `refuted`: a counterexample was found.

The precedence `a ≤ b` reads "`b` is at least as strong as `a`":

```
          proven
         /      \
     tested    assumed
         \      /
          unknown
             |
          refuted
```

`proven` is the top. `tested` and `assumed` are incomparable, because a test covers a
stated range of inputs and an assumption covers what a specification promises; neither
range contains the other. `unknown` is below both: it establishes nothing, and any
established status is at least that. `refuted` is the bottom: a counterexample is less
support than no evidence at all. Placing `refuted` at the bottom makes the status of a
conclusion the greatest lower bound of its premises' statuses (`Status.meet`), so a
refuted premise yields a refuted conclusion without a special case. A refuted conclusion
here means that this derivation is refuted (one of its premises is false), not that the
negation of the conclusion is proven.

The level `unknown` is therefore reached by every status except `refuted`, and the level
`refuted` by every status. Reaching the level is one of the two things a requirement asks: a
claim that carries an assumption that the requirement does not allow fails it at any level
(`Requirement.Satisfied`, `Requirement.SatisfiedAllowing`). -/
inductive Status where
  | proven
  | tested
  | assumed
  | unknown
  | refuted
  deriving DecidableEq, Repr

namespace Status

/-- `a.ble b`: `b` is at least as strong as `a` (the diagram on `Status`). -/
def ble : Status → Status → Bool
  | .refuted, _ => true
  | .unknown, .refuted => false
  | .unknown, _ => true
  | .tested, .tested => true
  | .tested, .proven => true
  | .assumed, .assumed => true
  | .assumed, .proven => true
  | .proven, .proven => true
  | _, _ => false

instance : LE Status := ⟨fun a b => a.ble b = true⟩

instance (a b : Status) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.ble b = true))

theorem le_refl (a : Status) : a ≤ a := by cases a <;> decide

theorem le_trans {a b c : Status} : a ≤ b → b ≤ c → a ≤ c := by
  cases a <;> cases b <;> cases c <;> decide

theorem le_antisymm {a b : Status} : a ≤ b → b ≤ a → a = b := by
  cases a <;> cases b <;> decide

/-- Tested and assumed are incomparable. -/
theorem tested_assumed_incomparable :
    ¬ Status.tested ≤ .assumed ∧ ¬ Status.assumed ≤ .tested := by
  decide

/-- The precedence is not total. -/
theorem not_total : ¬ ∀ a b : Status, a ≤ b ∨ b ≤ a := fun h => by
  have := h .tested .assumed
  revert this
  decide

theorem refuted_le (a : Status) : Status.refuted ≤ a := by cases a <;> decide

theorem le_proven (a : Status) : a ≤ Status.proven := by cases a <;> decide

/-- The greatest lower bound of two statuses: the strongest status that neither exceeds. -/
def meet : Status → Status → Status
  | .refuted, _ => .refuted
  | _, .refuted => .refuted
  | .proven, s => s
  | s, .proven => s
  | .tested, .tested => .tested
  | .assumed, .assumed => .assumed
  | _, _ => .unknown

theorem meet_le_left (a b : Status) : a.meet b ≤ a := by cases a <;> cases b <;> decide

theorem meet_le_right (a b : Status) : a.meet b ≤ b := by cases a <;> cases b <;> decide

theorem le_meet {a b c : Status} : c ≤ a → c ≤ b → c ≤ a.meet b := by
  cases a <;> cases b <;> cases c <;> decide

end Status

/-- A claim: an id (unique within a set of claims), a status, its evidence (a theorem
name, or the program, platform and inputs of a test), its scope (what exactly is claimed,
and where it stops), the keys of the claims it was derived from (`Claim.key`: the id of a
premise with no subject, `id@subject` of a premise about a subject), and the names of the
assumptions it rests on. A claim read from a manifest has no premises and no
assumptions; an `assumed` claim is itself an assumption, named by its id
(`Claim.carried`). The `subject` says what the claim is about (for example a model, or the
code generated from it), or is `none`; it is a label that is compared for equality and not
interpreted, and a requirement reads the claims with its own subject only
(`Requirement.Reads`). -/
structure Claim where
  id : String
  status : Status
  evidence : String
  scope : String
  premises : List String
  assumptions : List String
  subject : Option String := none
  deriving Repr

/-- The assumptions that a claim passes on to a conclusion derived from it: its own id
when it is `assumed`, then its named assumptions. -/
def Claim.carried (c : Claim) : List String :=
  (if c.status = .assumed then [c.id] else []) ++ c.assumptions

/-- A claim carries nothing exactly when it is not `assumed` and names no assumption. The two
ways of resting on an assumption are read together everywhere: by `check`, by `checkAllowing`
and by a derivation. -/
theorem Claim.carried_eq_nil_iff {c : Claim} :
    c.carried = [] ↔ c.status ≠ .assumed ∧ c.assumptions = [] := by
  by_cases h : c.status = .assumed <;> simp [Claim.carried, h]

/-! ## Combination -/

/-- The meet of the premises' statuses, `proven` for no premise. -/
def meetAll (ps : List Claim) : Status :=
  ps.foldr (fun p s => p.status.meet s) .proven

/-- The status of a conclusion derived from the premises `ps`: the greatest lower bound
of their statuses. A conclusion with no premise is `unknown`, not `proven`: nothing
supports it. A derivation step that is not immediate (more than chaining the premises)
must itself be one of the premises. -/
def combineStatus (ps : List Claim) : Status :=
  if ps.isEmpty then .unknown else meetAll ps

/-- The assumptions of a conclusion derived from `ps`: everything each premise carries
(`Claim.carried`), in the order of the premises. -/
def combineAssumptions (ps : List Claim) : List String :=
  ps.flatMap Claim.carried

/-- The key of a claim as text, as a conclusion records its premises: the id of a claim with
no subject, and `id@subject` for a claim about a subject. -/
def Claim.key (c : Claim) : String :=
  match c.subject with
  | none => c.id
  | some s => c.id ++ "@" ++ s

/-- The conclusion `id` about `subject`, derived from the premises `ps`, which may be about
other subjects or about none. This is the explicit transfer of evidence from one subject to
another: whoever calls it states the subject of the conclusion, and the conclusion records
the key of each premise (`Claim.key`). Its status is the greatest lower bound of the
premises' statuses (`combineStatus`). -/
def deriveAbout (subject : Option String) (id evidence scope : String) (ps : List Claim) :
    Claim where
  id := id
  status := combineStatus ps
  evidence := evidence
  scope := scope
  premises := ps.map Claim.key
  assumptions := combineAssumptions ps
  subject := subject

/-- The conclusion `id`, with no subject, derived from the premises `ps`. Evidence about a
subject is not reused implicitly: when a premise names a subject, the conclusion is at most
`unknown` (`derive_status_le_unknown`), and `refuted` when a premise is refuted, so that it is
never stronger than a premise (`derive_status_le`). For premises that name no subject it is
`deriveAbout none` (`derive_eq_deriveAbout`). A conclusion that rests on evidence about a
subject is stated with `deriveAbout`. -/
def derive (id evidence scope : String) (ps : List Claim) : Claim where
  id := id
  status :=
    if ps.all (·.subject.isNone) then combineStatus ps else (combineStatus ps).meet .unknown
  evidence := evidence
  scope := scope
  premises := ps.map Claim.key
  assumptions := combineAssumptions ps

/-- The claims of `cs` with the id `k.1` and the subject `k.2`, in the order of `cs`. -/
def recordsWith (cs : List Claim) (k : String × Option String) : List Claim :=
  cs.filter fun c => c.id == k.1 && c.subject == k.2

/-- The conclusion `id` about `subject`, derived from the claims of `cs` named by the keys
`premises` (id and subject, matched exactly), or `none` when no claim has one of the keys: a
missing premise is refused, not dropped. Every claim with a key is a premise, so with two
records under one key the weakest decides, the result does not depend on the order of `cs`
(`deriveFromAbout_status_perm`), and a refuted record is not hidden
(`deriveFromAbout_refuted`). -/
def deriveFromAbout (cs : List Claim) (id : String) (subject : Option String)
    (evidence scope : String) (premises : List (String × Option String)) : Option Claim :=
  if premises.all fun k => !(recordsWith cs k).isEmpty then
    some (deriveAbout subject id evidence scope (premises.flatMap (recordsWith cs)))
  else none

/-- The conclusion `id`, with no subject, derived from the claims of `cs` with no subject
named by `premiseIds`, or `none` when one of them is missing: a missing premise is refused,
not dropped. A claim about a subject is not read; a conclusion that rests on one is stated
with `deriveFromAbout`. -/
def deriveFrom (cs : List Claim) (id evidence scope : String) (premiseIds : List String) :
    Option Claim :=
  deriveFromAbout cs id none evidence scope (premiseIds.map (·, none))

/-- The derivation by id alone, whatever the subjects, reading the first claim with each id.
No derivation uses it. It is what `deriveFrom` was before claims could name a subject, and it
is defined to state that nothing changes for claims that name none and whose ids are
pairwise distinct (`deriveFrom_eq_deriveFromById`). -/
def deriveFromById (cs : List Claim) (id evidence scope : String) (premiseIds : List String) :
    Option Claim :=
  (premiseIds.mapM fun i => cs.find? (·.id == i)).map (derive id evidence scope)

theorem meetAll_le {ps : List Claim} {p : Claim} (h : p ∈ ps) : meetAll ps ≤ p.status := by
  induction ps with
  | nil => cases h
  | cons q qs ih =>
    simp only [meetAll, List.foldr_cons] at *
    cases h with
    | head => exact Status.meet_le_left _ _
    | tail _ h => exact Status.le_trans (Status.meet_le_right _ _) (ih h)

theorem le_meetAll {ps : List Claim} {s : Status} (h : ∀ p ∈ ps, s ≤ p.status) :
    s ≤ meetAll ps := by
  induction ps with
  | nil => exact Status.le_proven s
  | cons q qs ih =>
    simp only [meetAll, List.foldr_cons] at *
    exact Status.le_meet (h q (List.mem_cons_self ..))
      (ih fun p hp => h p (List.mem_cons_of_mem _ hp))

/-- A conclusion is never stronger than any of its premises. -/
theorem combineStatus_le {ps : List Claim} {p : Claim} (h : p ∈ ps) :
    combineStatus ps ≤ p.status := by
  have : ps.isEmpty = false := by cases ps <;> simp_all
  simp only [combineStatus, this]
  exact meetAll_le h

/-- A conclusion with premises is as strong as every status that no premise is below: it
is not weakened more than its weakest premise requires. -/
theorem le_combineStatus {ps : List Claim} {s : Status} (hne : ps ≠ [])
    (h : ∀ p ∈ ps, s ≤ p.status) : s ≤ combineStatus ps := by
  have : ps.isEmpty = false := by cases ps <;> simp_all
  simp only [combineStatus, this]
  exact le_meetAll h

/-- Security: a refuted premise makes the conclusion refuted. -/
theorem combineStatus_refuted {ps : List Claim} {p : Claim} (h : p ∈ ps)
    (hr : p.status = .refuted) : combineStatus ps = .refuted := by
  have := combineStatus_le h
  rw [hr] at this
  exact Status.le_antisymm this (Status.refuted_le _)

/-- Security: no silent weakening. If one premise is below a status `req`, then so is the
conclusion. -/
theorem no_silent_weakening {ps : List Claim} {p : Claim} {req : Status} (h : p ∈ ps)
    (hp : ¬ req ≤ p.status) : ¬ req ≤ combineStatus ps :=
  fun hc => hp (Status.le_trans hc (combineStatus_le h))

/-- Security: the conclusion carries the union of its premises' assumptions. -/
theorem combineAssumptions_superset {ps : List Claim} {p : Claim} {a : String} (h : p ∈ ps)
    (ha : a ∈ p.assumptions) : a ∈ combineAssumptions ps := by
  simp only [combineAssumptions, List.mem_flatMap, Claim.carried, List.mem_append]
  exact ⟨p, h, .inr ha⟩

/-- Security: an `assumed` premise becomes a named assumption of the conclusion. -/
theorem combineAssumptions_assumed {ps : List Claim} {p : Claim} (h : p ∈ ps)
    (ha : p.status = .assumed) : p.id ∈ combineAssumptions ps := by
  simp only [combineAssumptions, List.mem_flatMap, Claim.carried, List.mem_append, ha]
  exact ⟨p, h, .inl (by simp [ha])⟩

/-- Nothing else is carried: each assumption of the conclusion comes from a premise. -/
theorem mem_combineAssumptions {ps : List Claim} {a : String} :
    a ∈ combineAssumptions ps ↔ ∃ p ∈ ps, a ∈ p.carried := by
  simp [combineAssumptions]

/-! ### Derivation and subjects -/

theorem Status.meet_left_comm (a b c : Status) : a.meet (b.meet c) = b.meet (a.meet c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem meetAll_perm {ps ps' : List Claim} (h : ps.Perm ps') : meetAll ps = meetAll ps' := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [meetAll, List.foldr_cons] at *; rw [ih]
  | swap => simp only [meetAll, List.foldr_cons]; exact Status.meet_left_comm ..
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- The status of a conclusion does not depend on the order of its premises. -/
theorem combineStatus_perm {ps ps' : List Claim} (h : ps.Perm ps') :
    combineStatus ps = combineStatus ps' := by
  have he : ps.isEmpty = ps'.isEmpty := by
    have := h.length_eq
    cases ps <;> cases ps' <;> simp_all
  simp only [combineStatus, he, meetAll_perm h]

/-- A conclusion of `derive` carries no subject, whatever the subjects of its premises. -/
theorem derive_subject (id evidence scope : String) (ps : List Claim) :
    (derive id evidence scope ps).subject = none := rfl

/-- A conclusion of `derive` carries the assumptions of all its premises
(`combineAssumptions_superset`, `combineAssumptions_assumed`), whatever their subjects. -/
theorem derive_assumptions (id evidence scope : String) (ps : List Claim) :
    (derive id evidence scope ps).assumptions = combineAssumptions ps := rfl

/-- A conclusion of `deriveAbout` carries the assumptions of all its premises. -/
theorem deriveAbout_assumptions (subject : Option String) (id evidence scope : String)
    (ps : List Claim) :
    (deriveAbout subject id evidence scope ps).assumptions = combineAssumptions ps := rfl

/-- Compatibility: for premises that name no subject, `derive` is `deriveAbout none`: its
status is `combineStatus`, as before claims could name a subject. -/
theorem derive_eq_deriveAbout {ps : List Claim} (h : ∀ p ∈ ps, p.subject = none)
    (id evidence scope : String) :
    derive id evidence scope ps = deriveAbout none id evidence scope ps := by
  have hall : ps.all (·.subject.isNone) = true :=
    List.all_eq_true.2 fun p hp => by simp [h p hp]
  simp [derive, deriveAbout, hall]

/-- A conclusion of `derive` is never stronger than `combineStatus` of its premises, so never
stronger than any premise (`combineStatus_le`). -/
theorem derive_status_le (id evidence scope : String) (ps : List Claim) :
    (derive id evidence scope ps).status ≤ combineStatus ps := by
  simp only [derive]
  split
  · exact Status.le_refl _
  · exact Status.meet_le_left _ _

/-- Security: evidence about a subject is not reused implicitly. A conclusion of `derive`,
which has no subject, is at most `unknown` when one of its premises names a subject. -/
theorem derive_status_le_unknown {ps : List Claim} {p : Claim} (hp : p ∈ ps)
    (hs : p.subject ≠ none) (id evidence scope : String) :
    (derive id evidence scope ps).status ≤ .unknown := by
  have hall : ps.all (·.subject.isNone) = false :=
    List.all_eq_false.2 ⟨p, hp, by cases h : p.subject <;> simp_all⟩
  simp only [derive, hall, Bool.false_eq_true, ↓reduceIte]
  exact Status.meet_le_right _ _

theorem recordsWith_perm {cs cs' : List Claim} (hp : cs.Perm cs') (k : String × Option String) :
    (recordsWith cs k).Perm (recordsWith cs' k) :=
  hp.filter _

/-- The conclusion of `deriveFromAbout` carries the stated subject. -/
theorem deriveFromAbout_subject {cs : List Claim} {id evidence scope : String}
    {subject : Option String} {premises : List (String × Option String)} {d : Claim}
    (h : deriveFromAbout cs id subject evidence scope premises = some d) :
    d.subject = subject := by
  simp only [deriveFromAbout] at h
  split at h
  · cases h; rfl
  · cases h

/-- The status of the conclusion of `deriveFromAbout` does not depend on the order of the
claims. -/
theorem deriveFromAbout_status_perm {cs cs' : List Claim} (hp : cs.Perm cs') (id : String)
    (subject : Option String) (evidence scope : String)
    (premises : List (String × Option String)) :
    (deriveFromAbout cs id subject evidence scope premises).map (·.status) =
      (deriveFromAbout cs' id subject evidence scope premises).map (·.status) := by
  have hflat : (premises.flatMap (recordsWith cs)).Perm (premises.flatMap (recordsWith cs')) := by
    induction premises with
    | nil => exact .refl _
    | cons k ks ih =>
      simp only [List.flatMap_cons]
      exact (recordsWith_perm hp k).append ih
  have hempty : ∀ k, (recordsWith cs k).isEmpty = (recordsWith cs' k).isEmpty := fun k => by
    have := (recordsWith_perm hp k).length_eq
    cases h1 : recordsWith cs k <;> cases h2 : recordsWith cs' k <;> simp_all
  simp only [deriveFromAbout, hempty]
  split
  · simp only [Option.map_some, deriveAbout, combineStatus_perm hflat]
  · rfl

theorem mem_flatMap_recordsWith {cs : List Claim} {premises : List (String × Option String)}
    {c : Claim} (hc : c ∈ cs) (hk : (c.id, c.subject) ∈ premises) :
    c ∈ premises.flatMap (recordsWith cs) :=
  List.mem_flatMap.2 ⟨_, hk, List.mem_filter.2 ⟨hc, by simp⟩⟩

/-- The conclusion of `deriveFromAbout` is never stronger than any claim with the key of a
premise: every record with the key is read, not the first. -/
theorem deriveFromAbout_status_le {cs : List Claim} {id evidence scope : String}
    {subject : Option String} {premises : List (String × Option String)} {d c : Claim}
    (h : deriveFromAbout cs id subject evidence scope premises = some d) (hc : c ∈ cs)
    (hk : (c.id, c.subject) ∈ premises) : d.status ≤ c.status := by
  simp only [deriveFromAbout] at h
  split at h
  · cases h
    exact combineStatus_le (mem_flatMap_recordsWith hc hk)
  · cases h

/-- Security: a refuted claim with the key of a premise makes the conclusion of
`deriveFromAbout` refuted, whatever the other claims with that key say and wherever it
stands. -/
theorem deriveFromAbout_refuted {cs : List Claim} {id evidence scope : String}
    {subject : Option String} {premises : List (String × Option String)} {d c : Claim}
    (h : deriveFromAbout cs id subject evidence scope premises = some d) (hc : c ∈ cs)
    (hk : (c.id, c.subject) ∈ premises) (hr : c.status = .refuted) : d.status = .refuted := by
  have hle := deriveFromAbout_status_le h hc hk
  rw [hr] at hle
  exact Status.le_antisymm hle (Status.refuted_le _)

/-- Security: the conclusion of `deriveFromAbout` carries everything that each claim with the
key of a premise passes on: its named assumptions, and its id when it is `assumed`. -/
theorem deriveFromAbout_carries {cs : List Claim} {id evidence scope : String}
    {subject : Option String} {premises : List (String × Option String)} {d c : Claim}
    (h : deriveFromAbout cs id subject evidence scope premises = some d) (hc : c ∈ cs)
    (hk : (c.id, c.subject) ∈ premises) {a : String} (ha : a ∈ c.carried) :
    a ∈ d.assumptions := by
  simp only [deriveFromAbout] at h
  split at h
  · cases h
    exact mem_combineAssumptions.2 ⟨c, mem_flatMap_recordsWith hc hk, ha⟩
  · cases h

/-- The status of the conclusion of `deriveFromAbout` does not depend on the order in which
the premises are named. -/
theorem deriveFromAbout_status_perm_premises (cs : List Claim) (id : String)
    (subject : Option String) (evidence scope : String)
    {premises premises' : List (String × Option String)} (hp : premises.Perm premises') :
    (deriveFromAbout cs id subject evidence scope premises).map (·.status) =
      (deriveFromAbout cs id subject evidence scope premises').map (·.status) := by
  have hall : (premises.all fun k => !(recordsWith cs k).isEmpty) =
      premises'.all fun k => !(recordsWith cs k).isEmpty :=
    Bool.eq_iff_iff.2 (by simp only [List.all_eq_true, hp.mem_iff])
  simp only [deriveFromAbout, hall]
  split
  · simp only [Option.map_some, deriveAbout, combineStatus_perm (hp.flatMap_right _)]
  · rfl

/-- The limit of a derivation, which has no inventory: removing the refuted claim of two claims
under one key turns a refuted conclusion into a proven one. -/
theorem deriveFromAbout_refutation_deleted (x e s : String) :
    (deriveFromAbout [⟨x, .refuted, e, s, [], [], none⟩, ⟨x, .proven, e, s, [], [], none⟩]
        x none e s [(x, none)]).map (·.status) = some .refuted ∧
      (deriveFromAbout [⟨x, .proven, e, s, [], [], none⟩]
        x none e s [(x, none)]).map (·.status) = some .proven := by
  simp [deriveFromAbout, recordsWith, deriveAbout, combineStatus, meetAll, Status.meet]

/-- Security: `deriveFrom` does not read a claim that names a subject: it gives the same
conclusion from the claims of `cs` that name none. -/
theorem deriveFrom_filter_no_subject (cs : List Claim) (id evidence scope : String)
    (premiseIds : List String) :
    deriveFrom (cs.filter (·.subject.isNone)) id evidence scope premiseIds =
      deriveFrom cs id evidence scope premiseIds := by
  have hk : ∀ k : String × Option String, k.2 = none →
      recordsWith (cs.filter (·.subject.isNone)) k = recordsWith cs k := fun k hk => by
    simp only [recordsWith, List.filter_filter, hk]
    congr 1
    funext c
    cases c.subject <;> simp
  have hall : ∀ k ∈ premiseIds.map (·, (none : Option String)), k.2 = none := fun k hk => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hk
    rfl
  have hks : ∀ ks : List (String × Option String), (∀ k ∈ ks, k.2 = none) →
      (ks.all fun k => !(recordsWith (cs.filter (·.subject.isNone)) k).isEmpty) =
          (ks.all fun k => !(recordsWith cs k).isEmpty) ∧
        ks.flatMap (recordsWith (cs.filter (·.subject.isNone))) =
          ks.flatMap (recordsWith cs) := by
    intro ks
    induction ks with
    | nil => exact fun _ => ⟨rfl, rfl⟩
    | cons k ks ih =>
      intro h
      have ih := ih fun k hk => h k (List.mem_cons_of_mem _ hk)
      have hk := hk k (h k (List.mem_cons_self ..))
      exact ⟨by rw [List.all_cons, List.all_cons, hk, ih.1],
        by rw [List.flatMap_cons, List.flatMap_cons, hk, ih.2]⟩
  simp only [deriveFrom, deriveFromAbout, (hks _ hall).1, (hks _ hall).2]

/-- Security: `deriveFromAbout` reads only the claims with the key of a premise, id and subject
matched exactly: it gives the same conclusion from the claims of `cs` whose key is one of
`premises`. A claim with the id of a premise and another subject, or none, is not read. -/
theorem deriveFromAbout_filter_keys (cs : List Claim) (id : String) (subject : Option String)
    (evidence scope : String) (premises : List (String × Option String)) :
    deriveFromAbout (cs.filter fun c => premises.contains (c.id, c.subject)) id subject
        evidence scope premises =
      deriveFromAbout cs id subject evidence scope premises := by
  have hk : ∀ k ∈ premises,
      recordsWith (cs.filter fun c => premises.contains (c.id, c.subject)) k =
        recordsWith cs k := fun k hk => by
    simp only [recordsWith, List.filter_filter]
    refine List.filter_congr fun c _ => ?_
    by_cases h : (c.id == k.1 && c.subject == k.2) = true
    · have h' := h
      simp only [Bool.and_eq_true, beq_iff_eq] at h'
      have hmem : (c.id, c.subject) ∈ premises := by
        rw [show (c.id, c.subject) = k from Prod.ext h'.1 h'.2]
        exact hk
      simp [h, hmem]
    · simp [h]
  have hks : ∀ ks : List (String × Option String), (∀ k ∈ ks, k ∈ premises) →
      (ks.all fun k =>
          !(recordsWith (cs.filter fun c => premises.contains (c.id, c.subject)) k).isEmpty) =
          (ks.all fun k => !(recordsWith cs k).isEmpty) ∧
        ks.flatMap (recordsWith (cs.filter fun c => premises.contains (c.id, c.subject))) =
          ks.flatMap (recordsWith cs) := by
    intro ks
    induction ks with
    | nil => exact fun _ => ⟨rfl, rfl⟩
    | cons k ks ih =>
      intro h
      have ih := ih fun k hk => h k (List.mem_cons_of_mem _ hk)
      have hk := hk k (h k (List.mem_cons_self ..))
      exact ⟨by rw [List.all_cons, List.all_cons, hk, ih.1],
        by rw [List.flatMap_cons, List.flatMap_cons, hk, ih.2]⟩
  simp only [deriveFromAbout, (hks _ fun _ h => h).1, (hks _ fun _ h => h).2]

private theorem recordsWith_none_eq_find {cs : List Claim} (hnd : (cs.map (·.id)).Nodup)
    (hs : ∀ c ∈ cs, c.subject = none) (i : String) :
    recordsWith cs (i, none) = (cs.find? (·.id == i)).toList := by
  induction cs with
  | nil => rfl
  | cons a as ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    have ha : a.subject = none := hs a (List.mem_cons_self ..)
    have ih := ih hnd.2 fun c hc => hs c (List.mem_cons_of_mem _ hc)
    by_cases hai : a.id = i
    · simp only [recordsWith]
      simp [hai, ha]
      intro c hc hci
      exact absurd (by rw [hai, ← hci]; exact List.mem_map_of_mem (f := (·.id)) hc) hnd.1
    · simp [recordsWith, hai] at ih ⊢
      exact ih

private theorem mapM_option_eq {α β : Type} (g : α → Option β) (l : List α) :
    l.mapM g =
      if l.all (fun a => (g a).isSome) then some (l.flatMap fun a => (g a).toList)
      else none := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.mapM_cons, ih]
    cases hga : g a with
    | none => simp [hga]
    | some b => split <;> simp_all

/-- Compatibility: for claims that name no subject and whose ids are pairwise distinct,
`deriveFrom` is the derivation by id alone, which reads the first claim with each id. -/
theorem deriveFrom_eq_deriveFromById {cs : List Claim} (hnd : (cs.map (·.id)).Nodup)
    (hs : ∀ c ∈ cs, c.subject = none) (id evidence scope : String)
    (premiseIds : List String) :
    deriveFrom cs id evidence scope premiseIds =
      deriveFromById cs id evidence scope premiseIds := by
  have hsub : ∀ p ∈ premiseIds.flatMap (fun i => (cs.find? (·.id == i)).toList),
      p.subject = none := fun p hp => by
    obtain ⟨i, _, hpi⟩ := List.mem_flatMap.1 hp
    exact hs p (List.mem_of_find?_eq_some (by simpa using hpi))
  simp only [deriveFrom, deriveFromAbout, deriveFromById, mapM_option_eq, List.all_map,
    List.flatMap_map, Function.comp_def, recordsWith_none_eq_find hnd hs]
  split <;> simp_all [derive_eq_deriveAbout hsub]

/-! ## Requirement profiles -/

/-- A requirement: the claim `claim` about `subject` must reach the status `required`, the
level. The key of a requirement is the pair of its id and its subject, matched exactly
(`Requirement.Reads`): with `subject = none` it reads the claims that name no subject, and
with `subject = some s` the claims about `s`. Which assumptions the claim may carry is the
other half of a requirement, and it is not a field here: `check` allows none
(`Requirement.Satisfied`), and `checkAllowing` takes the list with the requirement
(`AllowingRequirement`). -/
structure Requirement where
  claim : String
  required : Status
  subject : Option String := none
  deriving DecidableEq, Repr

/-- A requirement profile, for example "bit-exact determinism proven". -/
abbrev Profile := List Requirement

/-- `r` reads the claim `c`: `c` has the id and the subject of `r`. -/
def Requirement.Reads (r : Requirement) (c : Claim) : Prop :=
  c.id = r.claim ∧ c.subject = r.subject

/-- The computable form of `Requirement.Reads`. -/
def Requirement.reads (r : Requirement) (c : Claim) : Bool :=
  c.id == r.claim && c.subject == r.subject

theorem Requirement.reads_iff (r : Requirement) (c : Claim) : r.reads c = true ↔ r.Reads c := by
  simp [reads, Reads]

/-- The level of `r` alone: `r` reads some claim of `cs` (one with the id `r.claim` and the
subject `r.subject`), and every claim of `cs` that it reads is at least as strong as
`r.required`. The assumptions that the claims carry are not read. No check uses it: it is the
half of `Requirement.Satisfied` and of `Requirement.SatisfiedAllowing` that is about the status
(`Requirement.Satisfied.satisfiedLevel`, `Requirement.SatisfiedAllowing.satisfiedLevel`). -/
def Requirement.SatisfiedLevel (cs : List Claim) (r : Requirement) : Prop :=
  (∃ c ∈ cs, r.Reads c) ∧ ∀ c ∈ cs, r.Reads c → r.required ≤ c.status

/-- The computable form of `Requirement.SatisfiedLevel`. -/
def Requirement.holdsLevel (cs : List Claim) (r : Requirement) : Bool :=
  cs.any r.reads && cs.all fun c => !r.reads c || r.required.ble c.status

theorem Requirement.holdsLevel_iff (cs : List Claim) (r : Requirement) :
    r.holdsLevel cs = true ↔ r.SatisfiedLevel cs := by
  simp only [holdsLevel, SatisfiedLevel, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', reads_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun c hc hid => (h2 c hc).resolve_left fun hne => by
      rw [(r.reads_iff c).2 hid] at hne; cases hne⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun c hc => ?_⟩
    by_cases hid : r.reads c = true
    · exact .inr (h2 c hc ((r.reads_iff c).1 hid))
    · exact .inl (by simpa using hid)

instance (cs : List Claim) (r : Requirement) : Decidable (r.SatisfiedLevel cs) :=
  decidable_of_iff _ (r.holdsLevel_iff cs)

/-- `r` is satisfied by `cs`: `r` reads some claim of `cs` (one with the id `r.claim` and the
subject `r.subject`), and every claim of `cs` that it reads is at least as strong as
`r.required` and carries no assumption (`Claim.carried`: it is not `assumed`, and it names
none). No assumption is allowed: it is `Requirement.SatisfiedAllowing` with the empty list
(`Requirement.satisfied_iff_satisfiedAllowing_nil`). The level and the assumptions are
independent: a requirement for `assumed` does not allow an `assumed` claim
(`Requirement.not_satisfied_of_assumed`); a requirement that accepts an assumption names it, with
`checkAllowing`.

An id and a subject name one proposition, so two claims with one id and one subject are two
records about the same proposition, and the weakest of them decides: the check does not rest on
the convention that ids are unique, which it does not verify. In particular a refuted claim that
`r` reads fails every requirement on it except one for `refuted`
(`Requirement.not_satisfied_of_refuted`), wherever it stands in `cs`
(`Requirement.satisfied_perm`). A claim with the id and another subject is not read. -/
def Requirement.Satisfied (cs : List Claim) (r : Requirement) : Prop :=
  (∃ c ∈ cs, r.Reads c) ∧ ∀ c ∈ cs, r.Reads c → r.required ≤ c.status ∧ c.carried = []

/-- The computable form of `Requirement.Satisfied`. -/
def Requirement.holds (cs : List Claim) (r : Requirement) : Bool :=
  cs.any r.reads && cs.all fun c =>
    !r.reads c || (r.required.ble c.status && c.carried.isEmpty)

theorem Requirement.holds_iff (cs : List Claim) (r : Requirement) :
    r.holds cs = true ↔ r.Satisfied cs := by
  simp only [holds, Satisfied, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', reads_iff, List.isEmpty_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun c hc hid => (h2 c hc).resolve_left fun hne => by
      rw [(r.reads_iff c).2 hid] at hne; cases hne⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun c hc => ?_⟩
    by_cases hid : r.reads c = true
    · exact .inr (h2 c hc ((r.reads_iff c).1 hid))
    · exact .inl (by simpa using hid)

instance (cs : List Claim) (r : Requirement) : Decidable (r.Satisfied cs) :=
  decidable_of_iff _ (r.holds_iff cs)

/-- The check is at most as permissive as the level alone: what it adds is that no claim that
the requirement reads carries an assumption. -/
theorem Requirement.Satisfied.satisfiedLevel {cs : List Claim} {r : Requirement}
    (h : r.Satisfied cs) : r.SatisfiedLevel cs :=
  ⟨h.1, fun c hc hid => (h.2 c hc hid).1⟩

/-- Compatibility: when no claim of `cs` that `r` reads carries an assumption, the check and the
level alone are the same. -/
theorem Requirement.satisfied_iff_satisfiedLevel {cs : List Claim} {r : Requirement}
    (hno : ∀ c ∈ cs, r.Reads c → c.carried = []) :
    r.Satisfied cs ↔ r.SatisfiedLevel cs :=
  ⟨Satisfied.satisfiedLevel,
    fun h => ⟨h.1, fun c hc hid => ⟨h.2 c hc hid, hno c hc hid⟩⟩⟩

/-- Compatibility for a required status of `proven` or `tested`: when no claim of `cs` that `r`
reads names an assumption (`Claim.assumptions`), the check and the level alone are the same. A
claim that `r` reads may be `assumed`, and so carry its own id: it fails both, since `assumed`
is below neither `proven` nor `tested`. -/
theorem Requirement.satisfied_iff_satisfiedLevel_of_floor {cs : List Claim} {r : Requirement}
    (hreq : r.required = .proven ∨ r.required = .tested)
    (hno : ∀ c ∈ cs, r.Reads c → c.assumptions = []) :
    r.Satisfied cs ↔ r.SatisfiedLevel cs := by
  refine ⟨Satisfied.satisfiedLevel, fun h => ⟨h.1, fun c hc hid => ⟨h.2 c hc hid, ?_⟩⟩⟩
  refine Claim.carried_eq_nil_iff.2 ⟨fun hs => ?_, hno c hc hid⟩
  have hle := h.2 c hc hid
  rw [hs] at hle
  rcases hreq with hr | hr <;> rw [hr] at hle <;> exact absurd hle (by decide)

/-- Security, no assumption is allowed: a claim that a requirement reads and that carries an
assumption fails it, whatever its status, whatever the level required and whatever the other
claims that it reads say. -/
theorem Requirement.not_satisfied_of_carried {cs : List Claim} {r : Requirement} {c : Claim}
    (hc : c ∈ cs) (hid : r.Reads c) (hne : c.carried ≠ []) : ¬ r.Satisfied cs :=
  fun h => hne (h.2 c hc hid).2

/-- Security: an `assumed` claim that a requirement reads fails it, for every level required:
`assumed`, `unknown` and `refuted` included. Asking for the level `assumed` does not allow an
assumption. -/
theorem Requirement.not_satisfied_of_assumed {cs : List Claim} {r : Requirement} {c : Claim}
    (hc : c ∈ cs) (hid : r.Reads c) (hs : c.status = .assumed) : ¬ r.Satisfied cs :=
  not_satisfied_of_carried hc hid fun h => (Claim.carried_eq_nil_iff.1 h).1 hs

/-- Security: a claim that a requirement reads and that names an assumption fails it, whatever
its status and the level required. -/
theorem Requirement.not_satisfied_of_assumptions {cs : List Claim} {r : Requirement} {c : Claim}
    (hc : c ∈ cs) (hid : r.Reads c) (ha : c.assumptions ≠ []) : ¬ r.Satisfied cs :=
  not_satisfied_of_carried hc hid fun h => ha (Claim.carried_eq_nil_iff.1 h).2

/-- Security: a refuted claim that a requirement reads (one with its id and its subject) fails
it, whatever the other claims that it reads say and wherever the refuted claim stands (the
level `refuted` is reached by every status, so it is excepted). -/
theorem Requirement.not_satisfied_of_refuted {cs : List Claim} {r : Requirement} {c : Claim}
    (hc : c ∈ cs) (hid : r.Reads c) (hr : c.status = .refuted)
    (hreq : r.required ≠ .refuted) : ¬ r.Satisfied cs := fun h => by
  have hle := (h.2 c hc hid).1
  rw [hr] at hle
  exact hreq (Status.le_antisymm hle (Status.refuted_le _))

/-- A requirement is satisfied by a list of claims exactly when it is satisfied by any
reordering of it. -/
theorem Requirement.satisfied_perm {cs cs' : List Claim} {r : Requirement} (hp : cs.Perm cs') :
    r.Satisfied cs ↔ r.Satisfied cs' := by
  simp only [Satisfied, hp.mem_iff]

/-- The first-claim reading of a requirement: the first claim of `cs` that `r` reads (with the
id `r.claim` and the subject `r.subject`) exists, is at least as strong as `r.required` and
carries no assumption; later such claims are not read. No check uses it. It is defined to state
how `Requirement.Satisfied` relates to it: `Satisfied` implies it
(`Requirement.Satisfied.satisfiedFirst`), and the two agree when the ids of `cs` are
pairwise distinct (`Requirement.satisfied_iff_satisfiedFirst`). -/
def Requirement.SatisfiedFirst (cs : List Claim) (r : Requirement) : Prop :=
  ∃ c, cs.find? r.reads = some c ∧ r.required ≤ c.status ∧ c.carried = []

/-- Reading every claim with the id and the subject is at most as permissive as reading the
first. -/
theorem Requirement.Satisfied.satisfiedFirst {cs : List Claim} {r : Requirement}
    (h : r.Satisfied cs) : r.SatisfiedFirst cs := by
  obtain ⟨⟨c, hc, hid⟩, hall⟩ := h
  cases hf : cs.find? r.reads with
  | none => exact absurd ((r.reads_iff c).2 hid) (List.find?_eq_none.1 hf c hc)
  | some d =>
    exact ⟨d, hf, hall d (List.mem_of_find?_eq_some hf) ((r.reads_iff d).1 (List.find?_some hf))⟩

/-- Compatibility: when the keys of `cs` (id and subject) are pairwise distinct, reading every
claim with the id and the subject and reading the first are the same. -/
theorem Requirement.satisfied_iff_satisfiedFirst_of_keys {cs : List Claim} {r : Requirement}
    (hnd : (cs.map fun c => (c.id, c.subject)).Nodup) :
    r.Satisfied cs ↔ r.SatisfiedFirst cs := by
  refine ⟨Satisfied.satisfiedFirst, ?_⟩
  rintro ⟨d, hd, hreq⟩
  have hdid : r.Reads d := (r.reads_iff d).1 (List.find?_some hd)
  refine ⟨⟨d, List.mem_of_find?_eq_some hd, hdid⟩, fun c hc hid => ?_⟩
  suffices h : ∀ {cs : List Claim}, (cs.map fun c => (c.id, c.subject)).Nodup →
      cs.find? r.reads = some d → c ∈ cs → c = d by
    rw [h hnd hd hc]; exact hreq
  intro cs hnd hd hc
  induction cs with
  | nil => cases hc
  | cons a as ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    by_cases ha : r.reads a = true
    · have had : a = d := by simpa [List.find?_cons, ha] using hd
      rcases List.mem_cons.1 hc with rfl | hc
      · exact had
      · have hra := (r.reads_iff a).1 ha
        exact absurd (List.mem_map_of_mem (f := fun c : Claim => (c.id, c.subject)) hc)
          (by rw [hid.1, hid.2, ← hra.1, ← hra.2]; exact hnd.1)
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact absurd ((r.reads_iff _).2 hid) ha
      · exact ih hnd.2 (by simpa [List.find?_cons, ha] using hd) hc

/-- Compatibility: when the ids of `cs` are pairwise distinct, reading every claim with the id
and the subject and reading the first are the same. -/
theorem Requirement.satisfied_iff_satisfiedFirst {cs : List Claim} {r : Requirement}
    (hnd : (cs.map (·.id)).Nodup) : r.Satisfied cs ↔ r.SatisfiedFirst cs :=
  satisfied_iff_satisfiedFirst_of_keys (by
    rw [List.Nodup, List.pairwise_map] at hnd ⊢
    exact hnd.imp fun h e => h (congrArg Prod.fst e))

/-! ### Subjects -/

/-- The reading of a requirement by id alone, whatever the subjects: some claim of `cs` has
the id `r.claim`, and every claim of `cs` with that id is at least as strong as `r.required`.
The assumptions that the claims carry are not read. No check uses it. It is the reading of the
level before claims and requirements could name a subject, and it is defined to state that
nothing changes for claims and requirements that name none
(`Requirement.satisfiedLevel_iff_satisfiedById`, `Requirement.satisfied_iff_satisfiedById`). -/
def Requirement.SatisfiedById (cs : List Claim) (r : Requirement) : Prop :=
  (∃ c ∈ cs, c.id = r.claim) ∧ ∀ c ∈ cs, c.id = r.claim → r.required ≤ c.status

/-- Compatibility: when no claim of `cs` names a subject and `r` names none, the level of `r`
is reached exactly when it is under the reading by id alone. -/
theorem Requirement.satisfiedLevel_iff_satisfiedById {cs : List Claim} {r : Requirement}
    (hcs : ∀ c ∈ cs, c.subject = none) (hr : r.subject = none) :
    r.SatisfiedLevel cs ↔ r.SatisfiedById cs := by
  have hreads : ∀ c ∈ cs, c.id = r.claim → r.Reads c := fun c hc h =>
    ⟨h, (hcs c hc).trans hr.symm⟩
  constructor
  · rintro ⟨⟨c, hc, hid⟩, hall⟩
    exact ⟨⟨c, hc, hid.1⟩, fun d hd hdid => hall d hd (hreads d hd hdid)⟩
  · rintro ⟨⟨c, hc, hid⟩, hall⟩
    exact ⟨⟨c, hc, hreads c hc hid⟩, fun d hd hdid => hall d hd hdid.1⟩

/-- Compatibility: when no claim of `cs` names a subject, `r` names none, and no claim that `r`
reads carries an assumption, `r` is satisfied exactly when it is under the reading by id alone.
The last hypothesis is needed: that reading does not read assumptions, and the check allows
none. -/
theorem Requirement.satisfied_iff_satisfiedById {cs : List Claim} {r : Requirement}
    (hcs : ∀ c ∈ cs, c.subject = none) (hr : r.subject = none)
    (hno : ∀ c ∈ cs, r.Reads c → c.carried = []) :
    r.Satisfied cs ↔ r.SatisfiedById cs :=
  (satisfied_iff_satisfiedLevel hno).trans (satisfiedLevel_iff_satisfiedById hcs hr)

/-- Security: a requirement about the subject `s` is not satisfied when no claim with its id
is about `s`, whatever the claims with its id about other subjects, or about none, say. -/
theorem Requirement.not_satisfied_of_no_claim_about {cs : List Claim} {r : Requirement}
    {s : String} (hr : r.subject = some s)
    (h : ∀ c ∈ cs, c.id = r.claim → c.subject ≠ some s) : ¬ r.Satisfied cs := by
  rintro ⟨⟨c, hc, hid, hsub⟩, _⟩
  exact h c hc hid (hsub.trans hr)

/-- Security: a requirement that names no subject is not satisfied when every claim with its
id names one. A claim about some subject never meets a requirement that does not say which
subject it is about. -/
theorem Requirement.not_satisfied_of_only_claims_about {cs : List Claim} {r : Requirement}
    (hr : r.subject = none) (h : ∀ c ∈ cs, c.id = r.claim → c.subject ≠ none) :
    ¬ r.Satisfied cs := by
  rintro ⟨⟨c, hc, hid, hsub⟩, _⟩
  exact h c hc hid (hsub.trans hr)

/-- A claim that `r` does not read changes nothing for `r`, whatever its status. -/
theorem Requirement.satisfied_cons_of_not_reads {cs : List Claim} {r : Requirement} {c : Claim}
    (h : ¬ r.Reads c) : r.Satisfied (c :: cs) ↔ r.Satisfied cs := by
  simp only [Satisfied, List.mem_cons]
  constructor
  · rintro ⟨⟨d, rfl | hd, hrd⟩, hall⟩
    · exact absurd hrd h
    · exact ⟨⟨d, hd, hrd⟩, fun x hx => hall x (.inr hx)⟩
  · rintro ⟨⟨d, hd, hrd⟩, hall⟩
    exact ⟨⟨d, .inr hd, hrd⟩, fun x hx hrx =>
      hx.elim (fun e => absurd (e ▸ hrx) h) fun hx => hall x hx hrx⟩

/-- The limit of a refutation: a claim about another subject than the one of `r`, refuted or
not, changes nothing for `r`. A refuted claim fails the requirements with its id and its own
subject (`Requirement.not_satisfied_of_refuted`) and no other: there is no claim about every
subject. -/
theorem Requirement.satisfied_cons_of_subject_ne {cs : List Claim} {r : Requirement} {c : Claim}
    (h : c.subject ≠ r.subject) : r.Satisfied (c :: cs) ↔ r.Satisfied cs :=
  satisfied_cons_of_not_reads fun hr => h hr.2

/-- The result of a check: every requirement met, or the failing requirements. -/
inductive Verdict where
  | met
  | unmet (failing : List Requirement)
  deriving DecidableEq, Repr

/-- The requirements of `p` that `cs` does not satisfy, in the order of `p`. -/
def failing (cs : List Claim) (p : Profile) : List Requirement :=
  p.filter fun r => !r.holds cs

/-- Check the claims `cs` against the profile `p`. The profile is an argument, with no
default and no lowering: each requirement is compared with its own status. No assumption is
allowed: a claim that carries one fails the requirements that read it
(`Requirement.Satisfied`). A profile that accepts named assumptions is checked with
`checkAllowing`. -/
def check (cs : List Claim) (p : Profile) : Verdict :=
  match failing cs p with
  | [] => .met
  | f@(_ :: _) => .unmet f

theorem mem_failing {cs : List Claim} {p : Profile} {r : Requirement} :
    r ∈ failing cs p ↔ r ∈ p ∧ ¬ r.Satisfied cs := by
  simp [failing, ← Requirement.holds_iff]

theorem check_eq (cs : List Claim) (p : Profile) :
    check cs p = if failing cs p = [] then .met else .unmet (failing cs p) := by
  unfold check
  split <;> simp_all

/-- Soundness and completeness of "met": the check returns `met` exactly when every
requirement of the profile is satisfied. -/
theorem check_met_iff {cs : List Claim} {p : Profile} :
    check cs p = .met ↔ ∀ r ∈ p, r.Satisfied cs := by
  rw [check_eq]
  constructor
  · intro h r hr
    by_cases hf : failing cs p = []
    · exact Classical.byContradiction fun hs =>
        by simpa [hf] using (mem_failing (cs := cs)).2 ⟨hr, hs⟩
    · simp [hf] at h
  · intro h
    have : failing cs p = [] := List.eq_nil_iff_forall_not_mem.2 fun r hr =>
      ((mem_failing.1 hr).2 (h r (mem_failing.1 hr).1))
    simp [this]

/-- Soundness and completeness of "unmet": the check returns `unmet f` exactly for the
nonempty list `f` of the requirements of the profile that are not satisfied, in the
order of the profile. -/
theorem check_unmet_iff {cs : List Claim} {p : Profile} {f : List Requirement} :
    check cs p = .unmet f ↔ f = failing cs p ∧ f ≠ [] := by
  rw [check_eq]
  by_cases hf : failing cs p = [] <;> simp [hf] <;> constructor <;> intro h <;> simp_all

/-- The unmet list names exactly the requirements that are not satisfied. -/
theorem check_unmet_mem {cs : List Claim} {p : Profile} {f : List Requirement}
    (h : check cs p = .unmet f) (r : Requirement) : r ∈ f ↔ r ∈ p ∧ ¬ r.Satisfied cs := by
  rw [(check_unmet_iff.1 h).1, mem_failing]

/-- Security: a requirement that is not satisfied is always reported. -/
theorem check_unmet_of_not_satisfied {cs : List Claim} {p : Profile} {r : Requirement}
    (hr : r ∈ p) (hs : ¬ r.Satisfied cs) : ∃ f, check cs p = .unmet f ∧ r ∈ f := by
  have hm : r ∈ failing cs p := mem_failing.2 ⟨hr, hs⟩
  have hne : failing cs p ≠ [] := List.ne_nil_of_mem hm
  exact ⟨failing cs p, check_unmet_iff.2 ⟨rfl, hne⟩, hm⟩

/-! ## Monotonicity -/

/-- `Strengthened cs cs'`: `cs'` lists the same ids and subjects in the same order as `cs`,
each with a status at least as strong and carrying (`Claim.carried`) no assumption that the
claim of `cs` did not carry. Evidence, scope and premises may change, and assumptions may be
dropped.

A status at least as strong is not enough: a claim that gains an assumption is not stronger. A
`tested` claim that names no assumption meets a requirement for `tested`, and the `proven`
claim that names the assumption `h` does not; an `unknown` claim meets a requirement for
`unknown`, and the `assumed` claim, which carries its own id, does not (the `#guard`s at the
end of this file). -/
inductive Strengthened : List Claim → List Claim → Prop
  | nil : Strengthened [] []
  | cons {c c' : Claim} {cs cs' : List Claim} :
      c.id = c'.id → c.subject = c'.subject → c.status ≤ c'.status →
      (∀ a ∈ c'.carried, a ∈ c.carried) → Strengthened cs cs' →
      Strengthened (c :: cs) (c' :: cs')

/-- Every claim of the stronger list has a claim of the weaker list with its id and its
subject, a status at most as strong, and every assumption that it carries. -/
theorem Strengthened.exists_of_mem_right {cs cs' : List Claim} (hs : Strengthened cs cs')
    {x' : Claim} (hx' : x' ∈ cs') :
    ∃ x ∈ cs, x.id = x'.id ∧ x.subject = x'.subject ∧ x.status ≤ x'.status ∧
      ∀ a ∈ x'.carried, a ∈ x.carried := by
  induction hs with
  | nil => exact nomatch hx'
  | cons hid hsb hle hsub _ ih =>
    rcases List.mem_cons.1 hx' with rfl | hx'
    · exact ⟨_, List.mem_cons_self .., hid, hsb, hle, hsub⟩
    · obtain ⟨x, hx, h⟩ := ih hx'
      exact ⟨x, List.mem_cons_of_mem _ hx, h⟩

/-- Every claim of the weaker list has a claim of the stronger list with its id and its
subject. -/
theorem Strengthened.exists_of_mem_left {cs cs' : List Claim} (hs : Strengthened cs cs')
    {x : Claim} (hx : x ∈ cs) : ∃ x' ∈ cs', x'.id = x.id ∧ x'.subject = x.subject := by
  induction hs with
  | nil => exact nomatch hx
  | cons hid hsb _ _ _ ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, List.mem_cons_self .., hid.symm, hsb.symm⟩
    · obtain ⟨x', hx', h⟩ := ih hx
      exact ⟨x', List.mem_cons_of_mem _ hx', h⟩

/-- `StrengthenedPlain cs cs'`: the relation that the monotonicity of the plain `check` uses
(`check_mono_plain`). `cs'` lists the same ids and subjects in the same order as `cs`, and each
claim of `cs` that carries no assumption is replaced by one that carries none and has a status
at least as strong. A claim of `cs` that carries an assumption meets no requirement under
`check`, so nothing more is asked of what replaces it: its status may even be lower.

Use it for a statement about `check` alone; use `Strengthened` for a statement that must also
hold for `checkAllowing`.

It is implied by `Strengthened` (`Strengthened.plain`) and it is enough for `check`
(`check_mono_plain`). Among relations that pair claims of the same id and subject position by
position, its condition is necessary for one claim: if replacing `c` by `c'` of the same id and
subject turns no satisfied requirement into an unsatisfied one, the condition holds
(`StrengthenedPlain.of_satisfied_imp`).
It is not the weakest relation on lists under which `check` is monotone: `check` is monotone on
a pair of lists of two claims with one id that it does not relate, since a claim of the first
list that carries an assumption makes it meet no requirement
(`StrengthenedPlain.not_of_satisfied_imp`), on a pair of single claims with different ids
(`StrengthenedPlain.not_of_satisfied_imp_of_id_ne`), and on a pair of single claims with one id
and different subjects (`StrengthenedPlain.not_of_satisfied_imp_of_subject_ne`).
It is not enough for `checkAllowing`: the `proven` claim that names `h` and the `refuted` claim
that names `g` are related by it, and the first meets "`proven`, allowing `h`" while the second
does not (an `example` at the end of this file). `checkAllowing_mono` needs `Strengthened`. -/
inductive StrengthenedPlain : List Claim → List Claim → Prop
  | nil : StrengthenedPlain [] []
  | cons {c c' : Claim} {cs cs' : List Claim} :
      c.id = c'.id → c.subject = c'.subject →
      (c.carried = [] → c.status ≤ c'.status ∧ c'.carried = []) →
      StrengthenedPlain cs cs' → StrengthenedPlain (c :: cs) (c' :: cs')

/-- `Strengthened` implies the relation that the plain check needs. -/
theorem Strengthened.plain {cs cs' : List Claim} (hs : Strengthened cs cs') :
    StrengthenedPlain cs cs' := by
  induction hs with
  | nil => exact .nil
  | @cons _ c' _ _ hid hsb hle hsub _ ih =>
    refine .cons hid hsb (fun hnil => ⟨hle, ?_⟩) ih
    cases hc : c'.carried with
    | nil => rfl
    | cons a l =>
      have := hsub a (hc ▸ List.mem_cons_self ..)
      rw [hnil] at this
      cases this

theorem StrengthenedPlain.exists_of_mem_right {cs cs' : List Claim}
    (hs : StrengthenedPlain cs cs') {x' : Claim} (hx' : x' ∈ cs') :
    ∃ x ∈ cs, x.id = x'.id ∧ x.subject = x'.subject ∧
      (x.carried = [] → x.status ≤ x'.status ∧ x'.carried = []) := by
  induction hs with
  | nil => exact nomatch hx'
  | cons hid hsb h _ ih =>
    rcases List.mem_cons.1 hx' with rfl | hx'
    · exact ⟨_, List.mem_cons_self .., hid, hsb, h⟩
    · obtain ⟨x, hx, h⟩ := ih hx'
      exact ⟨x, List.mem_cons_of_mem _ hx, h⟩

theorem StrengthenedPlain.exists_of_mem_left {cs cs' : List Claim}
    (hs : StrengthenedPlain cs cs') {x : Claim} (hx : x ∈ cs) :
    ∃ x' ∈ cs', x'.id = x.id ∧ x'.subject = x.subject := by
  induction hs with
  | nil => exact nomatch hx
  | cons hid hsb _ _ ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, List.mem_cons_self .., hid.symm, hsb.symm⟩
    · obtain ⟨x', hx', h⟩ := ih hx
      exact ⟨x', List.mem_cons_of_mem _ hx', h⟩

/-- A requirement satisfied under the plain check stays satisfied under `StrengthenedPlain`. -/
theorem Requirement.Satisfied.mono_plain {cs cs' : List Claim} {r : Requirement}
    (hs : StrengthenedPlain cs cs') (h : r.Satisfied cs) : r.Satisfied cs' := by
  obtain ⟨⟨d, hd, hdid⟩, hall⟩ := h
  obtain ⟨d', hd', hdid', hdsb'⟩ := hs.exists_of_mem_left hd
  refine ⟨⟨d', hd', hdid'.trans hdid.1, hdsb'.trans hdid.2⟩, fun x' hx' hxid' => ?_⟩
  obtain ⟨x, hx, hxid, hxsb, hx'⟩ := hs.exists_of_mem_right hx'
  obtain ⟨hreq, hnil⟩ := hall x hx ⟨hxid.trans hxid'.1, hxsb.trans hxid'.2⟩
  exact ⟨Status.le_trans hreq (hx' hnil).1, (hx' hnil).2⟩

/-- Monotonicity of the plain check under `StrengthenedPlain`, which asks less than
`Strengthened`: it never turns "met" into "unmet". -/
theorem check_mono_plain {cs cs' : List Claim} {p : Profile} (hs : StrengthenedPlain cs cs')
    (h : check cs p = .met) : check cs' p = .met :=
  check_met_iff.2 fun r hr => (check_met_iff.1 h r hr).mono_plain hs

/-- Necessity, for one claim: if replacing `c` by `c'`, with the same id and the same subject,
turns no satisfied requirement into an unsatisfied one, the two are related as
`StrengthenedPlain` asks. The hypothesis on the subject is needed, like the one on the id
(`StrengthenedPlain.not_of_satisfied_imp_of_subject_ne`). -/
theorem StrengthenedPlain.of_satisfied_imp {c c' : Claim} (hid : c.id = c'.id)
    (hsb : c.subject = c'.subject)
    (h : ∀ r : Requirement, r.Satisfied [c] → r.Satisfied [c']) :
    StrengthenedPlain [c] [c'] :=
  .cons hid hsb (fun hnil =>
    (h ⟨c.id, c.status, c.subject⟩
      ⟨⟨c, List.mem_singleton.2 rfl, rfl, rfl⟩, fun d hd _ => by
        rw [List.mem_singleton.1 hd]; exact ⟨Status.le_refl _, hnil⟩⟩).2 c'
      (List.mem_singleton.2 rfl) ⟨hid.symm, hsb.symm⟩) .nil

/-- The limit of `StrengthenedPlain.of_satisfied_imp`, for lists: `StrengthenedPlain` is not
necessary for the monotonicity of the plain check. The list of a `tested` claim `x` and a
`proven` claim `x` that names `h` meets no requirement, so replacing the first claim by a
`refuted` one turns no satisfied requirement into an unsatisfied one; the two lists are not
related, since the first claim carries nothing and its status is lowered. -/
theorem StrengthenedPlain.not_of_satisfied_imp :
    (∀ r : Requirement,
      r.Satisfied [⟨"x", .tested, "", "", [], [], none⟩,
        ⟨"x", .proven, "", "", [], ["h"], none⟩] →
      r.Satisfied [⟨"x", .refuted, "", "", [], [], none⟩,
        ⟨"x", .proven, "", "", [], ["h"], none⟩]) ∧
    ¬ StrengthenedPlain
      [⟨"x", .tested, "", "", [], [], none⟩, ⟨"x", .proven, "", "", [], ["h"], none⟩]
      [⟨"x", .refuted, "", "", [], [], none⟩, ⟨"x", .proven, "", "", [], ["h"], none⟩] := by
  refine ⟨fun r h => ?_, fun h => ?_⟩
  · obtain ⟨⟨d, hd, hdid⟩, hall⟩ := h
    have hx : r.Reads ⟨"x", .proven, "", "", [], ["h"], none⟩ := by
      rcases List.mem_cons.1 hd with rfl | hd
      · exact hdid
      · rw [List.mem_singleton.1 hd] at hdid; exact hdid
    exact absurd (hall ⟨"x", .proven, "", "", [], ["h"], none⟩
      (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)) hx).2 (by simp [Claim.carried])
  · cases h with
    | cons _ _ h _ => exact absurd (h (by simp [Claim.carried])).1 (by decide)

/-- The limit of `StrengthenedPlain.of_satisfied_imp`, for one claim: its hypothesis that the
ids are equal is not implied by monotonicity. An `assumed` claim `x` meets no requirement, so
replacing it by a `proven` claim `y` turns no satisfied requirement into an unsatisfied one; the
two are not related, since their ids differ. -/
theorem StrengthenedPlain.not_of_satisfied_imp_of_id_ne :
    (∀ r : Requirement, r.Satisfied [⟨"x", .assumed, "", "", [], [], none⟩] →
      r.Satisfied [⟨"y", .proven, "", "", [], [], none⟩]) ∧
    ¬ StrengthenedPlain [⟨"x", .assumed, "", "", [], [], none⟩]
      [⟨"y", .proven, "", "", [], [], none⟩] := by
  refine ⟨fun r h => ?_, fun h => ?_⟩
  · obtain ⟨⟨d, hd, hdid⟩, hall⟩ := h
    exact absurd (hall d hd hdid).2 (by rw [List.mem_singleton.1 hd]; simp [Claim.carried])
  · cases h with
    | cons hid _ _ _ => exact absurd hid (by decide)

/-- The limit of `StrengthenedPlain.of_satisfied_imp`, for one claim: its hypothesis that the
subjects are equal is not implied by monotonicity and equal ids. An `assumed` claim `x` with no
subject meets no requirement, so replacing it by a `proven` claim `x` about the subject `m`
turns no satisfied requirement into an unsatisfied one; the two are not related, since their
subjects differ. -/
theorem StrengthenedPlain.not_of_satisfied_imp_of_subject_ne :
    (∀ r : Requirement, r.Satisfied [⟨"x", .assumed, "", "", [], [], none⟩] →
      r.Satisfied [⟨"x", .proven, "", "", [], [], some "m"⟩]) ∧
    ¬ StrengthenedPlain [⟨"x", .assumed, "", "", [], [], none⟩]
      [⟨"x", .proven, "", "", [], [], some "m"⟩] := by
  refine ⟨fun r h => ?_, fun h => ?_⟩
  · obtain ⟨⟨d, hd, hdid⟩, hall⟩ := h
    exact absurd (hall d hd hdid).2 (by rw [List.mem_singleton.1 hd]; simp [Claim.carried])
  · cases h with
    | cons _ hsb _ _ => exact nomatch hsb

/-- A corollary of `Requirement.Satisfied.mono_plain`, by `Strengthened.plain`. -/
theorem Requirement.Satisfied.mono {cs cs' : List Claim} {r : Requirement}
    (hs : Strengthened cs cs') (h : r.Satisfied cs) : r.Satisfied cs' :=
  h.mono_plain hs.plain

/-- Monotonicity: strengthening the evidence never turns "met" into "unmet". A corollary of
`check_mono_plain`, which asks less; `Strengthened` is the relation that `checkAllowing_mono`
needs. -/
theorem check_mono {cs cs' : List Claim} {p : Profile} (hs : Strengthened cs cs')
    (h : check cs p = .met) : check cs' p = .met :=
  check_mono_plain hs.plain h

/-- The verdict does not depend on the order of the claims. -/
theorem check_perm {cs cs' : List Claim} (hp : cs.Perm cs') (p : Profile) :
    check cs p = check cs' p := by
  have hf : failing cs p = failing cs' p :=
    List.filter_congr fun r _ => congrArg (!·) (Bool.eq_iff_iff.2 (by
      rw [Requirement.holds_iff, Requirement.holds_iff]; exact Requirement.satisfied_perm hp))
  rw [check_eq, check_eq, hf]

/-! ## Completeness against an inventory

`check` reads the claims it is given. It cannot tell a set of claims from the same set with
one record removed: under `Requirement.Satisfied` alone, removing a refuted claim can turn
"unmet" into "met" (`Requirement.satisfied_of_refutation_deleted`). What is missing cannot be
recovered from what remains, so the issuer of the claims also issues a `ClaimInventory`: for
each id and subject, the number of records it issued. `checkComplete` requires, for each
requirement, that the number of claims with its id and its subject equals the inventory's,
and then checks as `check` does. Against
an inventory that the full set of claims matches, removing claims never turns "unmet" into
"met" (`Requirement.SatisfiedComplete.of_sublist`, `checkComplete_of_sublist`).

What the model does not contain: that the inventory is the one the issuer issued. An inventory
lowered together with the claims passes; its integrity is an assumption of every result here.
-/

/-- An inventory of supports: for each conclusion id, the number of supports that the issuer
of a set of conclusions says it issued for that conclusion
(`SupportRequirement.SatisfiedComplete`). -/
abbrev Inventory := String → Nat

/-- An inventory of claims: for each id and subject, the number of claims with that id and
that subject that the issuer of a set of claims says it issued
(`Requirement.SatisfiedComplete`). -/
abbrev ClaimInventory := String → Option String → Nat

/-- `r` is satisfied by `cs`, and `cs` has exactly as many claims with the id `r.claim` and the
subject `r.subject` as the inventory `inv` says. -/
def Requirement.SatisfiedComplete (inv : ClaimInventory) (cs : List Claim) (r : Requirement) :
    Prop :=
  cs.countP r.reads = inv r.claim r.subject ∧ r.Satisfied cs

/-- The computable form of `Requirement.SatisfiedComplete`. -/
def Requirement.holdsComplete (inv : ClaimInventory) (cs : List Claim) (r : Requirement) :
    Bool :=
  cs.countP r.reads == inv r.claim r.subject && r.holds cs

theorem Requirement.holdsComplete_iff (inv : ClaimInventory) (cs : List Claim)
    (r : Requirement) :
    r.holdsComplete inv cs = true ↔ r.SatisfiedComplete inv cs := by
  simp only [holdsComplete, SatisfiedComplete, Bool.and_eq_true, beq_iff_eq, holds_iff]

/-- Check the claims `cs` against the profile `p` and the inventory `inv`: as `check`, with a
requirement also failing when the number of claims with its id and its subject is not the
inventory's. -/
def checkComplete (inv : ClaimInventory) (cs : List Claim) (p : Profile) : Verdict :=
  match p.filter fun r => !r.holdsComplete inv cs with
  | [] => .met
  | f@(_ :: _) => .unmet f

/-- Soundness and completeness of "met" against an inventory. -/
theorem checkComplete_met_iff {inv : ClaimInventory} {cs : List Claim} {p : Profile} :
    checkComplete inv cs p = .met ↔ ∀ r ∈ p, r.SatisfiedComplete inv cs := by
  have hnil : (p.filter fun r => !r.holdsComplete inv cs) = [] ↔
      ∀ r ∈ p, r.SatisfiedComplete inv cs := by
    simp [List.filter_eq_nil_iff, Requirement.holdsComplete_iff]
  rw [← hnil]
  unfold checkComplete
  split <;> simp_all

/-- The verdict against an inventory does not depend on the order of the claims. -/
theorem checkComplete_perm {inv : ClaimInventory} {cs cs' : List Claim} (hp : cs.Perm cs')
    (p : Profile) : checkComplete inv cs p = checkComplete inv cs' p := by
  have hf : (p.filter fun r => !r.holdsComplete inv cs) =
      p.filter fun r => !r.holdsComplete inv cs' :=
    List.filter_congr fun r _ => by
      have : r.holds cs = r.holds cs' := Bool.eq_iff_iff.2 (by
        rw [Requirement.holds_iff, Requirement.holds_iff]
        exact Requirement.satisfied_perm hp)
      simp only [Requirement.holdsComplete, hp.countP_eq, this]
  unfold checkComplete
  rw [hf]

/-- Security: against an inventory that the claims `cs` match on the id and the subject of `r`,
a sublist of `cs` satisfies `r` only if `cs` does. Removing claims never turns "unmet" into
"met". -/
theorem Requirement.SatisfiedComplete.of_sublist {inv : ClaimInventory} {cs cs' : List Claim}
    {r : Requirement} (hsub : cs'.Sublist cs)
    (hinv : cs.countP r.reads = inv r.claim r.subject)
    (h : r.SatisfiedComplete inv cs') : r.SatisfiedComplete inv cs := by
  have hf : cs'.filter r.reads = cs.filter r.reads :=
    (hsub.filter _).eq_of_length (by
      rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter, h.1, hinv])
  obtain ⟨⟨c, hc, hid⟩, hall⟩ := h.2
  refine ⟨hinv, ⟨c, hsub.subset hc, hid⟩, fun d hd hdid => hall d ?_ hdid⟩
  have hd' : d ∈ cs.filter r.reads := List.mem_filter.2 ⟨hd, (r.reads_iff d).2 hdid⟩
  rw [← hf] at hd'
  exact (List.mem_filter.1 hd').1

/-- Security: against an inventory that the claims `cs` match on every id and subject of the
profile, a sublist of `cs` is "met" only if `cs` is. -/
theorem checkComplete_of_sublist {inv : ClaimInventory} {cs cs' : List Claim} {p : Profile}
    (hsub : cs'.Sublist cs) (hinv : ∀ r ∈ p, cs.countP r.reads = inv r.claim r.subject)
    (h : checkComplete inv cs' p = .met) : checkComplete inv cs p = .met :=
  checkComplete_met_iff.2 fun r hr =>
    (checkComplete_met_iff.1 h r hr).of_sublist hsub (hinv r hr)

/-- The limit of `Requirement.Satisfied` without an inventory: removing the refuted claim of
two claims with one id (and no subject) turns "not satisfied" into "satisfied". -/
theorem Requirement.satisfied_of_refutation_deleted (x e s : String) :
    ¬ (Requirement.mk x .proven none).Satisfied
        [⟨x, .refuted, e, s, [], [], none⟩, ⟨x, .proven, e, s, [], [], none⟩] ∧
      (Requirement.mk x .proven none).Satisfied [⟨x, .proven, e, s, [], [], none⟩] :=
  ⟨Requirement.not_satisfied_of_refuted (List.mem_cons_self ..) ⟨rfl, rfl⟩ rfl nofun,
    ⟨_, List.mem_cons_self .., rfl, rfl⟩, fun c hc _ => by
      rw [List.mem_singleton.1 hc]; exact ⟨Status.le_refl _, rfl⟩⟩

/-! ## Supports: independent evidence for one conclusion

A single status cannot say "proven under the assumptions `A`, and tested on the range
`R`". The two are independent: either one supports the conclusion on its own, and neither
range contains the other. A `Conclusion` therefore has a list of `Support`s, each with its
own status, evidence, scope (for a test, the range) and assumptions.

The two ways of combining evidence are kept apart:

* *all premises are needed* (a derivation step): a derived support takes one support of
  each premise, the meet of their statuses and the union of their assumptions
  (`Support.combine`, `deriveSupports`). This is `combineStatus` and
  `combineAssumptions` applied to one choice; for premises with one support each it is
  exactly them (`deriveSupports_ofClaim`);
* *any one support suffices* (independent evidence): the supports are kept side by side
  in a list (`Conclusion.addSupports`); they are never merged into one status.

A requirement (`SupportRequirement`) is met by a conclusion when none of its supports is
refuted and one of them reaches the required status and rests on no assumption outside
the requirement's `allowed` list (`SupportRequirement.Meets`). The check fails closed on
refutation: a refuted support is evidence that the conclusion is false, so no other
support can outweigh it. This includes a refuted derived support, which comes from a
refuted support of a premise.

What is proven, by theorem:

* adding supports that are not refuted never turns "met" into "unmet":
  `SupportRequirement.Satisfied.mono`, `checkSupports_mono`, `Extended.addSupports`;
  adding supports to premises never removes a derived support (`deriveSupports_mono`);
* security, fail closed: a conclusion with a refuted support meets no requirement
  (`not_satisfied_of_refuted`), so adding a refuted support makes every requirement on
  that conclusion unmet (`checkSupports_addSupports_refuted`);
* no derived support is stronger than the support it takes from any premise
  (`deriveSupports_le`), so a derived support meets a requirement only if every premise
  has a support that meets it (`deriveSupports_no_silent_weakening`), and every support
  of an independent combination is one of the supports combined, unchanged
  (`mem_addSupports`);
* every choice of one support per premise yields a derived support
  (`combine_mem_deriveSupports`), and a premise whose supports are all refuted makes
  every derived support refuted (`deriveSupports_refuted`);
* the check is sound and complete: `checkSupports_eq_nil_iff`, `mem_checkSupports`.

What the model does not contain: as with claims, whether a support's evidence is what its
status says, and the meaning of its scope.
-/

/-- One support of a conclusion: a status, its evidence, its scope (what exactly it
covers; for a test, the range of inputs) and the names of the assumptions it rests on. -/
structure Support where
  status : Status
  evidence : String
  scope : String
  assumptions : List String
  deriving Repr

/-- `s.Le t`: `t` is at least as strong as `s`: its status is at least `s`'s and it rests
on no assumption that `s` does not rest on. -/
def Support.Le (s t : Support) : Prop :=
  s.status ≤ t.status ∧ ∀ a ∈ t.assumptions, a ∈ s.assumptions

/-- A claim as a support: its status, evidence and scope, and the assumptions it passes
on (`Claim.carried`, which names an `assumed` claim itself). A support and a conclusion carry
no subject, and evidence about a subject is not reused implicitly: the support of a claim
about a subject is at most `unknown` (`Claim.support_status_le_unknown`), and `refuted` when
the claim is refuted, so that it is never stronger than the claim
(`Claim.support_status_le`). This is the one place where a claim becomes a support. -/
def Claim.support (c : Claim) : Support where
  status := if c.subject.isNone then c.status else c.status.meet .unknown
  evidence := c.evidence
  scope := c.scope
  assumptions := c.carried

/-- Compatibility: the support of a claim that names no subject has the status of the claim,
as before claims could name a subject. -/
theorem Claim.support_of_no_subject {c : Claim} (h : c.subject = none) :
    c.support = { status := c.status, evidence := c.evidence, scope := c.scope,
                  assumptions := c.carried } := by
  simp [Claim.support, h]

/-- The support of a claim is never stronger than the claim. -/
theorem Claim.support_status_le (c : Claim) : c.support.status ≤ c.status := by
  simp only [Claim.support]
  split
  · exact Status.le_refl _
  · exact Status.meet_le_left _ _

/-- Security: evidence about a subject is not reused implicitly. The support of a claim about
a subject is at most `unknown`. -/
theorem Claim.support_status_le_unknown {c : Claim} (h : c.subject ≠ none) :
    c.support.status ≤ .unknown := by
  have hn : c.subject.isNone = false := by cases hs : c.subject <;> simp_all
  simp only [Claim.support, hn, Bool.false_eq_true, ↓reduceIte]
  exact Status.meet_le_right _ _

/-- The support of a claim rests on everything the claim carries, whatever its subject: the
subject lowers the status of the support and drops no assumption. -/
theorem Claim.support_assumptions (c : Claim) : c.support.assumptions = c.carried := rfl

/-- A conclusion: an id (unique within a set of conclusions) and its independent
supports. A conclusion with no support is not established. -/
structure Conclusion where
  id : String
  supports : List Support
  deriving Repr

/-- A claim as a conclusion with one support (`Claim.support`): for a claim about a subject,
a support that is at most `unknown`. -/
def Conclusion.ofClaim (c : Claim) : Conclusion :=
  ⟨c.id, [c.support]⟩

/-- Compatibility: a claim that names no subject is a conclusion with one support of the
claim's status, as before claims could name a subject. -/
theorem Conclusion.ofClaim_of_no_subject {c : Claim} (h : c.subject = none) :
    Conclusion.ofClaim c =
      ⟨c.id, [⟨c.status, c.evidence, c.scope, c.carried⟩]⟩ := by
  rw [Conclusion.ofClaim, Claim.support_of_no_subject h]

/-- Security: every support of the conclusion of a claim about a subject is at most
`unknown`. -/
theorem Conclusion.ofClaim_status_le_unknown {c : Claim} (h : c.subject ≠ none) :
    ∀ s ∈ (Conclusion.ofClaim c).supports, s.status ≤ .unknown := fun s hs => by
  rw [List.mem_singleton.1 hs]
  exact Claim.support_status_le_unknown h

/-- Record independent supports `ss` for `c`, after its own. -/
def Conclusion.addSupports (c : Conclusion) (ss : List Support) : Conclusion :=
  { c with supports := c.supports ++ ss }

/-- Every way to choose one element from each list, in the order of the lists. -/
def choices {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | l :: ls => l.flatMap fun a => (choices ls).map (a :: ·)

/-- The support derived from `ss`, one support of each premise: the meet of their
statuses and the union of their assumptions, in the order of `ss`. -/
def Support.combine (evidence scope : String) (ss : List Support) : Support where
  status := ss.foldr (fun s t => s.status.meet t) .proven
  evidence := evidence
  scope := scope
  assumptions := ss.flatMap (·.assumptions)

/-- The supports of a conclusion derived from the premises `ps`, all of which are needed:
one for each choice of one support per premise. A conclusion with no premise, or with a
premise that has no support, has no derived support. -/
def deriveSupports (evidence scope : String) (ps : List Conclusion) : List Support :=
  if ps.isEmpty then [] else
    (choices (ps.map (·.supports))).map (Support.combine evidence scope)

/-- The conclusion `id` derived from the premises `ps`. -/
def Conclusion.derive (id evidence scope : String) (ps : List Conclusion) : Conclusion :=
  ⟨id, deriveSupports evidence scope ps⟩

/-- The conclusion `id` derived from the conclusions of `cs` named by `premiseIds`, or
`none` when one of them is missing: a missing premise is refused, not dropped. -/
def Conclusion.deriveFrom (cs : List Conclusion) (id evidence scope : String)
    (premiseIds : List String) : Option Conclusion :=
  (premiseIds.mapM fun i => cs.find? (·.id == i)).map (Conclusion.derive id evidence scope)

theorem mem_choices_of_mem {α : Type} {c : List α} {ls : List (List α)} {l : List α}
    (hc : c ∈ choices ls) (hl : l ∈ ls) : ∃ a ∈ l, a ∈ c := by
  induction ls generalizing c with
  | nil => cases hl
  | cons m ms ih =>
    simp only [choices, List.mem_flatMap, List.mem_map] at hc
    obtain ⟨a, ha, c', hc', rfl⟩ := hc
    cases hl with
    | head => exact ⟨a, ha, List.mem_cons_self ..⟩
    | tail _ hl =>
      obtain ⟨b, hb, hbc⟩ := ih hc' hl
      exact ⟨b, hb, List.mem_cons_of_mem _ hbc⟩

theorem combine_status_le {e sc : String} {ss : List Support} {t : Support} (h : t ∈ ss) :
    (Support.combine e sc ss).status ≤ t.status := by
  induction ss with
  | nil => cases h
  | cons u us ih =>
    simp only [Support.combine, List.foldr_cons] at *
    cases h with
    | head => exact Status.meet_le_left _ _
    | tail _ h => exact Status.le_trans (Status.meet_le_right _ _) (ih h)

theorem combine_le {e sc : String} {ss : List Support} {t : Support} (h : t ∈ ss) :
    (Support.combine e sc ss).Le t :=
  ⟨combine_status_le h, fun a ha => by
    simp only [Support.combine, List.mem_flatMap]
    exact ⟨t, h, ha⟩⟩

theorem mem_deriveSupports {e sc : String} {ps : List Conclusion} {s : Support} :
    s ∈ deriveSupports e sc ps ↔
      ps ≠ [] ∧ ∃ c ∈ choices (ps.map (·.supports)), Support.combine e sc c = s := by
  unfold deriveSupports
  cases ps <;> simp

/-- Every choice of one support per premise yields a derived support. -/
theorem combine_mem_deriveSupports {e sc : String} {ps : List Conclusion} {c : List Support}
    (hne : ps ≠ []) (hc : c ∈ choices (ps.map (·.supports))) :
    Support.combine e sc c ∈ deriveSupports e sc ps :=
  mem_deriveSupports.2 ⟨hne, c, hc, rfl⟩

/-- No derived support is stronger than the support it takes from any premise: for each
premise there is a support of that premise that is at least as strong. -/
theorem deriveSupports_le {e sc : String} {ps : List Conclusion} {s : Support} {p : Conclusion}
    (hs : s ∈ deriveSupports e sc ps) (hp : p ∈ ps) : ∃ t ∈ p.supports, s.Le t := by
  obtain ⟨_, c, hc, rfl⟩ := mem_deriveSupports.1 hs
  obtain ⟨t, ht, htc⟩ := mem_choices_of_mem hc (List.mem_map_of_mem hp)
  exact ⟨t, ht, combine_le htc⟩

/-- Security: a premise whose supports are all refuted makes every derived support
refuted. -/
theorem deriveSupports_refuted {e sc : String} {ps : List Conclusion} {s : Support}
    {p : Conclusion} (hs : s ∈ deriveSupports e sc ps) (hp : p ∈ ps)
    (hr : ∀ t ∈ p.supports, t.status = .refuted) : s.status = .refuted := by
  obtain ⟨t, ht, hle, _⟩ := deriveSupports_le hs hp
  rw [hr t ht] at hle
  exact Status.le_antisymm hle (Status.refuted_le _)

/-- Every support of an independent combination is one of the supports combined,
unchanged. -/
theorem mem_addSupports {c : Conclusion} {ss : List Support} {s : Support} :
    s ∈ (c.addSupports ss).supports ↔ s ∈ c.supports ∨ s ∈ ss := by
  simp [Conclusion.addSupports]

theorem choices_singletons (cs : List Claim) :
    choices (cs.map fun c => [c.support]) = [cs.map Claim.support] := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [choices, ih]

/-- For premises with one support each (claims) that name no subject, derivation is
`combineStatus` and `combineAssumptions`: the support model extends the claim model. (The
support of a claim about a subject is lowered, `Claim.support`, so the hypothesis is
needed.) -/
theorem deriveSupports_ofClaim {e sc : String} {ps : List Claim} (hne : ps ≠ [])
    (hs : ∀ p ∈ ps, p.subject = none) :
    deriveSupports e sc (ps.map Conclusion.ofClaim) =
      [{ status := combineStatus ps, evidence := e, scope := sc,
         assumptions := combineAssumptions ps }] := by
  have hne' : (ps.map Conclusion.ofClaim).isEmpty = false := by cases ps <;> simp_all
  have hps : ps.isEmpty = false := by cases ps <;> simp_all
  have hmap : (ps.map Conclusion.ofClaim).map (·.supports) = ps.map fun c => [c.support] := by
    simp [Function.comp_def, Conclusion.ofClaim]
  have hst : (ps.map Claim.support).foldr (fun s t => s.status.meet t) Status.proven =
      meetAll ps := by
    clear hne hne' hps hmap
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      have hp := Claim.support_of_no_subject (hs p (List.mem_cons_self ..))
      simp only [List.map_cons, List.foldr_cons, meetAll, hp] at ih ⊢
      rw [ih fun q hq => hs q (List.mem_cons_of_mem _ hq)]
  simp only [deriveSupports, hne', hmap, choices_singletons, combineStatus, hps,
    Bool.false_eq_true, if_false, List.map_cons, List.map_nil, Support.combine, hst,
    combineAssumptions, List.flatMap_map]
  rfl

/-! ## Requirements on supports -/

/-- A requirement on a conclusion: one of its supports must reach the status `required`
and rest on no assumption outside `allowed`. With `allowed = []`, an assumption-free
support is required. -/
structure SupportRequirement where
  conclusion : String
  required : Status
  allowed : List String
  deriving DecidableEq, Repr

/-- The support `s` meets the requirement `r`. -/
def SupportRequirement.Meets (r : SupportRequirement) (s : Support) : Prop :=
  r.required ≤ s.status ∧ ∀ a ∈ s.assumptions, a ∈ r.allowed

/-- The computable form of `SupportRequirement.Meets`. -/
def SupportRequirement.meets (r : SupportRequirement) (s : Support) : Bool :=
  r.required.ble s.status && s.assumptions.all (· ∈ r.allowed)

theorem SupportRequirement.meets_iff (r : SupportRequirement) (s : Support) :
    r.meets s = true ↔ r.Meets s := by
  simp only [meets, Meets, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]; rfl

/-- A support that meets a requirement still meets it when replaced by one at least as
strong. -/
theorem SupportRequirement.Meets.mono {r : SupportRequirement} {s t : Support}
    (hst : s.Le t) (h : r.Meets s) : r.Meets t :=
  ⟨Status.le_trans h.1 hst.1, fun a ha => h.2 a (hst.2 a ha)⟩

/-- Security: no silent weakening by derivation. If a derived support meets `r`, so does
some support of every premise; if no support of one premise meets `r`, no derived
support does. -/
theorem deriveSupports_no_silent_weakening {e sc : String} {ps : List Conclusion}
    {p : Conclusion} {r : SupportRequirement} (hp : p ∈ ps)
    (hnone : ∀ t ∈ p.supports, ¬ r.Meets t) :
    ∀ s ∈ deriveSupports e sc ps, ¬ r.Meets s := fun s hs hm => by
  obtain ⟨t, ht, hle⟩ := deriveSupports_le hs hp
  exact hnone t ht (hm.mono hle)

/-- A support profile: requirements on conclusions. -/
abbrev SupportProfile := List SupportRequirement

/-- `r` is satisfied by `cs`: the conclusion of `cs` with id `r.conclusion` (the first)
exists, none of its supports is refuted (fail closed), and one of its supports meets
`r`. -/
def SupportRequirement.Satisfied (cs : List Conclusion) (r : SupportRequirement) : Prop :=
  ∃ c, cs.find? (·.id == r.conclusion) = some c ∧
    (∀ s ∈ c.supports, s.status ≠ .refuted) ∧ ∃ s ∈ c.supports, r.Meets s

/-- The computable form of `SupportRequirement.Satisfied`. -/
def SupportRequirement.holds (cs : List Conclusion) (r : SupportRequirement) : Bool :=
  match cs.find? (·.id == r.conclusion) with
  | none => false
  | some c => c.supports.all (·.status != .refuted) && c.supports.any r.meets

theorem SupportRequirement.holds_iff (cs : List Conclusion) (r : SupportRequirement) :
    r.holds cs = true ↔ r.Satisfied cs := by
  unfold holds Satisfied
  cases cs.find? (·.id == r.conclusion) with
  | none => simp
  | some c => simp [SupportRequirement.meets_iff]

/-- Security, fail closed: a conclusion with a refuted support satisfies no requirement,
whatever its other supports. -/
theorem not_satisfied_of_refuted {cs : List Conclusion} {r : SupportRequirement}
    {c : Conclusion} {s : Support} (hc : cs.find? (·.id == r.conclusion) = some c)
    (hs : s ∈ c.supports) (hr : s.status = .refuted) : ¬ r.Satisfied cs := by
  rintro ⟨d, hd, hno, _⟩
  rw [hc] at hd
  cases hd
  exact hno s hs hr

/-- Check the conclusions `cs` against the profile `p`: the requirements of `p` that `cs`
does not satisfy, in the order of `p`. The profile is met exactly when this is empty. -/
def checkSupports (cs : List Conclusion) (p : SupportProfile) : List SupportRequirement :=
  p.filter fun r => !r.holds cs

theorem mem_checkSupports {cs : List Conclusion} {p : SupportProfile}
    {r : SupportRequirement} : r ∈ checkSupports cs p ↔ r ∈ p ∧ ¬ r.Satisfied cs := by
  simp [checkSupports, ← SupportRequirement.holds_iff]

/-- Soundness and completeness: nothing is reported exactly when every requirement of the
profile is satisfied. -/
theorem checkSupports_eq_nil_iff {cs : List Conclusion} {p : SupportProfile} :
    checkSupports cs p = [] ↔ ∀ r ∈ p, r.Satisfied cs := by
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · intro h r hr
    exact Classical.byContradiction fun hs => h r (mem_checkSupports.2 ⟨hr, hs⟩)
  · intro h r hr
    exact (mem_checkSupports.1 hr).2 (h r (mem_checkSupports.1 hr).1)

/-- Security, fail closed: adding a refuted support to a conclusion makes every
requirement on it unmet (the conclusion is the first with its id). -/
theorem checkSupports_addSupports_refuted {cs ds : List Conclusion} {c : Conclusion}
    {ss : List Support} {s : Support} {p : SupportProfile} {r : SupportRequirement}
    (hpre : ∀ d ∈ cs, d.id ≠ c.id) (hs : s ∈ ss) (hr : s.status = .refuted) (hrp : r ∈ p)
    (hrc : r.conclusion = c.id) : r ∈ checkSupports (cs ++ c.addSupports ss :: ds) p := by
  have hnone : cs.find? (·.id == r.conclusion) = none :=
    List.find?_eq_none.2 fun d hd => by simpa [hrc] using hpre d hd
  have hfind : (cs ++ c.addSupports ss :: ds).find? (·.id == r.conclusion) =
      some (c.addSupports ss) := by
    rw [hrc] at hnone ⊢
    simp [List.find?_append, hnone, List.find?_cons, Conclusion.addSupports]
  exact mem_checkSupports.2
    ⟨hrp, not_satisfied_of_refuted hfind (mem_addSupports.2 (.inr hs)) hr⟩

/-- `Extended cs cs'`: `cs'` lists the same ids in the same order as `cs`, each with every
support it had in `cs` and possibly more, none of them refuted: every refuted support of
`cs'` was already in `cs`. -/
inductive Extended : List Conclusion → List Conclusion → Prop
  | nil : Extended [] []
  | cons {c c' : Conclusion} {cs cs' : List Conclusion} :
      c.id = c'.id → (∀ s ∈ c.supports, s ∈ c'.supports) →
      (∀ s ∈ c'.supports, s.status = .refuted → s ∈ c.supports) → Extended cs cs' →
      Extended (c :: cs) (c' :: cs')

theorem Extended.refl : (cs : List Conclusion) → Extended cs cs
  | [] => .nil
  | _ :: cs => .cons rfl (fun _ h => h) (fun _ h _ => h) (Extended.refl cs)

/-- Adding independent supports that are not refuted to one conclusion of a list extends
the list. -/
theorem Extended.addSupports (cs ds : List Conclusion) (c : Conclusion) (ss : List Support)
    (hss : ∀ s ∈ ss, s.status ≠ .refuted) :
    Extended (cs ++ c :: ds) (cs ++ c.addSupports ss :: ds) := by
  induction cs with
  | nil =>
    refine .cons rfl (fun _ h => mem_addSupports.2 (.inl h)) (fun s h hr => ?_)
      (Extended.refl ds)
    rcases mem_addSupports.1 h with h | h
    · exact h
    · exact absurd hr (hss s h)
  | cons _ _ ih => exact .cons rfl (fun _ h => h) (fun _ h _ => h) ih

theorem SupportRequirement.Satisfied.mono {cs cs' : List Conclusion} {r : SupportRequirement}
    (hx : Extended cs cs') (h : r.Satisfied cs) : r.Satisfied cs' := by
  induction hx with
  | nil => exact h
  | @cons c c' _ _ hid hsub hnew _ ih =>
    obtain ⟨d, hd, hreq⟩ := h
    by_cases hc : (c.id == r.conclusion) = true
    · have hc' : (c'.id == r.conclusion) = true := hid ▸ hc
      simp only [List.find?_cons, hc] at hd
      cases hd
      obtain ⟨hno, s, hs, hm⟩ := hreq
      exact ⟨c', by simp [List.find?_cons, hc'],
        fun t ht hr => hno t (hnew t ht hr) hr, s, hsub s hs, hm⟩
    · have hc0 : (c.id == r.conclusion) = false := by simpa using hc
      have hc' : (c'.id == r.conclusion) = false := hid ▸ hc0
      simp only [List.find?_cons, hc0] at hd
      obtain ⟨d', hd', hreq'⟩ := ih ⟨d, hd, hreq⟩
      exact ⟨d', by simp [List.find?_cons, hc', hd'], hreq'⟩

/-- Monotonicity: adding supports that are not refuted never turns "met" into "unmet". -/
theorem checkSupports_mono {cs cs' : List Conclusion} {p : SupportProfile}
    (hx : Extended cs cs') (h : checkSupports cs p = []) : checkSupports cs' p = [] :=
  checkSupports_eq_nil_iff.2 fun r hr => (checkSupports_eq_nil_iff.1 h r hr).mono hx

/-- `Extended` relates premise lists of the same length, position by position. -/
theorem Extended.length_eq {ps ps' : List Conclusion} (hx : Extended ps ps') :
    ps.length = ps'.length := by
  induction hx with
  | nil => rfl
  | cons _ _ _ _ ih => simp [ih]

theorem choices_mono {ps ps' : List Conclusion} (hx : Extended ps ps') {c : List Support}
    (hc : c ∈ choices (ps.map (·.supports))) : c ∈ choices (ps'.map (·.supports)) := by
  induction hx generalizing c with
  | nil => exact hc
  | cons _ hsub _ _ ih =>
    simp only [List.map_cons, choices, List.mem_flatMap, List.mem_map] at hc ⊢
    obtain ⟨a, ha, c', hc', rfl⟩ := hc
    exact ⟨a, hsub a ha, c', ih hc', rfl⟩

/-- Monotonicity of derivation: adding supports to the premises never removes a derived
support. It can add derived supports, and one of them is refuted when it takes a refuted
support of another premise; the check then fails closed. -/
theorem deriveSupports_mono {e sc : String} {ps ps' : List Conclusion} (hx : Extended ps ps')
    {s : Support} (hs : s ∈ deriveSupports e sc ps) : s ∈ deriveSupports e sc ps' := by
  obtain ⟨hne, c, hc, rfl⟩ := mem_deriveSupports.1 hs
  have hne' : ps' ≠ [] := by
    intro h
    have := hx.length_eq
    simp [h] at this
    exact hne this
  exact mem_deriveSupports.2 ⟨hne', c, choices_mono hx hc, rfl⟩

/-! ## Completeness of supports against an inventory

The check of supports fails closed on a refuted support, so removing that support from a
conclusion can turn "unmet" into "met". As for claims, this is detected only against an
`Inventory`, which here gives the number of supports of each conclusion
(`SupportRequirement.SatisfiedComplete.of_sublist`). The integrity of the inventory is assumed,
as for claims.
-/

/-- `r` is satisfied by `cs`, and the conclusion of `cs` with id `r.conclusion` (the first) has
exactly as many supports as the inventory `inv` says. -/
def SupportRequirement.SatisfiedComplete (inv : Inventory) (cs : List Conclusion)
    (r : SupportRequirement) : Prop :=
  (∃ c, cs.find? (·.id == r.conclusion) = some c ∧ c.supports.length = inv r.conclusion) ∧
    r.Satisfied cs

/-- The computable form of `SupportRequirement.SatisfiedComplete`. -/
def SupportRequirement.holdsComplete (inv : Inventory) (cs : List Conclusion)
    (r : SupportRequirement) : Bool :=
  (match cs.find? (·.id == r.conclusion) with
    | none => false
    | some c => c.supports.length == inv r.conclusion) && r.holds cs

theorem SupportRequirement.holdsComplete_iff (inv : Inventory) (cs : List Conclusion)
    (r : SupportRequirement) : r.holdsComplete inv cs = true ↔ r.SatisfiedComplete inv cs := by
  unfold holdsComplete SatisfiedComplete
  rw [Bool.and_eq_true, SupportRequirement.holds_iff]
  cases cs.find? (·.id == r.conclusion) <;> simp

/-- Check the conclusions `cs` against the profile `p` and the inventory `inv`: as
`checkSupports`, with a requirement also reported when the number of supports of its
conclusion is not the inventory's. -/
def checkSupportsComplete (inv : Inventory) (cs : List Conclusion) (p : SupportProfile) :
    List SupportRequirement :=
  p.filter fun r => !r.holdsComplete inv cs

/-- Soundness and completeness against an inventory: nothing is reported exactly when every
requirement of the profile is satisfied and its conclusion has the inventory's number of
supports. -/
theorem checkSupportsComplete_eq_nil_iff {inv : Inventory} {cs : List Conclusion}
    {p : SupportProfile} :
    checkSupportsComplete inv cs p = [] ↔ ∀ r ∈ p, r.SatisfiedComplete inv cs := by
  simp [checkSupportsComplete, List.filter_eq_nil_iff, SupportRequirement.holdsComplete_iff]

/-- Security: against an inventory that the supports of the conclusion `c` match, the
conclusion `c'` with a sublist of those supports satisfies `r` only if `c` does. Removing
supports never turns "unmet" into "met". -/
theorem SupportRequirement.SatisfiedComplete.of_sublist {inv : Inventory}
    {cs cs' : List Conclusion} {r : SupportRequirement} {c c' : Conclusion}
    (hc : cs.find? (·.id == r.conclusion) = some c)
    (hc' : cs'.find? (·.id == r.conclusion) = some c')
    (hsub : c'.supports.Sublist c.supports) (hinv : c.supports.length = inv r.conclusion)
    (h : r.SatisfiedComplete inv cs') : r.SatisfiedComplete inv cs := by
  obtain ⟨⟨d, hd, hlen⟩, e, he, hno, hm⟩ := h
  rw [hc'] at hd he
  cases hd
  cases he
  have heq : c'.supports = c.supports := hsub.eq_of_length (hlen.trans hinv.symm)
  exact ⟨⟨c, hc, hinv⟩, c, hc, heq ▸ hno, heq ▸ hm⟩

/-! ## Requirements with allowed assumptions

`Requirement.Satisfied` allows no assumption. A claim that names assumptions
(`Claim.assumptions`), or that is itself an assumption (`assumed`), is accepted only by a
requirement that names what it carries (`Claim.carried`): `Requirement.SatisfiedAllowing` asks,
of every claim that the requirement reads (`Requirement.Reads`: its id and its subject), the
level of the requirement and that each carried assumption is in a list `allowed` that the
requirement states. It reads the status of the claim itself. For claims that name no subject it
is `SupportRequirement.Meets` applied to every claim that the requirement reads, read as a
support (`Claim.support`, `Requirement.satisfiedAllowing_iff_meets_support`); the support of a
claim about a subject is lowered, so that path would refuse every such claim above `unknown`.
With `allowed = []` it is `Requirement.Satisfied`, and `checkAllowing` is `check`.

What is proven, by theorem:

* with nothing allowed it is the plain check, for one requirement
  (`Requirement.satisfied_iff_satisfiedAllowing_nil`) and for a profile, where the requirements
  reported are those that `check` reports (`checkAllowing_nil`,
  `check_met_iff_checkAllowing_nil`); what the plain check accepts is accepted under every
  allowed list (`Requirement.Satisfied.satisfiedAllowing`);
* allowing assumptions never lowers the level: it is never more permissive than the level alone
  (`Requirement.SatisfiedAllowing.satisfiedLevel`). It can be more permissive than the plain
  check, which is its purpose, and it is the same when no claim that the requirement reads
  carries an assumption (`Requirement.satisfiedAllowing_iff_satisfied`), or when the required
  status is `proven` or `tested` and no claim that it reads names an assumption
  (`Requirement.satisfiedAllowing_iff_satisfied_of_floor`);
* security, no unconditional acceptance: a claim that the requirement reads and that carries an
  assumption outside `allowed` fails the requirement, whatever its status
  (`Requirement.not_satisfiedAllowing_of_not_allowed`);
* allowing more assumptions never turns "satisfied" into "not satisfied"
  (`Requirement.SatisfiedAllowing.mono_allowed`);
* a refuted claim that the requirement reads still fails it
  (`Requirement.not_satisfiedAllowing_of_refuted`), wherever it stands
  (`Requirement.satisfiedAllowing_perm`, `checkAllowing_perm`);
* allowing the name of an `assumed` claim does not lower the status that is required: for
  `proven` or `tested`, an `assumed` claim that the requirement reads fails it for every
  `allowed` (`Requirement.not_satisfiedAllowing_of_assumed`);
* the subject is matched exactly, as by the plain check: a claim about another subject, or
  about none, is not read (`Requirement.not_satisfiedAllowing_of_no_claim_about`);
* the check is sound and complete: `checkAllowing_eq_nil_iff`, `mem_checkAllowing`;
* strengthening evidence (`Strengthened`) never turns "met" into "unmet", for every allowed
  list: `Requirement.SatisfiedAllowing.mono`, `checkAllowing_mono`;
* the reasons of refusal (`Requirement.refusals`) are empty exactly when the requirement is met
  (`Requirement.refusals_eq_nil_iff`), and they are the same, up to their order, for any
  reordering of the claims (`Requirement.refusals_perm`).

What this section does not contain: a conclusion that rests on a tested claim and on an assumed
claim together has, by `combineStatus`, the status `unknown`, and no `allowed` list makes it
reach `tested`; a reading of such a chain is not defined here. Whether an allowed assumption
holds is outside the model.
-/

/-- `r` is satisfied by `cs` under the allowed assumptions `allowed`: `r` reads some claim of
`cs` (one with the id `r.claim` and the subject `r.subject`), and every claim of `cs` that it
reads is at least as strong as `r.required` and carries (`Claim.carried`) no assumption outside
`allowed`. It is `Requirement.Satisfied` with "carries no assumption outside `allowed`" in place
of "carries no assumption", and it reads the status of the claim itself, whatever its subject.
It does not go through `Claim.support`, which lowers the status of a claim about a subject; for
claims that name no subject the two agree (`Requirement.satisfiedAllowing_iff_meets_support`). -/
def Requirement.SatisfiedAllowing (allowed : List String) (cs : List Claim) (r : Requirement) :
    Prop :=
  (∃ c ∈ cs, r.Reads c) ∧
    ∀ c ∈ cs, r.Reads c → r.required ≤ c.status ∧ ∀ a ∈ c.carried, a ∈ allowed

/-- `Requirement.SatisfiedAllowing` in terms of statuses and carried assumptions. -/
theorem Requirement.satisfiedAllowing_iff {allowed : List String} {cs : List Claim}
    {r : Requirement} :
    r.SatisfiedAllowing allowed cs ↔ (∃ c ∈ cs, r.Reads c) ∧
      ∀ c ∈ cs, r.Reads c →
        r.required ≤ c.status ∧ ∀ a ∈ c.carried, a ∈ allowed :=
  Iff.rfl

/-- The relation to the requirements on supports: when every claim that `r` reads names no
subject, `Requirement.SatisfiedAllowing` asks `SupportRequirement.Meets` of every claim that `r`
reads, read as a support (`Claim.support`). The hypothesis is needed: the support of a claim
about a subject is at most `unknown` (`Claim.support_status_le_unknown`), so through
`Claim.support` such a claim would meet no requirement above `unknown` (a `#guard` at the end of
this file). -/
theorem Requirement.satisfiedAllowing_iff_meets_support {allowed : List String}
    {cs : List Claim} {r : Requirement} (hns : ∀ c ∈ cs, r.Reads c → c.subject = none) :
    r.SatisfiedAllowing allowed cs ↔ (∃ c ∈ cs, r.Reads c) ∧
      ∀ c ∈ cs, r.Reads c →
        SupportRequirement.Meets ⟨r.claim, r.required, allowed⟩ c.support :=
  and_congr_right fun _ => forall_congr' fun c => forall_congr' fun hc =>
    forall_congr' fun hr => by
      rw [Claim.support_of_no_subject (hns c hc hr)]
      exact Iff.rfl

/-- The computable form of `Requirement.SatisfiedAllowing`. -/
def Requirement.holdsAllowing (allowed : List String) (cs : List Claim) (r : Requirement) : Bool :=
  cs.any r.reads && cs.all fun c =>
    !r.reads c || (r.required.ble c.status && c.carried.all (· ∈ allowed))

theorem Requirement.holdsAllowing_iff (allowed : List String) (cs : List Claim) (r : Requirement) :
    r.holdsAllowing allowed cs = true ↔ r.SatisfiedAllowing allowed cs := by
  have hall : ∀ c : Claim, c.carried.all (· ∈ allowed) = true ↔ ∀ a ∈ c.carried, a ∈ allowed :=
    fun c => by simp
  simp only [holdsAllowing, SatisfiedAllowing, Bool.and_eq_true, List.any_eq_true, reads_iff]
  rw [List.all_eq_true]
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', hall]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun c hc hid => (h2 c hc).resolve_left fun hne => by
      rw [(r.reads_iff c).2 hid] at hne; cases hne⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun c hc => ?_⟩
    by_cases hid : r.reads c = true
    · exact .inr (h2 c hc ((r.reads_iff c).1 hid))
    · exact .inl (by simpa using hid)

instance (allowed : List String) (cs : List Claim) (r : Requirement) :
    Decidable (r.SatisfiedAllowing allowed cs) :=
  decidable_of_iff _ (r.holdsAllowing_iff allowed cs)

/-- Allowing assumptions never lowers the level: a requirement satisfied under any `allowed`
list reaches its level (`Requirement.SatisfiedLevel`). It need not be satisfied in the sense of
`Requirement.Satisfied`, which allows nothing: a `proven` claim that names `h` meets the
requirement that allows `h`, and not the plain one (a `#guard` at the end of this file). -/
theorem Requirement.SatisfiedAllowing.satisfiedLevel {allowed : List String} {cs : List Claim}
    {r : Requirement} (h : r.SatisfiedAllowing allowed cs) : r.SatisfiedLevel cs :=
  ⟨h.1, fun c hc hid => (h.2 c hc hid).1⟩

/-- The plain check is the check with nothing allowed. -/
theorem Requirement.satisfied_iff_satisfiedAllowing_nil {cs : List Claim} {r : Requirement} :
    r.Satisfied cs ↔ r.SatisfiedAllowing [] cs :=
  and_congr_right fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    and_congr_right fun _ => List.eq_nil_iff_forall_not_mem.trans
      (forall_congr' fun _ => ⟨fun h ha => absurd ha h, fun h ha => nomatch h ha⟩)

/-- The computable forms agree: `Requirement.holds` is `Requirement.holdsAllowing` with nothing
allowed. -/
theorem Requirement.holds_eq_holdsAllowing_nil (cs : List Claim) (r : Requirement) :
    r.holds cs = r.holdsAllowing [] cs :=
  Bool.eq_iff_iff.2 (by
    rw [holds_iff, holdsAllowing_iff]; exact satisfied_iff_satisfiedAllowing_nil)

/-- Monotone in the allowed list: a requirement satisfied under `allowed` is satisfied under
every list that contains `allowed`. -/
theorem Requirement.SatisfiedAllowing.mono_allowed {allowed allowed' : List String}
    {cs : List Claim} {r : Requirement} (hsub : allowed ⊆ allowed')
    (h : r.SatisfiedAllowing allowed cs) : r.SatisfiedAllowing allowed' cs :=
  ⟨h.1, fun c hc hid => ⟨(h.2 c hc hid).1, fun a ha => hsub ((h.2 c hc hid).2 a ha)⟩⟩

/-- What the plain check accepts is accepted under every allowed list. -/
theorem Requirement.Satisfied.satisfiedAllowing {allowed : List String} {cs : List Claim}
    {r : Requirement} (h : r.Satisfied cs) : r.SatisfiedAllowing allowed cs :=
  (satisfied_iff_satisfiedAllowing_nil.1 h).mono_allowed (List.nil_subset _)

/-- Compatibility: when no claim of `cs` that `r` reads carries an assumption, the allowed list
changes nothing: the requirement is satisfied under it exactly when the plain check satisfies it
(and, by `Requirement.satisfied_iff_satisfiedLevel`, when its level is reached). -/
theorem Requirement.satisfiedAllowing_iff_satisfied {allowed : List String} {cs : List Claim}
    {r : Requirement} (hno : ∀ c ∈ cs, r.Reads c → c.carried = []) :
    r.SatisfiedAllowing allowed cs ↔ r.Satisfied cs :=
  ⟨fun h => (satisfied_iff_satisfiedLevel hno).2 h.satisfiedLevel, Satisfied.satisfiedAllowing⟩

/-- A claim that is not `assumed` carries exactly its named assumptions. -/
theorem Claim.carried_of_ne_assumed {c : Claim} (h : c.status ≠ .assumed) :
    c.carried = c.assumptions := by
  simp [Claim.carried, h]

/-- Compatibility for a required status of `proven` or `tested`: when no claim of `cs` that `r`
reads names an assumption (`Claim.assumptions`), the allowed list changes nothing: the
requirement is satisfied under it exactly when the plain check satisfies it (and, by
`Requirement.satisfied_iff_satisfiedLevel_of_floor`, when its level is reached). A claim that
`r` reads may be `assumed`, and so carry its own id: it fails every reading, since `assumed` is
below neither `proven` nor `tested`. -/
theorem Requirement.satisfiedAllowing_iff_satisfied_of_floor {allowed : List String}
    {cs : List Claim} {r : Requirement} (hreq : r.required = .proven ∨ r.required = .tested)
    (hno : ∀ c ∈ cs, r.Reads c → c.assumptions = []) :
    r.SatisfiedAllowing allowed cs ↔ r.Satisfied cs :=
  ⟨fun h => (satisfied_iff_satisfiedLevel_of_floor hreq hno).2 h.satisfiedLevel,
    Satisfied.satisfiedAllowing⟩

/-- Security, no unconditional acceptance: a claim that a requirement reads and that carries an
assumption outside `allowed` fails the requirement, whatever its status and whatever the other
claims that it reads say. -/
theorem Requirement.not_satisfiedAllowing_of_not_allowed {allowed : List String}
    {cs : List Claim} {r : Requirement} {c : Claim} {a : String} (hc : c ∈ cs)
    (hid : r.Reads c) (ha : a ∈ c.carried) (hna : a ∉ allowed) :
    ¬ r.SatisfiedAllowing allowed cs :=
  fun h => hna ((h.2 c hc hid).2 a ha)

/-- Security: a refuted claim that a requirement reads fails it under every `allowed` list
(a requirement for `refuted` is excepted, as in `Requirement.not_satisfied_of_refuted`). -/
theorem Requirement.not_satisfiedAllowing_of_refuted {allowed : List String} {cs : List Claim}
    {r : Requirement} {c : Claim} (hc : c ∈ cs) (hid : r.Reads c)
    (hr : c.status = .refuted) (hreq : r.required ≠ .refuted) :
    ¬ r.SatisfiedAllowing allowed cs := fun h => by
  have hle : r.required ≤ c.status := (h.2 c hc hid).1
  rw [hr] at hle
  exact hreq (Status.le_antisymm hle (Status.refuted_le _))

/-- Security: the subject is matched exactly under every `allowed` list. A requirement is not
satisfied when no claim with its id has its subject, whatever the claims with its id about
other subjects, or about none, say and whatever is allowed. -/
theorem Requirement.not_satisfiedAllowing_of_no_claim_about {allowed : List String}
    {cs : List Claim} {r : Requirement}
    (h : ∀ c ∈ cs, c.id = r.claim → c.subject ≠ r.subject) :
    ¬ r.SatisfiedAllowing allowed cs := by
  rintro ⟨⟨c, hc, hid, hsub⟩, _⟩
  exact h c hc hid hsub

/-- Monotonicity under an allowed list: strengthening the evidence (`Strengthened`) never turns
"satisfied" into "not satisfied", whatever is allowed. This is why a stronger claim carries no
assumption that the weaker did not: for one claim replaced by one of the same id, the list that
allows exactly what the weaker claim carries makes that condition necessary
(`Strengthened.of_satisfiedAllowing_imp`). -/
theorem Requirement.SatisfiedAllowing.mono {allowed : List String} {cs cs' : List Claim}
    {r : Requirement} (hs : Strengthened cs cs') (h : r.SatisfiedAllowing allowed cs) :
    r.SatisfiedAllowing allowed cs' := by
  obtain ⟨⟨d, hd, hdid⟩, hall⟩ := h
  obtain ⟨d', hd', hdid', hdsb'⟩ := hs.exists_of_mem_left hd
  refine ⟨⟨d', hd', hdid'.trans hdid.1, hdsb'.trans hdid.2⟩, fun x' hx' hxid' => ?_⟩
  obtain ⟨x, hx, hxid, hxsb, hle, hsub⟩ := hs.exists_of_mem_right hx'
  have hx2 := hall x hx ⟨hxid.trans hxid'.1, hxsb.trans hxid'.2⟩
  exact ⟨Status.le_trans hx2.1 hle, fun a ha => hx2.2 a (hsub a ha)⟩

/-- Necessity, for one claim: if replacing `c` by `c'`, with the same id, turns no requirement
satisfied under an allowed list into an unsatisfied one, whatever the list, the two are related
as `Strengthened` asks. The list that allows exactly what `c` carries shows that `c'` carries
nothing else, and the requirement about the subject of `c` shows that `c'` has that subject.
Like `StrengthenedPlain.of_satisfied_imp`, this is about one claim replaced by one of the same
id, not about lists. -/
theorem Strengthened.of_satisfiedAllowing_imp {c c' : Claim} (hid : c.id = c'.id)
    (h : ∀ (allowed : List String) (r : Requirement),
      r.SatisfiedAllowing allowed [c] → r.SatisfiedAllowing allowed [c']) :
    Strengthened [c] [c'] := by
  obtain ⟨⟨d, hd, hrd⟩, hall⟩ := h c.carried ⟨c.id, c.status, c.subject⟩
    ⟨⟨c, List.mem_singleton.2 rfl, rfl, rfl⟩, fun d hd _ => by
      rw [List.mem_singleton.1 hd]; exact ⟨Status.le_refl _, fun _ ha => ha⟩⟩
  rw [List.mem_singleton.1 hd] at hrd
  have h' := hall c' (List.mem_singleton.2 rfl) hrd
  exact .cons hid hrd.2.symm h'.1 h'.2 .nil

/-- A requirement is satisfied under `allowed` by a list of claims exactly when it is satisfied
under `allowed` by any reordering of it. -/
theorem Requirement.satisfiedAllowing_perm {allowed : List String} {cs cs' : List Claim}
    {r : Requirement} (hp : cs.Perm cs') :
    r.SatisfiedAllowing allowed cs ↔ r.SatisfiedAllowing allowed cs' := by
  simp only [SatisfiedAllowing, hp.mem_iff]

/-- The status that is required is not lowered by allowing a name: when `r.required` is `proven`
or `tested`, an `assumed` claim that `r` reads fails the requirement for every `allowed` list,
the one that names the claim included. -/
theorem Requirement.not_satisfiedAllowing_of_assumed {allowed : List String} {cs : List Claim}
    {r : Requirement} {c : Claim} (hreq : r.required = .proven ∨ r.required = .tested)
    (hc : c ∈ cs) (hid : r.Reads c) (hs : c.status = .assumed) :
    ¬ r.SatisfiedAllowing allowed cs := fun h => by
  have hle : r.required ≤ c.status := (h.2 c hc hid).1
  rw [hs] at hle
  rcases hreq with hr | hr <;> rw [hr] at hle <;> exact absurd hle (by decide)

/-- A requirement with the assumptions that it allows: the claim `claim` about `subject` must
reach the status `required` and carry no assumption outside `allowed`. Without an `allowed`
list, none is allowed. The subject is the one of `Requirement`, matched exactly. -/
structure AllowingRequirement extends Requirement where
  allowed : List String := []
  deriving DecidableEq, Repr

/-- A profile of requirements, each with the assumptions that it allows. -/
abbrev AllowingProfile := List AllowingRequirement

/-- Check the claims `cs` against the profile `p`: the requirements of `p` that `cs` does not
satisfy under their own allowed assumptions (`Requirement.SatisfiedAllowing`), in the order of
`p`. The profile is met exactly when this is empty. -/
def checkAllowing (cs : List Claim) (p : AllowingProfile) : List AllowingRequirement :=
  p.filter fun r => !r.toRequirement.holdsAllowing r.allowed cs

theorem mem_checkAllowing {cs : List Claim} {p : AllowingProfile} {r : AllowingRequirement} :
    r ∈ checkAllowing cs p ↔ r ∈ p ∧ ¬ r.toRequirement.SatisfiedAllowing r.allowed cs := by
  simp [checkAllowing, ← Requirement.holdsAllowing_iff]

/-- Soundness and completeness: nothing is reported exactly when every requirement of the
profile is satisfied under its own allowed assumptions. -/
theorem checkAllowing_eq_nil_iff {cs : List Claim} {p : AllowingProfile} :
    checkAllowing cs p = [] ↔ ∀ r ∈ p, r.toRequirement.SatisfiedAllowing r.allowed cs := by
  simp [checkAllowing, List.filter_eq_nil_iff, Requirement.holdsAllowing_iff]

/-- The requirements reported do not depend on the order of the claims. -/
theorem checkAllowing_perm {cs cs' : List Claim} (hp : cs.Perm cs') (p : AllowingProfile) :
    checkAllowing cs p = checkAllowing cs' p :=
  List.filter_congr fun r _ => congrArg (!·) (Bool.eq_iff_iff.2 (by
    rw [Requirement.holdsAllowing_iff, Requirement.holdsAllowing_iff]
    exact Requirement.satisfiedAllowing_perm hp))

/-- Monotonicity: strengthening the evidence never turns "met" into "unmet", whatever each
requirement allows. -/
theorem checkAllowing_mono {cs cs' : List Claim} {p : AllowingProfile}
    (hs : Strengthened cs cs') (h : checkAllowing cs p = []) : checkAllowing cs' p = [] :=
  checkAllowing_eq_nil_iff.2 fun r hr => (checkAllowing_eq_nil_iff.1 h r hr).mono hs

/-- `r` is satisfied by `cs` under `allowed`, and `cs` has exactly as many claims with the id
`r.claim` and the subject `r.subject` as the inventory `inv` says. -/
def Requirement.SatisfiedAllowingComplete (inv : ClaimInventory) (allowed : List String)
    (cs : List Claim) (r : Requirement) : Prop :=
  cs.countP r.reads = inv r.claim r.subject ∧ r.SatisfiedAllowing allowed cs

/-- Check the claims `cs` against the profile `p` and the inventory `inv`: as `checkAllowing`,
with a requirement also reported when the number of claims with its id and its subject is not
the inventory's. -/
def checkAllowingComplete (inv : ClaimInventory) (cs : List Claim) (p : AllowingProfile) :
    List AllowingRequirement :=
  p.filter fun r => !(cs.countP r.toRequirement.reads == inv r.claim r.subject &&
    r.toRequirement.holdsAllowing r.allowed cs)

/-- Soundness and completeness against an inventory. -/
theorem checkAllowingComplete_eq_nil_iff {inv : ClaimInventory} {cs : List Claim}
    {p : AllowingProfile} : checkAllowingComplete inv cs p = [] ↔
      ∀ r ∈ p, r.toRequirement.SatisfiedAllowingComplete inv r.allowed cs := by
  simp [checkAllowingComplete, List.filter_eq_nil_iff, Requirement.holdsAllowing_iff,
    Requirement.SatisfiedAllowingComplete]

/-- Security: against an inventory that the claims `cs` match on the id and the subject of `r`,
a sublist of `cs` satisfies `r` under `allowed` only if `cs` does. Removing claims never turns
"unmet" into "met", whatever is allowed. -/
theorem Requirement.SatisfiedAllowingComplete.of_sublist {inv : ClaimInventory}
    {allowed : List String} {cs cs' : List Claim} {r : Requirement} (hsub : cs'.Sublist cs)
    (hinv : cs.countP r.reads = inv r.claim r.subject)
    (h : r.SatisfiedAllowingComplete inv allowed cs') :
    r.SatisfiedAllowingComplete inv allowed cs := by
  have hf : cs'.filter r.reads = cs.filter r.reads :=
    (hsub.filter _).eq_of_length (by
      rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter, h.1, hinv])
  obtain ⟨⟨c, hc, hid⟩, hall⟩ := h.2
  refine ⟨hinv, ⟨c, hsub.subset hc, hid⟩, fun d hd hdid => hall d ?_ hdid⟩
  have hd' : d ∈ cs.filter r.reads := List.mem_filter.2 ⟨hd, (r.reads_iff d).2 hdid⟩
  rw [← hf] at hd'
  exact (List.mem_filter.1 hd').1

/-- Security: against an inventory that the claims `cs` match on every id and subject of the
profile, a sublist of `cs` reports nothing only if `cs` reports nothing. -/
theorem checkAllowingComplete_of_sublist {inv : ClaimInventory} {cs cs' : List Claim}
    {p : AllowingProfile} (hsub : cs'.Sublist cs)
    (hinv : ∀ r ∈ p, cs.countP r.toRequirement.reads = inv r.claim r.subject)
    (h : checkAllowingComplete inv cs' p = []) : checkAllowingComplete inv cs p = [] :=
  checkAllowingComplete_eq_nil_iff.2 fun r hr =>
    (checkAllowingComplete_eq_nil_iff.1 h r hr).of_sublist hsub (hinv r hr)

/-- The plain check is the check with nothing allowed: for a profile read with no allowed
assumption, `checkAllowing` reports the requirements that `check` reports (`failing`), in the
same order. -/
theorem checkAllowing_nil (cs : List Claim) (p : Profile) :
    checkAllowing cs (p.map fun r => { toRequirement := r }) =
      (failing cs p).map fun r => { toRequirement := r } := by
  rw [checkAllowing, failing, List.filter_map]
  exact congrArg _ (List.filter_congr fun r _ =>
    congrArg (!·) (Requirement.holds_eq_holdsAllowing_nil cs r).symm)

/-- `check` is met exactly when `checkAllowing`, with nothing allowed, reports nothing. -/
theorem check_met_iff_checkAllowing_nil {cs : List Claim} {p : Profile} :
    check cs p = .met ↔ checkAllowing cs (p.map fun r => { toRequirement := r }) = [] := by
  rw [checkAllowing_nil, List.map_eq_nil_iff, check_eq]
  by_cases hf : failing cs p = [] <;> simp [hf]

/-! ## Reasons of refusal -/

/-- Why a requirement is not met: it reads no claim (none has its id and its subject), a claim
that it reads is below the level (with the status of that claim), or a claim that it reads
carries assumptions that are not allowed (with those assumptions). The second and the third are
independent: one claim can give both. -/
inductive Refusal where
  | noClaim
  | level (actual : Status)
  | assumptions (notAllowed : List String)
  deriving DecidableEq, Repr

/-- The reasons why `cs` does not satisfy `r` under the allowed assumptions `allowed`: `noClaim`
when `r` reads no claim, and then, for each claim that it reads in the order of `cs`, `level`
when its status is below `r.required` and `assumptions` when it carries assumptions outside
`allowed`. For the plain `check`, `allowed` is `[]`. There is none exactly when the requirement
is satisfied (`Requirement.refusals_eq_nil_iff`). -/
def Requirement.refusals (allowed : List String) (cs : List Claim) (r : Requirement) :
    List Refusal :=
  (if cs.any r.reads then [] else [.noClaim]) ++
    cs.flatMap fun c =>
      if r.reads c then
        (if r.required.ble c.status then [] else [.level c.status]) ++
          (if c.carried.all (allowed.contains ·) then []
            else [.assumptions (c.carried.filter (!allowed.contains ·))])
      else []

/-- A requirement has no reason of refusal exactly when it is satisfied. -/
theorem Requirement.refusals_eq_nil_iff {allowed : List String} {cs : List Claim}
    {r : Requirement} : r.refusals allowed cs = [] ↔ r.SatisfiedAllowing allowed cs := by
  simp only [refusals, List.append_eq_nil_iff, List.flatMap_eq_nil_iff, satisfiedAllowing_iff]
  refine and_congr (by simp [reads_iff]) (forall_congr' fun c => forall_congr' fun _ => ?_)
  by_cases hid : r.reads c = true
  · have hrd : r.Reads c := (r.reads_iff c).1 hid
    have hle : r.required ≤ c.status ↔ r.required.ble c.status = true := Iff.rfl
    by_cases hl : r.required.ble c.status = true <;>
      by_cases ha : c.carried.all (allowed.contains ·) = true <;> simp_all
  · have hrd : ¬ r.Reads c := fun h => hid ((r.reads_iff c).2 h)
    simp [hid, hrd]

/-- The plain check has no reason of refusal exactly when the requirement is satisfied. -/
theorem Requirement.refusals_nil_eq_nil_iff {cs : List Claim} {r : Requirement} :
    r.refusals [] cs = [] ↔ r.Satisfied cs :=
  refusals_eq_nil_iff.trans satisfied_iff_satisfiedAllowing_nil.symm

/-- The reasons of refusal of a reordering of the claims are a reordering of the reasons. -/
theorem Requirement.refusals_perm {allowed : List String} {cs cs' : List Claim}
    {r : Requirement} (hp : cs.Perm cs') :
    (r.refusals allowed cs).Perm (r.refusals allowed cs') := by
  unfold refusals
  rw [hp.any_eq]
  exact (hp.flatMap_right _).append_left _

/-- `noClaim` is a reason exactly when the requirement reads no claim: none has its id and its
subject. -/
theorem Requirement.noClaim_mem_refusals {allowed : List String} {cs : List Claim}
    {r : Requirement} :
    Refusal.noClaim ∈ r.refusals allowed cs ↔ ∀ c ∈ cs, ¬ r.Reads c := by
  have hno : ∀ c : Claim, Refusal.noClaim ∉
      (if r.reads c then
        (if r.required.ble c.status then [] else [Refusal.level c.status]) ++
          (if c.carried.all (allowed.contains ·) then []
            else [Refusal.assumptions (c.carried.filter (!allowed.contains ·))])
      else []) := by
    intro c
    split
    · split <;> split <;> simp
    · simp
  simp only [refusals, List.mem_append, List.mem_flatMap]
  constructor
  · rintro (h | ⟨c, _, hc⟩)
    · by_cases hany : cs.any r.reads = true
      · simp [hany] at h
      · exact fun c hc hrc => hany (List.any_eq_true.2 ⟨c, hc, (r.reads_iff c).2 hrc⟩)
    · exact absurd hc (hno c)
  · intro h
    have hany : cs.any r.reads = false := by
      cases hb : cs.any r.reads with
      | false => rfl
      | true =>
        obtain ⟨c, hc, hrc⟩ := List.any_eq_true.1 hb
        exact absurd ((r.reads_iff c).1 hrc) (h c hc)
    exact .inl (by simp [hany])

/-- `level s` is a reason exactly when a claim that the requirement reads has the status `s`,
and `s` is below the level required. The level is reported whether or not the assumptions of
that claim are allowed. -/
theorem Requirement.level_mem_refusals {allowed : List String} {cs : List Claim}
    {r : Requirement} {s : Status} : Refusal.level s ∈ r.refusals allowed cs ↔
      ∃ c ∈ cs, r.Reads c ∧ c.status = s ∧ ¬ r.required ≤ s := by
  have hle : ∀ c : Claim, r.required ≤ c.status ↔ r.required.ble c.status = true :=
    fun _ => Iff.rfl
  simp only [refusals, List.mem_append, List.mem_flatMap]
  constructor
  · rintro (h | ⟨c, hc, h⟩)
    · split at h <;> simp at h
    · refine ⟨c, hc, ?_⟩
      split at h
      · rename_i hid
        rcases List.mem_append.1 h with h | h
        · split at h
          · simp at h
          · rename_i hl
            have hs : s = c.status := by simpa using h
            exact ⟨(r.reads_iff c).1 hid, hs.symm, hs ▸ fun h => hl ((hle c).1 h)⟩
        · split at h <;> simp at h
      · simp at h
  · rintro ⟨c, hc, hid, rfl, hl⟩
    refine .inr ⟨c, hc, ?_⟩
    have hl' : r.required.ble c.status = false := by
      simpa using fun h => hl ((hle c).2 h)
    simp [(r.reads_iff c).2 hid, hl']

/-- `assumptions as` is a reason exactly when a claim that the requirement reads carries
assumptions outside `allowed`, and `as` lists them, in the order in which the claim carries
them. -/
theorem Requirement.assumptions_mem_refusals {allowed : List String} {cs : List Claim}
    {r : Requirement} {as : List String} : Refusal.assumptions as ∈ r.refusals allowed cs ↔
      ∃ c ∈ cs, r.Reads c ∧
        as = c.carried.filter (!allowed.contains ·) ∧ as ≠ [] := by
  have hne : ∀ c : Claim, c.carried.all (allowed.contains ·) = true ↔
      c.carried.filter (!allowed.contains ·) = [] := by
    intro c
    simp [List.filter_eq_nil_iff]
  simp only [refusals, List.mem_append, List.mem_flatMap]
  constructor
  · rintro (h | ⟨c, hc, h⟩)
    · split at h <;> simp at h
    · refine ⟨c, hc, ?_⟩
      split at h
      · rename_i hid
        rcases List.mem_append.1 h with h | h
        · split at h <;> simp at h
        · split at h
          · simp at h
          · rename_i ha
            have hs : as = c.carried.filter (!allowed.contains ·) := by simpa using h
            exact ⟨(r.reads_iff c).1 hid, hs, hs ▸ fun h => ha ((hne c).2 h)⟩
      · simp at h
  · rintro ⟨c, hc, hid, rfl, ha⟩
    refine .inr ⟨c, hc, ?_⟩
    have ha' : c.carried.all (allowed.contains ·) = false := by
      simpa using fun h => ha ((hne c).1 h)
    rw [(r.reads_iff c).2 hid, ha']
    simp

end Evident.Verification.Assurance

section
open Evident.Verification.Assurance

private def testClaim (id : String) (s : Status) : Claim := ⟨id, s, "", "", [], [], none⟩
/-- The claim `id` about the subject `subject`. -/
private def testClaimAbout (id subject : String) (s : Status) : Claim :=
  { testClaim id s with subject := some subject }
private def testSupport (s : Status) : Support := ⟨s, "", "", []⟩
private def testRequirement : Requirement := ⟨"x", .proven, none⟩
/-- The requirement that `x` about the subject `subject` is proven. -/
private def testRequirementAbout (subject : String) : Requirement :=
  ⟨"x", .proven, some subject⟩
private def testSupportRequirement : SupportRequirement := ⟨"x", .proven, []⟩
/-- The inventory that says `n` records were issued for `x` and none for any other id. -/
private def testInventory (n : Nat) : Inventory := fun id => if id == "x" then n else 0
/-- The inventory that says `n` claims were issued for `x` with no subject, and none for any
other id or subject. -/
private def testClaimInventory (n : Nat) : ClaimInventory := fun id subject =>
  if id == "x" && subject == none then n else 0

-- Derivation does not reuse evidence about a subject implicitly. `deriveFrom` reads only
-- claims with no subject, so two proven premises about two subjects give no conclusion, and
-- `derive` from them gives a conclusion with no subject that is `unknown`, which does not meet
-- a requirement for `proven`.
#guard (deriveFrom [testClaimAbout "p" "A" .proven, testClaimAbout "q" "B" .proven]
  "x" "" "" ["p", "q"]).isNone
#guard (derive "x" "" "" [testClaimAbout "p" "A" .proven, testClaimAbout "q" "B" .proven]).status
  = .unknown
#guard (derive "x" "" "" [testClaimAbout "p" "A" .proven, testClaim "q" .proven]).subject = none
#guard check [derive "x" "" "" [testClaimAbout "p" "A" .proven, testClaimAbout "q" "B" .proven]]
  [testRequirement] = .unmet [testRequirement]
-- A refuted premise still makes the conclusion refuted, and premises with no subject are
-- combined as before.
#guard (derive "x" "" "" [testClaimAbout "p" "A" .refuted, testClaim "q" .proven]).status
  = .refuted
#guard (derive "x" "" "" [testClaim "p" .proven, testClaim "q" .tested]).status = .tested
#guard (deriveFrom [testClaim "p" .proven, testClaim "q" .tested] "x" "" "" ["p", "q"]).map
  (·.status) = some .tested
-- Two records of one id under two subjects: `deriveFrom` reads neither, in either order, and
-- the explicit form reads the one it names, in either order.
#guard (deriveFrom [testClaimAbout "p" "B" .proven, testClaimAbout "p" "A" .refuted]
  "x" "" "" ["p"]).isNone
#guard (deriveFrom [testClaimAbout "p" "A" .refuted, testClaimAbout "p" "B" .proven]
  "x" "" "" ["p"]).isNone
#guard (deriveFromAbout [testClaimAbout "p" "B" .proven, testClaimAbout "p" "A" .refuted]
  "x" none "" "" [("p", some "A")]).map (·.status) = some .refuted
#guard (deriveFromAbout [testClaimAbout "p" "A" .refuted, testClaimAbout "p" "B" .proven]
  "x" none "" "" [("p", some "A")]).map (·.status) = some .refuted
-- Two records under one key: every one is a premise, so the refuted one decides in either
-- order.
#guard (deriveFromAbout [testClaimAbout "p" "A" .proven, testClaimAbout "p" "A" .refuted]
  "x" none "" "" [("p", some "A")]).map (·.status) = some .refuted
#guard (deriveFromAbout [testClaimAbout "p" "A" .refuted, testClaimAbout "p" "A" .proven]
  "x" none "" "" [("p", some "A")]).map (·.status) = some .refuted
-- The explicit transfer: from a proof about the model and a proof of the lowering, the
-- conclusion about the generated code. It meets the requirement about that subject and not
-- the requirement that names none, and it records the keys of its premises.
private def testTransfer : List Claim :=
  [testClaimAbout "x" "model" .proven, testClaim "lowering" .proven]
#guard ((deriveFromAbout testTransfer "x" (some "rust") "" ""
  [("x", some "model"), ("lowering", none)]).map fun c => (c.status, c.subject, c.premises)) =
  some (.proven, some "rust", ["x@model", "lowering"])
#guard ((deriveFromAbout testTransfer "x" (some "rust") "" ""
  [("x", some "model"), ("lowering", none)]).map fun c =>
    (check [c] [testRequirementAbout "rust"], check [c] [testRequirement])) =
  some (.met, .unmet [testRequirement])
-- A conclusion with supports names no subject, so a proven claim about a subject does not
-- meet a requirement on supports: as a conclusion itself, through a derivation, or looked up
-- by id. A claim with no subject does.
private def testEvidence : List Claim := [testClaimAbout "x" "model" .proven]
#guard checkSupports (testEvidence.map Conclusion.ofClaim) [testSupportRequirement] =
  [testSupportRequirement]
#guard checkSupports [Conclusion.derive "x" "" "" (testEvidence.map Conclusion.ofClaim)]
  [testSupportRequirement] = [testSupportRequirement]
#guard ((Conclusion.deriveFrom (testEvidence.map Conclusion.ofClaim) "d" "" "" ["x"]).map
  fun c => checkSupports [c] [⟨"d", .proven, []⟩]) = some [⟨"d", .proven, []⟩]
#guard checkSupports ([testClaim "x" .proven].map Conclusion.ofClaim) [testSupportRequirement] =
  []
#guard (testClaimAbout "x" "model" .refuted).support.status = .refuted
-- A premise named under another subject, or under none, is missing.
#guard (deriveFromAbout testTransfer "x" (some "rust") "" ""
  [("x", some "rust"), ("lowering", none)]).isNone
#guard (deriveFromAbout testTransfer "x" (some "rust") "" ""
  [("x", none), ("lowering", none)]).isNone

-- Subjects are matched exactly. A claim with no subject meets a requirement with none.
#guard check [testClaim "x" .proven] [testRequirement] = .met
-- A claim about a subject does not meet a requirement that names none.
#guard check [testClaimAbout "x" "rust" .proven] [testRequirement] = .unmet [testRequirement]
-- A claim about one subject does not meet a requirement about another, and a claim with no
-- subject does not meet a requirement about one.
#guard check [testClaimAbout "x" "model" .proven] [testRequirementAbout "rust"] =
  .unmet [testRequirementAbout "rust"]
#guard check [testClaim "x" .proven] [testRequirementAbout "rust"] =
  .unmet [testRequirementAbout "rust"]
-- A refutation about one subject fails the requirement about that subject and not the one
-- about another, in either order.
#guard check [testClaimAbout "x" "rust" .proven, testClaimAbout "x" "model" .refuted]
  [testRequirementAbout "rust"] = .met
#guard check [testClaimAbout "x" "model" .refuted, testClaimAbout "x" "rust" .proven]
  [testRequirementAbout "rust"] = .met
#guard check [testClaimAbout "x" "rust" .proven, testClaimAbout "x" "model" .refuted]
  [testRequirementAbout "model"] = .unmet [testRequirementAbout "model"]
#guard check [testClaimAbout "x" "model" .refuted, testClaimAbout "x" "rust" .proven]
  [testRequirementAbout "model"] = .unmet [testRequirementAbout "model"]
-- Two claims with one id and one subject, one of them refuted: unmet, in either order.
#guard check [testClaimAbout "x" "rust" .proven, testClaimAbout "x" "rust" .refuted]
  [testRequirementAbout "rust"] = .unmet [testRequirementAbout "rust"]
#guard check [testClaimAbout "x" "rust" .refuted, testClaimAbout "x" "rust" .proven]
  [testRequirementAbout "rust"] = .unmet [testRequirementAbout "rust"]
-- The inventory is read at the subject of the requirement: a claim about a subject is not
-- counted for the requirement that names none.
#guard checkComplete (testClaimInventory 1)
  [testClaim "x" .proven, testClaimAbout "x" "rust" .refuted] [testRequirement] = .met
#guard checkComplete (testClaimInventory 1) [testClaimAbout "x" "rust" .proven]
  [testRequirementAbout "rust"] = .unmet [testRequirementAbout "rust"]


-- Two claims with one id, one of them refuted: unmet, in either order.
#guard check [testClaim "x" .proven, testClaim "x" .refuted] [testRequirement] =
  .unmet [testRequirement]
#guard check [testClaim "x" .refuted, testClaim "x" .proven] [testRequirement] =
  .unmet [testRequirement]
-- Two claims with one id that both reach the requirement, distinct ids, and a missing claim.
#guard check [testClaim "x" .proven, testClaim "x" .proven] [testRequirement] = .met
#guard check [testClaim "x" .proven, testClaim "y" .tested]
  [testRequirement, ⟨"y", .tested, none⟩] = .met
#guard check [testClaim "y" .proven] [testRequirement] = .unmet [testRequirement]
-- The limit without an inventory: with the refuted claim removed, the check is met.
#guard check [testClaim "x" .proven] [testRequirement] = .met
-- With the inventory of the two claims issued, the removal is detected: unmet before it and
-- after it. A full set without a refutation is met.
#guard checkComplete (testClaimInventory 2) [testClaim "x" .refuted, testClaim "x" .proven]
  [testRequirement] = .unmet [testRequirement]
#guard checkComplete (testClaimInventory 2) [testClaim "x" .proven] [testRequirement] =
  .unmet [testRequirement]
#guard checkComplete (testClaimInventory 2) [testClaim "x" .proven, testClaim "x" .proven]
  [testRequirement] = .met
-- What the integrity of the inventory carries: lowered together with the claims, it passes.
#guard checkComplete (testClaimInventory 1) [testClaim "x" .proven] [testRequirement] = .met
-- Supports: a refuted support fails the requirement, and removing it turns the check to met.
#guard checkSupports [⟨"x", [testSupport .proven, testSupport .refuted]⟩]
  [testSupportRequirement] = [testSupportRequirement]
#guard checkSupports [⟨"x", [testSupport .proven]⟩] [testSupportRequirement] = []
-- With the inventory of the two supports issued, the removal is detected.
#guard checkSupportsComplete (testInventory 2)
  [⟨"x", [testSupport .proven, testSupport .refuted]⟩] [testSupportRequirement] =
  [testSupportRequirement]
#guard checkSupportsComplete (testInventory 2) [⟨"x", [testSupport .proven]⟩]
  [testSupportRequirement] = [testSupportRequirement]
#guard checkSupportsComplete (testInventory 2)
  [⟨"x", [testSupport .proven, testSupport .tested]⟩] [testSupportRequirement] = []
#guard checkSupportsComplete (testInventory 1) [⟨"x", [testSupport .proven]⟩]
  [testSupportRequirement] = []
-- Allowed assumptions: a proven claim that names the assumption `h` fails a requirement that
-- allows none and one that allows another, and meets one that allows `h`.
#guard checkAllowing [⟨"x", .proven, "", "", [], ["h"], none⟩]
  [{ claim := "x", required := .proven }] = [{ claim := "x", required := .proven }]
-- `check` allows no assumption either: that same claim is refused, and the reason is the
-- assumption that is not allowed, not the level.
#guard check [⟨"x", .proven, "", "", [], ["h"], none⟩] [testRequirement] =
  .unmet [testRequirement]
#guard testRequirement.refusals [] [⟨"x", .proven, "", "", [], ["h"], none⟩] =
  [.assumptions ["h"]]
#guard testRequirement.holdsLevel [⟨"x", .proven, "", "", [], ["h"], none⟩]
-- Allowing `h` accepts it: `SatisfiedAllowing` does not imply `Satisfied`.
#guard testRequirement.holdsAllowing ["h"] [⟨"x", .proven, "", "", [], ["h"], none⟩] &&
  !testRequirement.holds [⟨"x", .proven, "", "", [], ["h"], none⟩]
#guard checkAllowing [⟨"x", .proven, "", "", [], ["h"], none⟩]
  [{ claim := "x", required := .proven, allowed := ["g"] }] =
  [{ claim := "x", required := .proven, allowed := ["g"] }]
#guard checkAllowing [⟨"x", .proven, "", "", [], ["h"], none⟩]
  [{ claim := "x", required := .proven, allowed := ["g", "h"] }] = []
-- A claim without assumptions is read as by `check`; an `assumed` claim carries its own id, and
-- allowing that id does not make it reach `tested`; a refuted claim with the id still fails.
#guard checkAllowing [testClaim "x" .proven] [{ claim := "x", required := .proven }] = []
#guard checkAllowing [testClaim "x" .assumed]
  [{ claim := "x", required := .tested, allowed := ["x"] }] =
  [{ claim := "x", required := .tested, allowed := ["x"] }]
#guard checkAllowing [⟨"x", .proven, "", "", [], ["h"], none⟩, testClaim "x" .refuted]
  [{ claim := "x", required := .proven, allowed := ["h"] }] =
  [{ claim := "x", required := .proven, allowed := ["h"] }]

-- The level `assumed` does not allow an assumption: under `check` an `assumed` claim meets no
-- requirement, and the reason is its own id, which it carries. The requirement that names the
-- id accepts it.
#guard [Status.proven, .tested, .assumed, .unknown, .refuted].all fun lvl =>
  check [testClaim "x" .assumed] [⟨"x", lvl, none⟩] = .unmet [⟨"x", lvl, none⟩]
#guard (Requirement.mk "x" .assumed none).refusals [] [testClaim "x" .assumed] =
  [.assumptions ["x"]]
#guard checkAllowing [testClaim "x" .assumed]
  [{ claim := "x", required := .assumed, allowed := ["x"] }] = []
-- The reasons of refusal: no claim, the level, an assumption, and both for one claim; for two
-- claims with one id, the reasons of each.
#guard testRequirement.refusals [] [testClaim "y" .proven] = [.noClaim]
#guard testRequirement.refusals [] [testClaim "x" .tested] = [.level .tested]
#guard testRequirement.refusals ["h"] [⟨"x", .tested, "", "", [], ["g", "h"], none⟩] =
  [.level .tested, .assumptions ["g"]]
#guard testRequirement.refusals []
    [testClaim "x" .assumed, ⟨"x", .proven, "", "", [], ["h"], none⟩] =
  [.level .assumed, .assumptions ["x"], .assumptions ["h"]]
#guard testRequirement.refusals ["h"] [⟨"x", .proven, "", "", [], ["h"], none⟩] = []
-- A status at least as strong is not a stronger claim when an assumption is gained: `tested`
-- to `proven` naming `h`, and `unknown` to `assumed`, each turn "met" into "unmet". The second
-- claim of each pair carries an assumption that the first did not, so the pair is not in
-- `Strengthened`.
#guard check [testClaim "x" .tested] [⟨"x", .tested, none⟩] = .met &&
  check [⟨"x", .proven, "", "", [], ["h"], none⟩] [⟨"x", .tested, none⟩] =
    .unmet [⟨"x", .tested, none⟩]
#guard check [testClaim "x" .unknown] [⟨"x", .unknown, none⟩] = .met &&
  check [testClaim "x" .assumed] [⟨"x", .unknown, none⟩] = .unmet [⟨"x", .unknown, none⟩]

/-- One row of the table of the module docstring: for the claim `x` with the status `s` and the
named assumptions `as`, and each level `proven`, `tested`, `assumed`, `unknown`, `refuted`, four
marks for the allowed lists `[]`, `[h]`, `[x]`, `[h, x]`: `+` met, `-` not met. -/
private def tableRow (s : Status) (as : List String) : List String :=
  [Status.proven, .tested, .assumed, .unknown, .refuted].map fun lvl =>
    String.ofList <| [[], ["h"], ["x"], ["h", "x"]].map fun allowed =>
      if (Requirement.mk "x" lvl none).holdsAllowing allowed [⟨"x", s, "", "", [], as, none⟩]
      then '+' else '-'

#guard tableRow .proven [] = ["++++", "++++", "++++", "++++", "++++"]
#guard tableRow .proven ["h"] = ["-+-+", "-+-+", "-+-+", "-+-+", "-+-+"]
#guard tableRow .tested [] = ["----", "++++", "----", "++++", "++++"]
#guard tableRow .tested ["h"] = ["----", "-+-+", "----", "-+-+", "-+-+"]
#guard tableRow .assumed [] = ["----", "----", "--++", "--++", "--++"]
#guard tableRow .assumed ["h"] = ["----", "----", "---+", "---+", "---+"]
#guard tableRow .unknown [] = ["----", "----", "----", "++++", "++++"]
#guard tableRow .unknown ["h"] = ["----", "----", "----", "-+-+", "-+-+"]
#guard tableRow .refuted [] = ["----", "----", "----", "----", "++++"]
#guard tableRow .refuted ["h"] = ["----", "----", "----", "----", "-+-+"]
-- `StrengthenedPlain` is not enough for `checkAllowing`: the `proven` claim that names `h` and
-- the `refuted` claim that names `g` are related by it, since the first carries an assumption;
-- under "`proven`, allowing `h`" the first is met and the second is not.
example : StrengthenedPlain [⟨"x", .proven, "", "", [], ["h"], none⟩]
    [⟨"x", .refuted, "", "", [], ["g"], none⟩] :=
  .cons rfl rfl (fun h => absurd h (by simp [Claim.carried])) .nil
#guard checkAllowing [⟨"x", .proven, "", "", [], ["h"], none⟩]
    [{ claim := "x", required := .proven, allowed := ["h"] }] = [] &&
  checkAllowing [⟨"x", .refuted, "", "", [], ["g"], none⟩]
    [{ claim := "x", required := .proven, allowed := ["h"] }] ≠ []
-- The first mark of each cell is the plain `check`.
#guard [Status.proven, .tested, .assumed, .unknown, .refuted].all fun s =>
  [[], ["h"]].all fun as => [Status.proven, .tested, .assumed, .unknown, .refuted].all fun lvl =>
    (check [⟨"x", s, "", "", [], as, none⟩] [⟨"x", lvl, none⟩] == .met) ==
      (Requirement.mk "x" lvl none).holdsAllowing [] [⟨"x", s, "", "", [], as, none⟩]
-- The table is the same for a claim and a requirement about one subject: the status of the
-- claim itself is read, not the lowered status of its support.
#guard [Status.proven, .tested, .assumed, .unknown, .refuted].all fun s =>
  [[], ["h"]].all fun as => [Status.proven, .tested, .assumed, .unknown, .refuted].all fun lvl =>
    [[], ["h"], ["x"], ["h", "x"]].all fun allowed =>
      (Requirement.mk "x" lvl (some "m")).holdsAllowing allowed
          [⟨"x", s, "", "", [], as, some "m"⟩] ==
        (Requirement.mk "x" lvl none).holdsAllowing allowed [⟨"x", s, "", "", [], as, none⟩]
-- Through `Claim.support` a proven claim about a subject would meet no requirement above
-- `unknown`: its support is `unknown`. `checkAllowing` reads the claim itself.
#guard (testClaimAbout "x" "m" .proven).support.status = .unknown
#guard checkAllowing [testClaimAbout "x" "m" .proven]
  [{ claim := "x", required := .proven, subject := some "m" }] = []
-- Allowed assumptions and subjects together: a proven claim about `m` that names `h` meets
-- "`proven` about `m`, allowing `h`", and not that requirement about another subject, about
-- none, or with nothing allowed; the plain check refuses it for the assumption.
private def testClaimAboutNaming : Claim := ⟨"x", .proven, "", "", [], ["h"], some "m"⟩
#guard checkAllowing [testClaimAboutNaming]
  [{ claim := "x", required := .proven, subject := some "m", allowed := ["h"] }] = []
#guard [some "n", none].all fun sb =>
  checkAllowing [testClaimAboutNaming]
    [{ claim := "x", required := .proven, subject := sb, allowed := ["h"] }] ≠ []
#guard checkAllowing [testClaimAboutNaming]
  [{ claim := "x", required := .proven, subject := some "m" }] ≠ []
#guard (testRequirementAbout "m").refusals [] [testClaimAboutNaming] = [.assumptions ["h"]]
#guard (testRequirementAbout "n").refusals ["h"] [testClaimAboutNaming] = [.noClaim]
-- A claim about another subject changes nothing under an allowed list either, refuted or
-- carrying an assumption that is not allowed.
#guard checkAllowing [testClaimAboutNaming, testClaimAbout "x" "n" .refuted,
    ⟨"x", .proven, "", "", [], ["g"], none⟩]
  [{ claim := "x", required := .proven, subject := some "m", allowed := ["h"] }] = []
-- The inventory of the check with allowed assumptions is read at the subject too.
#guard checkAllowingComplete (testClaimInventory 1)
  [testClaim "x" .proven, testClaimAbout "x" "rust" .refuted]
  [{ claim := "x", required := .proven }] = []
#guard checkAllowingComplete (testClaimInventory 1) [testClaimAbout "x" "rust" .proven]
  [{ claim := "x", required := .proven, subject := some "rust" }] ≠ []
-- `deriveFromAbout` matches the subject of a premise exactly: a claim with the id and no
-- subject is not the premise about `m`.
#guard (deriveFromAbout [testClaim "x" .proven] "d" none "" "" [("x", some "m")]).isNone

end
