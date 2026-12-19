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
  `check` allows no assumption, so a supporting claim that carries one (`Claim.carried`: a
  named assumption, or its own id when it is `assumed`) fails the requirement (the section
  "The level and the allowed assumptions" below);
* `Interval` and `Domain`, a range of inputs as a box of closed integer intervals, with the
  tests `Domain.sub` ("inside") and `Domain.disjoint`; a claim may state the range over which
  it holds and a requirement the range over which it asks, and of the claims that a
  requirement reads, the range decides which support it (`Requirement.Supports`) and which
  refuted ones apply to it (`Requirement.Refutes`);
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
  not reached from an assumption that is not allowed;
* `combineStatusUnder`, `deriveUnder` and `Claim.flatStatus`, the conclusion of a step whose
  `assumed` premises are read as names and not as a level (the section "Derivation under named
  assumptions" below, with its own list of theorems and limits).

## Derivation under named assumptions, in short

`derive` counts an `assumed` premise twice: in the status of the conclusion, by the meet, and
as a named assumption. Tested evidence that relies on a named assumption is then `unknown`.
`deriveUnder` counts it once, as a name: the status is the meet of the statuses of the other
premises, and the assumptions are those of `derive`. `derive` is unchanged, and it is the
flattened view of `deriveUnder`: never stronger (`combineStatus_le_combineStatusUnder`), and
what `Claim.flatStatus` reads from the conclusion of `deriveUnder` when every premise that names
an assumption is `assumed` (`flatStatus_deriveUnder`; without that, at most it:
`flatStatus_deriveUnder_le`). Two properties are proven:

* the assumptions are kept while the level is handled: the conclusion carries exactly what its
  premises carry (`mem_deriveUnder_carried`), and, with at least one premise, its status is the
  strongest that no premise other than an `assumed` one is below (`le_combineStatusUnder_iff`);
  for no premise it is `unknown`;
* an assumption that is not allowed is never an unconditional guarantee: the plain `check`
  refuses the conclusion when a premise carries an assumption
  (`Requirement.not_satisfied_deriveUnder`), `checkAllowing` refuses it when a premise carries
  one outside the allowed list (`Requirement.not_satisfiedAllowing_deriveUnder`), and what is
  allowed never raises the level (`Requirement.SatisfiedAllowing.le_premise_of_deriveUnder`,
  `Requirement.satisfiedAllowing_deriveUnder_iff`).

Limits. The status of a conclusion of `deriveUnder`, read alone, is not a guarantee: the
level-only reading (`Requirement.SatisfiedLevel`, `Requirement.holdsLevel`) accepts the
conclusion "`proven`, under `h`" at the level `proven`, and `derive` applied to such a
conclusion keeps `proven` or `tested` with the names. `check` and `checkAllowing` are the
readings that are guarantees. A manifest of evidentc has no field for assumptions, so a claim
built with `deriveUnder` must not be written to a manifest by its status alone: write
`Claim.flatStatus`, or check the claim with `checkAllowing`; nothing here enforces that.
`deriveFromUnder` reads every claim with a named id, so a refuted record of a premise is not
hidden by another record with its id; it reads them whatever their subject, where `deriveFrom`
reads the records that name none. An assumption is a
string, and nothing checks that an allowed name denotes the assumption that the reader has in
mind. Removing a refuted premise raises the status of the conclusion, as for `derive`.

## The level and the allowed assumptions

A requirement asks two independent things of every claim with its id: that its status reach a
level, and that it carry no assumption outside a list that the requirement allows. `check`
allows none; `checkAllowing` allows exactly the names that each requirement lists. Asking for
the level `assumed` allows no assumption: under `check`, a claim whose status is `assumed`
carries its own id, so it meets no requirement, one for `assumed`, `unknown` or `refuted`
included (`Requirement.not_satisfied_of_assumed`).

The table below is computed (the `#guard`s on `tableRow` at the end of this file). A row is one
claim with the id `x`: its status, and whether it names the assumption `h`. A column is the
level required. Each cell has four marks, for the allowed lists `[]` (the plain `check`), `[h]`,
`[x]` and `[h, x]` in this order: `+` met, `-` not met.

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
(`Requirement.satisfied_iff_satisfiedLevel`). It is not a guarantee on its own: it accepts a
claim that is `proven` or `tested` under a named assumption, as a conclusion of `deriveUnder`
can be.

Migration from a `check` that compared statuses only. These uses change verdict, from met to
unmet: a requirement for the level `assumed`, `unknown` or `refuted` that an `assumed` claim
met (an `assumed` claim now meets no level under `check`), and a requirement, at any level, met
by a claim that names assumptions. Each is written with `checkAllowing`, naming what is
accepted. The theorem `Requirement.SatisfiedAllowing.satisfied` is removed, since it is false
for the strict `Requirement.Satisfied`; its replacement is
`Requirement.SatisfiedAllowing.satisfiedLevel`.

What is proven, by theorem:

* the precedence is a partial order and not total: `Status.le_refl`, `Status.le_trans`,
  `Status.le_antisymm`, `Status.not_total`;
* a conclusion is never stronger than any premise, and it is the strongest status with
  that property: `combineStatus_le`, `le_combineStatus`;
* a conclusion carries every assumption of its premises, and the id of every `assumed`
  premise: `combineAssumptions_superset`, `combineAssumptions_assumed`;
* a refuted premise makes the conclusion refuted: `combineStatus_refuted`;
* the check is sound and complete: `check_met_iff`, `check_unmet_iff`;
* the check allows no assumption: a supporting claim of a requirement that is `assumed`, or
  that names an assumption, fails it whatever the level required
  (`Requirement.not_satisfied_of_assumed`, `Requirement.not_satisfied_of_assumptions`); it is
  `checkAllowing` with nothing allowed (`Requirement.satisfied_iff_satisfiedAllowing_nil`,
  `checkAllowing_nil`, `check_met_iff_checkAllowing_nil`), so what it accepts is accepted under
  every allowed list (`Requirement.Satisfied.satisfiedAllowing`); it is at most as permissive as
  the level alone (`Requirement.Satisfied.satisfiedLevel`), and the same when no claim with the
  id carries an assumption (`Requirement.satisfied_iff_satisfiedLevel`);
* strengthening evidence never turns "met" into "unmet": `check_mono`, `checkAllowing_mono`,
  where a stronger claim has the same id, subject and range, a status at least as strong, and
  carries no assumption that the weaker did not (`Strengthened`). The plain check needs less:
  of a claim that carries nothing, that what replaces it carries nothing and is at least as
  strong, and of every claim, that what replaces it is refuted only if it was
  (`StrengthenedPlain`, `check_mono_plain`; implied by `Strengthened`: `Strengthened.plain`),
  and for one claim among others that is necessary (`StrengthenedPlain.of_satisfied_imp`). It
  is not enough for `checkAllowing` (an `example` at the end of this file);
* a requirement reads every claim with its id and its subject, so the verdict does not depend
  on the order of the claims (`Requirement.satisfied_perm`, `check_perm`) and a refuted claim
  that it reads fails the requirement unless its range is provably disjoint from the required
  one (`Requirement.not_satisfied_of_refuted`); this is at
  most as permissive as reading the first such claim
  (`Requirement.Satisfied.satisfiedFirst`), and the same when ids are pairwise distinct
  (`Requirement.satisfied_iff_satisfiedFirst`);
* the subject is matched exactly: a requirement that names a subject is not satisfied by
  claims about other subjects or about none (`Requirement.not_satisfied_of_no_claim_about`),
  a requirement that names no subject is not satisfied by claims that name one
  (`Requirement.not_satisfied_of_only_claims_about`), and a claim that a requirement does
  not read, refuted or not, does not change its verdict
  (`Requirement.satisfied_cons_of_not_reads`, `Requirement.satisfied_cons_of_subject_ne`);
  when no claim and no requirement names a subject or states a range, the level alone is the
  reading by id alone (`Requirement.satisfiedLevel_iff_satisfiedById`), and so is the check
  when no claim with the id carries an assumption (`Requirement.satisfied_iff_satisfiedById`);
* the tests on ranges are sound for the meaning of a range (`Domain.sub_sound`,
  `Domain.disjoint_sound`), and `Domain.sub` is reflexive and transitive (`Domain.sub_refl`,
  `Domain.sub_trans`);
* evidence is not reused beyond its range: a requirement over a range is not satisfied by
  claims whose ranges the test does not place around it, or that state none
  (`Requirement.not_satisfied_of_no_claim_over`,
  `Requirement.not_satisfied_of_claims_without_domain`), a requirement that asks for no range
  is not satisfied by claims over a range (`Requirement.not_satisfied_of_only_claims_over`),
  and a satisfied requirement over a range has a claim that reaches its status over a range
  containing every point of the asked one (`Requirement.Satisfied.exists_covering`);
* a refuted claim that a requirement reads fails it unless its range is provably elsewhere
  (`Requirement.not_satisfied_of_refuted`, `Requirement.not_satisfied_of_refuted_no_domain`,
  `Requirement.not_satisfied_of_refuted_of_no_domain`), and one that is provably elsewhere
  than a non-empty asked range changes nothing (`Requirement.satisfied_cons_of_disjoint`);
* when no claim and no requirement states a range, the level alone is the reading by id and
  subject (`Requirement.satisfiedLevel_iff_satisfiedByKey`), and so is the check when no claim
  that the requirement reads carries an assumption (`Requirement.satisfied_iff_satisfiedByKey`);
* narrowing the asked range keeps "satisfied" when every claim that supports over the
  narrower range reaches the status and carries nothing (`Requirement.Satisfied.narrow`), and
  not in general
  (`Requirement.narrowing_can_fail`);
* the check against an inventory is sound and complete (`checkComplete_met_iff`,
  `checkSupportsComplete_eq_nil_iff`), and against an inventory that the full records match,
  removing claims or supports never turns "unmet" into "met"
  (`Requirement.SatisfiedComplete.of_sublist`, `checkComplete_of_sublist`,
  `SupportRequirement.SatisfiedComplete.of_sublist`);
* a requirement read with its allowed assumptions is at most as permissive as its level alone
  (`Requirement.SatisfiedAllowing.satisfiedLevel`), and a claim that carries an assumption
  outside the list fails it whatever its status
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
* *A requirement met by evidence over other inputs.* A proof over one range does not meet a
  requirement over a range that the test does not place inside it, and a claim that states no
  range is not read as a claim over every input:
  `Requirement.not_satisfied_of_no_claim_over`,
  `Requirement.not_satisfied_of_claims_without_domain`,
  `Requirement.Satisfied.exists_covering`. A derivation does not carry evidence beyond its
  range either: `derive_status_le_unknown_of_domain`, `deriveAbout_status_le_unknown`.
* *A refutation set aside because of its range.* Only a range that `Domain.disjoint` proves
  to have no common point with the asked one sets a refutation aside:
  `Requirement.not_satisfied_of_refuted`.
* *A refuted claim or support removed from the records.* Detected only against an inventory
  that the issuer issued with the records: `Requirement.SatisfiedComplete.of_sublist`,
  `SupportRequirement.SatisfiedComplete.of_sublist`.

What the model does not contain: whether a claim's evidence is what its status says
(that a theorem exists, that a test ran) is outside it, and so is the meaning of a
claim's scope. A tested claim's range written in its scope is text and is not read; a range
that the check reads is stated in the claim's `domain` (below). The integrity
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
copy of another record keeps the count.

`check`, `checkComplete` and `checkAllowing` read the assumptions of the
claims they are given, and a `Claim` has no way to say that its assumptions are not known:
`assumptions = []` reads as "rests on no named assumption", so a claim built with an assumption
left out is read as resting on none, and no inventory counts assumptions. This is the one way
left to have `check` accept a conditional guarantee: to state the claim without its condition.
A caller that may not know the assumptions of a claim keeps that state outside `Claim` and
refuses such a claim before this check, as evidentc's requirement checker does: there,
forgetting what is known about a claim never turns "unmet" into "met". What remains there too
is a caller that states "no assumption" falsely. An assumption is a name, a string compared
exactly with the names a requirement allows; names have no canonical form. No check decides
whether an allowed assumption holds. A conclusion of `derive` that rests on a tested claim and
on an assumed claim together is `unknown` under every check; `deriveUnder` is the derivation
that reads it as `tested` under the name of the assumption. The reasons of refusal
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
`Claim.support_status_le_unknown`), so that a requirement on supports, which names no
subject, is not met by evidence about one; a claim with no subject becomes a support with its
own status (`Claim.support_of_no_subject`).

A range (`Domain`) is a box of closed intervals of integers, and the model does not interpret
the integers or the names of the variables: the issuer of the claims and the author of the
requirements choose one encoding (an integer input by itself, a binary32 input by an integer
that is monotone in its value). What the model does not contain about ranges:

* no union and no difference: two claims that cover the asked range only together do not
  support a requirement, and a refutation is set aside only as a whole;
* `Domain.sub` and `Domain.disjoint` are sufficient tests, not complete ones (an empty range,
  or constraints that decide only together, can get the answer `false`); a wrong `false`
  makes a check refuse. For an empty asked range both can answer `true`; a refuted claim is
  then a supporting claim and fails the requirement;
* every supporting claim must reach the required status, so a weaker claim over a range that
  covers the asked one fails a requirement that a stronger claim over a smaller covering range
  would meet alone, and narrowing the asked range can turn "met" into "unmet"
  (`Requirement.narrowing_can_fail`);
* a derived claim states no range unless its author states one (`deriveAbout`,
  `deriveFromAbout`): the ranges of the premises are not intersected. The stated range is
  checked to be inside the range of every premise (`domainWithin`), and a premise that states
  no range does not support a conclusion over a range
  (`deriveAbout_status_le_unknown_of_no_domain`): a premise that holds for every input, for
  example a claim about a lowering, is issued over the range `some ⟨[]⟩`. A conclusion
  records the keys of its premises, not their ranges, and a premise is named by its id and
  subject, so every record with that key is a premise, whatever its range: a derivation
  cannot select a record by its range, and a refuted record over a range elsewhere makes the
  conclusion refuted although a requirement over the stated range would set it aside
  (conservative: the conclusion is never stronger);
* supports, conclusions with supports and requirements on supports carry no range: a claim
  over a range becomes a support that is at most `unknown`
  (`Claim.support_status_le_unknown_of_domain`);
* an inventory counts the records for an id and a subject, whatever their ranges: a refuted
  record whose range is changed to one elsewhere keeps the count and stops failing the
  requirement, as a record replaced by a copy of another does;
* a refuted claim over an empty range is treated as any other: it is set aside where
  `Domain.disjoint` proves its range elsewhere, and applies where the test does not;
* the reading is not per range. A reading that compares only records whose ranges are inside
  one another (`Domain.sub` in both directions) is the known alternative, and is not what
  this module does: a proof over `[0, 10]` with a test over `[0, 20]` does not meet a
  requirement for `proven` over `[2, 5]`;
* the text of a tested claim's scope is still not read: a range is evidence for the check only
  when it is stated in `domain`.

Subjects, ranges and allowed assumptions together. Which claims a requirement looks at is
decided by the key and the range (`Requirement.Supports`, `Requirement.Refutes`); what each
supporting claim must satisfy is the level and the allowed assumptions. `deriveUnder` and
`deriveFromUnder` state no subject and no range, as `derive` does, and their conclusion is at
most `unknown` when a premise names a subject or states a range
(`deriveUnder_status_le_unknown`, `deriveUnder_status_le_unknown_of_domain`); there is no
derivation under named assumptions that states a subject or a range, so a conclusion
"`tested` about `s`, under `h`" cannot be derived here and is issued as a claim.
`deriveFromUnder` reads every claim with a named id, whatever its subject, where `deriveFrom`
reads only the claims that name none.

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

/-! ## Input ranges

A claim may state over which inputs it holds, and a requirement over which inputs it asks for
the claim: a `Domain`, a box of closed integer intervals. The two tests on domains,
`Domain.sub` and `Domain.disjoint`, are sufficient tests, proven sound against the meaning of a
domain (`Domain.Holds`): a wrong answer of either is always on the side that makes a check
refuse. There is no union and no difference of domains.
-/

/-- A closed interval of integers, `lo ≤ v ≤ hi`. It is empty when `hi < lo`. -/
structure Interval where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

/-- `v` is in the interval. -/
def Interval.Mem (i : Interval) (v : Int) : Prop := i.lo ≤ v ∧ v ≤ i.hi

/-- `i.sub j`: the bounds of `i` are within the bounds of `j`. A sufficient test of inclusion
(`Interval.sub_sound`); it answers `false` for some empty `i`, which every interval contains. -/
def Interval.sub (i j : Interval) : Bool := decide (j.lo ≤ i.lo) && decide (i.hi ≤ j.hi)

/-- `i.disjoint j`: one interval ends before the other starts. Two closed intervals that touch
at one point are not disjoint. -/
def Interval.disjoint (i j : Interval) : Bool := decide (i.hi < j.lo) || decide (j.hi < i.lo)

theorem Interval.sub_sound {i j : Interval} (h : i.sub j = true) {v : Int} (hv : i.Mem v) :
    j.Mem v := by
  simp only [sub, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨Int.le_trans h.1 hv.1, Int.le_trans hv.2 h.2⟩

theorem Interval.disjoint_sound {i j : Interval} (h : i.disjoint j = true) {v : Int}
    (hi : i.Mem v) (hj : j.Mem v) : False := by
  simp only [disjoint, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := hi
  obtain ⟨h3, h4⟩ := hj
  omega

theorem Interval.sub_refl (i : Interval) : i.sub i = true := by
  simp [sub]

theorem Interval.sub_trans {i j k : Interval} (h1 : i.sub j = true) (h2 : j.sub k = true) :
    i.sub k = true := by
  simp only [sub, Bool.and_eq_true, decide_eq_true_eq] at *
  exact ⟨Int.le_trans h2.1 h1.1, Int.le_trans h1.2 h2.2⟩

/-- An interval inside one that is disjoint from `k` is disjoint from `k`. -/
theorem Interval.disjoint_of_sub {i j k : Interval} (h1 : i.sub j = true)
    (h2 : j.disjoint k = true) : i.disjoint k = true := by
  simp only [sub, disjoint, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at *
  omega

/-- The inputs over which a claim holds, or over which a requirement asks for it: a box, given
as a list of constraints, each a variable name with a closed interval of integers. A variable
that is not listed is unconstrained, and a variable listed twice must satisfy both constraints
(`Domain.Holds`). The empty list is every input.

The integers are deliberate, and the library does not interpret them: whoever issues the claims
and writes the requirements chooses the encoding and uses one encoding for both (an integer
input by itself; a binary32 input by an order key, an integer that is monotone in the value).
The names of the variables are compared as written. -/
structure Domain where
  constraints : List (String × Interval)
  deriving DecidableEq, Repr

/-- The assignment `x` of the variables is in the domain: every constraint holds at `x`. -/
def Domain.Holds (d : Domain) (x : String → Int) : Prop :=
  ∀ p ∈ d.constraints, p.2.Mem (x p.1)

/-- `d.sub e`, "`d` is inside `e`": every constraint of `e` is implied by one constraint of
`d` on the same variable. It is a sufficient test of inclusion (`Domain.sub_sound`) and not a
complete one: it answers `false` for some `d` inside `e`, namely when `d` is empty (an empty
interval, or two constraints on one variable with no common point), or when a constraint of
`e` follows only from two constraints of `d` on one variable together. A `false` answer makes
a check refuse, never accept. The test is reflexive and transitive (`Domain.sub_refl`,
`Domain.sub_trans`). -/
def Domain.sub (d e : Domain) : Bool :=
  e.constraints.all fun q => d.constraints.any fun p => p.1 == q.1 && p.2.sub q.2

/-- `d.disjoint e`: one constraint of `d` and one of `e` on the same variable have disjoint
intervals. It is a sufficient test (`Domain.disjoint_sound`) and not a complete one: it answers
`false`, "may overlap", for some domains with no common point (an empty domain, or domains
separated only by several constraints together). A `false` answer is the safe one: a
refutation is then taken to apply. -/
def Domain.disjoint (d e : Domain) : Bool :=
  d.constraints.any fun p => e.constraints.any fun q => p.1 == q.1 && p.2.disjoint q.2

/-- Soundness of `Domain.sub`: every point of `d` is a point of `e`. -/
theorem Domain.sub_sound {d e : Domain} (h : d.sub e = true) (x : String → Int)
    (hd : d.Holds x) : e.Holds x := fun q hq => by
  simp only [sub, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨p, hp, hpq, hsub⟩ := h q hq
  rw [← hpq]
  exact Interval.sub_sound hsub (hd p hp)

/-- Soundness of `Domain.disjoint`: no point is in both. -/
theorem Domain.disjoint_sound {d e : Domain} (h : d.disjoint e = true) :
    ¬ ∃ x, d.Holds x ∧ e.Holds x := by
  rintro ⟨x, hd, he⟩
  simp only [disjoint, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨p, hp, q, hq, hpq, hdis⟩ := h
  have hqx := he q hq
  rw [← hpq] at hqx
  exact Interval.disjoint_sound hdis (hd p hp) hqx

theorem Domain.sub_refl (d : Domain) : d.sub d = true := by
  simp only [sub, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  exact fun q hq => ⟨q, hq, rfl, Interval.sub_refl _⟩

theorem Domain.sub_trans {d e f : Domain} (h1 : d.sub e = true) (h2 : e.sub f = true) :
    d.sub f = true := by
  simp only [sub, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at *
  intro r hr
  obtain ⟨q, hq, hqr, hsub2⟩ := h2 r hr
  obtain ⟨p, hp, hpq, hsub1⟩ := h1 q hq
  exact ⟨p, hp, hpq.trans hqr, Interval.sub_trans hsub1 hsub2⟩

/-- A domain inside one that is disjoint from `f` is disjoint from `f`: narrowing a range never
makes a refutation elsewhere apply. -/
theorem Domain.disjoint_of_sub {d e f : Domain} (h1 : d.sub e = true)
    (h2 : e.disjoint f = true) : d.disjoint f = true := by
  simp only [sub, disjoint, List.all_eq_true, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq] at *
  obtain ⟨q, hq, r, hr, hqr, hdis⟩ := h2
  obtain ⟨p, hp, hpq, hsub⟩ := h1 q hq
  exact ⟨p, hp, r, hr, hpq.trans hqr, Interval.disjoint_of_sub hsub hdis⟩

/-- A claim: an id (unique within a set of claims), a status, its evidence (a theorem
name, or the program, platform and inputs of a test), its scope (what exactly is claimed,
and where it stops), the keys of the claims it was derived from (`Claim.key`: the id of a
premise with no subject, `id@subject` of a premise about a subject), and the names of the
assumptions it rests on. A claim read from a manifest has no premises and no
assumptions; an `assumed` claim is itself an assumption, named by its id
(`Claim.carried`). The `subject` says what the claim is about (for example a model, or the
code generated from it), or is `none`; it is a label that is compared for equality and not
interpreted, and a requirement reads the claims with its own subject only
(`Requirement.Reads`). The `domain` is the range of inputs over which the claim holds, or
`none` when the claim states no range; no stated range is not "every input", and such a claim
supports only a requirement that asks for no range (`Requirement.Supports`). -/
structure Claim where
  id : String
  status : Status
  evidence : String
  scope : String
  premises : List String
  assumptions : List String
  subject : Option String := none
  domain : Option Domain := none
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

/-- The stated range `domain` of a conclusion is within the stated range of every premise of
`ps`, read as a requirement reads a claim (`Requirement.covers`): a conclusion with no stated
range is within the premises with no stated range only, and a conclusion over `D` is within a
premise over `E` with `D.sub E = true` only. No stated range is not "every input" on either
side: a conclusion over a range is not within a premise that states none, and a conclusion
that states none is not within a premise over a range. A premise that holds whatever the
inputs (for example a claim about a lowering) is issued over the range of every input,
`some ⟨[]⟩`, since `D.sub ⟨[]⟩ = true` for every `D`. -/
def domainWithin (domain : Option Domain) (ps : List Claim) : Bool :=
  ps.all fun p =>
    match p.domain, domain with
    | none, none => true
    | some E, some D => D.sub E
    | none, some _ => false
    | some _, none => false

/-- The conclusion `id` about `subject` over the range `domain`, derived from the premises
`ps`, which may be about other subjects or about none. This is the explicit transfer of
evidence from one subject to another: whoever calls it states the subject and the range of
the conclusion, and the conclusion records the key of each premise (`Claim.key`). Its status
is the greatest lower bound of the premises' statuses (`combineStatus`) when the stated range
is within the range of every premise (`domainWithin`), and at most `unknown` otherwise
(`deriveAbout_status_le_unknown`, `deriveAbout_status_le_unknown_of_no_domain`): evidence over
a range is not reused beyond it, and a premise that states no range does not support a
conclusion over a range; a premise that holds for every input states the range `some ⟨[]⟩`.
The range is the author's statement and is checked only in that way: the ranges of the
premises are not intersected. -/
def deriveAbout (subject : Option String) (domain : Option Domain) (id evidence scope : String)
    (ps : List Claim) : Claim where
  id := id
  status := if domainWithin domain ps then combineStatus ps else (combineStatus ps).meet .unknown
  evidence := evidence
  scope := scope
  premises := ps.map Claim.key
  assumptions := combineAssumptions ps
  subject := subject
  domain := domain

/-- The conclusion `id`, with no subject and no stated range, derived from the premises `ps`.
Evidence about a subject or over a range is not reused implicitly: when a premise names a
subject or states a range, the conclusion is at most `unknown` (`derive_status_le_unknown`,
`derive_status_le_unknown_of_domain`), and `refuted` when a premise is refuted, so that it is
never stronger than a premise (`derive_status_le`). For premises that name no subject it is
`deriveAbout none none` (`derive_eq_deriveAbout`). A conclusion that rests on evidence about a
subject or over a range is stated with `deriveAbout`. -/
def derive (id evidence scope : String) (ps : List Claim) : Claim where
  id := id
  status :=
    if ps.all (fun p => p.subject.isNone && p.domain.isNone) then combineStatus ps
    else (combineStatus ps).meet .unknown
  evidence := evidence
  scope := scope
  premises := ps.map Claim.key
  assumptions := combineAssumptions ps

/-- The claims of `cs` with the id `k.1` and the subject `k.2`, in the order of `cs`. -/
def recordsWith (cs : List Claim) (k : String × Option String) : List Claim :=
  cs.filter fun c => c.id == k.1 && c.subject == k.2

/-- The conclusion `id` about `subject` over the range `domain`, derived from the claims of `cs`
named by the keys `premises` (id and subject, matched exactly), or `none` when no claim has
one of the keys: a missing premise is refused, not dropped. Every claim with a key is a
premise, whatever its range, so with two records under one key the weakest decides, the result
does not depend on the order of `cs` (`deriveFromAbout_status_perm`), and a refuted record is
not hidden (`deriveFromAbout_refuted`). The stated range is checked against the ranges of
those premises as in `deriveAbout`. -/
def deriveFromAbout (cs : List Claim) (id : String) (subject : Option String)
    (domain : Option Domain) (evidence scope : String)
    (premises : List (String × Option String)) : Option Claim :=
  if premises.all fun k => !(recordsWith cs k).isEmpty then
    some (deriveAbout subject domain id evidence scope (premises.flatMap (recordsWith cs)))
  else none

/-- The conclusion `id`, with no subject and no stated range, derived from the claims of `cs`
with no subject named by `premiseIds`, or `none` when one of them is missing: a missing
premise is refused, not dropped. A claim about a subject is not read; a conclusion that rests
on one is stated with `deriveFromAbout`. A claim over a range is read, and makes the
conclusion at most `unknown`. -/
def deriveFrom (cs : List Claim) (id evidence scope : String) (premiseIds : List String) :
    Option Claim :=
  deriveFromAbout cs id none none evidence scope (premiseIds.map (·, none))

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
theorem deriveAbout_assumptions (subject : Option String) (domain : Option Domain)
    (id evidence scope : String) (ps : List Claim) :
    (deriveAbout subject domain id evidence scope ps).assumptions = combineAssumptions ps := rfl

/-- A conclusion of `derive` states no range, whatever the ranges of its premises. -/
theorem derive_domain (id evidence scope : String) (ps : List Claim) :
    (derive id evidence scope ps).domain = none := rfl

/-- A conclusion of `deriveAbout` is never stronger than `combineStatus` of its premises, so
never stronger than any premise (`combineStatus_le`). -/
theorem deriveAbout_status_le (subject : Option String) (domain : Option Domain)
    (id evidence scope : String) (ps : List Claim) :
    (deriveAbout subject domain id evidence scope ps).status ≤ combineStatus ps := by
  simp only [deriveAbout]
  split
  · exact Status.le_refl _
  · exact Status.meet_le_left _ _

/-- Security: evidence over a range is not reused beyond it by a derivation. A conclusion of
`deriveAbout` is at most `unknown` when a premise states a range `E` and the conclusion states
no range, or a range `D` that the test `D.sub E` does not place inside `E`. -/
theorem deriveAbout_status_le_unknown {ps : List Claim} {p : Claim} {E : Domain}
    {domain : Option Domain} (hp : p ∈ ps) (hE : p.domain = some E)
    (h : ∀ D, domain = some D → D.sub E = false) (subject : Option String)
    (id evidence scope : String) :
    (deriveAbout subject domain id evidence scope ps).status ≤ .unknown := by
  have hw : domainWithin domain ps = false :=
    List.all_eq_false.2 ⟨p, hp, by
      rw [hE]
      cases hd : domain with
      | none => simp
      | some D => simp [h D hd]⟩
  simp only [deriveAbout, hw, Bool.false_eq_true, ↓reduceIte]
  exact Status.meet_le_right _ _

/-- Security: a missing statement is not read as the strongest one by a derivation. A
conclusion of `deriveAbout` over a range is at most `unknown` when a premise states no range,
whatever the status of that premise. -/
theorem deriveAbout_status_le_unknown_of_no_domain {ps : List Claim} {p : Claim} (hp : p ∈ ps)
    (hd : p.domain = none) (subject : Option String) (D : Domain)
    (id evidence scope : String) :
    (deriveAbout subject (some D) id evidence scope ps).status ≤ .unknown := by
  have hw : domainWithin (some D) ps = false :=
    List.all_eq_false.2 ⟨p, hp, by simp [hd]⟩
  simp only [deriveAbout, hw, Bool.false_eq_true, ↓reduceIte]
  exact Status.meet_le_right _ _

/-- What the check of a derivation's range means: when it passes for the stated range `D`,
every premise states a range, and every point of `D` is a point of it. -/
theorem domainWithin_sound {ps : List Claim} {p : Claim} {D : Domain}
    (h : domainWithin (some D) ps = true) (hp : p ∈ ps) :
    ∃ E, p.domain = some E ∧ ∀ x, D.Holds x → E.Holds x := by
  have := List.all_eq_true.1 h p hp
  cases hE : p.domain with
  | none => simp [hE] at this
  | some E =>
    rw [hE] at this
    exact ⟨E, rfl, Domain.sub_sound this⟩

theorem domainWithin_perm {ps ps' : List Claim} (h : ps.Perm ps') (domain : Option Domain) :
    domainWithin domain ps = domainWithin domain ps' :=
  Bool.eq_iff_iff.2 (by simp only [domainWithin, List.all_eq_true, h.mem_iff])

/-- Compatibility: for premises that name no subject, `derive` is `deriveAbout none none`. For
premises that also state no range its status is `combineStatus`, as before claims could name a
subject or state a range (`derive_status_of_plain`). -/
theorem derive_eq_deriveAbout {ps : List Claim} (h : ∀ p ∈ ps, p.subject = none)
    (id evidence scope : String) :
    derive id evidence scope ps = deriveAbout none none id evidence scope ps := by
  have hall : ps.all (fun p => p.subject.isNone && p.domain.isNone) = domainWithin none ps := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      have hp := h p (List.mem_cons_self ..)
      simp only [domainWithin, List.all_cons] at ih ⊢
      rw [ih fun q hq => h q (List.mem_cons_of_mem _ hq), hp]
      cases p.domain <;> rfl
  simp [derive, deriveAbout, hall]

/-- Compatibility: for premises that name no subject and state no range, the status of a
conclusion of `derive` is `combineStatus`. -/
theorem derive_status_of_plain {ps : List Claim}
    (h : ∀ p ∈ ps, p.subject = none ∧ p.domain = none) (id evidence scope : String) :
    (derive id evidence scope ps).status = combineStatus ps := by
  have hall : ps.all (fun p => p.subject.isNone && p.domain.isNone) = true :=
    List.all_eq_true.2 fun p hp => by simp [(h p hp).1, (h p hp).2]
  simp [derive, hall]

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
  have hall : ps.all (fun p => p.subject.isNone && p.domain.isNone) = false :=
    List.all_eq_false.2 ⟨p, hp, by cases h : p.subject <;> simp_all⟩
  simp only [derive, hall, Bool.false_eq_true, ↓reduceIte]
  exact Status.meet_le_right _ _

/-- Security: evidence over a range is not reused implicitly. A conclusion of `derive`, which
states no range, is at most `unknown` when one of its premises states a range. -/
theorem derive_status_le_unknown_of_domain {ps : List Claim} {p : Claim} (hp : p ∈ ps)
    (hd : p.domain ≠ none) (id evidence scope : String) :
    (derive id evidence scope ps).status ≤ .unknown := by
  have hall : ps.all (fun p => p.subject.isNone && p.domain.isNone) = false :=
    List.all_eq_false.2 ⟨p, hp, by cases h : p.domain <;> simp_all⟩
  simp only [derive, hall, Bool.false_eq_true, ↓reduceIte]
  exact Status.meet_le_right _ _

theorem recordsWith_perm {cs cs' : List Claim} (hp : cs.Perm cs') (k : String × Option String) :
    (recordsWith cs k).Perm (recordsWith cs' k) :=
  hp.filter _

/-- The conclusion of `deriveFromAbout` carries the stated subject. -/
theorem deriveFromAbout_subject {cs : List Claim} {id evidence scope : String}
    {subject : Option String} {domain : Option Domain}
    {premises : List (String × Option String)} {d : Claim}
    (h : deriveFromAbout cs id subject domain evidence scope premises = some d) :
    d.subject = subject := by
  simp only [deriveFromAbout] at h
  split at h
  · cases h; rfl
  · cases h

/-- The conclusion of `deriveFromAbout` carries the stated range. -/
theorem deriveFromAbout_domain {cs : List Claim} {id evidence scope : String}
    {subject : Option String} {domain : Option Domain}
    {premises : List (String × Option String)} {d : Claim}
    (h : deriveFromAbout cs id subject domain evidence scope premises = some d) :
    d.domain = domain := by
  simp only [deriveFromAbout] at h
  split at h
  · cases h; rfl
  · cases h

/-- The status of the conclusion of `deriveFromAbout` does not depend on the order of the
claims. -/
theorem deriveFromAbout_status_perm {cs cs' : List Claim} (hp : cs.Perm cs') (id : String)
    (subject : Option String) (domain : Option Domain) (evidence scope : String)
    (premises : List (String × Option String)) :
    (deriveFromAbout cs id subject domain evidence scope premises).map (·.status) =
      (deriveFromAbout cs' id subject domain evidence scope premises).map (·.status) := by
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
  · simp only [Option.map_some, deriveAbout, combineStatus_perm hflat,
      domainWithin_perm hflat]
  · rfl

theorem mem_flatMap_recordsWith {cs : List Claim} {premises : List (String × Option String)}
    {c : Claim} (hc : c ∈ cs) (hk : (c.id, c.subject) ∈ premises) :
    c ∈ premises.flatMap (recordsWith cs) :=
  List.mem_flatMap.2 ⟨_, hk, List.mem_filter.2 ⟨hc, by simp⟩⟩

/-- The conclusion of `deriveFromAbout` is never stronger than any claim with the key of a
premise: every record with the key is read, not the first. -/
theorem deriveFromAbout_status_le {cs : List Claim} {id evidence scope : String}
    {subject : Option String} {domain : Option Domain}
    {premises : List (String × Option String)} {d c : Claim}
    (h : deriveFromAbout cs id subject domain evidence scope premises = some d) (hc : c ∈ cs)
    (hk : (c.id, c.subject) ∈ premises) : d.status ≤ c.status := by
  simp only [deriveFromAbout] at h
  split at h
  · cases h
    exact Status.le_trans (deriveAbout_status_le ..)
      (combineStatus_le (mem_flatMap_recordsWith hc hk))
  · cases h

/-- Security: the conclusion of `deriveFromAbout` is at most `unknown` when a claim with the
key of a premise states a range `E` and the conclusion states no range, or a range `D` that
the test `D.sub E` does not place inside `E`. -/
theorem deriveFromAbout_status_le_unknown {cs : List Claim} {id evidence scope : String}
    {subject : Option String} {domain : Option Domain}
    {premises : List (String × Option String)} {d c : Claim} {E : Domain}
    (h : deriveFromAbout cs id subject domain evidence scope premises = some d) (hc : c ∈ cs)
    (hk : (c.id, c.subject) ∈ premises) (hE : c.domain = some E)
    (hsub : ∀ D, domain = some D → D.sub E = false) : d.status ≤ .unknown := by
  simp only [deriveFromAbout] at h
  split at h
  · cases h
    exact deriveAbout_status_le_unknown (mem_flatMap_recordsWith hc hk) hE hsub ..
  · cases h

/-- Security: the conclusion of `deriveFromAbout` over a range is at most `unknown` when a
claim with the key of a premise states no range. -/
theorem deriveFromAbout_status_le_unknown_of_no_domain {cs : List Claim}
    {id evidence scope : String} {subject : Option String} {D : Domain}
    {premises : List (String × Option String)} {d c : Claim}
    (h : deriveFromAbout cs id subject (some D) evidence scope premises = some d) (hc : c ∈ cs)
    (hk : (c.id, c.subject) ∈ premises) (hd : c.domain = none) : d.status ≤ .unknown := by
  simp only [deriveFromAbout] at h
  split at h
  · cases h
    exact deriveAbout_status_le_unknown_of_no_domain (mem_flatMap_recordsWith hc hk) hd ..
  · cases h

/-- Security: a refuted claim with the key of a premise makes the conclusion of
`deriveFromAbout` refuted, whatever the other claims with that key say and wherever it
stands. -/
theorem deriveFromAbout_refuted {cs : List Claim} {id evidence scope : String}
    {subject : Option String} {domain : Option Domain}
    {premises : List (String × Option String)} {d c : Claim}
    (h : deriveFromAbout cs id subject domain evidence scope premises = some d) (hc : c ∈ cs)
    (hk : (c.id, c.subject) ∈ premises) (hr : c.status = .refuted) : d.status = .refuted := by
  have hle := deriveFromAbout_status_le h hc hk
  rw [hr] at hle
  exact Status.le_antisymm hle (Status.refuted_le _)

/-- Security: the conclusion of `deriveFromAbout` carries everything that each claim with the
key of a premise passes on: its named assumptions, and its id when it is `assumed`. -/
theorem deriveFromAbout_carries {cs : List Claim} {id evidence scope : String}
    {subject : Option String} {domain : Option Domain}
    {premises : List (String × Option String)} {d c : Claim}
    (h : deriveFromAbout cs id subject domain evidence scope premises = some d) (hc : c ∈ cs)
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
    (subject : Option String) (domain : Option Domain) (evidence scope : String)
    {premises premises' : List (String × Option String)} (hp : premises.Perm premises') :
    (deriveFromAbout cs id subject domain evidence scope premises).map (·.status) =
      (deriveFromAbout cs id subject domain evidence scope premises').map (·.status) := by
  have hall : (premises.all fun k => !(recordsWith cs k).isEmpty) =
      premises'.all fun k => !(recordsWith cs k).isEmpty :=
    Bool.eq_iff_iff.2 (by simp only [List.all_eq_true, hp.mem_iff])
  simp only [deriveFromAbout, hall]
  split
  · simp only [Option.map_some, deriveAbout, combineStatus_perm (hp.flatMap_right _),
      domainWithin_perm (hp.flatMap_right _)]
  · rfl

/-- The limit of a derivation, which has no inventory: removing the refuted claim of two claims
under one key turns a refuted conclusion into a proven one. -/
theorem deriveFromAbout_refutation_deleted (x e s : String) :
    (deriveFromAbout
        [⟨x, .refuted, e, s, [], [], none, none⟩, ⟨x, .proven, e, s, [], [], none, none⟩]
        x none none e s [(x, none)]).map (·.status) = some .refuted ∧
      (deriveFromAbout [⟨x, .proven, e, s, [], [], none, none⟩]
        x none none e s [(x, none)]).map (·.status) = some .proven := by
  simp [deriveFromAbout, recordsWith, deriveAbout, combineStatus, meetAll, Status.meet,
    domainWithin]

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
with `subject = some s` the claims about `s`. The `domain` is the range of inputs over which
the claim is asked for, or `none` when no range is asked: of the claims that the requirement
reads, the range decides which support it (`Requirement.Supports`) and which refuted ones
apply to it (`Requirement.Refutes`). Which assumptions a supporting claim may carry is the
other half of a requirement, and it is not a field here: `check` allows none
(`Requirement.Satisfied`), and `checkAllowing` takes the list with the requirement
(`AllowingRequirement`). -/
structure Requirement where
  claim : String
  required : Status
  subject : Option String := none
  domain : Option Domain := none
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

/-- The range of the claim `c` covers the range that `r` asks for: both state none, or `r`
asks for `D`, `c` states `E`, and `D.sub E = true`. No stated range is not "every input": a
claim with no range does not cover a requirement that asks for one, and a claim over a range
does not cover a requirement that asks for none. -/
def Requirement.covers (r : Requirement) (c : Claim) : Bool :=
  match r.domain, c.domain with
  | none, none => true
  | some D, some E => D.sub E
  | none, some _ => false
  | some _, none => false

/-- The range of the claim `c` is provably elsewhere than the range that `r` asks for: `r`
asks for `D`, `c` states `E`, and `D.disjoint E = true`. With no range on either side the
answer is `false`. -/
def Requirement.elsewhere (r : Requirement) (c : Claim) : Bool :=
  match r.domain, c.domain with
  | some D, some E => D.disjoint E
  | none, _ => false
  | some _, none => false

/-- `c` is a supporting claim of `r`: `r` reads it, and its range covers the range that `r`
asks for (`Requirement.covers`). -/
def Requirement.Supports (r : Requirement) (c : Claim) : Prop :=
  r.Reads c ∧ r.covers c = true

/-- The computable form of `Requirement.Supports`. -/
def Requirement.supports (r : Requirement) (c : Claim) : Bool :=
  r.reads c && r.covers c

theorem Requirement.supports_iff (r : Requirement) (c : Claim) :
    r.supports c = true ↔ r.Supports c := by
  simp [supports, Supports, reads_iff]

/-- `c` is a refutation that applies to `r`: `r` reads it, it is refuted, and its range is not
provably elsewhere (`Requirement.elsewhere`). A refuted claim that states no range applies to
every requirement that reads it, and every refuted claim that a requirement with no range
reads applies to it. -/
def Requirement.Refutes (r : Requirement) (c : Claim) : Prop :=
  r.Reads c ∧ c.status = .refuted ∧ r.elsewhere c = false

/-- The computable form of `Requirement.Refutes`. -/
def Requirement.refutes (r : Requirement) (c : Claim) : Bool :=
  r.reads c && (c.status == .refuted && !r.elsewhere c)

theorem Requirement.refutes_iff (r : Requirement) (c : Claim) :
    r.refutes c = true ↔ r.Refutes c := by
  simp [refutes, Refutes, reads_iff]

/-- The level of `r` alone, over the claims that `r` looks at: some claim of `cs` supports `r`
(it has the id `r.claim` and the subject `r.subject`, and its range covers the range that `r`
asks for), every supporting claim of `cs` is at least as strong as `r.required`, and so is
every refutation of `cs` that applies to `r`, which, a refutation being `refuted`, says that
there is none unless `r.required` is `refuted`. The assumptions that the claims carry are not
read, so it is not a guarantee on its own: it accepts a claim that is `proven` or `tested`
under a named assumption, for example the conclusion of `deriveUnder` from one `assumed`
premise, which is `proven` under the name of that premise. Use `check` or `checkAllowing` to
decide a requirement. No check uses this reading: it is the half of `Requirement.Satisfied` and
of `Requirement.SatisfiedAllowing` that is about the status
(`Requirement.Satisfied.satisfiedLevel`, `Requirement.SatisfiedAllowing.satisfiedLevel`). -/
def Requirement.SatisfiedLevel (cs : List Claim) (r : Requirement) : Prop :=
  (∃ c ∈ cs, r.Supports c) ∧ (∀ c ∈ cs, r.Supports c → r.required ≤ c.status) ∧
    ∀ c ∈ cs, r.Refutes c → r.required ≤ c.status

/-- The computable form of `Requirement.SatisfiedLevel`. -/
def Requirement.holdsLevel (cs : List Claim) (r : Requirement) : Bool :=
  cs.any r.supports &&
    cs.all fun c => !(r.supports c || r.refutes c) || r.required.ble c.status

theorem Requirement.holdsLevel_iff (cs : List Claim) (r : Requirement) :
    r.holdsLevel cs = true ↔ r.SatisfiedLevel cs := by
  simp only [holdsLevel, SatisfiedLevel, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff]
  constructor
  · rintro ⟨⟨c, hc, hs⟩, h2⟩
    refine ⟨⟨c, hc, (r.supports_iff c).1 hs⟩, fun c hc hs => ?_, fun c hc hr => ?_⟩
    · exact (h2 c hc).resolve_left fun hne => by
        have := hne.1
        rw [(r.supports_iff c).2 hs] at this
        cases this
    · exact (h2 c hc).resolve_left fun hne => by
        have := hne.2
        rw [(r.refutes_iff c).2 hr] at this
        cases this
  · rintro ⟨⟨c, hc, hs⟩, h2, h3⟩
    refine ⟨⟨c, hc, (r.supports_iff c).2 hs⟩, fun c hc => ?_⟩
    by_cases hs : r.supports c = true
    · exact .inr (h2 c hc ((r.supports_iff c).1 hs))
    · by_cases hr : r.refutes c = true
      · exact .inr (h3 c hc ((r.refutes_iff c).1 hr))
      · exact .inl ⟨by simpa using hs, by simpa using hr⟩

instance (cs : List Claim) (r : Requirement) : Decidable (r.SatisfiedLevel cs) :=
  decidable_of_iff _ (r.holdsLevel_iff cs)

/-- `r` is satisfied by `cs`: some claim of `cs` supports `r` (it has the id `r.claim` and the
subject `r.subject`, and its range covers the range that `r` asks for), every supporting claim
of `cs` is at least as strong as `r.required` and carries no assumption (`Claim.carried`: it is
not `assumed`, and it names none), and every refutation of `cs` that applies to `r` is at least
as strong as `r.required`, which, a refutation being `refuted`, says that there is none unless
`r.required` is `refuted`.

Which claims are looked at is decided by the key and the range (`Requirement.Supports`,
`Requirement.Refutes`); what each supporting claim must satisfy is the level and the
assumptions. No assumption is allowed: it is `Requirement.SatisfiedAllowing` with the empty
list (`Requirement.satisfied_iff_satisfiedAllowing_nil`). The level and the assumptions are
independent: a requirement for `assumed` does not allow an `assumed` claim
(`Requirement.not_satisfied_of_assumed`); a requirement that accepts an assumption names it,
with `checkAllowing`.

An id and a subject name one proposition, so two supporting claims are two records about the
same proposition over the asked range, and the weakest of them decides: the check does not
rest on the convention that ids are unique, which it does not verify. In particular a refuted
claim that `r` reads and whose range is not provably elsewhere fails every requirement on it
except one for `refuted` (`Requirement.not_satisfied_of_refuted`), wherever it stands in `cs`
(`Requirement.satisfied_perm`). A claim with the id and another subject is not read.

Evidence is not reused beyond its range: a claim over a range that the test `Domain.sub` does
not place around the asked range does not support (`Requirement.not_satisfied_of_no_claim_over`),
and there is no union of ranges, so two claims that cover the asked range only together do not
support. A consequence of "every supporting claim" that is deliberate: a weaker claim over a
wider range fails the requirement like a weaker claim over the same range, so a proof over
`[0, 10]` with a test over `[0, 20]` does not meet a requirement for `proven` over `[2, 5]`.
A reading per range, which compares only records whose ranges are inside one another, is the
known alternative, and is not what this definition does. -/
def Requirement.Satisfied (cs : List Claim) (r : Requirement) : Prop :=
  (∃ c ∈ cs, r.Supports c) ∧
    (∀ c ∈ cs, r.Supports c → r.required ≤ c.status ∧ c.carried = []) ∧
    ∀ c ∈ cs, r.Refutes c → r.required ≤ c.status

/-- The computable form of `Requirement.Satisfied`. -/
def Requirement.holds (cs : List Claim) (r : Requirement) : Bool :=
  cs.any r.supports && cs.all fun c =>
    (!r.supports c || (r.required.ble c.status && c.carried.isEmpty)) &&
      (!r.refutes c || r.required.ble c.status)

theorem Requirement.holds_iff (cs : List Claim) (r : Requirement) :
    r.holds cs = true ↔ r.Satisfied cs := by
  simp only [holds, Satisfied, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff]
  constructor
  · rintro ⟨⟨c, hc, hs⟩, h2⟩
    refine ⟨⟨c, hc, (r.supports_iff c).1 hs⟩, fun c hc hs => ?_, fun c hc hr => ?_⟩
    · exact (h2 c hc).1.resolve_left fun hne => by
        rw [(r.supports_iff c).2 hs] at hne
        cases hne
    · exact (h2 c hc).2.resolve_left fun hne => by
        rw [(r.refutes_iff c).2 hr] at hne
        cases hne
  · rintro ⟨⟨c, hc, hs⟩, h2, h3⟩
    refine ⟨⟨c, hc, (r.supports_iff c).2 hs⟩, fun c hc => ⟨?_, ?_⟩⟩
    · by_cases hs : r.supports c = true
      · exact .inr (h2 c hc ((r.supports_iff c).1 hs))
      · exact .inl (by simpa using hs)
    · by_cases hr : r.refutes c = true
      · exact .inr (h3 c hc ((r.refutes_iff c).1 hr))
      · exact .inl (by simpa using hr)

instance (cs : List Claim) (r : Requirement) : Decidable (r.Satisfied cs) :=
  decidable_of_iff _ (r.holds_iff cs)

/-- The check is at most as permissive as the level alone: what it adds is that no supporting
claim carries an assumption. -/
theorem Requirement.Satisfied.satisfiedLevel {cs : List Claim} {r : Requirement}
    (h : r.Satisfied cs) : r.SatisfiedLevel cs :=
  ⟨h.1, fun c hc hs => (h.2.1 c hc hs).1, h.2.2⟩

/-- Compatibility: when no claim of `cs` with the id `r.claim` carries an assumption, the check
and the level alone are the same. -/
theorem Requirement.satisfied_iff_satisfiedLevel {cs : List Claim} {r : Requirement}
    (hno : ∀ c ∈ cs, c.id = r.claim → c.carried = []) :
    r.Satisfied cs ↔ r.SatisfiedLevel cs :=
  ⟨Satisfied.satisfiedLevel,
    fun h => ⟨h.1, fun c hc hs => ⟨h.2.1 c hc hs, hno c hc hs.1.1⟩, h.2.2⟩⟩

/-- Compatibility for a required status of `proven` or `tested`: when no claim of `cs` with the
id `r.claim` names an assumption (`Claim.assumptions`), the check and the level alone are the
same. A claim with the id may be `assumed`, and so carry its own id: it fails both, since
`assumed` is below neither `proven` nor `tested`. -/
theorem Requirement.satisfied_iff_satisfiedLevel_of_floor {cs : List Claim} {r : Requirement}
    (hreq : r.required = .proven ∨ r.required = .tested)
    (hno : ∀ c ∈ cs, c.id = r.claim → c.assumptions = []) :
    r.Satisfied cs ↔ r.SatisfiedLevel cs := by
  refine ⟨Satisfied.satisfiedLevel,
    fun h => ⟨h.1, fun c hc hs => ⟨h.2.1 c hc hs, ?_⟩, h.2.2⟩⟩
  refine Claim.carried_eq_nil_iff.2 ⟨fun hst => ?_, hno c hc hs.1.1⟩
  have hle := h.2.1 c hc hs
  rw [hst] at hle
  rcases hreq with hr | hr <;> rw [hr] at hle <;> exact absurd hle (by decide)

/-- Security, no assumption is allowed: a supporting claim of a requirement that carries an
assumption fails it, whatever its status, whatever the level required and whatever the other
claims say. A claim that the requirement does not look at (another id or subject, or a range
that does not cover the asked one) is not read, with or without an assumption. -/
theorem Requirement.not_satisfied_of_carried {cs : List Claim} {r : Requirement} {c : Claim}
    (hc : c ∈ cs) (hs : r.Supports c) (hne : c.carried ≠ []) : ¬ r.Satisfied cs :=
  fun h => hne (h.2.1 c hc hs).2

/-- Security: an `assumed` supporting claim of a requirement fails it, for every level
required: `assumed`, `unknown` and `refuted` included. Asking for the level `assumed` does not
allow an assumption. -/
theorem Requirement.not_satisfied_of_assumed {cs : List Claim} {r : Requirement} {c : Claim}
    (hc : c ∈ cs) (hs : r.Supports c) (hst : c.status = .assumed) : ¬ r.Satisfied cs :=
  not_satisfied_of_carried hc hs fun h => (Claim.carried_eq_nil_iff.1 h).1 hst

/-- Security: a supporting claim of a requirement that names an assumption fails it, whatever
its status and the level required. -/
theorem Requirement.not_satisfied_of_assumptions {cs : List Claim} {r : Requirement} {c : Claim}
    (hc : c ∈ cs) (hs : r.Supports c) (ha : c.assumptions ≠ []) : ¬ r.Satisfied cs :=
  not_satisfied_of_carried hc hs fun h => ha (Claim.carried_eq_nil_iff.1 h).2

/-- Security: an applicable refutation is not ignored. A refuted claim that a requirement
reads (one with its id and its subject) and whose range is not provably elsewhere fails it,
whatever the other claims say and wherever the refuted claim stands (a requirement for
`refuted` is met by every status, so it is excepted). -/
theorem Requirement.not_satisfied_of_refuted {cs : List Claim} {r : Requirement} {c : Claim}
    (hc : c ∈ cs) (hid : r.Reads c) (hr : c.status = .refuted)
    (hel : r.elsewhere c = false) (hreq : r.required ≠ .refuted) : ¬ r.Satisfied cs := by
  intro h
  have hle := h.2.2 c hc ⟨hid, hr, hel⟩
  rw [hr] at hle
  exact hreq (Status.le_antisymm hle (Status.refuted_le _))

/-- A claim that states no range is elsewhere than no requirement. -/
theorem Requirement.elsewhere_of_claim_no_domain {r : Requirement} {c : Claim}
    (h : c.domain = none) : r.elsewhere c = false := by
  cases hr : r.domain <;> simp [elsewhere, hr, h]

/-- No claim is elsewhere than a requirement that asks for no range. -/
theorem Requirement.elsewhere_of_no_domain {r : Requirement} {c : Claim}
    (h : r.domain = none) : r.elsewhere c = false := by
  simp [elsewhere, h]

/-- Security: a refuted claim that states no range fails every requirement that reads it,
whatever range the requirement asks for (except a requirement for `refuted`). -/
theorem Requirement.not_satisfied_of_refuted_no_domain {cs : List Claim} {r : Requirement}
    {c : Claim} (hc : c ∈ cs) (hid : r.Reads c) (hr : c.status = .refuted)
    (hd : c.domain = none) (hreq : r.required ≠ .refuted) : ¬ r.Satisfied cs :=
  not_satisfied_of_refuted hc hid hr (elsewhere_of_claim_no_domain hd) hreq

/-- Security: a refuted claim fails a requirement that reads it and asks for no range, whatever
range the claim states (except a requirement for `refuted`). -/
theorem Requirement.not_satisfied_of_refuted_of_no_domain {cs : List Claim} {r : Requirement}
    {c : Claim} (hc : c ∈ cs) (hid : r.Reads c) (hr : c.status = .refuted)
    (hd : r.domain = none) (hreq : r.required ≠ .refuted) : ¬ r.Satisfied cs :=
  not_satisfied_of_refuted hc hid hr (elsewhere_of_no_domain hd) hreq

/-- A requirement is satisfied by a list of claims exactly when it is satisfied by any
reordering of it. -/
theorem Requirement.satisfied_perm {cs cs' : List Claim} {r : Requirement} (hp : cs.Perm cs') :
    r.Satisfied cs ↔ r.Satisfied cs' := by
  simp only [Satisfied, hp.mem_iff]

/-- The first-claim reading of a requirement: the first claim of `cs` that supports `r` (with
the id `r.claim` and the subject `r.subject`, over a range that covers the asked one) exists,
is at least as strong as `r.required` and carries no assumption; later such claims are not
read. It takes the first
supporting claim, not the first claim that `r` reads: with a test over `[50, 60]` followed by
a proof over `[0, 10]`, a requirement for `proven` over `[2, 5]` is satisfied, and the first
claim that it reads is the test, which does not cover the asked range. For claims and
requirements without ranges the two are the same claim. No check uses it.
It is defined to state how `Requirement.Satisfied` relates to it: `Satisfied` implies it
(`Requirement.Satisfied.satisfiedFirst`), and the two agree when the ids of `cs` are
pairwise distinct (`Requirement.satisfied_iff_satisfiedFirst`). -/
def Requirement.SatisfiedFirst (cs : List Claim) (r : Requirement) : Prop :=
  ∃ c, cs.find? r.supports = some c ∧ r.required ≤ c.status ∧ c.carried = []

/-- Reading every claim with the id and the subject is at most as permissive as reading the
first supporting one. -/
theorem Requirement.Satisfied.satisfiedFirst {cs : List Claim} {r : Requirement}
    (h : r.Satisfied cs) : r.SatisfiedFirst cs := by
  obtain ⟨⟨c, hc, hid⟩, hall, _⟩ := h
  cases hf : cs.find? r.supports with
  | none => exact absurd ((r.supports_iff c).2 hid) (List.find?_eq_none.1 hf c hc)
  | some d =>
    exact ⟨d, hf,
      hall d (List.mem_of_find?_eq_some hf) ((r.supports_iff d).1 (List.find?_some hf))⟩

private theorem eq_of_nodup_map {α β : Type} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup →
      ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => nomatch ha
  | x :: xs, hnd, a, b, ha, hb, hab => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 ha with ha | ha <;> rcases List.mem_cons.1 hb with hb | hb
    · rw [ha, hb]
    · exact absurd (by rw [← ha, hab]; exact List.mem_map_of_mem (f := f) hb) hnd.1
    · exact absurd (by rw [← hb, ← hab]; exact List.mem_map_of_mem (f := f) ha) hnd.1
    · exact eq_of_nodup_map hnd.2 ha hb hab

/-- Compatibility: when the keys of `cs` (id and subject) are pairwise distinct, reading every
claim with the id and the subject and reading the first supporting one are the same. -/
theorem Requirement.satisfied_iff_satisfiedFirst_of_keys {cs : List Claim} {r : Requirement}
    (hnd : (cs.map fun c => (c.id, c.subject)).Nodup) :
    r.Satisfied cs ↔ r.SatisfiedFirst cs := by
  refine ⟨Satisfied.satisfiedFirst, ?_⟩
  rintro ⟨d, hd, hreq⟩
  have hds : r.Supports d := (r.supports_iff d).1 (List.find?_some hd)
  have hdm : d ∈ cs := List.mem_of_find?_eq_some hd
  have huniq : ∀ c ∈ cs, r.Reads c → c = d := fun c hc hid =>
    eq_of_nodup_map hnd hc hdm (by rw [hid.1, hid.2, hds.1.1, hds.1.2])
  refine ⟨⟨d, hdm, hds⟩, fun c hc hs => ?_, fun c hc hr => ?_⟩
  · rw [huniq c hc hs.1]; exact hreq
  · rw [huniq c hc hr.1]; exact hreq.1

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
No check uses it. It is the reading that `Requirement.Satisfied` had before claims and
requirements could name a subject, and it is defined to state that nothing changes for claims
and requirements that name none (`Requirement.satisfied_iff_satisfiedById`). -/
def Requirement.SatisfiedById (cs : List Claim) (r : Requirement) : Prop :=
  (∃ c ∈ cs, c.id = r.claim) ∧ ∀ c ∈ cs, c.id = r.claim → r.required ≤ c.status

/-- The reading of a requirement by id and subject, whatever the ranges: `r` reads some claim
of `cs`, and every claim of `cs` that it reads is at least as strong as `r.required`. No check
uses it. It is the reading that `Requirement.Satisfied` had before claims and requirements
could state a range, and it is defined to state that nothing changes for claims and
requirements that state none (`Requirement.satisfied_iff_satisfiedByKey`). -/
def Requirement.SatisfiedByKey (cs : List Claim) (r : Requirement) : Prop :=
  (∃ c ∈ cs, r.Reads c) ∧ ∀ c ∈ cs, r.Reads c → r.required ≤ c.status

/-- Compatibility: when no claim of `cs` states a range and `r` asks for none, the level of
`r` is reached exactly when it is under the reading by id and subject, so every level-only
verdict on claims and requirements without ranges is kept. -/
theorem Requirement.satisfiedLevel_iff_satisfiedByKey {cs : List Claim} {r : Requirement}
    (hcs : ∀ c ∈ cs, c.domain = none) (hr : r.domain = none) :
    r.SatisfiedLevel cs ↔ r.SatisfiedByKey cs := by
  have hsup : ∀ c ∈ cs, r.Reads c → r.Supports c := fun c hc h =>
    ⟨h, by simp [covers, hr, hcs c hc]⟩
  constructor
  · rintro ⟨⟨c, hc, hs⟩, hall, _⟩
    exact ⟨⟨c, hc, hs.1⟩, fun d hd hrd => hall d hd (hsup d hd hrd)⟩
  · rintro ⟨⟨c, hc, hrc⟩, hall⟩
    exact ⟨⟨c, hc, hsup c hc hrc⟩, fun d hd hs => hall d hd hs.1,
      fun d hd hrf => hall d hd hrf.1⟩

/-- Compatibility: when no claim of `cs` states a range, `r` asks for none, and no claim that
`r` reads carries an assumption, `r` is satisfied exactly when it is under the reading by id
and subject. The last hypothesis is needed: that reading does not read assumptions, and the
check allows none. -/
theorem Requirement.satisfied_iff_satisfiedByKey {cs : List Claim} {r : Requirement}
    (hcs : ∀ c ∈ cs, c.domain = none) (hr : r.domain = none)
    (hno : ∀ c ∈ cs, r.Reads c → c.carried = []) :
    r.Satisfied cs ↔ r.SatisfiedByKey cs :=
  Iff.trans
    ⟨Satisfied.satisfiedLevel,
      fun h => ⟨h.1, fun c hc hs => ⟨h.2.1 c hc hs, hno c hc hs.1⟩, h.2.2⟩⟩
    (satisfiedLevel_iff_satisfiedByKey hcs hr)

/-- Compatibility: when no claim of `cs` names a subject or states a range and `r` names no
subject and asks for no range, the level of `r` is reached exactly when it is under the
reading by id alone. -/
theorem Requirement.satisfiedLevel_iff_satisfiedById {cs : List Claim} {r : Requirement}
    (hcs : ∀ c ∈ cs, c.subject = none) (hr : r.subject = none)
    (hcd : ∀ c ∈ cs, c.domain = none) (hrd : r.domain = none) :
    r.SatisfiedLevel cs ↔ r.SatisfiedById cs := by
  rw [satisfiedLevel_iff_satisfiedByKey hcd hrd]
  have hreads : ∀ c ∈ cs, c.id = r.claim → r.Reads c := fun c hc h =>
    ⟨h, (hcs c hc).trans hr.symm⟩
  constructor
  · rintro ⟨⟨c, hc, hid⟩, hall⟩
    exact ⟨⟨c, hc, hid.1⟩, fun d hd hdid => hall d hd (hreads d hd hdid)⟩
  · rintro ⟨⟨c, hc, hid⟩, hall⟩
    exact ⟨⟨c, hc, hreads c hc hid⟩, fun d hd hdid => hall d hd hdid.1⟩

/-- Compatibility: when no claim of `cs` names a subject or states a range, `r` names no
subject and asks for no range, and no claim with the id `r.claim` carries an assumption, `r`
is satisfied exactly when it is under the reading by id alone. -/
theorem Requirement.satisfied_iff_satisfiedById {cs : List Claim} {r : Requirement}
    (hcs : ∀ c ∈ cs, c.subject = none) (hr : r.subject = none)
    (hcd : ∀ c ∈ cs, c.domain = none) (hrd : r.domain = none)
    (hno : ∀ c ∈ cs, c.id = r.claim → c.carried = []) :
    r.Satisfied cs ↔ r.SatisfiedById cs :=
  (satisfied_iff_satisfiedLevel hno).trans (satisfiedLevel_iff_satisfiedById hcs hr hcd hrd)

/-- Security: a requirement about the subject `s` is not satisfied when no claim with its id
is about `s`, whatever the claims with its id about other subjects, or about none, say. -/
theorem Requirement.not_satisfied_of_no_claim_about {cs : List Claim} {r : Requirement}
    {s : String} (hr : r.subject = some s)
    (h : ∀ c ∈ cs, c.id = r.claim → c.subject ≠ some s) : ¬ r.Satisfied cs := by
  rintro ⟨⟨c, hc, ⟨hid, hsub⟩, _⟩, _⟩
  exact h c hc hid (hsub.trans hr)

/-- Security: a requirement that names no subject is not satisfied when every claim with its
id names one. A claim about some subject never meets a requirement that does not say which
subject it is about. -/
theorem Requirement.not_satisfied_of_only_claims_about {cs : List Claim} {r : Requirement}
    (hr : r.subject = none) (h : ∀ c ∈ cs, c.id = r.claim → c.subject ≠ none) :
    ¬ r.Satisfied cs := by
  rintro ⟨⟨c, hc, ⟨hid, hsub⟩, _⟩, _⟩
  exact h c hc hid (hsub.trans hr)

/-- A claim that neither supports `r` nor is a refutation that applies to `r` changes nothing
for `r`. -/
theorem Requirement.satisfied_cons_of_not_supports_of_not_refutes {cs : List Claim}
    {r : Requirement} {c : Claim} (hs : ¬ r.Supports c) (hr : ¬ r.Refutes c) :
    r.Satisfied (c :: cs) ↔ r.Satisfied cs := by
  simp only [Satisfied, List.mem_cons]
  constructor
  · rintro ⟨⟨d, rfl | hd, hsd⟩, hall, href⟩
    · exact absurd hsd hs
    · exact ⟨⟨d, hd, hsd⟩, fun x hx => hall x (.inr hx), fun x hx => href x (.inr hx)⟩
  · rintro ⟨⟨d, hd, hsd⟩, hall, href⟩
    exact ⟨⟨d, .inr hd, hsd⟩,
      fun x hx hsx => hx.elim (fun e => absurd (e ▸ hsx) hs) fun hx => hall x hx hsx,
      fun x hx hrx => hx.elim (fun e => absurd (e ▸ hrx) hr) fun hx => href x hx hrx⟩

/-- A claim that `r` does not read changes nothing for `r`, whatever its status. -/
theorem Requirement.satisfied_cons_of_not_reads {cs : List Claim} {r : Requirement} {c : Claim}
    (h : ¬ r.Reads c) : r.Satisfied (c :: cs) ↔ r.Satisfied cs :=
  satisfied_cons_of_not_supports_of_not_refutes (fun hs => h hs.1) fun hr => h hr.1

/-- The limit of a refutation: a claim about another subject than the one of `r`, refuted or
not, changes nothing for `r`. A refuted claim fails the requirements with its id and its own
subject (`Requirement.not_satisfied_of_refuted`) and no other: there is no claim about every
subject. -/
theorem Requirement.satisfied_cons_of_subject_ne {cs : List Claim} {r : Requirement} {c : Claim}
    (h : c.subject ≠ r.subject) : r.Satisfied (c :: cs) ↔ r.Satisfied cs :=
  satisfied_cons_of_not_reads fun hr => h hr.2

/-! ### Ranges -/

/-- Security: evidence is not reused beyond its range. A requirement over the range `D` is not
satisfied when the test `D.sub E` fails for every claim that it reads and that states a range
`E`, whatever those claims and the claims that state no range say. -/
theorem Requirement.not_satisfied_of_no_claim_over {cs : List Claim} {r : Requirement}
    {D : Domain} (hr : r.domain = some D)
    (h : ∀ c ∈ cs, r.Reads c → ∀ E, c.domain = some E → D.sub E = false) :
    ¬ r.Satisfied cs := by
  rintro ⟨⟨c, hc, hid, hcov⟩, _⟩
  cases hd : c.domain with
  | none => simp [covers, hr, hd] at hcov
  | some E => simp [covers, hr, hd, h c hc hid E hd] at hcov

/-- Security: a missing statement is not read as the strongest one. A requirement over a range
is not satisfied when every claim that it reads states no range. -/
theorem Requirement.not_satisfied_of_claims_without_domain {cs : List Claim} {r : Requirement}
    {D : Domain} (hr : r.domain = some D) (h : ∀ c ∈ cs, r.Reads c → c.domain = none) :
    ¬ r.Satisfied cs :=
  not_satisfied_of_no_claim_over hr fun c hc hid E hE => by
    rw [h c hc hid] at hE
    cases hE

/-- Security: a requirement that asks for no range is not satisfied when every claim that it
reads states one. A claim over some range never meets a requirement that does not say over
which range it asks. -/
theorem Requirement.not_satisfied_of_only_claims_over {cs : List Claim} {r : Requirement}
    (hr : r.domain = none) (h : ∀ c ∈ cs, r.Reads c → c.domain ≠ none) :
    ¬ r.Satisfied cs := by
  rintro ⟨⟨c, hc, hid, hcov⟩, _⟩
  cases hd : c.domain with
  | none => exact h c hc hid hd
  | some E => simp [covers, hr, hd] at hcov

/-- What a satisfied requirement over a range means: some claim of `cs` with its id and its
subject reaches the required status over a range that contains every point of the asked
range. -/
theorem Requirement.Satisfied.exists_covering {cs : List Claim} {r : Requirement} {D : Domain}
    (h : r.Satisfied cs) (hr : r.domain = some D) :
    ∃ c ∈ cs, r.Reads c ∧ r.required ≤ c.status ∧
      ∃ E, c.domain = some E ∧ ∀ x, D.Holds x → E.Holds x := by
  obtain ⟨⟨c, hc, hid, hcov⟩, hall, _⟩ := h
  cases hd : c.domain with
  | none => simp [covers, hr, hd] at hcov
  | some E =>
    have hsub : D.sub E = true := by simpa [covers, hr, hd] using hcov
    exact ⟨c, hc, hid, (hall c hc ⟨hid, hcov⟩).1, E, hd, Domain.sub_sound hsub⟩

/-- Narrowing the asked range. A requirement satisfied over `D` is satisfied over a range `D'`
inside `D` when every claim that supports it over `D'` reaches the required status and
carries no assumption. The hypothesis is needed (`Requirement.narrowing_can_fail`): narrowing
never removes a supporting claim and never makes a refutation apply, but it can make a weaker
claim over a smaller range, or one that carries an assumption, a supporting claim, and every
supporting claim must reach the required status and carry nothing. -/
theorem Requirement.Satisfied.narrow {cs : List Claim} {r : Requirement} {D D' : Domain}
    (h : r.Satisfied cs) (hr : r.domain = some D) (hsub : D'.sub D = true)
    (hnew : ∀ c ∈ cs, ({ r with domain := some D' } : Requirement).Supports c →
      r.required ≤ c.status ∧ c.carried = []) :
    ({ r with domain := some D' } : Requirement).Satisfied cs := by
  obtain ⟨⟨c, hc, hid, hcov⟩, _, href⟩ := h
  refine ⟨⟨c, hc, hid, ?_⟩, hnew, fun d hd hrf => href d hd ⟨hrf.1, hrf.2.1, ?_⟩⟩
  · cases hd : c.domain with
    | none => simp [covers, hr, hd] at hcov
    | some E =>
      have hDE : D.sub E = true := by simpa [covers, hr, hd] using hcov
      simp [covers, hd, Domain.sub_trans hsub hDE]
  · have hel := hrf.2.2
    cases hdd : d.domain with
    | none => simp [elsewhere, hr, hdd]
    | some E =>
      cases hdis : D.disjoint E with
      | false => simp [elsewhere, hr, hdd, hdis]
      | true => simp [elsewhere, hdd, Domain.disjoint_of_sub hsub hdis] at hel

/-- Narrowing the asked range can turn "satisfied" into "not satisfied": with a proof over
`[0, 10]` and a test over `[2, 5]`, a requirement for `proven` over `[0, 10]` is satisfied (the
test does not cover it, so only the proof supports), and the requirement over `[2, 5]` is not
(both support, and the test does not reach `proven`). -/
theorem Requirement.narrowing_can_fail :
    (Requirement.mk "x" .proven none (some ⟨[("v", ⟨0, 10⟩)]⟩)).Satisfied
        [⟨"x", .proven, "", "", [], [], none, some ⟨[("v", ⟨0, 10⟩)]⟩⟩,
         ⟨"x", .tested, "", "", [], [], none, some ⟨[("v", ⟨2, 5⟩)]⟩⟩] ∧
      ¬ (Requirement.mk "x" .proven none (some ⟨[("v", ⟨2, 5⟩)]⟩)).Satisfied
        [⟨"x", .proven, "", "", [], [], none, some ⟨[("v", ⟨0, 10⟩)]⟩⟩,
         ⟨"x", .tested, "", "", [], [], none, some ⟨[("v", ⟨2, 5⟩)]⟩⟩] := by
  decide

/-- The control of `Requirement.not_satisfied_of_refuted`: a claim whose range is provably
elsewhere than a non-empty asked range (`D.disjoint E = true`), refuted or not, changes
nothing for the requirement. (For an empty asked range the test `Domain.sub` can place it
inside a range that `Domain.disjoint` places elsewhere; such a claim is then a supporting
claim, and a refuted one fails the requirement.) -/
theorem Requirement.satisfied_cons_of_disjoint {cs : List Claim} {r : Requirement} {c : Claim}
    {D E : Domain} (hr : r.domain = some D) (hc : c.domain = some E)
    (hd : D.disjoint E = true) (hne : ∃ x, D.Holds x) :
    r.Satisfied (c :: cs) ↔ r.Satisfied cs :=
  satisfied_cons_of_not_supports_of_not_refutes
    (fun hs => by
      have hsub : D.sub E = true := by simpa [covers, hr, hc] using hs.2
      obtain ⟨x, hx⟩ := hne
      exact Domain.disjoint_sound hd ⟨x, hx, Domain.sub_sound hsub x hx⟩)
    (fun hrf => by simpa [elsewhere, hr, hc, hd] using hrf.2.2)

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
allowed: a claim that carries one fails the requirements on its id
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

/-- `c` and `c'` have the same id, subject and range: every requirement looks at both in the
same way (`SameKey.supports_iff`, `SameKey.refutes_iff`). -/
def SameKey (c c' : Claim) : Prop :=
  c.id = c'.id ∧ c.subject = c'.subject ∧ c.domain = c'.domain

theorem SameKey.supports_iff {c c' : Claim} (h : SameKey c c') (r : Requirement) :
    r.Supports c ↔ r.Supports c' := by
  simp only [Requirement.Supports, Requirement.Reads, Requirement.covers, h.1, h.2.1, h.2.2]

theorem SameKey.reads_elsewhere {c c' : Claim} (h : SameKey c c') (r : Requirement) :
    (r.Reads c ↔ r.Reads c') ∧ r.elsewhere c = r.elsewhere c' := by
  simp only [Requirement.Reads, Requirement.elsewhere, h.1, h.2.1, h.2.2, and_self]

/-- `Strengthened cs cs'`: `cs'` lists the same ids, subjects and ranges in the same order as
`cs`, each with a status at least as strong and carrying (`Claim.carried`) no assumption that
the claim of `cs` did not carry. Evidence, scope and premises may change, and assumptions may
be dropped. The range is fixed like the subject, since a change of range in either direction
can turn "met" into "unmet": a wider range can make a claim that does not reach a requirement
a supporting claim of it, and a narrower one, or none, can stop the only supporting claim from
covering the asked range.

A status at least as strong is not enough: a claim that gains an assumption is not stronger. A
`tested` claim that names no assumption meets a requirement for `tested`, and the `proven`
claim that names the assumption `h` does not; an `unknown` claim meets a requirement for
`unknown`, and the `assumed` claim, which carries its own id, does not (the `#guard`s at the
end of this file). -/
inductive Strengthened : List Claim → List Claim → Prop
  | nil : Strengthened [] []
  | cons {c c' : Claim} {cs cs' : List Claim} :
      c.id = c'.id → c.subject = c'.subject → c.domain = c'.domain →
      c.status ≤ c'.status → (∀ a ∈ c'.carried, a ∈ c.carried) →
      Strengthened cs cs' → Strengthened (c :: cs) (c' :: cs')

/-- Every claim of the stronger list has a claim of the weaker list with its id, subject and
range, a status at most as strong, and every assumption that it carries. -/
theorem Strengthened.exists_of_mem_right {cs cs' : List Claim} (hs : Strengthened cs cs')
    {x' : Claim} (hx' : x' ∈ cs') :
    ∃ x ∈ cs, SameKey x x' ∧ x.status ≤ x'.status ∧
      ∀ a ∈ x'.carried, a ∈ x.carried := by
  induction hs with
  | nil => exact nomatch hx'
  | cons hid hsb hdom hle hsub _ ih =>
    rcases List.mem_cons.1 hx' with rfl | hx'
    · exact ⟨_, List.mem_cons_self .., ⟨hid, hsb, hdom⟩, hle, hsub⟩
    · obtain ⟨x, hx, h⟩ := ih hx'
      exact ⟨x, List.mem_cons_of_mem _ hx, h⟩

/-- Every claim of the weaker list has a claim of the stronger list with its id, subject and
range. -/
theorem Strengthened.exists_of_mem_left {cs cs' : List Claim} (hs : Strengthened cs cs')
    {x : Claim} (hx : x ∈ cs) : ∃ x' ∈ cs', SameKey x x' := by
  induction hs with
  | nil => exact nomatch hx
  | cons hid hsb hdom _ _ _ ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, List.mem_cons_self .., hid, hsb, hdom⟩
    · obtain ⟨x', hx', h⟩ := ih hx
      exact ⟨x', List.mem_cons_of_mem _ hx', h⟩

/-- `StrengthenedPlain cs cs'`: the weakest relation, position by position and for claims with
the same id, subject and range, under which the plain `check` is monotone. `cs'` lists the
same ids, subjects and ranges in the same order as `cs`; each claim of `cs` that carries no
assumption is replaced by one that carries none and has a status at least as strong; and a
claim is replaced by a refuted one only if it was refuted. A supporting claim that carries an
assumption fails its requirement under `check`, so nothing else is asked of what replaces a
claim that carries one: its status may be lower, down to `unknown`. It may not become
`refuted`, because a claim that carries an assumption and does not cover the asked range is
not looked at, and a refuted claim in its place can be a refutation that applies (an `example`
at the end of this file).

It is implied by `Strengthened` (`Strengthened.plain`), it is enough for `check`
(`check_mono_plain`), and for one claim among others it is necessary
(`StrengthenedPlain.of_satisfied_imp`).
It is not enough for `checkAllowing`: the `proven` claim that names `h` and the `unknown` claim
that names `g` are related by it, and the first meets "`proven`, allowing `h`" while the second
does not (an `example` at the end of this file). `checkAllowing_mono` needs `Strengthened`. -/
inductive StrengthenedPlain : List Claim → List Claim → Prop
  | nil : StrengthenedPlain [] []
  | cons {c c' : Claim} {cs cs' : List Claim} :
      c.id = c'.id → c.subject = c'.subject → c.domain = c'.domain →
      (c.carried = [] → c.status ≤ c'.status ∧ c'.carried = []) →
      (c'.status = .refuted → c.status = .refuted) →
      StrengthenedPlain cs cs' → StrengthenedPlain (c :: cs) (c' :: cs')

/-- `Strengthened` implies the relation that the plain check needs. -/
theorem Strengthened.plain {cs cs' : List Claim} (hs : Strengthened cs cs') :
    StrengthenedPlain cs cs' := by
  induction hs with
  | nil => exact .nil
  | cons hid hsb hdom hle hsub _ ih =>
    refine .cons hid hsb hdom
      (fun hnil => ⟨hle, List.eq_nil_iff_forall_not_mem.2 fun a ha => ?_⟩)
      (fun hr => Status.le_antisymm (hr ▸ hle) (Status.refuted_le _)) ih
    have := hsub a ha
    rw [hnil] at this
    cases this

theorem StrengthenedPlain.exists_of_mem_right {cs cs' : List Claim}
    (hs : StrengthenedPlain cs cs') {x' : Claim} (hx' : x' ∈ cs') :
    ∃ x ∈ cs, SameKey x x' ∧
      (x.carried = [] → x.status ≤ x'.status ∧ x'.carried = []) ∧
      (x'.status = .refuted → x.status = .refuted) := by
  induction hs with
  | nil => exact nomatch hx'
  | cons hid hsb hdom h hr _ ih =>
    rcases List.mem_cons.1 hx' with rfl | hx'
    · exact ⟨_, List.mem_cons_self .., ⟨hid, hsb, hdom⟩, h, hr⟩
    · obtain ⟨x, hx, h⟩ := ih hx'
      exact ⟨x, List.mem_cons_of_mem _ hx, h⟩

theorem StrengthenedPlain.exists_of_mem_left {cs cs' : List Claim}
    (hs : StrengthenedPlain cs cs') {x : Claim} (hx : x ∈ cs) : ∃ x' ∈ cs', SameKey x x' := by
  induction hs with
  | nil => exact nomatch hx
  | cons hid hsb hdom _ _ _ ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, List.mem_cons_self .., hid, hsb, hdom⟩
    · obtain ⟨x', hx', h⟩ := ih hx
      exact ⟨x', List.mem_cons_of_mem _ hx', h⟩

/-- A requirement satisfied under the plain check stays satisfied under `StrengthenedPlain`. -/
theorem Requirement.Satisfied.mono_plain {cs cs' : List Claim} {r : Requirement}
    (hs : StrengthenedPlain cs cs') (h : r.Satisfied cs) : r.Satisfied cs' := by
  obtain ⟨⟨d, hd, hds⟩, hall, href⟩ := h
  obtain ⟨d', hd', hk⟩ := hs.exists_of_mem_left hd
  refine ⟨⟨d', hd', (hk.supports_iff r).1 hds⟩, fun x' hx' hs' => ?_, fun x' hx' hr' => ?_⟩
  · obtain ⟨x, hx, hk, hx', _⟩ := hs.exists_of_mem_right hx'
    obtain ⟨hreq, hnil⟩ := hall x hx ((hk.supports_iff r).2 hs')
    exact ⟨Status.le_trans hreq (hx' hnil).1, (hx' hnil).2⟩
  · obtain ⟨x, hx, hk, _, hxr⟩ := hs.exists_of_mem_right hx'
    have hle := href x hx
      ⟨(hk.reads_elsewhere r).1.2 hr'.1, hxr hr'.2.1, (hk.reads_elsewhere r).2.trans hr'.2.2⟩
    rw [hxr hr'.2.1] at hle
    rw [hr'.2.1]
    exact hle

/-- Monotonicity of the plain check under the weakest relation: `StrengthenedPlain` never turns
"met" into "unmet". -/
theorem check_mono_plain {cs cs' : List Claim} {p : Profile} (hs : StrengthenedPlain cs cs')
    (h : check cs p = .met) : check cs' p = .met :=
  check_met_iff.2 fun r hr => (check_met_iff.1 h r hr).mono_plain hs

/-- Necessity, for one claim among others: if replacing `c` by `c'`, with the same id, subject
and range, turns no satisfied requirement into an unsatisfied one, whatever the other claims
are, the two are related as `StrengthenedPlain` asks. The other claims are needed in the
hypothesis: a claim that carries an assumption satisfies no requirement alone, and replacing
it by a refuted claim still breaks a requirement that another claim satisfied (an `example` at
the end of this file). -/
theorem StrengthenedPlain.of_satisfied_imp {c c' : Claim} (hid : c.id = c'.id)
    (hsb : c.subject = c'.subject) (hdom : c.domain = c'.domain)
    (h : ∀ (cs : List Claim) (r : Requirement), r.Satisfied (c :: cs) → r.Satisfied (c' :: cs)) :
    StrengthenedPlain [c] [c'] := by
  refine .cons hid hsb hdom (fun hnil => ?_) (fun hr' => ?_) .nil
  · have hsup : (Requirement.mk c.id c.status c.subject c.domain).Supports c :=
      ⟨⟨rfl, rfl⟩, by
        cases hd : c.domain <;> simp [Requirement.covers, hd, Domain.sub_refl]⟩
    have hsat : (Requirement.mk c.id c.status c.subject c.domain).Satisfied [c] :=
      ⟨⟨c, List.mem_singleton.2 rfl, hsup⟩,
        fun d hd _ => by rw [List.mem_singleton.1 hd]; exact ⟨Status.le_refl _, hnil⟩,
        fun d hd _ => by rw [List.mem_singleton.1 hd]; exact Status.le_refl _⟩
    exact (h [] _ hsat).2.1 c' (List.mem_singleton.2 rfl)
      ((SameKey.supports_iff ⟨hid, hsb, hdom⟩ _).1 hsup)
  · -- A requirement that `c` does not support and that a refuted `c'` applies to: it asks for
    -- every input when `c` states no range, and for no range when `c` states one.
    refine Classical.byContradiction fun hne => ?_
    let D : Option Domain := if c.domain = none then some ⟨[]⟩ else none
    let r : Requirement := ⟨c.id, .proven, c.subject, D⟩
    let d : Claim := ⟨c.id, .proven, "", "", [], [], c.subject, D⟩
    have hcov : r.covers c = false ∧ r.elsewhere c = false := by
      cases hd : c.domain <;> simp [r, D, Requirement.covers, Requirement.elsewhere, hd]
    have hds : r.Supports d :=
      ⟨⟨rfl, rfl⟩, by
        cases hd : c.domain <;> simp [r, d, D, Requirement.covers, hd, Domain.sub_refl]⟩
    have hdr : ¬ r.Refutes d := fun hr => by
      have : Status.proven = .refuted := hr.2.1
      cases this
    have hcs : ¬ r.Supports c := fun hs => by
      have := hs.2
      rw [hcov.1] at this
      cases this
    have hcr : ¬ r.Refutes c := fun hr => hne hr.2.1
    have hsat : r.Satisfied (c :: [d]) :=
      (Requirement.satisfied_cons_of_not_supports_of_not_refutes hcs hcr).2
        ⟨⟨d, List.mem_singleton.2 rfl, hds⟩,
          fun x hx _ => by rw [List.mem_singleton.1 hx]; exact ⟨Status.le_refl _, rfl⟩,
          fun x hx hrx => by rw [List.mem_singleton.1 hx] at hrx; exact absurd hrx hdr⟩
    have hk : SameKey c c' := ⟨hid, hsb, hdom⟩
    have hle := (h [d] r hsat).2.2 c' (List.mem_cons_self ..)
      ⟨(hk.reads_elsewhere r).1.1 ⟨rfl, rfl⟩, hr', (hk.reads_elsewhere r).2 ▸ hcov.2⟩
    rw [hr'] at hle
    exact absurd (show Status.proven ≤ Status.refuted from hle) (by decide)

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
subject `r.subject` as the inventory `inv` says. The count is of every claim that `r` reads,
whatever its range: the supporting claims and the refutations that apply are among them, so a
removed record of either kind changes the count. -/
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
  have hmem : ∀ d ∈ cs, r.Reads d → d ∈ cs' := fun d hd hdid => by
    have hd' : d ∈ cs.filter r.reads := List.mem_filter.2 ⟨hd, (r.reads_iff d).2 hdid⟩
    rw [← hf] at hd'
    exact (List.mem_filter.1 hd').1
  obtain ⟨⟨c, hc, hs⟩, hall, href⟩ := h.2
  exact ⟨hinv, ⟨c, hsub.subset hc, hs⟩, fun d hd hds => hall d (hmem d hd hds.1) hds,
    fun d hd hdr => href d (hmem d hd hdr.1) hdr⟩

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
    ¬ (Requirement.mk x .proven none none).Satisfied
        [⟨x, .refuted, e, s, [], [], none, none⟩,
         ⟨x, .proven, e, s, [], [], none, none⟩] ∧
      (Requirement.mk x .proven none none).Satisfied
        [⟨x, .proven, e, s, [], [], none, none⟩] :=
  ⟨Requirement.not_satisfied_of_refuted (List.mem_cons_self ..) ⟨rfl, rfl⟩ rfl rfl nofun,
    ⟨_, List.mem_cons_self .., ⟨rfl, rfl⟩, rfl⟩,
    fun c hc _ => by rw [List.mem_singleton.1 hc]; exact ⟨Status.le_refl _, rfl⟩,
    fun c hc _ => by rw [List.mem_singleton.1 hc]; exact Status.le_refl _⟩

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
no subject and no range, and evidence about a subject or over a range is not reused
implicitly: the support of a claim about a subject or over a range is at most `unknown`
(`Claim.support_status_le_unknown`, `Claim.support_status_le_unknown_of_domain`), and `refuted`
when the claim is refuted, so that it is never stronger than the claim
(`Claim.support_status_le`). This is the one place where a claim becomes a support. -/
def Claim.support (c : Claim) : Support where
  status := if c.subject.isNone && c.domain.isNone then c.status else c.status.meet .unknown
  evidence := c.evidence
  scope := c.scope
  assumptions := c.carried

/-- Compatibility: the support of a claim that names no subject and states no range has the
status of the claim, as before claims could name a subject or state a range. -/
theorem Claim.support_of_no_subject {c : Claim} (h : c.subject = none) (hd : c.domain = none) :
    c.support = { status := c.status, evidence := c.evidence, scope := c.scope,
                  assumptions := c.carried } := by
  simp [Claim.support, h, hd]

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
  simp only [Claim.support, hn, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  exact Status.meet_le_right _ _

/-- Security: evidence over a range is not reused implicitly. The support of a claim that
states a range is at most `unknown`. -/
theorem Claim.support_status_le_unknown_of_domain {c : Claim} (h : c.domain ≠ none) :
    c.support.status ≤ .unknown := by
  have hn : c.domain.isNone = false := by cases hs : c.domain <;> simp_all
  simp only [Claim.support, hn, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  exact Status.meet_le_right _ _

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

/-- Compatibility: a claim that names no subject and states no range is a conclusion with one
support of the claim's status, as before claims could name a subject or state a range. -/
theorem Conclusion.ofClaim_of_no_subject {c : Claim} (h : c.subject = none)
    (hd : c.domain = none) :
    Conclusion.ofClaim c =
      ⟨c.id, [⟨c.status, c.evidence, c.scope, c.carried⟩]⟩ := by
  rw [Conclusion.ofClaim, Claim.support_of_no_subject h hd]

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

/-- For premises with one support each (claims) that name no subject and state no range,
derivation is `combineStatus` and `combineAssumptions`: the support model extends the claim
model. (The support of a claim about a subject or over a range is lowered, `Claim.support`,
so the hypotheses are needed.) -/
theorem deriveSupports_ofClaim {e sc : String} {ps : List Claim} (hne : ps ≠ [])
    (hs : ∀ p ∈ ps, p.subject = none) (hds : ∀ p ∈ ps, p.domain = none) :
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
        (hds p (List.mem_cons_self ..))
      simp only [List.map_cons, List.foldr_cons, meetAll, hp] at ih ⊢
      rw [ih (fun q hq => hs q (List.mem_cons_of_mem _ hq))
        fun q hq => hds q (List.mem_cons_of_mem _ hq)]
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
of every supporting claim (`Requirement.Supports`: the id, the subject and a covering range),
the level of the requirement and that each carried assumption is in a list `allowed` that the
requirement states, and of every refutation that applies, what `Requirement.Satisfied` asks.
It reads the status of the claim itself. For claims that name no subject and state no range
it is `SupportRequirement.Meets` applied to every supporting claim, read as a support
(`Requirement.satisfiedAllowing_iff_meets_support`); it is not defined through
`Claim.support`, which lowers a claim about a subject or over a range to at most `unknown`.
With `allowed = []` it is `Requirement.Satisfied`, and `checkAllowing` is `check`.

What is proven, by theorem:

* with nothing allowed it is the plain check, for one requirement
  (`Requirement.satisfied_iff_satisfiedAllowing_nil`) and for a profile, where the requirements
  reported are those that `check` reports (`checkAllowing_nil`,
  `check_met_iff_checkAllowing_nil`); what the plain check accepts is accepted under every
  allowed list (`Requirement.Satisfied.satisfiedAllowing`);
* allowing assumptions never lowers the level: it is never more permissive than the level alone
  (`Requirement.SatisfiedAllowing.satisfiedLevel`). It can be more permissive than the plain
  check, which is its purpose, and it is the same when no claim with the id carries an
  assumption (`Requirement.satisfiedAllowing_iff_satisfied`), or when the required status is
  `proven` or `tested` and no claim with the id names an assumption
  (`Requirement.satisfiedAllowing_iff_satisfied_of_floor`);
* security, no unconditional acceptance: a claim with the id that carries an assumption outside
  `allowed` fails the requirement, whatever its status
  (`Requirement.not_satisfiedAllowing_of_not_allowed`);
* allowing more assumptions never turns "satisfied" into "not satisfied"
  (`Requirement.SatisfiedAllowing.mono_allowed`);
* a refuted claim with the id still fails the requirement
  (`Requirement.not_satisfiedAllowing_of_refuted`), wherever it stands
  (`Requirement.satisfiedAllowing_perm`, `checkAllowing_perm`);
* allowing the name of an `assumed` claim does not lower the status that is required: for
  `proven` or `tested`, an `assumed` claim with the id fails for every `allowed`
  (`Requirement.not_satisfiedAllowing_of_assumed`);
* the check is sound and complete: `checkAllowing_eq_nil_iff`, `mem_checkAllowing`;
* strengthening evidence (`Strengthened`) never turns "met" into "unmet", for every allowed
  list: `Requirement.SatisfiedAllowing.mono`, `checkAllowing_mono`;
* the reasons of refusal (`Requirement.refusals`) are empty exactly when the requirement is met
  (`Requirement.refusals_eq_nil_iff`), and they are the same, up to their order, for any
  reordering of the claims (`Requirement.refusals_perm`).

What this section does not contain: a conclusion that rests on a tested claim and on an assumed
claim together has, by `combineStatus`, the status `unknown`, and no `allowed` list makes it
reach `tested`; the derivation that reads such a chain as `tested` under the name of the
assumption is `deriveUnder` (the section "Derivation under named assumptions" below). Whether
an allowed assumption holds is outside the model.
-/

/-- `r` is satisfied by `cs` under the allowed assumptions `allowed`: some claim of `cs`
supports `r`, every supporting claim of `cs` is at least as strong as `r.required` and carries
(`Claim.carried`) no assumption outside `allowed`, and every refutation of `cs` that applies to
`r` is at least as strong as `r.required`. It is `Requirement.Satisfied` with "carries no
assumption outside `allowed`" in place of "carries no assumption", and it reads the status of
the claim itself, whatever its subject and its range. -/
def Requirement.SatisfiedAllowing (allowed : List String) (cs : List Claim) (r : Requirement) :
    Prop :=
  (∃ c ∈ cs, r.Supports c) ∧
    (∀ c ∈ cs, r.Supports c → r.required ≤ c.status ∧ ∀ a ∈ c.carried, a ∈ allowed) ∧
    ∀ c ∈ cs, r.Refutes c → r.required ≤ c.status

/-- `Requirement.SatisfiedAllowing` in terms of statuses and carried assumptions. -/
theorem Requirement.satisfiedAllowing_iff {allowed : List String} {cs : List Claim}
    {r : Requirement} :
    r.SatisfiedAllowing allowed cs ↔ (∃ c ∈ cs, r.Supports c) ∧
      (∀ c ∈ cs, r.Supports c → r.required ≤ c.status ∧ ∀ a ∈ c.carried, a ∈ allowed) ∧
      ∀ c ∈ cs, r.Refutes c → r.required ≤ c.status :=
  Iff.rfl

/-- The relation to the requirements on supports: when every supporting claim names no subject
and states no range, `Requirement.SatisfiedAllowing` asks `SupportRequirement.Meets` of every
supporting claim read as a support (`Claim.support`). The hypothesis is needed: the support of
a claim about a subject or over a range is at most `unknown` (`Claim.support_status_le_unknown`,
`Claim.support_status_le_unknown_of_domain`), so through `Claim.support` such a claim would
meet no requirement above `unknown` (a `#guard` at the end of this file). -/
theorem Requirement.satisfiedAllowing_iff_meets_support {allowed : List String}
    {cs : List Claim} {r : Requirement}
    (hplain : ∀ c ∈ cs, r.Supports c → c.subject = none ∧ c.domain = none) :
    r.SatisfiedAllowing allowed cs ↔ (∃ c ∈ cs, r.Supports c) ∧
      (∀ c ∈ cs, r.Supports c →
        SupportRequirement.Meets ⟨r.claim, r.required, allowed⟩ c.support) ∧
      ∀ c ∈ cs, r.Refutes c → r.required ≤ c.status :=
  and_congr_right fun _ => and_congr_left fun _ => forall_congr' fun c => forall_congr' fun hc =>
    forall_congr' fun hs => by
      rw [Claim.support_of_no_subject (hplain c hc hs).1 (hplain c hc hs).2]
      exact Iff.rfl

/-- The computable form of `Requirement.SatisfiedAllowing`. -/
def Requirement.holdsAllowing (allowed : List String) (cs : List Claim) (r : Requirement) : Bool :=
  cs.any r.supports && cs.all fun c =>
    (!r.supports c || (r.required.ble c.status && c.carried.all (· ∈ allowed))) &&
      (!r.refutes c || r.required.ble c.status)

theorem Requirement.holdsAllowing_iff (allowed : List String) (cs : List Claim) (r : Requirement) :
    r.holdsAllowing allowed cs = true ↔ r.SatisfiedAllowing allowed cs := by
  have hall : ∀ c : Claim, c.carried.all (· ∈ allowed) = true ↔ ∀ a ∈ c.carried, a ∈ allowed :=
    fun c => by simp
  simp only [holdsAllowing, SatisfiedAllowing, Bool.and_eq_true, List.any_eq_true]
  rw [List.all_eq_true]
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', hall]
  constructor
  · rintro ⟨⟨c, hc, hs⟩, h2⟩
    refine ⟨⟨c, hc, (r.supports_iff c).1 hs⟩, fun c hc hs => ?_, fun c hc hr => ?_⟩
    · exact (h2 c hc).1.resolve_left fun hne => by
        rw [(r.supports_iff c).2 hs] at hne
        cases hne
    · exact (h2 c hc).2.resolve_left fun hne => by
        rw [(r.refutes_iff c).2 hr] at hne
        cases hne
  · rintro ⟨⟨c, hc, hs⟩, h2, h3⟩
    refine ⟨⟨c, hc, (r.supports_iff c).2 hs⟩, fun c hc => ⟨?_, ?_⟩⟩
    · by_cases hs : r.supports c = true
      · exact .inr (h2 c hc ((r.supports_iff c).1 hs))
      · exact .inl (by simpa using hs)
    · by_cases hr : r.refutes c = true
      · exact .inr (h3 c hc ((r.refutes_iff c).1 hr))
      · exact .inl (by simpa using hr)

instance (allowed : List String) (cs : List Claim) (r : Requirement) :
    Decidable (r.SatisfiedAllowing allowed cs) :=
  decidable_of_iff _ (r.holdsAllowing_iff allowed cs)

/-- Allowing assumptions never lowers the level: a requirement satisfied under any `allowed`
list reaches its level (`Requirement.SatisfiedLevel`). It need not be satisfied in the sense of
`Requirement.Satisfied`, which allows nothing: a `proven` claim that names `h` meets the
requirement that allows `h`, and not the plain one (a `#guard` at the end of this file). -/
theorem Requirement.SatisfiedAllowing.satisfiedLevel {allowed : List String} {cs : List Claim}
    {r : Requirement} (h : r.SatisfiedAllowing allowed cs) : r.SatisfiedLevel cs :=
  ⟨h.1, fun c hc hs => (h.2.1 c hc hs).1, h.2.2⟩

/-- The plain check is the check with nothing allowed, for a requirement with any subject and
any range. -/
theorem Requirement.satisfied_iff_satisfiedAllowing_nil {cs : List Claim} {r : Requirement} :
    r.Satisfied cs ↔ r.SatisfiedAllowing [] cs :=
  and_congr_right fun _ => and_congr_left fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => and_congr_right fun _ => List.eq_nil_iff_forall_not_mem.trans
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
  ⟨h.1, fun c hc hs => ⟨(h.2.1 c hc hs).1, fun a ha => hsub ((h.2.1 c hc hs).2 a ha)⟩, h.2.2⟩

/-- What the plain check accepts is accepted under every allowed list. -/
theorem Requirement.Satisfied.satisfiedAllowing {allowed : List String} {cs : List Claim}
    {r : Requirement} (h : r.Satisfied cs) : r.SatisfiedAllowing allowed cs :=
  (satisfied_iff_satisfiedAllowing_nil.1 h).mono_allowed (List.nil_subset _)

/-- Compatibility: when no claim of `cs` with the id `r.claim` carries an assumption, the
allowed list changes nothing: the requirement is satisfied under it exactly when the plain check
satisfies it (and, by `Requirement.satisfied_iff_satisfiedLevel`, when its level is reached). -/
theorem Requirement.satisfiedAllowing_iff_satisfied {allowed : List String} {cs : List Claim}
    {r : Requirement} (hno : ∀ c ∈ cs, c.id = r.claim → c.carried = []) :
    r.SatisfiedAllowing allowed cs ↔ r.Satisfied cs :=
  ⟨fun h => (satisfied_iff_satisfiedLevel hno).2 h.satisfiedLevel, Satisfied.satisfiedAllowing⟩

/-- A claim that is not `assumed` carries exactly its named assumptions. -/
theorem Claim.carried_of_ne_assumed {c : Claim} (h : c.status ≠ .assumed) :
    c.carried = c.assumptions := by
  simp [Claim.carried, h]

/-- Compatibility for a required status of `proven` or `tested`: when no claim of `cs` with the
id `r.claim` names an assumption (`Claim.assumptions`), the allowed list changes nothing: the
requirement is satisfied under it exactly when the plain check satisfies it (and, by
`Requirement.satisfied_iff_satisfiedLevel_of_floor`, when its level is reached). A claim with
the id may be `assumed`, and so carry its own id: it fails every reading, since `assumed` is
below neither `proven` nor `tested`. -/
theorem Requirement.satisfiedAllowing_iff_satisfied_of_floor {allowed : List String}
    {cs : List Claim} {r : Requirement} (hreq : r.required = .proven ∨ r.required = .tested)
    (hno : ∀ c ∈ cs, c.id = r.claim → c.assumptions = []) :
    r.SatisfiedAllowing allowed cs ↔ r.Satisfied cs :=
  ⟨fun h => (satisfied_iff_satisfiedLevel_of_floor hreq hno).2 h.satisfiedLevel,
    Satisfied.satisfiedAllowing⟩

/-- Security, no unconditional acceptance: a supporting claim of a requirement that carries an
assumption outside `allowed` fails the requirement, whatever its status and whatever the other
claims say. -/
theorem Requirement.not_satisfiedAllowing_of_not_allowed {allowed : List String}
    {cs : List Claim} {r : Requirement} {c : Claim} {a : String} (hc : c ∈ cs)
    (hs : r.Supports c) (ha : a ∈ c.carried) (hna : a ∉ allowed) :
    ¬ r.SatisfiedAllowing allowed cs :=
  fun h => hna ((h.2.1 c hc hs).2 a ha)

/-- Security: a refuted claim that a requirement reads and whose range is not provably
elsewhere fails it under every `allowed` list (a requirement for `refuted` is excepted, as in
`Requirement.not_satisfied_of_refuted`). -/
theorem Requirement.not_satisfiedAllowing_of_refuted {allowed : List String} {cs : List Claim}
    {r : Requirement} {c : Claim} (hc : c ∈ cs) (hid : r.Reads c)
    (hr : c.status = .refuted) (hel : r.elsewhere c = false) (hreq : r.required ≠ .refuted) :
    ¬ r.SatisfiedAllowing allowed cs := fun h => by
  have hle : r.required ≤ c.status := h.2.2 c hc ⟨hid, hr, hel⟩
  rw [hr] at hle
  exact hreq (Status.le_antisymm hle (Status.refuted_le _))

/-- Monotonicity under an allowed list: strengthening the evidence (`Strengthened`) never turns
"satisfied" into "not satisfied", whatever is allowed. This is why a stronger claim carries no
assumption that the weaker did not: for the list that allows exactly what the weaker claim
carries, nothing less would do. -/
theorem Requirement.SatisfiedAllowing.mono {allowed : List String} {cs cs' : List Claim}
    {r : Requirement} (hs : Strengthened cs cs') (h : r.SatisfiedAllowing allowed cs) :
    r.SatisfiedAllowing allowed cs' := by
  obtain ⟨⟨d, hd, hds⟩, hall, href⟩ := h
  obtain ⟨d', hd', hk⟩ := hs.exists_of_mem_left hd
  refine ⟨⟨d', hd', (hk.supports_iff r).1 hds⟩, fun x' hx' hs' => ?_, fun x' hx' hr' => ?_⟩
  · obtain ⟨x, hx, hk, hle, hsub⟩ := hs.exists_of_mem_right hx'
    obtain ⟨hreq, hal⟩ := hall x hx ((hk.supports_iff r).2 hs')
    exact ⟨Status.le_trans hreq hle, fun a ha => hal a (hsub a ha)⟩
  · obtain ⟨x, hx, hk, hle, _⟩ := hs.exists_of_mem_right hx'
    have hxr : x.status = .refuted := by
      rw [hr'.2.1] at hle
      exact Status.le_antisymm hle (Status.refuted_le _)
    exact Status.le_trans (href x hx
      ⟨(hk.reads_elsewhere r).1.2 hr'.1, hxr, (hk.reads_elsewhere r).2.trans hr'.2.2⟩) hle

/-- A requirement is satisfied under `allowed` by a list of claims exactly when it is satisfied
under `allowed` by any reordering of it. -/
theorem Requirement.satisfiedAllowing_perm {allowed : List String} {cs cs' : List Claim}
    {r : Requirement} (hp : cs.Perm cs') :
    r.SatisfiedAllowing allowed cs ↔ r.SatisfiedAllowing allowed cs' := by
  simp only [SatisfiedAllowing, hp.mem_iff]

/-- The status that is required is not lowered by allowing a name: when `r.required` is `proven`
or `tested`, an `assumed` supporting claim fails the requirement for every `allowed` list, the
one that names the claim included. -/
theorem Requirement.not_satisfiedAllowing_of_assumed {allowed : List String} {cs : List Claim}
    {r : Requirement} {c : Claim} (hreq : r.required = .proven ∨ r.required = .tested)
    (hc : c ∈ cs) (hsup : r.Supports c) (hs : c.status = .assumed) :
    ¬ r.SatisfiedAllowing allowed cs := fun h => by
  have hle : r.required ≤ c.status := (h.2.1 c hc hsup).1
  rw [hs] at hle
  rcases hreq with hr | hr <;> rw [hr] at hle <;> exact absurd hle (by decide)

/-- A requirement with the assumptions that it allows: the claim `claim` must reach the status
`required` and carry no assumption outside `allowed`. Without an `allowed` list, none is
allowed. -/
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
`r.claim` and the subject `r.subject` as the inventory `inv` says, whatever their ranges. -/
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
  have hmem : ∀ d ∈ cs, r.Reads d → d ∈ cs' := fun d hd hdid => by
    have hd' : d ∈ cs.filter r.reads := List.mem_filter.2 ⟨hd, (r.reads_iff d).2 hdid⟩
    rw [← hf] at hd'
    exact (List.mem_filter.1 hd').1
  obtain ⟨⟨c, hc, hs⟩, hall, href⟩ := h.2
  exact ⟨hinv, ⟨c, hsub.subset hc, hs⟩, fun d hd hds => hall d (hmem d hd hds.1) hds,
    fun d hd hdr => href d (hmem d hd hdr.1) hdr⟩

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

/-- Why a requirement is not met: no claim has its id and its subject (`noClaim`); claims have
them, and none over a range that covers the asked one (`noCover`); a supporting claim, or a
refutation that applies, is below the level (`level`, with the status of that claim); or a
supporting claim carries assumptions that are not allowed (`assumptions`, with those
assumptions). The last two are independent: one claim can give both. -/
inductive Refusal where
  | noClaim
  | noCover
  | level (actual : Status)
  | assumptions (notAllowed : List String)
  deriving DecidableEq, Repr

/-- The reasons that the claim `c` gives against `r` under `allowed`: for a supporting claim,
`level` when its status is below `r.required` and `assumptions` when it carries assumptions
outside `allowed`; for a refutation that applies and does not support, `level`; none for a
claim that `r` does not look at. -/
def Requirement.claimRefusals (allowed : List String) (r : Requirement) (c : Claim) :
    List Refusal :=
  if r.supports c then
    (if r.required.ble c.status then [] else [.level c.status]) ++
      (if (c.carried.filter (!allowed.contains ·)).isEmpty then []
        else [.assumptions (c.carried.filter (!allowed.contains ·))])
  else if r.refutes c && !r.required.ble c.status then [.level c.status]
  else []

/-- The reasons why `cs` does not satisfy `r` under the allowed assumptions `allowed`: `noClaim`
or `noCover` when no claim supports `r`, and then the reasons of each claim
(`Requirement.claimRefusals`), in the order of `cs`. For the plain `check`, `allowed` is `[]`.
There is none exactly when the requirement is satisfied (`Requirement.refusals_eq_nil_iff`). -/
def Requirement.refusals (allowed : List String) (cs : List Claim) (r : Requirement) :
    List Refusal :=
  (if cs.any r.supports then [] else if cs.any r.reads then [.noCover] else [.noClaim]) ++
    cs.flatMap (r.claimRefusals allowed)

/-- A claim gives no reason exactly when it meets what the requirement asks of it. -/
theorem Requirement.claimRefusals_eq_nil_iff {allowed : List String} {r : Requirement}
    {c : Claim} : r.claimRefusals allowed c = [] ↔
      (r.Supports c → r.required ≤ c.status ∧ ∀ a ∈ c.carried, a ∈ allowed) ∧
        (r.Refutes c → r.required ≤ c.status) := by
  have hle : r.required ≤ c.status ↔ r.required.ble c.status = true := Iff.rfl
  have hna : c.carried.filter (!allowed.contains ·) = [] ↔ ∀ a ∈ c.carried, a ∈ allowed := by
    simp [List.filter_eq_nil_iff]
  rw [← r.supports_iff c, ← r.refutes_iff c, hle, ← hna]
  unfold claimRefusals
  cases r.supports c <;> cases r.refutes c <;> cases r.required.ble c.status <;>
    cases c.carried.filter (!allowed.contains ·) <;> simp

/-- The reasons of one claim: `level` with its status, when it supports or is a refutation that
applies and is below the level; `assumptions` with what it carries outside `allowed`, when it
supports and carries such assumptions. -/
theorem Requirement.mem_claimRefusals {allowed : List String} {r : Requirement} {c : Claim}
    {x : Refusal} : x ∈ r.claimRefusals allowed c ↔
      ((r.Supports c ∨ r.Refutes c) ∧ ¬ r.required ≤ c.status ∧ x = .level c.status) ∨
        (r.Supports c ∧ c.carried.filter (!allowed.contains ·) ≠ [] ∧
          x = .assumptions (c.carried.filter (!allowed.contains ·))) := by
  have hle : ¬ r.required ≤ c.status ↔ r.required.ble c.status = false := by
    show ¬ r.required.ble c.status = true ↔ _
    simp
  rw [← r.supports_iff c, ← r.refutes_iff c, hle]
  unfold claimRefusals
  cases r.supports c <;> cases r.refutes c <;> cases r.required.ble c.status <;>
    cases c.carried.filter (!allowed.contains ·) <;> simp

private theorem Requirement.mem_refusals_head {cs : List Claim} {r : Requirement} {x : Refusal} :
    x ∈ (if cs.any r.supports then []
      else if cs.any r.reads then [Refusal.noCover] else [Refusal.noClaim]) ↔
      (x = .noCover ∧ (∃ c ∈ cs, r.Reads c) ∧ ∀ c ∈ cs, ¬ r.Supports c) ∨
        (x = .noClaim ∧ ∀ c ∈ cs, ¬ r.Reads c) := by
  have hs : cs.any r.supports = false ↔ ∀ c ∈ cs, ¬ r.Supports c := by
    simp only [List.any_eq_false, supports_iff]
  have hr : cs.any r.reads = true ↔ ∃ c ∈ cs, r.Reads c := by
    simp only [List.any_eq_true, reads_iff]
  have hsr : (∀ c ∈ cs, ¬ r.Reads c) → ∀ c ∈ cs, ¬ r.Supports c :=
    fun h c hc hsup => h c hc hsup.1
  by_cases h1 : cs.any r.supports = true
  · have hex : ∃ c ∈ cs, r.Supports c := by
      simpa only [List.any_eq_true, supports_iff] using h1
    obtain ⟨c, hc, hsup⟩ := hex
    simp only [h1, ite_true, List.not_mem_nil, false_iff]
    rintro (⟨_, _, h⟩ | ⟨_, h⟩)
    · exact h c hc hsup
    · exact h c hc hsup.1
  · have h1' : cs.any r.supports = false := by simpa using h1
    have hns := hs.1 h1'
    by_cases h2 : cs.any r.reads = true
    · have hex := hr.1 h2
      simp only [h1', h2, ite_true, Bool.false_eq_true, ite_false, List.mem_singleton]
      constructor
      · exact fun h => .inl ⟨h, hex, hns⟩
      · rintro (⟨h, _⟩ | ⟨_, h⟩)
        · exact h
        · obtain ⟨c, hc, hrc⟩ := hex
          exact absurd hrc (h c hc)
    · have hnr : ∀ c ∈ cs, ¬ r.Reads c := fun c hc hrc => h2 (hr.2 ⟨c, hc, hrc⟩)
      have h2' : cs.any r.reads = false := by simpa using h2
      simp only [h1', h2', Bool.false_eq_true, ite_false, List.mem_singleton]
      constructor
      · exact fun h => .inr ⟨h, hnr⟩
      · rintro (⟨_, ⟨c, hc, hrc⟩, _⟩ | ⟨h, _⟩)
        · exact absurd hrc (hnr c hc)
        · exact h

/-- A requirement has no reason of refusal exactly when it is satisfied. -/
theorem Requirement.refusals_eq_nil_iff {allowed : List String} {cs : List Claim}
    {r : Requirement} : r.refusals allowed cs = [] ↔ r.SatisfiedAllowing allowed cs := by
  have hany : cs.any r.supports = true ↔ ∃ c ∈ cs, r.Supports c := by
    simp only [List.any_eq_true, supports_iff]
  simp only [refusals, List.append_eq_nil_iff, List.flatMap_eq_nil_iff, satisfiedAllowing_iff,
    claimRefusals_eq_nil_iff]
  refine and_congr ?_ ⟨fun h => ⟨fun c hc => (h c hc).1, fun c hc => (h c hc).2⟩,
    fun h c hc => ⟨h.1 c hc, h.2 c hc⟩⟩
  rw [← hany]
  cases cs.any r.supports <;> cases cs.any r.reads <;> simp

/-- The plain check has no reason of refusal exactly when the requirement is satisfied. -/
theorem Requirement.refusals_nil_eq_nil_iff {cs : List Claim} {r : Requirement} :
    r.refusals [] cs = [] ↔ r.Satisfied cs :=
  refusals_eq_nil_iff.trans satisfied_iff_satisfiedAllowing_nil.symm

/-- The reasons of refusal of a reordering of the claims are a reordering of the reasons. -/
theorem Requirement.refusals_perm {allowed : List String} {cs cs' : List Claim}
    {r : Requirement} (hp : cs.Perm cs') :
    (r.refusals allowed cs).Perm (r.refusals allowed cs') := by
  unfold refusals
  rw [hp.any_eq, hp.any_eq]
  exact (hp.flatMap_right _).append_left _

/-- `noClaim` is a reason exactly when no claim has the id and the subject. -/
theorem Requirement.noClaim_mem_refusals {allowed : List String} {cs : List Claim}
    {r : Requirement} :
    Refusal.noClaim ∈ r.refusals allowed cs ↔ ∀ c ∈ cs, ¬ r.Reads c := by
  simp only [refusals, List.mem_append, mem_refusals_head, List.mem_flatMap, mem_claimRefusals]
  constructor
  · rintro ((⟨h, _⟩ | ⟨_, h⟩) | ⟨c, _, ⟨_, _, h⟩ | ⟨_, _, h⟩⟩)
    · cases h
    · exact h
    · cases h
    · cases h
  · exact fun h => .inl (.inr ⟨trivial, h⟩)

/-- `noCover` is a reason exactly when some claim has the id and the subject, and none of them
is over a range that covers the asked one. -/
theorem Requirement.noCover_mem_refusals {allowed : List String} {cs : List Claim}
    {r : Requirement} :
    Refusal.noCover ∈ r.refusals allowed cs ↔
      (∃ c ∈ cs, r.Reads c) ∧ ∀ c ∈ cs, ¬ r.Supports c := by
  simp only [refusals, List.mem_append, mem_refusals_head, List.mem_flatMap, mem_claimRefusals]
  constructor
  · rintro ((⟨_, h⟩ | ⟨h, _⟩) | ⟨c, _, ⟨_, _, h⟩ | ⟨_, _, h⟩⟩)
    · exact h
    · cases h
    · cases h
    · cases h
  · exact fun h => .inl (.inl ⟨trivial, h⟩)

/-- `level s` is a reason exactly when a supporting claim, or a refutation that applies, has the
status `s`, and `s` is below the level required. The level is reported whether or not the
assumptions of that claim are allowed. -/
theorem Requirement.level_mem_refusals {allowed : List String} {cs : List Claim}
    {r : Requirement} {s : Status} : Refusal.level s ∈ r.refusals allowed cs ↔
      ∃ c ∈ cs, (r.Supports c ∨ r.Refutes c) ∧ c.status = s ∧ ¬ r.required ≤ s := by
  simp only [refusals, List.mem_append, mem_refusals_head, List.mem_flatMap, mem_claimRefusals]
  constructor
  · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨c, hc, ⟨hsr, hl, h⟩ | ⟨_, _, h⟩⟩)
    · cases h
    · cases h
    · cases h
      exact ⟨c, hc, hsr, rfl, hl⟩
    · cases h
  · rintro ⟨c, hc, hsr, rfl, hl⟩
    exact .inr ⟨c, hc, .inl ⟨hsr, hl, rfl⟩⟩

/-- `assumptions as` is a reason exactly when a supporting claim carries assumptions outside
`allowed`, and `as` lists them, in the order in which the claim carries them. -/
theorem Requirement.assumptions_mem_refusals {allowed : List String} {cs : List Claim}
    {r : Requirement} {as : List String} : Refusal.assumptions as ∈ r.refusals allowed cs ↔
      ∃ c ∈ cs, r.Supports c ∧
        as = c.carried.filter (!allowed.contains ·) ∧ as ≠ [] := by
  simp only [refusals, List.mem_append, mem_refusals_head, List.mem_flatMap, mem_claimRefusals]
  constructor
  · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨c, hc, ⟨_, _, h⟩ | ⟨hs, hne, h⟩⟩)
    · cases h
    · cases h
    · cases h
    · cases h
      exact ⟨c, hc, hs, rfl, hne⟩
  · rintro ⟨c, hc, hs, rfl, hne⟩
    exact .inr ⟨c, hc, .inr ⟨hs, hne, rfl⟩⟩

/-! ## Derivation under named assumptions

`derive` reads an `assumed` premise twice: it lowers the status of the conclusion by the meet
(`proven` with `assumed` is `assumed`, `tested` with `assumed` is `unknown`), and it carries the
id of the premise as a named assumption. A conclusion that rests on tested evidence and on a
named assumption is therefore `unknown`, and no requirement "`tested`, allowing that assumption"
can be met by it.

`deriveUnder` reads an `assumed` premise once: as a name. Its status is the meet of the statuses
of the premises that are not `assumed` (`combineStatusUnder`), and its assumptions are those of
`derive` (`combineAssumptions`), which already hold the id of every `assumed` premise. The
conclusion reads "this level, under these assumptions", the two halves that
`Requirement.SatisfiedAllowing` asks for separately. `derive`, `deriveFrom`, `combineStatus` and
`Claim.carried` are unchanged.

What is proven, by theorem:

* the assumptions are kept: the conclusion carries exactly what its premises carry
  (`mem_deriveUnder_carried`, `deriveUnder_carried`);
* the level is that of the evidence that is not an assumption: with at least one premise, the
  status is the strongest status that no premise other than an `assumed` one is below
  (`combineStatusUnder_le`, `le_combineStatusUnder`, `le_combineStatusUnder_iff`); for no
  premise it is `unknown`, and for premises that are all `assumed` it is `proven`, under their
  names; a refuted premise gives `refuted`
  (`combineStatusUnder_refuted`), an `unknown` premise gives at most `unknown`
  (`combineStatusUnder_le_unknown`), and the status is never `assumed`
  (`combineStatusUnder_ne_assumed`);
* security, an assumption that is not allowed is never an unconditional guarantee: when a
  premise carries an assumption, the conclusion meets no requirement under the plain `check`
  (`Requirement.not_satisfied_deriveUnder`), and when a premise carries an assumption outside
  the allowed list, it meets none under that list
  (`Requirement.not_satisfiedAllowing_deriveUnder`);
* premise by premise: the conclusion of at least one premise meets "level `lvl`, allowing
  `allowed`" exactly when every premise is `assumed` or reaches `lvl`, and every assumption that
  a premise carries is in `allowed` (`Requirement.satisfiedAllowing_deriveUnder_iff`). This holds
  for every level; for the level `assumed` it asks that every premise that is not `assumed` be
  `proven`;
* allowing a name does not raise the level: a conclusion that meets a requirement under any
  allowed list has every premise that is not `assumed` at the level required
  (`Requirement.SatisfiedAllowing.le_premise_of_deriveUnder`);
* `derive` is a view of `deriveUnder` that loses information and is never stronger: its status
  is at most that of `deriveUnder` (`combineStatus_le_combineStatusUnder`), equal to it when no
  premise is `assumed` (`combineStatus_eq_of_no_assumed`), and its meet with `assumed` when one
  is (`combineStatus_eq_of_assumed`);
* the flat status (`Claim.flatStatus`) of a conclusion of `deriveUnder` is at most the status
  that `derive` gives (`flatStatus_deriveUnder_le`), and it is that status when every premise
  that names an assumption is `assumed` (`flatStatus_deriveUnder`). Without that hypothesis no
  function of the conclusion gives the status of `derive` (`not_exists_flat_of_deriveUnder`):
  an `assumed` premise `h` and a `proven` premise `h` that names `h` give the same conclusion
  under `deriveUnder`, and `assumed` and `proven` under `derive`. A claim that carries an
  assumption has a flat status of at most `assumed` (`Claim.flatStatus_le_assumed`), so it is
  never `proven` or `tested`;
* strengthening the premises (`Strengthened`) never lowers the status and never adds an
  assumption (`combineStatusUnder_mono`, `combineAssumptions_mono`, `deriveUnder_strengthened`);
  `StrengthenedPlain` is not enough (a `#guard` at the end of this file);
* the status does not depend on the order of the premises, and the assumptions are the same up
  to their order (`combineStatusUnder_perm`, `combineAssumptions_perm`);
* `deriveFromUnder` reads every claim with a named id, not the first: its conclusion is
  `deriveUnder` of exactly those claims (`deriveFromUnder_eq_some_iff`,
  `deriveFromUnder_eq_some`), a named id without a claim gives `none`
  (`deriveFromUnder_eq_none_iff`), a refuted claim with a named id gives `refuted` wherever it
  stands (`deriveFromUnder_refuted`, `deriveFromUnder_status_le`), every assumption that such a
  claim carries is carried (`mem_deriveFromUnder_carried`), and the result does not depend on
  the order of the claims (`deriveFromUnder_perm`: the same id, status, evidence and scope, and
  the same premises and assumptions up to their order) or on the order or repetition of the ids
  named (`deriveFromUnder_congr_ids`, `deriveFromUnder_perm_ids`: equal in every field). Two
  claims with one named id that both carry a name give that name twice. `deriveFrom` reads
  every claim with a named id and no subject, and refuses a named id that only claims about a
  subject have; `deriveFromUnder` reads the claims about a subject too, and its conclusion is
  then at most `unknown`.

What this section does not contain:

* the status of a conclusion of `deriveUnder`, read alone, is not a guarantee. The level-only
  reading (`Requirement.SatisfiedLevel`, `Requirement.holdsLevel`) accepts such a conclusion:
  from the one premise `h`, `assumed`, the conclusion is `proven` under the name `h`, and it
  reaches the level `proven`. For a claim built by `derive` from claims that name no assumption
  (as claims read from a manifest), the status alone was a safe reading, since an assumption
  lowered it; for `deriveUnder` it is not. The readings that are guarantees are `check` and
  `checkAllowing`, which read what the claim carries. `derive` applied to a conclusion of
  `deriveUnder` does not flatten it: it keeps `proven` or `tested`, with the names
  (`#guard`s at the end of this file);
* a manifest of evidentc has no field for assumptions. A claim built with `deriveUnder` must not
  be written to a manifest by its status alone: that drops the names, and what is left reads as
  an unconditional guarantee. Write `Claim.flatStatus`, or keep the claim and check it with
  `checkAllowing`. Nothing here enforces this;
* an assumption is a name, a string. Nothing checks that a name a requirement allows denotes
  the assumption that the reader has in mind, or that the assumption holds;
* removing a refuted premise raises the status of the conclusion, as for `derive` (a `#guard`
  at the end of this file): a derivation reads the premises it is given. As for `derive`, a
  conclusion with no premise is `unknown`.
-/

/-- The status of a conclusion derived from the premises `ps` under named assumptions: the
greatest lower bound of the statuses of the premises that are not `assumed`. An `assumed`
premise does not lower it: it contributes `proven`, the unit of `Status.meet`, and it is read
as a name instead (`Claim.carried`, `combineAssumptions`). As for `combineStatus`, a conclusion
with no premise is `unknown`; a conclusion whose premises are all `assumed` is `proven` under
their names. -/
def combineStatusUnder (ps : List Claim) : Status :=
  if ps.isEmpty then .unknown else meetAll (ps.filter (·.status != .assumed))

/-- The conclusion `id`, with no subject and no stated range, derived from the premises `ps`
under named assumptions: the status `combineStatusUnder ps`, and the assumptions and the other
fields of `derive`. As for `derive`, evidence about a subject or over a range is not reused
implicitly: when a premise names a subject or states a range, the conclusion is at most
`unknown` (`deriveUnder_status_le_unknown`, `deriveUnder_status_le_unknown_of_domain`), and
`refuted` when a premise is refuted. It is read with `checkAllowing`, by a requirement that
names the assumptions; the plain `check` refuses it when a premise carries an assumption
(`Requirement.not_satisfied_deriveUnder`). -/
def deriveUnder (id evidence scope : String) (ps : List Claim) : Claim where
  id := id
  status :=
    if ps.all (fun p => p.subject.isNone && p.domain.isNone) then combineStatusUnder ps
    else (combineStatusUnder ps).meet .unknown
  evidence := evidence
  scope := scope
  premises := ps.map Claim.key
  assumptions := combineAssumptions ps

/-- `deriveUnder` from the claims of `cs` named by `premiseIds`. The premises are every claim of
`cs` whose id is in `premiseIds`, in the order of `cs`: every record of a named id is read, so a
refuted record of a premise is not hidden by another record with its id
(`deriveFromUnder_refuted`), and the result does not depend on the order of `cs`
(`deriveFromUnder_perm`). The result is `none` when some named id has no claim in `cs`
(`deriveFromUnder_eq_none_iff`): a missing premise is refused, not dropped. Only the set of the
ids named matters, so their order and a repeated id change nothing
(`deriveFromUnder_congr_ids`). The field `premises` of the conclusion holds the key of each
premise read (`Claim.key`), one for each record.

A claim with a named id is read whatever its subject and its range, and one that names a
subject or states a range makes the conclusion at most `unknown` (`deriveUnder`). `deriveFrom`
differs: it does not read a claim about a subject, and gives `none` when only such claims have
a named id. -/
def deriveFromUnder (cs : List Claim) (id evidence scope : String) (premiseIds : List String) :
    Option Claim :=
  if ∀ i ∈ premiseIds, ∃ c ∈ cs, c.id = i then
    some (deriveUnder id evidence scope (cs.filter (·.id ∈ premiseIds)))
  else none

/-- The status of a claim read without its assumptions, as a single status has to be: the status
itself for a claim that carries nothing, and its meet with `assumed` for one that carries an
assumption (`assumed` for `proven`, `unknown` for `tested`). For a conclusion of `deriveUnder`
it is at most the status that `derive` gives (`flatStatus_deriveUnder_le`). -/
def Claim.flatStatus (c : Claim) : Status :=
  if c.carried = [] then c.status else c.status.meet .assumed

/-- A meet is `assumed` only when one of the two statuses is. -/
theorem Status.meet_eq_assumed {a b : Status} (h : a.meet b = .assumed) :
    a = .assumed ∨ b = .assumed := by
  revert h
  cases a <;> cases b <;> decide

/-- With at least one premise, `combineStatusUnder` is the meet of the statuses of the premises
that are not `assumed`. -/
theorem combineStatusUnder_of_ne_nil {ps : List Claim} (hne : ps ≠ []) :
    combineStatusUnder ps = meetAll (ps.filter (·.status != .assumed)) := by
  have : ps.isEmpty = false := by cases ps <;> simp_all
  simp [combineStatusUnder, this]

/-- The level is handled: a conclusion under named assumptions is never stronger than a premise
that is not `assumed`. -/
theorem combineStatusUnder_le {ps : List Claim} {p : Claim} (h : p ∈ ps)
    (hna : p.status ≠ .assumed) : combineStatusUnder ps ≤ p.status := by
  rw [combineStatusUnder_of_ne_nil (List.ne_nil_of_mem h)]
  exact meetAll_le (List.mem_filter.2 ⟨h, by simpa using hna⟩)

/-- A conclusion under named assumptions, with premises, is as strong as every status that no
premise other than an `assumed` one is below: only the assumptions are taken out of the level. -/
theorem le_combineStatusUnder {ps : List Claim} {s : Status} (hne : ps ≠ [])
    (h : ∀ p ∈ ps, p.status ≠ .assumed → s ≤ p.status) : s ≤ combineStatusUnder ps := by
  rw [combineStatusUnder_of_ne_nil hne]
  exact le_meetAll fun p hp =>
    h p (List.mem_filter.1 hp).1 (by simpa using (List.mem_filter.1 hp).2)

/-- The level of a conclusion under named assumptions, premise by premise: with at least one
premise, it reaches `s` exactly when every premise is `assumed` or reaches `s`. -/
theorem le_combineStatusUnder_iff {ps : List Claim} {s : Status} (hne : ps ≠ []) :
    s ≤ combineStatusUnder ps ↔ ∀ p ∈ ps, p.status = .assumed ∨ s ≤ p.status := by
  constructor
  · intro h p hp
    by_cases hna : p.status = .assumed
    · exact .inl hna
    · exact .inr (Status.le_trans h (combineStatusUnder_le hp hna))
  · intro h
    exact le_combineStatusUnder hne fun p hp hna => (h p hp).resolve_left hna

/-- Security: a refuted premise makes the conclusion under named assumptions refuted, whatever
is assumed. -/
theorem combineStatusUnder_refuted {ps : List Claim} {p : Claim} (h : p ∈ ps)
    (hr : p.status = .refuted) : combineStatusUnder ps = .refuted := by
  have := combineStatusUnder_le h (by rw [hr]; decide)
  rw [hr] at this
  exact Status.le_antisymm this (Status.refuted_le _)

/-- An `unknown` premise makes the conclusion under named assumptions at most `unknown`: naming
assumptions does not establish what is not established. -/
theorem combineStatusUnder_le_unknown {ps : List Claim} {p : Claim} (h : p ∈ ps)
    (hu : p.status = .unknown) : combineStatusUnder ps ≤ .unknown := by
  have := combineStatusUnder_le h (by rw [hu]; decide)
  rwa [hu] at this

/-- The status of a conclusion under named assumptions is never `assumed`: an assumption is a
name that the conclusion carries, not its level. -/
theorem combineStatusUnder_ne_assumed (ps : List Claim) : combineStatusUnder ps ≠ .assumed := by
  unfold combineStatusUnder
  split
  · decide
  · suffices h : ∀ l : List Claim, (∀ p ∈ l, p.status ≠ .assumed) → meetAll l ≠ .assumed from
      h _ fun p hp => by simpa using (List.mem_filter.1 hp).2
    intro l hl
    induction l with
    | nil => decide
    | cons q qs ih =>
      intro h
      have h' : q.status.meet (meetAll qs) = .assumed := h
      rcases Status.meet_eq_assumed h' with h' | h'
      · exact hl q (List.mem_cons_self ..) h'
      · exact ih (fun p hp => hl p (List.mem_cons_of_mem _ hp)) h'

/-- Compatibility: for premises that name no subject and state no range, the status of a
conclusion of `deriveUnder` is `combineStatusUnder`. -/
theorem deriveUnder_status_of_plain {ps : List Claim}
    (h : ∀ p ∈ ps, p.subject = none ∧ p.domain = none) (id e s : String) :
    (deriveUnder id e s ps).status = combineStatusUnder ps := by
  have hall : ps.all (fun p => p.subject.isNone && p.domain.isNone) = true :=
    List.all_eq_true.2 fun p hp => by simp [(h p hp).1, (h p hp).2]
  simp [deriveUnder, hall]

/-- A conclusion of `deriveUnder` is never stronger than `combineStatusUnder` of its premises,
so never stronger than a premise that is not `assumed` (`combineStatusUnder_le`). -/
theorem deriveUnder_status_le (id e s : String) (ps : List Claim) :
    (deriveUnder id e s ps).status ≤ combineStatusUnder ps := by
  simp only [deriveUnder]
  split
  · exact Status.le_refl _
  · exact Status.meet_le_left _ _

/-- Security: evidence about a subject is not reused implicitly under named assumptions. A
conclusion of `deriveUnder`, which has no subject, is at most `unknown` when one of its
premises names a subject. -/
theorem deriveUnder_status_le_unknown {ps : List Claim} {p : Claim} (hp : p ∈ ps)
    (hs : p.subject ≠ none) (id e s : String) :
    (deriveUnder id e s ps).status ≤ .unknown := by
  have hall : ps.all (fun p => p.subject.isNone && p.domain.isNone) = false :=
    List.all_eq_false.2 ⟨p, hp, by cases h : p.subject <;> simp_all⟩
  simp only [deriveUnder, hall, Bool.false_eq_true, ↓reduceIte]
  exact Status.meet_le_right _ _

/-- Security: evidence over a range is not reused implicitly under named assumptions. A
conclusion of `deriveUnder`, which states no range, is at most `unknown` when one of its
premises states a range. -/
theorem deriveUnder_status_le_unknown_of_domain {ps : List Claim} {p : Claim} (hp : p ∈ ps)
    (hd : p.domain ≠ none) (id e s : String) :
    (deriveUnder id e s ps).status ≤ .unknown := by
  have hall : ps.all (fun p => p.subject.isNone && p.domain.isNone) = false :=
    List.all_eq_false.2 ⟨p, hp, by cases h : p.domain <;> simp_all⟩
  simp only [deriveUnder, hall, Bool.false_eq_true, ↓reduceIte]
  exact Status.meet_le_right _ _

/-- The status of a conclusion of `deriveUnder` is never `assumed`. -/
theorem deriveUnder_status_ne_assumed (id e s : String) (ps : List Claim) :
    (deriveUnder id e s ps).status ≠ .assumed := by
  simp only [deriveUnder]
  split
  · exact combineStatusUnder_ne_assumed ps
  · intro h
    rcases Status.meet_eq_assumed h with h | h
    · exact combineStatusUnder_ne_assumed ps h
    · cases h

/-- What a conclusion of `deriveUnder` carries is its named assumptions, those of `derive`. -/
theorem deriveUnder_carried (id e s : String) (ps : List Claim) :
    (deriveUnder id e s ps).carried = combineAssumptions ps :=
  Claim.carried_of_ne_assumed (deriveUnder_status_ne_assumed id e s ps)

/-- The assumptions are kept, and nothing is added: a conclusion of `deriveUnder` carries
exactly what its premises carry, the id of each `assumed` premise included. -/
theorem mem_deriveUnder_carried {id e s : String} {ps : List Claim} {a : String} :
    a ∈ (deriveUnder id e s ps).carried ↔ ∃ p ∈ ps, a ∈ p.carried := by
  rw [deriveUnder_carried]
  exact mem_combineAssumptions

/-- `derive` is never stronger than `deriveUnder`: its status is at most the status under named
assumptions. -/
theorem combineStatus_le_combineStatusUnder (ps : List Claim) :
    combineStatus ps ≤ combineStatusUnder ps := by
  by_cases hne : ps = []
  · subst hne
    exact Status.le_refl _
  · exact le_combineStatusUnder hne fun p hp _ => combineStatus_le hp

/-- With no `assumed` premise, `derive` and `deriveUnder` give the same status. -/
theorem combineStatus_eq_of_no_assumed {ps : List Claim} (h : ∀ p ∈ ps, p.status ≠ .assumed) :
    combineStatus ps = combineStatusUnder ps := by
  by_cases hne : ps = []
  · subst hne
    rfl
  · exact Status.le_antisymm (combineStatus_le_combineStatusUnder ps)
      (le_combineStatus hne fun p hp => combineStatusUnder_le hp (h p hp))

/-- The status under named assumptions, lowered by `assumed`, is at most the status that
`derive` gives: `derive` lowers by `assumed` only when a premise is `assumed`. -/
theorem meet_assumed_le_combineStatus (ps : List Claim) :
    (combineStatusUnder ps).meet .assumed ≤ combineStatus ps := by
  by_cases hne : ps = []
  · subst hne
    decide
  · refine le_combineStatus hne fun p hp => ?_
    by_cases hna : p.status = .assumed
    · rw [hna]
      exact Status.meet_le_right _ _
    · exact Status.le_trans (Status.meet_le_left _ _) (combineStatusUnder_le hp hna)

/-- With an `assumed` premise, the status that `derive` gives is the status under named
assumptions lowered by `assumed`: `derive` counts the assumption in the level too. -/
theorem combineStatus_eq_of_assumed {ps : List Claim} {p : Claim} (hp : p ∈ ps)
    (ha : p.status = .assumed) :
    combineStatus ps = (combineStatusUnder ps).meet .assumed := by
  refine Status.le_antisymm (Status.le_meet (combineStatus_le_combineStatusUnder ps) ?_)
    (meet_assumed_le_combineStatus ps)
  rw [← ha]
  exact combineStatus_le hp

/-- The flat status of a claim that carries nothing is its status. -/
theorem Claim.flatStatus_of_carried_eq_nil {c : Claim} (h : c.carried = []) :
    c.flatStatus = c.status := by
  simp [Claim.flatStatus, h]

/-- The flat status of a claim that carries an assumption is the meet of its status with
`assumed`. -/
theorem Claim.flatStatus_of_carried_ne_nil {c : Claim} (h : c.carried ≠ []) :
    c.flatStatus = c.status.meet .assumed := by
  simp [Claim.flatStatus, h]

/-- The flat status is at most the status. -/
theorem Claim.flatStatus_le (c : Claim) : c.flatStatus ≤ c.status := by
  unfold Claim.flatStatus
  split
  · exact Status.le_refl _
  · exact Status.meet_le_left _ _

/-- The flat status of a claim that carries an assumption is at most `assumed`: it is never
`proven` or `tested`, so it does not read as a guarantee without conditions. -/
theorem Claim.flatStatus_le_assumed {c : Claim} (h : c.carried ≠ []) :
    c.flatStatus ≤ .assumed := by
  rw [Claim.flatStatus_of_carried_ne_nil h]
  exact Status.meet_le_right _ _

/-- The flat status of a conclusion of `deriveUnder` is at most the status that `derive` gives
from the same premises: read without its assumptions, `deriveUnder` claims no more than
`derive`. -/
theorem flatStatus_deriveUnder_le (id e s : String) (ps : List Claim) :
    (deriveUnder id e s ps).flatStatus ≤ (derive id e s ps).status := by
  have hlow : ∀ a b : Status, a.meet .assumed ≤ b →
      (a.meet .unknown).meet .assumed ≤ b.meet .unknown := by
    intro a b
    cases a <;> cases b <;> decide
  by_cases hc : (deriveUnder id e s ps).carried = []
  · rw [Claim.flatStatus_of_carried_eq_nil hc]
    have hno : ∀ p ∈ ps, p.status ≠ .assumed := fun p hp ha => by
      have hm : p.id ∈ (deriveUnder id e s ps).carried :=
        mem_deriveUnder_carried.2 ⟨p, hp, by simp [Claim.carried, ha]⟩
      rw [hc] at hm
      cases hm
    simp only [deriveUnder, derive, combineStatus_eq_of_no_assumed hno]
    exact Status.le_refl _
  · rw [Claim.flatStatus_of_carried_ne_nil hc]
    simp only [deriveUnder, derive]
    split
    · exact meet_assumed_le_combineStatus ps
    · exact hlow _ _ (meet_assumed_le_combineStatus ps)

/-- `derive` is the flat view of `deriveUnder`: when every premise that names an assumption is
`assumed` (as for premises read from a manifest, which name none), the flat status of the
conclusion of `deriveUnder` is the status that `derive` gives. Without the hypothesis it is at
most that status (`flatStatus_deriveUnder_le`), and no function of the conclusion gives it
(`not_exists_flat_of_deriveUnder`). -/
theorem flatStatus_deriveUnder {ps : List Claim} (id e s : String)
    (hwf : ∀ p ∈ ps, p.status ≠ .assumed → p.assumptions = []) :
    (deriveUnder id e s ps).flatStatus = (derive id e s ps).status := by
  have hcomm : ∀ a : Status, (a.meet .unknown).meet .assumed = (a.meet .assumed).meet .unknown := by
    intro a
    cases a <;> rfl
  by_cases hc : (deriveUnder id e s ps).carried = []
  · exact Status.le_antisymm (flatStatus_deriveUnder_le id e s ps) (by
      rw [Claim.flatStatus_of_carried_eq_nil hc]
      have hle := combineStatus_le_combineStatusUnder ps
      simp only [deriveUnder, derive]
      split
      · exact hle
      · revert hle
        cases combineStatus ps <;> cases combineStatusUnder ps <;> decide)
  · rw [Claim.flatStatus_of_carried_ne_nil hc]
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hc
    obtain ⟨p, hp, hap⟩ := mem_deriveUnder_carried.1 ha
    have hpa : p.status = .assumed := Classical.byContradiction fun hna => by
      rw [Claim.carried_of_ne_assumed hna, hwf p hp hna] at hap
      cases hap
    simp only [deriveUnder, derive, combineStatus_eq_of_assumed hp hpa]
    split
    · rfl
    · exact hcomm _

/-- The limit of every flat reading: no function of the conclusion of `deriveUnder` gives the
status of `derive` for all premises. The `assumed` premise `h`, and the `proven` premise `h`
that names the assumption `h`, give the same conclusion under `deriveUnder`; `derive` gives
`assumed` for the first and `proven` for the second. -/
theorem not_exists_flat_of_deriveUnder (id e s : String) :
    ¬ ∃ f : Claim → Status, ∀ ps, f (deriveUnder id e s ps) = (derive id e s ps).status := by
  rintro ⟨f, hf⟩
  have h1 := hf [⟨"h", .assumed, "", "", [], [], none, none⟩]
  have h2 := hf [⟨"h", .proven, "", "", [], ["h"], none, none⟩]
  have heq : deriveUnder id e s [⟨"h", .assumed, "", "", [], [], none, none⟩] =
      deriveUnder id e s [⟨"h", .proven, "", "", [], ["h"], none, none⟩] := rfl
  rw [heq] at h1
  have : Status.assumed = .proven := h1.symm.trans h2
  cases this

/-- A requirement that names no subject and asks for no range reads a conclusion of
`deriveUnder` with its id as a supporting claim. -/
theorem Requirement.supports_deriveUnder {r : Requirement} {id e s : String} {ps : List Claim}
    (hid : id = r.claim) (hsb : r.subject = none) (hdom : r.domain = none) :
    r.Supports (deriveUnder id e s ps) :=
  ⟨⟨hid, hsb.symm⟩, by simp [covers, hdom, deriveUnder]⟩

/-- Security, no unconditional guarantee: when a premise is `assumed` or names an assumption,
the conclusion of `deriveUnder` meets no requirement on its id (with no subject and no range, as
the conclusion has none) under the plain `check`, whatever its status, whatever the level
required and whatever the other claims say. -/
theorem Requirement.not_satisfied_deriveUnder {cs : List Claim} {r : Requirement}
    {id e s : String} {ps : List Claim} {p : Claim} (hc : deriveUnder id e s ps ∈ cs)
    (hid : id = r.claim) (hsb : r.subject = none) (hdom : r.domain = none) (hp : p ∈ ps)
    (hcar : p.carried ≠ []) : ¬ r.Satisfied cs :=
  not_satisfied_of_carried hc (supports_deriveUnder hid hsb hdom) fun h => by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hcar
    have hm : a ∈ (deriveUnder id e s ps).carried := mem_deriveUnder_carried.2 ⟨p, hp, ha⟩
    rw [h] at hm
    cases hm

/-- Security, no acceptance outside the allowed list: when a premise carries an assumption that
is not in `allowed`, the conclusion of `deriveUnder` meets no requirement on its id (with no
subject and no range) under `allowed`, whatever its status and the level required. -/
theorem Requirement.not_satisfiedAllowing_deriveUnder {allowed : List String} {cs : List Claim}
    {r : Requirement} {id e s : String} {ps : List Claim} {p : Claim} {a : String}
    (hc : deriveUnder id e s ps ∈ cs) (hid : id = r.claim) (hsb : r.subject = none)
    (hdom : r.domain = none) (hp : p ∈ ps) (ha : a ∈ p.carried)
    (hna : a ∉ allowed) : ¬ r.SatisfiedAllowing allowed cs :=
  not_satisfiedAllowing_of_not_allowed hc (supports_deriveUnder hid hsb hdom)
    (mem_deriveUnder_carried.2 ⟨p, hp, ha⟩) hna

/-- Premise by premise: the conclusion of `deriveUnder` from at least one premise, none of which
names a subject or states a range, alone under its id, meets "level `lvl`, allowing `allowed`"
exactly when every premise is `assumed` or reaches `lvl`, and every assumption that a premise
carries is in `allowed`. It holds for every level: for `lvl = assumed`, a premise that is not
`assumed` reaches it only when it is `proven`. Without a premise the conclusion is `unknown`
and the right side holds for every level (a `#guard` at the end of this file); with a premise
about a subject or over a range the conclusion is at most `unknown`
(`deriveUnder_status_le_unknown`, `deriveUnder_status_le_unknown_of_domain`). -/
theorem Requirement.satisfiedAllowing_deriveUnder_iff {allowed : List String} {id e s : String}
    {ps : List Claim} {lvl : Status} (hne : ps ≠ [])
    (hplain : ∀ p ∈ ps, p.subject = none ∧ p.domain = none) :
    (Requirement.mk id lvl none none).SatisfiedAllowing allowed [deriveUnder id e s ps] ↔
      (∀ p ∈ ps, p.status = .assumed ∨ lvl ≤ p.status) ∧
        ∀ p ∈ ps, ∀ a ∈ p.carried, a ∈ allowed := by
  have hsup : (Requirement.mk id lvl none none).Supports (deriveUnder id e s ps) :=
    supports_deriveUnder rfl rfl rfl
  rw [satisfiedAllowing_iff]
  constructor
  · rintro ⟨_, h, _⟩
    obtain ⟨hl, ha⟩ := h _ (List.mem_singleton.2 rfl) hsup
    rw [deriveUnder_status_of_plain hplain] at hl
    exact ⟨(le_combineStatusUnder_iff hne).1 hl,
      fun p hp a hap => ha a (mem_deriveUnder_carried.2 ⟨p, hp, hap⟩)⟩
  · rintro ⟨hl, ha⟩
    have hlvl : lvl ≤ (deriveUnder id e s ps).status := by
      rw [deriveUnder_status_of_plain hplain]
      exact (le_combineStatusUnder_iff hne).2 hl
    refine ⟨⟨_, List.mem_singleton.2 rfl, hsup⟩, fun c hc _ => ?_, fun c hc _ => ?_⟩
    · rw [List.mem_singleton.1 hc]
      refine ⟨hlvl, fun a hac => ?_⟩
      obtain ⟨p, hp, hap⟩ := mem_deriveUnder_carried.1 hac
      exact ha p hp a hap
    · rw [List.mem_singleton.1 hc]
      exact hlvl

/-- Allowing a name does not raise the level: when a conclusion of `deriveUnder` is among claims
that satisfy a requirement on its id (with no subject and no range), under any allowed list,
every premise that is not `assumed` reaches the level required. -/
theorem Requirement.SatisfiedAllowing.le_premise_of_deriveUnder {allowed : List String}
    {cs : List Claim} {r : Requirement} {id e s : String} {ps : List Claim} {p : Claim}
    (h : r.SatisfiedAllowing allowed cs) (hc : deriveUnder id e s ps ∈ cs) (hid : id = r.claim)
    (hsb : r.subject = none) (hdom : r.domain = none)
    (hp : p ∈ ps) (hna : p.status ≠ .assumed) : r.required ≤ p.status := by
  have hle : r.required ≤ (deriveUnder id e s ps).status :=
    (h.2.1 _ hc (supports_deriveUnder hid hsb hdom)).1
  exact Status.le_trans hle
    (Status.le_trans (deriveUnder_status_le id e s ps) (combineStatusUnder_le hp hna))

/-- Monotonicity: strengthening the premises (`Strengthened`) never lowers the status of the
conclusion under named assumptions. -/
theorem combineStatusUnder_mono {ps ps' : List Claim} (hs : Strengthened ps ps') :
    combineStatusUnder ps ≤ combineStatusUnder ps' := by
  have key : ∀ t : Status, Status.assumed ≤ t → t ≠ .assumed → t = .proven := by
    intro t
    cases t <;> decide
  cases hs with
  | nil => exact Status.le_refl _
  | cons hid hsb hdom hle hsub htl =>
    refine le_combineStatusUnder (List.cons_ne_nil _ _) fun x' hx' hna' => ?_
    obtain ⟨x, hx, _, hxle, _⟩ :=
      (Strengthened.cons hid hsb hdom hle hsub htl).exists_of_mem_right hx'
    by_cases hna : x.status = .assumed
    · rw [hna] at hxle
      rw [key _ hxle hna']
      exact Status.le_proven _
    · exact Status.le_trans (combineStatusUnder_le hx hna) hxle

/-- Monotonicity: strengthening the premises (`Strengthened`) never adds an assumption to the
conclusion, of `derive` or of `deriveUnder`. -/
theorem combineAssumptions_mono {ps ps' : List Claim} (hs : Strengthened ps ps') {a : String}
    (ha : a ∈ combineAssumptions ps') : a ∈ combineAssumptions ps := by
  obtain ⟨x', hx', hax'⟩ := mem_combineAssumptions.1 ha
  obtain ⟨x, hx, _, _, hsub⟩ := hs.exists_of_mem_right hx'
  exact mem_combineAssumptions.2 ⟨x, hx, hsub a hax'⟩

/-- Monotonicity of `deriveUnder`: from strengthened premises it gives a strengthened
conclusion, so by `checkAllowing_mono` and `check_mono` no check turns from "met" to "unmet". -/
theorem deriveUnder_strengthened {ps ps' : List Claim} (hs : Strengthened ps ps')
    (id e s e' s' : String) :
    Strengthened [deriveUnder id e s ps] [deriveUnder id e' s' ps'] := by
  have hmeet : ∀ a b : Status, a ≤ b → a.meet .unknown ≤ b.meet .unknown := by
    intro a b
    cases a <;> cases b <;> decide
  have hall : ps.all (fun p => p.subject.isNone && p.domain.isNone) =
      ps'.all (fun p => p.subject.isNone && p.domain.isNone) := by
    induction hs with
    | nil => rfl
    | cons _ hsb hdom _ _ _ ih => simp only [List.all_cons, hsb, hdom, ih]
  refine .cons rfl rfl rfl ?_ (fun a ha => by
    rw [deriveUnder_carried] at ha ⊢
    exact combineAssumptions_mono hs ha) .nil
  simp only [deriveUnder, hall]
  split
  · exact combineStatusUnder_mono hs
  · exact hmeet _ _ (combineStatusUnder_mono hs)

/-- The status of a conclusion under named assumptions does not depend on the order of the
premises. -/
theorem combineStatusUnder_perm {ps ps' : List Claim} (hp : ps.Perm ps') :
    combineStatusUnder ps = combineStatusUnder ps' := by
  have aux : ∀ {l l' : List Claim}, l.Perm l' → combineStatusUnder l ≤ combineStatusUnder l' := by
    intro l l' h
    by_cases hne : l' = []
    · subst hne
      rw [h.eq_nil]
      exact Status.le_refl _
    · exact le_combineStatusUnder hne fun p hp' hna =>
        combineStatusUnder_le (h.mem_iff.2 hp') hna
  exact Status.le_antisymm (aux hp) (aux hp.symm)

/-- The assumptions of a conclusion, of `derive` or of `deriveUnder`, are the same for any
reordering of the premises, up to their own order. -/
theorem combineAssumptions_perm {ps ps' : List Claim} (hp : ps.Perm ps') :
    (combineAssumptions ps).Perm (combineAssumptions ps') :=
  hp.flatMap_right _

/-- `deriveFromUnder` gives a conclusion exactly when every named id has a claim in `cs`, and the
conclusion is then `deriveUnder` of every claim of `cs` with a named id, in the order of `cs`. -/
theorem deriveFromUnder_eq_some_iff {cs : List Claim} {id e s : String} {premiseIds : List String}
    {d : Claim} :
    deriveFromUnder cs id e s premiseIds = some d ↔
      (∀ i ∈ premiseIds, ∃ c ∈ cs, c.id = i) ∧
        d = deriveUnder id e s (cs.filter (·.id ∈ premiseIds)) := by
  unfold deriveFromUnder
  split
  · rename_i h
    exact ⟨fun hd => ⟨h, (Option.some.inj hd).symm⟩, fun hd => congrArg some hd.2.symm⟩
  · rename_i h
    exact ⟨fun hd => (nomatch hd), fun hd => absurd hd.1 h⟩

/-- A conclusion of `deriveFromUnder` is `deriveUnder` of premises that are exactly the claims
of `cs` with a named id: every record of each named id, and nothing else. -/
theorem deriveFromUnder_eq_some {cs : List Claim} {id e s : String} {premiseIds : List String}
    {d : Claim} (h : deriveFromUnder cs id e s premiseIds = some d) :
    ∃ ps, d = deriveUnder id e s ps ∧ ∀ p, p ∈ ps ↔ p ∈ cs ∧ p.id ∈ premiseIds :=
  ⟨_, (deriveFromUnder_eq_some_iff.1 h).2, fun p => by simp [List.mem_filter]⟩

/-- A missing premise is refused: `deriveFromUnder` gives `none` exactly when some named id has
no claim in `cs`. -/
theorem deriveFromUnder_eq_none_iff {cs : List Claim} {id e s : String}
    {premiseIds : List String} :
    deriveFromUnder cs id e s premiseIds = none ↔ ∃ i ∈ premiseIds, ∀ c ∈ cs, c.id ≠ i := by
  unfold deriveFromUnder
  split
  · rename_i h
    refine ⟨fun hd => (nomatch hd), fun ⟨i, hi, hno⟩ => ?_⟩
    obtain ⟨c, hc, hid⟩ := h i hi
    exact absurd hid (hno c hc)
  · rename_i h
    refine ⟨fun _ => ?_, fun _ => rfl⟩
    exact Classical.byContradiction fun hne => h fun i hi =>
      Classical.byContradiction fun hno => hne ⟨i, hi, fun c hc hid => hno ⟨c, hc, hid⟩⟩

/-- Security: a refuted claim of `cs` with a named id makes the conclusion of `deriveFromUnder`
refuted, wherever it stands in `cs` and whatever the other claims with that id say. -/
theorem deriveFromUnder_refuted {cs : List Claim} {id e s : String} {premiseIds : List String}
    {d c : Claim} (h : deriveFromUnder cs id e s premiseIds = some d) (hc : c ∈ cs)
    (hid : c.id ∈ premiseIds) (hr : c.status = .refuted) : d.status = .refuted := by
  obtain ⟨_, rfl⟩ := deriveFromUnder_eq_some_iff.1 h
  have hle := deriveUnder_status_le id e s (cs.filter (·.id ∈ premiseIds))
  rw [combineStatusUnder_refuted (List.mem_filter.2 ⟨hc, by simpa using hid⟩) hr] at hle
  exact Status.le_antisymm hle (Status.refuted_le _)

/-- The level of a conclusion of `deriveFromUnder`: it is never stronger than a claim of `cs`
with a named id that is not `assumed`. -/
theorem deriveFromUnder_status_le {cs : List Claim} {id e s : String}
    {premiseIds : List String} {d c : Claim} (h : deriveFromUnder cs id e s premiseIds = some d)
    (hc : c ∈ cs) (hid : c.id ∈ premiseIds) (hna : c.status ≠ .assumed) :
    d.status ≤ c.status := by
  obtain ⟨_, rfl⟩ := deriveFromUnder_eq_some_iff.1 h
  exact Status.le_trans (deriveUnder_status_le ..)
    (combineStatusUnder_le (List.mem_filter.2 ⟨hc, by simpa using hid⟩) hna)

/-- The assumptions are kept, and nothing is added: a conclusion of `deriveFromUnder` carries
exactly what the claims of `cs` with a named id carry, every record of each id included. -/
theorem mem_deriveFromUnder_carried {cs : List Claim} {id e s : String}
    {premiseIds : List String} {d : Claim} {a : String}
    (h : deriveFromUnder cs id e s premiseIds = some d) :
    a ∈ d.carried ↔ ∃ c ∈ cs, c.id ∈ premiseIds ∧ a ∈ c.carried := by
  obtain ⟨_, rfl⟩ := deriveFromUnder_eq_some_iff.1 h
  rw [mem_deriveUnder_carried]
  constructor
  · rintro ⟨p, hp, ha⟩
    exact ⟨p, (List.mem_filter.1 hp).1, by simpa using (List.mem_filter.1 hp).2, ha⟩
  · rintro ⟨c, hc, hid, ha⟩
    exact ⟨c, List.mem_filter.2 ⟨hc, by simpa using hid⟩, ha⟩

/-- Only the set of the ids named matters: for two lists with the same members,
`deriveFromUnder` gives the same result, equal in every field. A repeated id and the order of
the ids change nothing. -/
theorem deriveFromUnder_congr_ids {cs : List Claim} {id e s : String}
    {premiseIds premiseIds' : List String} (h : ∀ i, i ∈ premiseIds ↔ i ∈ premiseIds') :
    deriveFromUnder cs id e s premiseIds = deriveFromUnder cs id e s premiseIds' := by
  have hf : cs.filter (·.id ∈ premiseIds) = cs.filter (·.id ∈ premiseIds') :=
    List.filter_congr fun c _ => by simp [h]
  cases hr : deriveFromUnder cs id e s premiseIds' with
  | none =>
    obtain ⟨i, hi, hno⟩ := deriveFromUnder_eq_none_iff.1 hr
    exact deriveFromUnder_eq_none_iff.2 ⟨i, (h i).2 hi, hno⟩
  | some d =>
    obtain ⟨hall, hd⟩ := deriveFromUnder_eq_some_iff.1 hr
    exact deriveFromUnder_eq_some_iff.2 ⟨fun i hi => hall i ((h i).1 hi), by rw [hf]; exact hd⟩

/-- The result of `deriveFromUnder` is the same, in every field, for any reordering of the ids
named. -/
theorem deriveFromUnder_perm_ids {cs : List Claim} {id e s : String}
    {premiseIds premiseIds' : List String} (hp : premiseIds.Perm premiseIds') :
    deriveFromUnder cs id e s premiseIds = deriveFromUnder cs id e s premiseIds' :=
  deriveFromUnder_congr_ids fun _ => hp.mem_iff

/-- `deriveFromUnder` does not depend on the order of the claims: for a reordering of `cs` it
gives a conclusion when it gave one (and so `none` when it gave `none`), with the same id,
status, evidence and scope; the premises and the assumptions carried are the same up to their
order. -/
theorem deriveFromUnder_perm {cs cs' : List Claim} {id e s : String} {premiseIds : List String}
    {d : Claim} (hp : cs.Perm cs') (h : deriveFromUnder cs id e s premiseIds = some d) :
    ∃ d', deriveFromUnder cs' id e s premiseIds = some d' ∧ d'.id = d.id ∧
      d'.status = d.status ∧ d'.evidence = d.evidence ∧ d'.scope = d.scope ∧
      d'.premises.Perm d.premises ∧ d'.carried.Perm d.carried := by
  obtain ⟨hall, rfl⟩ := deriveFromUnder_eq_some_iff.1 h
  have hf : (cs'.filter (·.id ∈ premiseIds)).Perm (cs.filter (·.id ∈ premiseIds)) :=
    (hp.filter _).symm
  have hplain : (cs'.filter (·.id ∈ premiseIds)).all (fun p => p.subject.isNone && p.domain.isNone) =
      (cs.filter (·.id ∈ premiseIds)).all (fun p => p.subject.isNone && p.domain.isNone) :=
    Bool.eq_iff_iff.2 (by simp only [List.all_eq_true, hf.mem_iff])
  refine ⟨_, deriveFromUnder_eq_some_iff.2 ⟨fun i hi => ?_, rfl⟩, rfl,
    ?_, rfl, rfl, hf.map _, ?_⟩
  · obtain ⟨c, hc, hid⟩ := hall i hi
    exact ⟨c, hp.mem_iff.1 hc, hid⟩
  · simp only [deriveUnder, hplain, combineStatusUnder_perm hf]
  · rw [deriveUnder_carried, deriveUnder_carried]
    exact combineAssumptions_perm hf

end Evident.Verification.Assurance

section
open Evident.Verification.Assurance

private def testClaim (id : String) (s : Status) : Claim :=
  ⟨id, s, "", "", [], [], none, none⟩
/-- The claim `id` about the subject `subject`. -/
private def testClaimAbout (id subject : String) (s : Status) : Claim :=
  { testClaim id s with subject := some subject }
private def testSupport (s : Status) : Support := ⟨s, "", "", []⟩
private def testRequirement : Requirement := ⟨"x", .proven, none, none⟩
/-- The requirement that `x` about the subject `subject` is proven. -/
private def testRequirementAbout (subject : String) : Requirement :=
  ⟨"x", .proven, some subject, none⟩
/-- The range `lo ≤ v ≤ hi` of the variable `v`. -/
private def testRange (lo hi : Int) : Domain := ⟨[("v", ⟨lo, hi⟩)]⟩
/-- The claim `x` over the range `lo ≤ v ≤ hi`. -/
private def testClaimOver (lo hi : Int) (s : Status) : Claim :=
  { testClaim "x" s with domain := some (testRange lo hi) }
/-- The requirement that `x` is proven over the range `lo ≤ v ≤ hi`. -/
private def testRequirementOver (lo hi : Int) : Requirement :=
  ⟨"x", .proven, none, some (testRange lo hi)⟩
/-- Whether the claims `cs` meet the requirement `r`. -/
private def testMet (cs : List Claim) (r : Requirement) : Bool := check cs [r] = .met
private def testSupportRequirement : SupportRequirement := ⟨"x", .proven, []⟩
/-- The inventory that says `n` records were issued for `x` and none for any other id. -/
private def testInventory (n : Nat) : Inventory := fun id => if id == "x" then n else 0
/-- The inventory that says `n` claims were issued for `x` with no subject, and none for any
other id or subject. -/
private def testClaimInventory (n : Nat) : ClaimInventory := fun id subject =>
  if id == "x" && subject == none then n else 0

-- Ranges. The tests on domains: inside, and disjoint. Closed intervals that touch at one
-- point are not disjoint, and an unlisted variable is unconstrained.
#guard (testRange 2 5).sub (testRange 0 10) && !(testRange 0 20).sub (testRange 0 10)
#guard (testRange 0 4).disjoint (testRange 5 9) && !(testRange 0 5).disjoint (testRange 5 9)
#guard (testRange 2 5).sub ⟨[]⟩ && !(Domain.mk []).sub (testRange 2 5)
#guard !(testRange 0 4).disjoint ⟨[("w", ⟨5, 9⟩)]⟩
-- The tests are sufficient only: an empty range is inside every range and disjoint from every
-- range, and the tests can answer `false`. For an empty range they can also both answer
-- `true`, which no range with a point allows (`Requirement.satisfied_cons_of_disjoint`).
#guard !(testRange 5 3).sub (testRange 0 1) && !(testRange 5 3).disjoint (testRange 0 10)
#guard (testRange 5 3).sub (testRange 4 6) && (testRange 5 3).disjoint (testRange 4 6)
-- (a) A proof over [0, 10] meets the requirement over [2, 5]; (b) not the one over [0, 20];
-- (c) not the one that asks for no range.
#guard testMet [testClaimOver 0 10 .proven] (testRequirementOver 2 5)
#guard !testMet [testClaimOver 0 10 .proven] (testRequirementOver 0 20)
#guard !testMet [testClaimOver 0 10 .proven] testRequirement
-- (d) A claim that states no range does not meet a requirement over a range.
#guard !testMet [testClaim "x" .proven] (testRequirementOver 2 5)
-- (e) There is no union: proofs over [0, 5] and [5, 10] do not meet the requirement over
-- [0, 10], and each meets the requirement over its own range.
#guard !testMet [testClaimOver 0 5 .proven, testClaimOver 5 10 .proven]
  (testRequirementOver 0 10)
#guard testMet [testClaimOver 0 5 .proven, testClaimOver 5 10 .proven] (testRequirementOver 1 4)
-- (f) A refutation over [3, 4] applies to the requirement over [2, 5] and not to the one over
-- [6, 8], where it is provably elsewhere; in either order.
#guard !testMet [testClaimOver 0 10 .proven, testClaimOver 3 4 .refuted]
  (testRequirementOver 2 5)
#guard !testMet [testClaimOver 3 4 .refuted, testClaimOver 0 10 .proven]
  (testRequirementOver 2 5)
#guard testMet [testClaimOver 0 10 .proven, testClaimOver 3 4 .refuted] (testRequirementOver 6 8)
#guard testMet [testClaimOver 3 4 .refuted, testClaimOver 0 10 .proven] (testRequirementOver 6 8)
-- A refutation over a range that touches the asked one at a point applies.
#guard !testMet [testClaimOver 0 10 .proven, testClaimOver 0 6 .refuted]
  (testRequirementOver 6 8)
-- (g) A refutation that states no range applies to a requirement over any range, in either
-- order, and a refutation over a range applies to the requirement that asks for none.
#guard !testMet [testClaim "x" .refuted, testClaimOver 0 10 .proven] (testRequirementOver 2 5)
#guard !testMet [testClaimOver 0 10 .proven, testClaim "x" .refuted] (testRequirementOver 2 5)
#guard !testMet [testClaim "x" .proven, testClaimOver 3 4 .refuted] testRequirement
#guard testMet [testClaim "x" .proven, testClaimOver 3 4 .proven] testRequirement
-- (h) Several variables. A claim that constrains `v` alone covers a requirement that constrains
-- `v` and `w`; a claim that constrains `v` and `w` does not cover a requirement on `v` alone.
#guard testMet [testClaimOver 0 10 .proven]
  ⟨"x", .proven, none, some ⟨[("v", ⟨2, 5⟩), ("w", ⟨0, 1⟩)]⟩⟩
#guard !testMet [testClaimOver 0 10 .proven]
  ⟨"x", .proven, none, some ⟨[("v", ⟨2, 50⟩), ("w", ⟨0, 1⟩)]⟩⟩
#guard !testMet
  [{ testClaim "x" .proven with domain := some ⟨[("v", ⟨0, 10⟩), ("w", ⟨0, 1⟩)]⟩ }]
  (testRequirementOver 2 5)
-- (i) Every supporting claim must reach the level: a proof over [0, 10] with a test over
-- [0, 20] does not meet the requirement for `proven` over [2, 5], in either order, since both
-- cover it. The test alone over a range that does not cover the asked one changes nothing.
#guard !testMet [testClaimOver 0 10 .proven, testClaimOver 0 20 .tested] (testRequirementOver 2 5)
#guard !testMet [testClaimOver 0 20 .tested, testClaimOver 0 10 .proven] (testRequirementOver 2 5)
#guard testMet [testClaimOver 0 10 .proven, testClaimOver 3 4 .tested] (testRequirementOver 2 5)
-- Narrowing the asked range can fail (`Requirement.narrowing_can_fail`): over [2, 5] the test
-- over [3, 4] does not cover, and over [3, 4] it does.
#guard !testMet [testClaimOver 0 10 .proven, testClaimOver 3 4 .tested] (testRequirementOver 3 4)
-- A claim strengthened in status with its range changed is not `Strengthened`: the proof over
-- [0, 10] meets the requirement over [2, 5], and a proof with no range, or over [3, 4], does not.
#guard !testMet [testClaim "x" .proven] (testRequirementOver 2 5) &&
  !testMet [testClaimOver 3 4 .proven] (testRequirementOver 2 5)
-- The range is independent of the subject: a claim about another subject over the asked
-- range does not support, and its refutation does not apply.
#guard !testMet [{ testClaimOver 0 10 .proven with subject := some "model" }]
  (testRequirementOver 2 5)
#guard testMet
  [testClaimOver 0 10 .proven, { testClaimOver 3 4 .refuted with subject := some "model" }]
  (testRequirementOver 2 5)
-- The inventory counts every record with the id and the subject, whatever its range: with the
-- two records issued, removing the refutation over [3, 4] is detected.
#guard checkComplete (testClaimInventory 2) [testClaimOver 0 10 .proven, testClaimOver 3 4 .refuted]
  [testRequirementOver 2 5] = .unmet [testRequirementOver 2 5]
#guard checkComplete (testClaimInventory 2) [testClaimOver 0 10 .proven]
  [testRequirementOver 2 5] = .unmet [testRequirementOver 2 5]
#guard checkComplete (testClaimInventory 2) [testClaimOver 0 10 .proven, testClaimOver 3 4 .refuted]
  [testRequirementOver 6 8] = .met
-- Derivation. `derive` states no range and does not reuse evidence over one: with a premise
-- over a range its conclusion is `unknown`, and `refuted` when that premise is refuted.
#guard (derive "d" "" "" [testClaimOver 0 10 .proven, testClaim "q" .proven]).status = .unknown
#guard (derive "d" "" "" [testClaimOver 0 10 .refuted, testClaim "q" .proven]).status = .refuted
#guard ((deriveFrom [testClaimOver 0 10 .proven] "d" "" "" ["x"]).map fun c =>
  (c.status, c.domain)) = some (.unknown, none)
-- The explicit form states the range of the conclusion: inside the range of every premise, the
-- conclusion has the combined status; beyond one, or with no range, `unknown`. A premise that
-- holds for every input is issued over the range `⟨[]⟩`; a premise that states no range does
-- not support a conclusion over a range.
#guard ((deriveFromAbout
  [testClaimOver 0 10 .proven, { testClaim "q" .proven with domain := some ⟨[]⟩ }] "d" none
  (some (testRange 2 5)) "" "" [("x", none), ("q", none)]).map fun c => (c.status, c.domain)) =
  some (.proven, some (testRange 2 5))
#guard (deriveFromAbout [testClaimOver 0 10 .proven, testClaim "q" .proven] "d" none
  (some (testRange 2 5)) "" "" [("x", none), ("q", none)]).map (·.status) = some .unknown
-- A proof with no stated range is not turned into a proof over a range: the conclusion over
-- 0 ≤ v ≤ 1000000 derived from it is `unknown`, and with it the claims do not meet the
-- requirement over that range.
#guard (deriveAbout none (some (testRange 0 1000000)) "x" "" "" [testClaim "x" .proven]).status
  = .unknown
#guard !testMet [testClaim "x" .proven,
    deriveAbout none (some (testRange 0 1000000)) "x" "" "" [testClaim "x" .proven]]
  (testRequirementOver 0 1000000)
#guard (deriveAbout none (some (testRange 0 1000000)) "x" "" "" [testClaim "x" .refuted]).status
  = .refuted
-- A derivation names a premise by its id and subject and cannot select a record by its range:
-- with a proof over [0, 10] and a refutation over [100, 200], the conclusion over [2, 5] is
-- `refuted`, although the check over [2, 5] is met. The conclusion is never the stronger one.
#guard (deriveFromAbout [testClaimOver 0 10 .proven, testClaimOver 100 200 .refuted] "d" none
  (some (testRange 2 5)) "" "" [("x", none)]).map (·.status) = some .refuted
#guard testMet [testClaimOver 0 10 .proven, testClaimOver 100 200 .refuted]
  (testRequirementOver 2 5)
-- The limit of the inventory: it counts records whatever their ranges, so a refuted record
-- whose range is changed from [3, 4] to [300, 400] keeps the count, and unmet becomes met.
#guard checkComplete (testClaimInventory 2)
  [testClaimOver 0 10 .proven, testClaimOver 300 400 .refuted] [testRequirementOver 2 5] = .met
-- A refuted claim over an empty range, [10, 0]: the test places it elsewhere than [3, 5]
-- (0 < 3), so it is set aside there, and not elsewhere than [0, 20], where it applies.
#guard testMet [testClaimOver 0 30 .proven, testClaimOver 10 0 .refuted] (testRequirementOver 3 5)
#guard !testMet [testClaimOver 0 30 .proven, testClaimOver 10 0 .refuted]
  (testRequirementOver 0 20)
-- The first supporting claim is not the first claim read: the test over [50, 60] is read
-- first and does not cover [2, 5].
#guard testMet [testClaimOver 50 60 .tested, testClaimOver 0 10 .proven] (testRequirementOver 2 5)
#guard (deriveFromAbout [testClaimOver 0 10 .proven, testClaim "q" .proven] "d" none
  (some (testRange 0 20)) "" "" [("x", none), ("q", none)]).map (·.status) = some .unknown
#guard (deriveFromAbout [testClaimOver 0 10 .proven, testClaim "q" .proven] "d" none
  none "" "" [("x", none), ("q", none)]).map (·.status) = some .unknown
#guard (deriveFromAbout [testClaimOver 0 5 .proven, testClaimOver 5 10 .proven] "d" none
  (some (testRange 0 10)) "" "" [("x", none)]).map (·.status) = some .unknown
#guard (deriveFromAbout [testClaimOver 0 5 .proven, testClaimOver 5 10 .proven] "d" none
  (some (testRange 5 5)) "" "" [("x", none)]).map (·.status) = some .proven
-- A claim over a range becomes a support that is at most `unknown`.
#guard (testClaimOver 0 10 .proven).support.status = .unknown
#guard checkSupports ([testClaimOver 0 10 .proven].map Conclusion.ofClaim)
  [testSupportRequirement] = [testSupportRequirement]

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
  "x" none none "" "" [("p", some "A")]).map (·.status) = some .refuted
#guard (deriveFromAbout [testClaimAbout "p" "A" .refuted, testClaimAbout "p" "B" .proven]
  "x" none none "" "" [("p", some "A")]).map (·.status) = some .refuted
-- Two records under one key: every one is a premise, so the refuted one decides in either
-- order.
#guard (deriveFromAbout [testClaimAbout "p" "A" .proven, testClaimAbout "p" "A" .refuted]
  "x" none none "" "" [("p", some "A")]).map (·.status) = some .refuted
#guard (deriveFromAbout [testClaimAbout "p" "A" .refuted, testClaimAbout "p" "A" .proven]
  "x" none none "" "" [("p", some "A")]).map (·.status) = some .refuted
-- The explicit transfer: from a proof about the model and a proof of the lowering, the
-- conclusion about the generated code. It meets the requirement about that subject and not
-- the requirement that names none, and it records the keys of its premises.
private def testTransfer : List Claim :=
  [testClaimAbout "x" "model" .proven, testClaim "lowering" .proven]
#guard ((deriveFromAbout testTransfer "x" (some "rust") none "" ""
  [("x", some "model"), ("lowering", none)]).map fun c => (c.status, c.subject, c.premises)) =
  some (.proven, some "rust", ["x@model", "lowering"])
#guard ((deriveFromAbout testTransfer "x" (some "rust") none "" ""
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
#guard (deriveFromAbout testTransfer "x" (some "rust") none "" ""
  [("x", some "rust"), ("lowering", none)]).isNone
#guard (deriveFromAbout testTransfer "x" (some "rust") none "" ""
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
  [testRequirement, ⟨"y", .tested, none, none⟩] = .met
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
#guard checkAllowing [⟨"x", .proven, "", "", [], ["h"], none, none⟩]
  [{ claim := "x", required := .proven }] = [{ claim := "x", required := .proven }]
-- `check` allows no assumption either: that same claim is refused, and the reason is the
-- assumption that is not allowed, not the level.
#guard check [⟨"x", .proven, "", "", [], ["h"], none, none⟩] [testRequirement] = .unmet [testRequirement]
#guard testRequirement.refusals [] [⟨"x", .proven, "", "", [], ["h"], none, none⟩] = [.assumptions ["h"]]
#guard testRequirement.holdsLevel [⟨"x", .proven, "", "", [], ["h"], none, none⟩]
-- Allowing `h` accepts it: `SatisfiedAllowing` does not imply `Satisfied`.
#guard testRequirement.holdsAllowing ["h"] [⟨"x", .proven, "", "", [], ["h"], none, none⟩] &&
  !testRequirement.holds [⟨"x", .proven, "", "", [], ["h"], none, none⟩]
#guard checkAllowing [⟨"x", .proven, "", "", [], ["h"], none, none⟩]
  [{ claim := "x", required := .proven, allowed := ["g"] }] =
  [{ claim := "x", required := .proven, allowed := ["g"] }]
#guard checkAllowing [⟨"x", .proven, "", "", [], ["h"], none, none⟩]
  [{ claim := "x", required := .proven, allowed := ["g", "h"] }] = []
-- A claim without assumptions is read as by `check`; an `assumed` claim carries its own id, and
-- allowing that id does not make it reach `tested`; a refuted claim with the id still fails.
#guard checkAllowing [testClaim "x" .proven] [{ claim := "x", required := .proven }] = []
#guard checkAllowing [testClaim "x" .assumed]
  [{ claim := "x", required := .tested, allowed := ["x"] }] =
  [{ claim := "x", required := .tested, allowed := ["x"] }]
#guard checkAllowing [⟨"x", .proven, "", "", [], ["h"], none, none⟩, testClaim "x" .refuted]
  [{ claim := "x", required := .proven, allowed := ["h"] }] =
  [{ claim := "x", required := .proven, allowed := ["h"] }]

-- The level `assumed` does not allow an assumption: under `check` an `assumed` claim meets no
-- requirement, and the reason is its own id, which it carries. The requirement that names the
-- id accepts it.
#guard [Status.proven, .tested, .assumed, .unknown, .refuted].all fun lvl =>
  check [testClaim "x" .assumed] [⟨"x", lvl, none, none⟩] = .unmet [⟨"x", lvl, none, none⟩]
#guard (Requirement.mk "x" .assumed none none).refusals [] [testClaim "x" .assumed] = [.assumptions ["x"]]
#guard checkAllowing [testClaim "x" .assumed]
  [{ claim := "x", required := .assumed, allowed := ["x"] }] = []
-- The reasons of refusal: no claim, the level, an assumption, and both for one claim; for two
-- claims with one id, the reasons of each.
#guard testRequirement.refusals [] [testClaim "y" .proven] = [.noClaim]
#guard testRequirement.refusals [] [testClaim "x" .tested] = [.level .tested]
#guard testRequirement.refusals ["h"] [⟨"x", .tested, "", "", [], ["g", "h"], none, none⟩] =
  [.level .tested, .assumptions ["g"]]
#guard testRequirement.refusals [] [testClaim "x" .assumed, ⟨"x", .proven, "", "", [], ["h"], none, none⟩] =
  [.level .assumed, .assumptions ["x"], .assumptions ["h"]]
#guard testRequirement.refusals ["h"] [⟨"x", .proven, "", "", [], ["h"], none, none⟩] = []
-- A status at least as strong is not a stronger claim when an assumption is gained: `tested`
-- to `proven` naming `h`, and `unknown` to `assumed`, each turn "met" into "unmet". The second
-- claim of each pair carries an assumption that the first did not, so the pair is not in
-- `Strengthened`.
#guard check [testClaim "x" .tested] [⟨"x", .tested, none, none⟩] = .met &&
  check [⟨"x", .proven, "", "", [], ["h"], none, none⟩] [⟨"x", .tested, none, none⟩] = .unmet [⟨"x", .tested, none, none⟩]
#guard check [testClaim "x" .unknown] [⟨"x", .unknown, none, none⟩] = .met &&
  check [testClaim "x" .assumed] [⟨"x", .unknown, none, none⟩] = .unmet [⟨"x", .unknown, none, none⟩]

/-- One row of the table of the module docstring: for the claim `x` with the status `s` and the
named assumptions `as`, and each level `proven`, `tested`, `assumed`, `unknown`, `refuted`, four
marks for the allowed lists `[]`, `[h]`, `[x]`, `[h, x]`: `+` met, `-` not met. -/
private def tableRow (s : Status) (as : List String) : List String :=
  [Status.proven, .tested, .assumed, .unknown, .refuted].map fun lvl =>
    String.ofList <| [[], ["h"], ["x"], ["h", "x"]].map fun allowed =>
      if (Requirement.mk "x" lvl none none).holdsAllowing allowed [⟨"x", s, "", "", [], as, none, none⟩] then '+'
      else '-'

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
-- the `unknown` claim that names `g` are related by it, since the first carries an assumption;
-- under "`proven`, allowing `h`" the first is met and the second is not.
example : StrengthenedPlain [⟨"x", .proven, "", "", [], ["h"], none, none⟩]
    [⟨"x", .unknown, "", "", [], ["g"], none, none⟩] :=
  .cons rfl rfl rfl (fun h => absurd h (by simp [Claim.carried])) (fun h => nomatch h) .nil
#guard checkAllowing [⟨"x", .proven, "", "", [], ["h"], none, none⟩]
    [{ claim := "x", required := .proven, allowed := ["h"] }] = [] &&
  checkAllowing [⟨"x", .unknown, "", "", [], ["g"], none, none⟩]
    [{ claim := "x", required := .proven, allowed := ["h"] }] ≠ []
-- Why `StrengthenedPlain` asks that a claim is replaced by a refuted one only if it was
-- refuted, also of a claim that carries an assumption. Over [2, 5], the proof over [0, 10]
-- supports; the proof under `h` over [3, 4] does not cover and is not looked at: met. With a
-- refuted claim in its place, over the same range, the refutation applies: unmet. Alone, the
-- claim under `h` satisfies no requirement, so a statement about one claim alone does not see
-- this (`StrengthenedPlain.of_satisfied_imp` quantifies over the other claims).
#guard testMet [testClaimOver 0 10 .proven,
    { testClaimOver 3 4 .proven with assumptions := ["h"] }] (testRequirementOver 2 5) &&
  !testMet [testClaimOver 0 10 .proven,
    { testClaimOver 3 4 .refuted with assumptions := ["h"] }] (testRequirementOver 2 5)
-- The first mark of each cell is the plain `check`.
#guard [Status.proven, .tested, .assumed, .unknown, .refuted].all fun s =>
  [[], ["h"]].all fun as => [Status.proven, .tested, .assumed, .unknown, .refuted].all fun lvl =>
    (check [⟨"x", s, "", "", [], as, none, none⟩] [⟨"x", lvl, none, none⟩] == .met) ==
      (Requirement.mk "x" lvl none none).holdsAllowing [] [⟨"x", s, "", "", [], as, none, none⟩]

-- Derivation under named assumptions. Tested evidence `t` and the assumption `h`: `derive`
-- gives `unknown`, `deriveUnder` gives `tested` under the name `h`.
private def underTested : Claim :=
  deriveUnder "x" "" "" [testClaim "t" .tested, testClaim "h" .assumed]
#guard underTested.status = .tested && underTested.assumptions = ["h"] &&
  underTested.premises = ["t", "h"]
#guard (derive "x" "" "" [testClaim "t" .tested, testClaim "h" .assumed]).status = .unknown
-- The plain check refuses it at `tested`, and the reason is the assumption; allowing `h` meets
-- `tested` and does not meet `proven`; allowing another name meets nothing.
#guard check [underTested] [⟨"x", .tested, none, none⟩] = .unmet [⟨"x", .tested, none, none⟩]
#guard (Requirement.mk "x" .tested none none).refusals [] [underTested] = [.assumptions ["h"]]
#guard checkAllowing [underTested] [{ claim := "x", required := .tested, allowed := ["h"] }] = []
#guard checkAllowing [underTested] [{ claim := "x", required := .proven, allowed := ["h"] }] =
  [{ claim := "x", required := .proven, allowed := ["h"] }]
#guard checkAllowing [underTested] [{ claim := "x", required := .tested, allowed := ["k"] }] =
  [{ claim := "x", required := .tested, allowed := ["k"] }]
-- A proof under `h`: `proven` under the name `h`, where `derive` gives `assumed`. With a test
-- too: `tested` under `h`, where `derive` gives `unknown`. Only assumptions: `proven` under
-- their names.
#guard (deriveUnder "x" "" "" [testClaim "p" .proven, testClaim "h" .assumed]).status = .proven &&
  (deriveUnder "x" "" "" [testClaim "p" .proven, testClaim "h" .assumed]).assumptions = ["h"] &&
  (derive "x" "" "" [testClaim "p" .proven, testClaim "h" .assumed]).status = .assumed
#guard (deriveUnder "x" "" ""
    [testClaim "p" .proven, testClaim "t" .tested, testClaim "h" .assumed]).status = .tested &&
  (deriveUnder "x" "" ""
    [testClaim "p" .proven, testClaim "t" .tested, testClaim "h" .assumed]).assumptions = ["h"] &&
  (derive "x" "" ""
    [testClaim "p" .proven, testClaim "t" .tested, testClaim "h" .assumed]).status = .unknown
#guard (deriveUnder "x" "" "" [testClaim "h" .assumed, testClaim "g" .assumed]).status = .proven &&
  (deriveUnder "x" "" "" [testClaim "h" .assumed, testClaim "g" .assumed]).assumptions =
    ["h", "g"]
-- An assumption does not establish what is not established: with an `unknown` premise the
-- conclusion is `unknown`, and with a refuted premise it is refuted, whatever the other is.
#guard (deriveUnder "x" "" "" [testClaim "u" .unknown, testClaim "h" .assumed]).status = .unknown
#guard [Status.proven, .tested, .assumed, .unknown, .refuted].all fun s =>
  (deriveUnder "x" "" "" [testClaim "a" s, testClaim "r" .refuted]).status = .refuted &&
    (deriveUnder "x" "" ""
      [testClaim "a" s, testClaim "h" .assumed, testClaim "r" .refuted]).status = .refuted
-- The named assumptions of a premise are carried with the id of an `assumed` premise.
#guard (deriveUnder "x" "" ""
  [⟨"p", .proven, "", "", [], ["g"], none, none⟩, testClaim "h" .assumed]).assumptions = ["g", "h"]
-- Deletion: with the refuted premise removed, the status rises, as for `derive`. A derivation
-- reads the premises it is given.
#guard (deriveUnder "x" "" "" [testClaim "t" .tested, testClaim "r" .refuted]).status = .refuted &&
  (deriveUnder "x" "" "" [testClaim "t" .tested]).status = .tested &&
  (derive "x" "" "" [testClaim "t" .tested, testClaim "r" .refuted]).status = .refuted &&
  (derive "x" "" "" [testClaim "t" .tested]).status = .tested
-- The flat status: what `derive` gives for these premises, and the status itself for a
-- conclusion that carries nothing.
#guard underTested.flatStatus = .unknown &&
  (deriveUnder "x" "" "" [testClaim "p" .proven, testClaim "h" .assumed]).flatStatus = .assumed &&
  (deriveUnder "x" "" "" [testClaim "p" .proven, testClaim "t" .tested]).flatStatus = .tested
-- For a `proven` premise that names `h`, the flat status (`assumed`) is below what `derive`
-- gives (`proven`): the conclusion does not say whether a premise was `assumed`.
#guard (deriveUnder "x" "" "" [⟨"p", .proven, "", "", [], ["h"], none, none⟩]).flatStatus = .assumed &&
  (derive "x" "" "" [⟨"p", .proven, "", "", [], ["h"], none, none⟩]).status = .proven
-- No premise: `unknown`, as for `derive`. `Requirement.satisfiedAllowing_deriveUnder_iff` needs a
-- premise: here its right side holds for every level, and `proven` is not met.
#guard (deriveUnder "x" "" "" []).status = .unknown &&
  !(Requirement.mk "x" .proven none none).holdsAllowing [] [deriveUnder "x" "" "" []]
-- `StrengthenedPlain` is not enough for `combineStatusUnder_mono`: the pair of the `example`
-- above lowers the status of the conclusion.
#guard (deriveUnder "x" "" "" [⟨"x", .proven, "", "", [], ["h"], none, none⟩]).status = .proven &&
  (deriveUnder "x" "" "" [⟨"x", .unknown, "", "", [], ["g"], none, none⟩]).status = .unknown
-- The status of a conclusion of `deriveUnder` read alone is not a guarantee. The worst case:
-- from the one premise `h`, `assumed`, the conclusion is `proven` under the name `h`. The level
-- alone (`holdsLevel`) accepts it at `proven`; `check` refuses it, and `checkAllowing` accepts it
-- only when `h` is allowed.
private def underAssumed : Claim := deriveUnder "x" "" "" [testClaim "h" .assumed]
#guard underAssumed.status = .proven && underAssumed.assumptions = ["h"] &&
  testRequirement.holdsLevel [underAssumed] &&
  check [underAssumed] [testRequirement] = .unmet [testRequirement] &&
  checkAllowing [underAssumed] [{ claim := "x", required := .proven }] ≠ [] &&
  checkAllowing [underAssumed] [{ claim := "x", required := .proven, allowed := ["k"] }] ≠ [] &&
  checkAllowing [underAssumed] [{ claim := "x", required := .proven, allowed := ["h"] }] = [] &&
  underAssumed.flatStatus = .assumed
-- `derive` does not flatten a conclusion of `deriveUnder`: it keeps `proven` or `tested`, with
-- the names.
#guard (derive "y" "" "" [underAssumed]).status = .proven &&
  (derive "y" "" "" [underAssumed]).assumptions = ["h"] &&
  (derive "y" "" "" [underTested]).status = .tested &&
  (derive "y" "" "" [underTested]).assumptions = ["h"]
-- `deriveFromUnder` reads every claim with a named id; a missing premise is refused.
#guard ((deriveFromUnder [testClaim "t" .tested, testClaim "h" .assumed] "x" "" ""
    ["t", "h"]).map (·.status)) = some .tested &&
  ((deriveFromUnder [testClaim "t" .tested, testClaim "h" .assumed, testClaim "o" .refuted]
    "x" "" "" ["t", "h"]).map (·.premises)) = some ["t", "h"] &&
  (deriveFromUnder [testClaim "t" .tested] "x" "" "" ["t", "h"]).isNone
-- A refuted record under the id of a premise is read wherever it stands: the conclusion is
-- refuted for both orders, and the requirement that allows `h` is not met. `deriveFrom` reads
-- every record with the id too: refuted for both orders.
#guard [[testClaim "t" .tested, testClaim "h" .assumed, testClaim "h" .refuted],
    [testClaim "t" .tested, testClaim "h" .refuted, testClaim "h" .assumed]].all fun cs =>
  match deriveFromUnder cs "x" "" "" ["t", "h"] with
  | none => false
  | some d => d.status = .refuted && d.assumptions = ["h"] && d.premises.length = 3 &&
      checkAllowing [d] [{ claim := "x", required := .tested, allowed := ["h"] }] ≠ []
#guard ((deriveFrom [testClaim "t" .tested, testClaim "h" .assumed, testClaim "h" .refuted]
    "x" "" "" ["t", "h"]).map (·.status)) = some .refuted &&
  ((deriveFrom [testClaim "t" .tested, testClaim "h" .refuted, testClaim "h" .assumed]
    "x" "" "" ["t", "h"]).map (·.status)) = some .refuted
-- A repeated id, and the order of the ids, change nothing: the status and the list carried
-- are the same, with no name repeated. Two `assumed` records under one id give its name twice.
#guard [["t", "h"], ["h", "t"], ["t", "h", "h", "t"]].all fun ids =>
  match deriveFromUnder [testClaim "t" .tested, testClaim "h" .assumed] "x" "" "" ids with
  | none => false
  | some d => d.status = .tested && d.assumptions = ["h"] && d.premises = ["t", "h"]
#guard ((deriveFromUnder [testClaim "h" .assumed, testClaim "h" .assumed] "x" "" ""
    ["h"]).map (·.assumptions)) = some ["h", "h"]
-- Subjects and ranges under named assumptions. `deriveUnder` states no subject and no range:
-- with a premise about a subject, or over a range, its conclusion is `unknown`, and `refuted`
-- when that premise is refuted. `deriveFromUnder` reads a claim about a subject, where
-- `deriveFrom` refuses the id.
#guard (deriveUnder "x" "" "" [testClaimAbout "p" "gpu" .proven, testClaim "h" .assumed]).status
    = .unknown &&
  (deriveUnder "x" "" "" [testClaimOver 0 10 .tested, testClaim "h" .assumed]).status = .unknown &&
  (deriveUnder "x" "" "" [testClaimAbout "p" "gpu" .refuted, testClaim "h" .assumed]).status
    = .refuted &&
  (deriveUnder "x" "" "" [testClaimAbout "p" "gpu" .proven]).premises = ["p@gpu"]
#guard ((deriveFromUnder [testClaimAbout "p" "gpu" .proven, testClaim "h" .assumed] "x" "" ""
    ["p", "h"]).map (·.status)) = some .unknown &&
  (deriveFrom [testClaimAbout "p" "gpu" .proven, testClaim "h" .assumed] "x" "" ""
    ["p", "h"]).isNone
-- The check with allowed assumptions reads the status of the claim itself. Read as a support, a
-- claim about a subject is `unknown` (`Claim.support`), and would meet no requirement for
-- `tested`; the hypothesis of `Requirement.satisfiedAllowing_iff_meets_support` excludes it.
#guard ({ testClaimAbout "x" "gpu" .tested with assumptions := ["h"] } : Claim).support.status
    = .unknown &&
  checkAllowing [{ testClaimAbout "x" "gpu" .tested with assumptions := ["h"] }]
    [{ claim := "x", required := .tested, subject := some "gpu", allowed := ["h"] }] = []

/-! ## Six requirement examples

Each example is a requirement, the claims that meet it, and the nearest claims that are refused,
with the reason of the refusal. They use the model alone. The ids are opaque to the model: what
a claim says (that a result is exact, that an error is at most two ulp) is the proposition that
its id names, and the model compares ids for equality only. -/

/-- A claim with the id `id`, the status `s` and the named assumptions `as`. -/
private def exClaim (id : String) (s : Status) (as : List String := []) : Claim :=
  ⟨id, s, "", "", [], as, none, none⟩
/-- Whether the claims `cs` meet the requirement `r` under the assumptions that `r` allows. -/
private def exMet (cs : List Claim) (r : AllowingRequirement) : Bool := checkAllowing cs [r] = []
/-- The reasons why the claims `cs` do not meet `r` under the assumptions that `r` allows. -/
private def exWhy (cs : List Claim) (r : AllowingRequirement) : List Refusal :=
  r.toRequirement.refusals r.allowed cs

-- 1. Exact, proven, no assumption. A requirement with no allowed list is the plain check
-- (`check_met_iff_checkAllowing_nil`).
private def ex1 : AllowingRequirement := { claim := "exact_result", required := .proven }
#guard exMet [exClaim "exact_result" .proven] ex1 &&
  testMet [exClaim "exact_result" .proven] ex1.toRequirement
-- Refused: a proof that names `h`; a conclusion of `deriveUnder` that is `proven` under `h`; a
-- test; an assumption.
#guard !exMet [exClaim "exact_result" .proven ["h"]] ex1 &&
  exWhy [exClaim "exact_result" .proven ["h"]] ex1 = [.assumptions ["h"]]
private def ex1Under : Claim :=
  deriveUnder "exact_result" "" "" [exClaim "exact_of_h" .proven, exClaim "h" .assumed]
#guard ex1Under.status = .proven && ex1Under.assumptions = ["h"] && !exMet [ex1Under] ex1 &&
  !testMet [ex1Under] ex1.toRequirement && exWhy [ex1Under] ex1 = [.assumptions ["h"]]
#guard !exMet [exClaim "exact_result" .tested] ex1 &&
  exWhy [exClaim "exact_result" .tested] ex1 = [.level .tested]
#guard !exMet [exClaim "exact_result" .assumed] ex1 &&
  exWhy [exClaim "exact_result" .assumed] ex1 = [.level .assumed, .assumptions ["exact_result"]]

-- 2. An error bound with a named rounding assumption: "`proven`, allowing
-- `round_to_nearest_even`". Met by the conclusion of `deriveUnder` from a proven theorem and
-- the assumed claim `round_to_nearest_even`.
private def ex2 : AllowingRequirement :=
  { claim := "error_le_2ulp", required := .proven, allowed := ["round_to_nearest_even"] }
private def ex2Rounding : Claim := exClaim "round_to_nearest_even" .assumed
private def ex2Bound : Claim :=
  deriveUnder "error_le_2ulp" "" "" [exClaim "error_le_2ulp_of_rne" .proven, ex2Rounding]
#guard ex2Bound.status = .proven && ex2Bound.assumptions = ["round_to_nearest_even"] &&
  exMet [ex2Bound] ex2
-- Refused: with the further assumption `fma_contracted`; a tested bound; a requirement that
-- allows another name; the plain check.
#guard exWhy [deriveUnder "error_le_2ulp" "" ""
    [exClaim "error_le_2ulp_of_rne" .proven, ex2Rounding, exClaim "fma_contracted" .assumed]] ex2
  = [.assumptions ["fma_contracted"]]
#guard exWhy [deriveUnder "error_le_2ulp" "" ""
    [exClaim "error_le_2ulp_measured" .tested, ex2Rounding]] ex2 = [.level .tested]
#guard exWhy [ex2Bound] { ex2 with allowed := ["round_toward_zero"] } =
  [.assumptions ["round_to_nearest_even"]]
#guard !testMet [ex2Bound] ex2.toRequirement
-- The model does not order bounds: ids are opaque, so a claim `error_le_1ulp` does not meet the
-- requirement on `error_le_2ulp`, although one ulp is at most two.
private def ex2OneUlp : Claim :=
  deriveUnder "error_le_1ulp" "" "" [exClaim "error_le_1ulp_of_rne" .proven, ex2Rounding]
#guard ex2OneUlp.status = .proven && exWhy [ex2OneUlp] ex2 = [.noClaim]
-- The way to state it in the model: a derived claim `error_le_2ulp` whose premises are the claim
-- `error_le_1ulp` and the step from one bound to the other, which is itself a premise. The
-- assumption of the premise is carried.
#guard exMet [ex2OneUlp, deriveUnder "error_le_2ulp" "" ""
    [ex2OneUlp, exClaim "le_1ulp_imp_le_2ulp" .proven]] ex2 &&
  !exMet [ex2OneUlp, deriveUnder "error_le_2ulp" "" ""
    [ex2OneUlp, exClaim "le_1ulp_imp_le_2ulp" .unknown]] ex2

-- 3. A guarantee over a stated input range only: `proven` over 0 ≤ x ≤ 255.
private def ex3Range (lo hi : Int) : Option Domain := some ⟨[("x", ⟨lo, hi⟩)]⟩
private def ex3 : AllowingRequirement :=
  { claim := "result_in_bounds", required := .proven, domain := ex3Range 0 255 }
private def ex3Claim (lo hi : Int) (s : Status) (as : List String := []) : Claim :=
  { exClaim "result_in_bounds" s as with domain := ex3Range lo hi }
#guard exMet [ex3Claim 0 1000 .proven] ex3
-- Refused: a proof over [0, 100]; a proof that states no range; two proofs over [0, 100] and
-- [100, 255] (there is no union); a proof over [0, 1000] with a refutation over [200, 210].
#guard exWhy [ex3Claim 0 100 .proven] ex3 = [.noCover]
#guard exWhy [exClaim "result_in_bounds" .proven] ex3 = [.noCover]
#guard exWhy [ex3Claim 0 100 .proven, ex3Claim 100 255 .proven] ex3 = [.noCover]
#guard exWhy [ex3Claim 0 1000 .proven, ex3Claim 200 210 .refuted] ex3 = [.level .refuted]
-- Met again when the refutation is over [300, 400], provably elsewhere.
#guard exMet [ex3Claim 0 1000 .proven, ex3Claim 300 400 .refuted] ex3
-- The range and the allowed assumptions together: a proof over [0, 1000] under `h` meets the
-- requirement that allows `h` and not the plain one; a proof under `h` over a range that does
-- not cover is not looked at; an applicable refutation fails the requirement whatever is
-- allowed.
#guard exMet [ex3Claim 0 1000 .proven ["h"]] { ex3 with allowed := ["h"] } &&
  exWhy [ex3Claim 0 1000 .proven ["h"]] ex3 = [.assumptions ["h"]] &&
  exMet [ex3Claim 0 1000 .proven, ex3Claim 0 100 .proven ["h"]] ex3 &&
  exWhy [ex3Claim 0 1000 .proven ["h"], ex3Claim 200 210 .refuted ["h"]]
    { ex3 with allowed := ["h"] } = [.level .refuted] &&
  !exMet [ex3Claim 0 1000 .proven ["h"], ex3Claim 200 210 .refuted ["h"]]
    { ex3 with allowed := ["h"] }

-- 4. Measured evidence is allowed: the level `tested`. Met by a test and by a proof.
private def ex4 : AllowingRequirement := { claim := "matches_reference", required := .tested }
#guard exMet [exClaim "matches_reference" .tested] ex4 &&
  exMet [exClaim "matches_reference" .proven] ex4
-- Refused: an assumption; no evidence; a test under `h`, which is met only when `h` is allowed.
#guard exWhy [exClaim "matches_reference" .assumed] ex4 =
    [.level .assumed, .assumptions ["matches_reference"]] &&
  exWhy [exClaim "matches_reference" .unknown] ex4 = [.level .unknown] &&
  exWhy [exClaim "matches_reference" .tested ["h"]] ex4 = [.assumptions ["h"]] &&
  exMet [exClaim "matches_reference" .tested ["h"]] { ex4 with allowed := ["h"] } &&
  !exMet [exClaim "matches_reference" .tested ["h"]] { ex4 with allowed := ["g"] }

-- 5. Two subjects need different evidence for one id: `proven` about `cpu`, and `tested`
-- allowing `driver_conforms` about `gpu`.
private def ex5Cpu : AllowingRequirement :=
  { claim := "matches_model", required := .proven, subject := some "cpu" }
private def ex5Gpu : AllowingRequirement :=
  { claim := "matches_model", required := .tested, subject := some "gpu",
    allowed := ["driver_conforms"] }
private def ex5Claim (subject : String) (s : Status) (as : List String := []) : Claim :=
  { exClaim "matches_model" s as with subject := some subject }
#guard checkAllowing
  [ex5Claim "cpu" .proven, ex5Claim "gpu" .tested ["driver_conforms"]] [ex5Cpu, ex5Gpu] = []
-- Refused: the proof about `cpu` alone (evidence is not reused for another subject, although
-- `proven` is above `tested`); a test about `cpu`; claims that name no subject, for both; a
-- further assumption about `gpu`.
#guard checkAllowing [ex5Claim "cpu" .proven] [ex5Cpu, ex5Gpu] = [ex5Gpu] &&
  exWhy [ex5Claim "cpu" .proven] ex5Gpu = [.noClaim]
#guard checkAllowing
  [ex5Claim "cpu" .tested, ex5Claim "gpu" .tested ["driver_conforms"]] [ex5Cpu, ex5Gpu]
  = [ex5Cpu]
#guard checkAllowing
  [exClaim "matches_model" .proven, exClaim "matches_model" .tested ["driver_conforms"]]
  [ex5Cpu, ex5Gpu] = [ex5Cpu, ex5Gpu]
#guard exWhy [ex5Claim "gpu" .tested ["driver_conforms", "vendor_extension"]] ex5Gpu =
  [.assumptions ["vendor_extension"]]
-- What the model does not express here: the claim about `gpu` under `driver_conforms` is issued
-- as it is. It cannot be derived: `deriveUnder` states no subject, and `deriveAbout` counts an
-- `assumed` premise in the level, so both give `unknown`.
#guard (deriveUnder "matches_model" "" ""
    [ex5Claim "gpu" .tested, exClaim "driver_conforms" .assumed]).status = .unknown &&
  (deriveAbout (some "gpu") none "matches_model" "" ""
    [ex5Claim "gpu" .tested, exClaim "driver_conforms" .assumed]).status = .unknown

-- 6. Missing evidence is refused: no claim, and a claim for another id.
private def ex6 : AllowingRequirement := { claim := "no_overflow", required := .proven }
#guard exWhy [] ex6 = [.noClaim] && exWhy [exClaim "other" .proven] ex6 = [.noClaim]
-- Deletion. Two records were issued, one of them refuted. Without an inventory, removing the
-- refuted record turns unmet into met: the stated counterexample
-- (`Requirement.satisfied_of_refutation_deleted`).
private def ex6Issued : List Claim :=
  [exClaim "no_overflow" .proven, exClaim "no_overflow" .refuted]
#guard !exMet ex6Issued ex6 && exMet [exClaim "no_overflow" .proven] ex6 &&
  check ex6Issued [ex6.toRequirement] = .unmet [ex6.toRequirement] &&
  check [exClaim "no_overflow" .proven] [ex6.toRequirement] = .met
-- Against the inventory of the two records, it stays unmet, under both checks.
private def ex6Inventory : ClaimInventory := fun id subject =>
  if id == "no_overflow" && subject == none then 2 else 0
#guard checkComplete ex6Inventory ex6Issued [ex6.toRequirement] = .unmet [ex6.toRequirement] &&
  checkComplete ex6Inventory [exClaim "no_overflow" .proven] [ex6.toRequirement] =
    .unmet [ex6.toRequirement] &&
  checkAllowingComplete ex6Inventory ex6Issued [ex6] = [ex6] &&
  checkAllowingComplete ex6Inventory [exClaim "no_overflow" .proven] [ex6] = [ex6] &&
  checkAllowingComplete ex6Inventory
    [exClaim "no_overflow" .proven, exClaim "no_overflow" .proven] [ex6] = []

-- Four notions that stay separate.
-- (a) What is claimed (that the result is exact) and (b) the tolerance (two ulp) are in the
-- proposition that the id of a claim names: the requirement on `error_le_2ulp` reads no claim
-- with another id, whatever its status.
#guard exWhy [exClaim "exact_result" .proven, exClaim "error_le_1ulp" .proven] ex2 = [.noClaim]
-- (c) The level and the allowed assumptions are in the requirement: one claim, four
-- requirements on its id, two verdicts.
#guard [(Status.proven, ["round_to_nearest_even"]), (.proven, []), (.tested, []),
    (.tested, ["round_to_nearest_even"])].map (fun (lvl, allowed) =>
      exMet [ex2Bound] { ex2 with required := lvl, allowed := allowed }) =
  [true, false, false, true]
-- (d) An optimisation target ("the fastest") is not a requirement. Two candidates that both
-- meet the profile get the same verdict, and nothing in the verdict orders them. A bound on a
-- cost can be a claim and a requirement ("at most 40 cycles", by its id); "the least cost
-- among the candidates" compares candidates, and the check reads one set of claims. Choosing
-- between sets of claims that are all met is outside this model.
private def exCandidateA : List Claim :=
  [exClaim "exact_result" .proven, exClaim "matches_reference" .tested,
   exClaim "cycles_le_40" .tested]
private def exCandidateB : List Claim :=
  [exClaim "exact_result" .proven, exClaim "matches_reference" .proven,
   exClaim "cycles_le_40" .tested, exClaim "cycles_le_12" .tested]
#guard checkAllowing exCandidateA [ex1, ex4, { claim := "cycles_le_40", required := .tested }]
    = [] &&
  checkAllowing exCandidateB [ex1, ex4, { claim := "cycles_le_40", required := .tested }] = []

end
