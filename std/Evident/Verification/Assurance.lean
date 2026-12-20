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
* `Domain`, a range of inputs that a claim may state and a requirement may ask for, with the
  tests `Domain.sub`, `Domain.disjoint` and `Domain.same`, the normal form `Domain.wellFormed`
  on which the tests of inclusion are complete, and `Requirement.SatisfiedWith`,
  the one definition of "satisfied" of which the three readings of a requirement are instances
  (the section "Ranges" below);
* `ClaimInventory` and `checkComplete`, the same check against the issuer's count of the
  records for each id and subject, which detects a removed record (the section "Completeness
  against an inventory" below), and `ContentInventory` and `checkContent`, the same check against
  what the records are, which also detects a changed record (the section "Completeness against a
  content inventory" below, with its own list of theorems), and `IdInventory` and
  `checkIdContent`, a draft of the same check against an inventory per id over every subject,
  which can say that an id has no inventory (its subsection "An inventory per id, over every
  subject");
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
* `combineStatusUnder`, `deriveUnder`, `deriveFromUnder` and `Claim.flatStatus`, the conclusion
  of a step whose `assumed` premises are read as names and not as a level (the section
  "Derivation under named assumptions" below, with its own list of theorems and limits).

## Derivation under named assumptions, in short

`derive` counts an `assumed` premise twice: in the status of the conclusion, by the meet, and
as a named assumption. Tested evidence that relies on a named assumption is then `unknown`.
`deriveUnder` counts it once, as a name: the status is the meet of the statuses of the other
premises, and the assumptions are those of `derive`. `derive` is unchanged, and it is the
flattened view of `deriveUnder`: never stronger (`combineStatus_le_combineStatusUnder`), and
what `Claim.flatStatus` reads from the conclusion of `deriveUnder` when every premise that names
an assumption is `assumed` and no premise has the id of the conclusion
(`flatStatus_deriveUnder`; without that, at most it: `flatStatus_deriveUnder_le`). Two
properties are proven:

* the assumptions are kept while the level is handled: the conclusion carries exactly what its
  premises carry (`mem_deriveUnder_carried`), and, with at least one premise, none of which has
  the id of the conclusion, its status reaches a level exactly when every premise is `assumed`
  or reaches it, and no premise names a subject or states a range unless the level is `unknown`
  or `refuted` (`le_deriveUnder_status_iff`); for no premise it is `unknown`, and with a
  premise that has the id of the conclusion it is at most `unknown`
  (`deriveUnder_status_le_unknown_of_self`);
* an assumption that is not allowed is never an unconditional guarantee: the plain `check`
  refuses the conclusion when a premise carries an assumption
  (`Requirement.not_satisfied_deriveUnder`), `checkAllowing` refuses it when a premise carries
  one outside the allowed list (`Requirement.not_satisfiedAllowing_deriveUnder`), and what is
  allowed never raises the level (`Requirement.SatisfiedAllowing.le_premise_of_deriveUnder`,
  `Requirement.satisfiedAllowing_deriveUnder_iff`). These are stated for the requirements that
  read the conclusion as a supporting claim: those on its id that name no subject and ask for
  no range. For the others: the conclusion supports no requirement that names a subject or
  asks for a range (`Requirement.not_supports_deriveUnder`), and it serves no requirement at
  all, under the plain condition when a premise carries an assumption and under an allowed
  list when a premise carries one outside it (`Requirement.not_serves_deriveUnder_of_carried`,
  `Requirement.not_serves_deriveUnder_of_not_allowed`). Another claim of the list may still
  serve such a requirement: that is a guarantee of that claim, not of the conclusion.

Limits. The status of a conclusion of `deriveUnder`, read alone, is not a guarantee: the
definitions that accept a claim by its status without reading what it carries
(`Requirement.SatisfiedLevel`, `Requirement.holdsLevel`, `Requirement.SatisfiedById`) accept
the conclusion "`proven`, under `h`" at the level `proven`, and `derive` applied to such a
conclusion keeps `proven` or `tested` with the names. `check`, `checkAllowing` and their
inventory forms are the readings that are guarantees. Generated output has no field for the
names (a manifest of evidentc records a status and no assumptions), so no generator may emit a
claim built with `deriveUnder` that carries a name: the single status that may be written is
`Claim.flatStatus`, in a record that is then another record than the conclusion; nothing here
enforces that. A premise with the id of the conclusion is refused: it makes `deriveUnder` at
most `unknown`, and `deriveFromUnder` gives no conclusion when that id is among the ids named
(`deriveFromUnder_eq_none_of_self`). Only the ids of the premises are compared: a premise with
another id that names the id of the conclusion among its assumptions is not seen, in one step
or more, and the caller has to derive in an order without one. Allowing a name
is the decision of the requirement: no check looks up the status of the assumption named, so a
refuted record of it in the same list does not make the check fail, unless the conclusion was
derived with `deriveFromUnder` from that list (`deriveFromUnder_refuted`) or a requirement for
a level above `refuted` is put on the assumption. The conclusion names no subject and states no range, and a premise that
names a subject or states a range makes it at most `unknown`; a derivation under named assumptions
whose conclusion is about a subject or over a range is not defined. `deriveFromUnder` reads
every claim with a named id, whatever its subject and its range, so a refuted record of a
premise is not hidden, and it gives no conclusion when a named id has no claim without a
subject. An assumption is a string, and nothing checks that an allowed name denotes the
assumption that the reader has in mind. Removing a refuted premise raises the status of the
conclusion, as for `derive`. The section below states each limit, with a `#guard` for the
limits that an example can show.

## The level and the allowed assumptions

A requirement asks two independent things of a claim: that its status reach a level, and that
it carry no assumption outside a list that the requirement allows. `check` allows none;
`checkAllowing` allows exactly the names that each requirement lists. For claims and
requirements that state no range, the two are asked of every claim that the requirement reads
(the claims with its id and its subject, `Requirement.Reads`;
`Requirement.satisfied_iff_satisfiedByKey`); with ranges, of the records over one range that
covers the asked one (the section "Ranges" below). Asking for the level `assumed` allows no
assumption: under `check`, a claim whose status is `assumed` carries its own id, so it serves no
requirement, one for `assumed`, `unknown` or `refuted` included
(`Requirement.not_satisfied_of_assumed`).

The table below is computed (the `#guard`s on `tableRow` at the end of this file). A row is one
claim with the id `x`, no subject and no range, read by a requirement on `x` that names no
subject and asks for no range: its status, and whether it names the assumption `h`. The table
is the same for a claim and a requirement about one subject (a `#guard` there). A column is the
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
`Requirement.SatisfiedAllowing.satisfiedLevel`. The constructor `Strengthened.cons` gained a
hypothesis: the stronger claim carries no assumption that the weaker did not. `Strengthened` is
therefore a smaller relation than before, and a monotonicity theorem stated with it, `check_mono`
or a user's own, now assumes that as well: it no longer covers a pair in which a claim gains an
assumption. Both `Strengthened.cons` and `StrengthenedPlain.cons` also ask that the two claims
name the same subject.

## Ranges

A claim may state the range of inputs that it is about (`Claim.domain`), and a requirement the
range that it asks for (`Requirement.domain`). A range (`Domain`) is a list of constraints
`lo ≤ variable ≤ hi` on integer variables, all of which hold; a variable that is not listed is
unconstrained. Stating no range is not "every input": it is a case of its own, matched exactly,
as the subject is.

Two tests compare ranges, and both are sufficient only: `Domain.sub D E`, "every input of `D`
is in `E`" (`Domain.sub_sound`), and `Domain.disjoint D E`, "no input is in both"
(`Domain.disjoint_sound`). When a test answers `false`, nothing is known. "The same range" is
`Domain.same`: each is inside the other, by `Domain.sub`. It is an equivalence
(`Domain.same_refl`, `Domain.same_symm`, `Domain.same_trans`).

A range is well-formed (`Domain.wellFormed`) when no variable is constrained twice and no
interval is empty. Every box with an input can be written so, and a well-formed range has an
input (`Domain.exists_holds_of_wellFormed`). On well-formed ranges the tests of inclusion are
complete: `Domain.sub D E` answers `true` exactly when every input of a well-formed `D` is in
`E` (`Domain.sub_complete`), and `Domain.same` exactly when two well-formed ranges have the same
inputs (`Domain.same_iff_of_wellFormed`). The checks compare well-formed ranges only, and refuse
the others (`Requirement.WellRanged`).

A requirement is satisfied (`Requirement.SatisfiedWith`, of which `Requirement.Satisfied`,
`Requirement.SatisfiedLevel` and `Requirement.SatisfiedAllowing` are instances) when:

1. the range of some claim serves it (`Requirement.Serves`). A claim *supports* the requirement
   when it has its id and its subject and its range covers the asked one
   (`Requirement.Supports`: both state none, or `Domain.sub` places the asked range inside the
   stated one). Its range *serves* when that claim meets the condition of the reading (it
   reaches the level, and carries no assumption, or none outside the allowed list), and so does
   every claim with the id and the subject over the same range;
2. no refutation applies (`Requirement.Refutes`): a refuted claim with the id and the subject
   applies unless `Domain.disjoint` places its range elsewhere than the asked one. A refuted
   claim that states no range applies to every requirement that reads it, and every refuted
   claim that a requirement with no range reads applies to it. A requirement for the level
   `refuted`, which every status reaches, is excepted;
3. the ranges compared are well-formed (`Requirement.WellRanged`): the range that the
   requirement asks for, and the range of every claim with its id and its subject. A
   requirement over a range that is not well-formed is not satisfied
   (`Requirement.not_satisfiedWith_of_illFormed`), and a claim with the id and the subject over
   such a range makes it not satisfied, whatever that claim and the others say
   (`Requirement.not_satisfiedWith_of_illFormed_claim`): a record that cannot be compared is
   not skipped. The reason reported is `Refusal.illFormedRange`
   (`Requirement.illFormedRange_mem_refusals`).

What follows, by theorem, for the three readings:

* a record that does not meet the condition defeats the range that it is over, and no other. A
  test over `[0, 20]` beside a proof over `[0, 10]` does not fail a requirement for `proven`
  over `[2, 5]`: adding a claim that is not a refutation that applies and that is over the
  range of no supporting claim keeps "satisfied"
  (`Requirement.SatisfiedWith.cons_of_other_range`). A test over `[0, 10]` beside that proof
  does fail it: contradictory records over one range are not ignored
  (`Requirement.not_serves_of_not_good`, `Requirement.not_satisfiedWith_of_not_good`), however
  the equal ranges are written (`Requirement.not_satisfiedWith_of_not_good_of_same_points`);
* a refutation that applies fails the requirement whatever supports it, also when its range
  only overlaps the asked one (`Requirement.not_satisfiedWith_of_refutes`), and a refuted claim
  over a range with an input in the asked range applies (`Requirement.refutes_of_overlap`); a
  claim whose well-formed range is provably elsewhere than a non-empty asked range changes
  nothing (`Requirement.satisfiedWith_cons_of_disjoint`);
* narrowing the asked range to a well-formed range keeps "satisfied"
  (`Requirement.SatisfiedWith.narrow`);
* evidence is not reused beyond its range (`Requirement.not_satisfiedWith_of_no_claim_over`,
  `Requirement.not_satisfiedWith_of_claims_without_domain`,
  `Requirement.not_satisfiedWith_of_only_claims_over`), and a satisfied requirement over a
  range has a claim that meets the condition over a range that contains every asked input
  (`Requirement.SatisfiedWith.exists_covering`);
* with no range on any claim and none on the requirement, each reading is what it was before
  claims could state a range, with no other hypothesis
  (`Requirement.satisfied_iff_satisfiedByKey`, `Requirement.satisfiedLevel_iff_satisfiedByKey`,
  `Requirement.satisfiedAllowing_iff_satisfiedByKey`, `check_met_iff_of_no_domain`,
  `Requirement.refusals_eq_of_no_domain`).

Adding a claim can turn "met" into "unmet": a refutation that applies, a record over the
range that serves that does not meet the condition, or a record over a range that is not
well-formed. Removing a claim can turn "unmet" into "met": any of those three records. The
inventory detects a removal, and counts every record
with the id and the subject whatever its range (the section "Completeness against an
inventory").

The limits:

* a range must be written in the well-formed way: each variable constrained once, no empty
  interval. A requirement that compares another writing is not satisfied, although the inputs
  may be those of a well-formed range: `0 ≤ v ≤ 10` with `5 ≤ v ≤ 20` is refused, and is to be
  written `5 ≤ v ≤ 10`. An empty range cannot be stated;
* on ranges that are not well-formed the tests are not complete. `Domain.sub` answers `false`
  for some range inside another: an empty range, and a range of which a constraint follows only
  from two constraints of the other on one variable together. `Domain.same` answers `false` for
  such ranges with the same inputs, which would make a check not compare two records over equal
  ranges; this is why they are refused, and with them refused no wrong answer of a test on
  ranges turns "unmet" into "met" (`Requirement.not_satisfied_of_range_not_recognised`,
  `Requirement.not_satisfiedWith_of_not_good_of_same_points`);
* `Domain.disjoint` is proven sound (`Domain.disjoint_sound`) and its completeness on
  well-formed ranges is not proven here. Its `false` for two ranges with no common input is on
  the refusing side: a refutation applies;
* there is no union of ranges: two claims that cover the asked range only together do not
  support it;
* a refutation is never set aside because a stronger record exists over its range or over a
  wider one, only because its range is provably elsewhere;
* a derivation does not select a premise by its range: `deriveFromAbout` reads every record
  with the id and the subject of a premise, and the conclusion over a range is at most
  `unknown` unless every premise states a range that `Domain.sub` places around it
  (`deriveAbout_status_le_unknown`), and when its range or the range of a premise is not
  well-formed (`deriveAbout_status_le_unknown_of_illFormed`,
  `deriveAbout_status_le_unknown_of_illFormed_premise`). A conclusion of `derive`, which states
  no range, is at most `unknown` when a premise states one
  (`derive_status_le_unknown_of_domain`);
* a claim over a range becomes a support that is at most `unknown`
  (`Claim.support_status_le_unknown_of_domain`): conclusions with supports carry no range.

Migration from claims and requirements without ranges. `Claim` and `Requirement` each gained a
last field, `domain`, with the default `none`: a literal written with the anonymous
constructor needs one more `none`. `deriveAbout` and `deriveFromAbout` take the range of the
conclusion as a positional argument, `domain`, after the subject: a call written before ranges
does not compile, and passes `none` there to state no range. Verdicts on claims and
requirements that state no range are unchanged. These statements changed, because each is false
once claims can state a range:
`Requirement.not_satisfied_of_carried`, `Requirement.not_satisfied_of_assumed`,
`Requirement.not_satisfied_of_assumptions`, `Requirement.not_satisfiedAllowing_of_not_allowed`
and `Requirement.not_satisfiedAllowing_of_assumed` ask that every supporting claim be over the
range of the claim named; `Requirement.not_satisfied_of_refuted` and
`Requirement.not_satisfiedAllowing_of_refuted` ask that the range of the refuted claim be not
provably elsewhere; each of the seven has its earlier statement, for claims or a requirement
that state no range, under its name followed by `_of_no_domain`;
`Requirement.Satisfied.satisfiedFirst` asks that the supporting claims be
over one range, and `Requirement.SatisfiedFirst` reads the first supporting claim;
`Requirement.satisfied_iff_satisfiedFirst` and `Requirement.satisfied_iff_satisfiedFirst_of_keys`
conclude that the requirement is satisfied exactly when the first-claim reading holds and the
ranges are well-formed;
`Requirement.satisfiedLevel_iff_satisfiedById`, `Requirement.satisfied_iff_satisfiedById`,
`Requirement.satisfiedAllowing_iff_meets_support`, `Claim.support_of_no_subject`,
`Conclusion.ofClaim_of_no_subject` and `deriveSupports_ofClaim` ask that no range be stated;
`Strengthened.cons` and `StrengthenedPlain.cons` ask that the two claims state the same range,
written the same, and `StrengthenedPlain.cons` that a claim that is not refuted be not replaced
by a refuted one, so that `Strengthened.exists_of_mem_left`,
`Strengthened.exists_of_mem_right`, `StrengthenedPlain.exists_of_mem_left` and
`StrengthenedPlain.exists_of_mem_right` conclude those too;
`StrengthenedPlain.of_satisfied_imp` asks that the two claims have the same subject and the
same range, that the range be well-formed, and that the second be not refuted unless the first
is; `Strengthened.of_satisfiedAllowing_imp` asks that the two claims have the same range and
that it be well-formed; `Requirement.satisfiedAllowing_iff` unfolds to the definition with
ranges;
`Requirement.level_mem_refusals` and `Requirement.assumptions_mem_refusals` report a supporting
claim when no range serves, and a refutation that applies; `Refusal` gained `noCover` and
`illFormedRange`.

What is proven, by theorem:

* the precedence is a partial order and not total: `Status.le_refl`, `Status.le_trans`,
  `Status.le_antisymm`, `Status.not_total`;
* a conclusion is never stronger than any premise, and it is the strongest status with
  that property: `combineStatus_le`, `le_combineStatus`;
* a conclusion carries every assumption of its premises, and the id of every `assumed`
  premise: `combineAssumptions_superset`, `combineAssumptions_assumed`;
* a refuted premise makes the conclusion refuted: `combineStatus_refuted`;
* the check is sound and complete: `check_met_iff`, `check_unmet_iff`;
* the check allows no assumption: a claim that is `assumed`, or that names an assumption,
  serves no requirement and defeats the range that it is over, so it fails a requirement that
  reads it, whatever the level required, when every supporting claim is over its range, as is
  the case when no claim states a range
  (`Requirement.not_satisfied_of_assumed`, `Requirement.not_satisfied_of_assumptions`); it is
  `checkAllowing` with nothing allowed (`Requirement.satisfied_iff_satisfiedAllowing_nil`,
  `checkAllowing_nil`, `check_met_iff_checkAllowing_nil`), so what it accepts is accepted under
  every allowed list (`Requirement.Satisfied.satisfiedAllowing`); it is at most as permissive as
  the level alone (`Requirement.Satisfied.satisfiedLevel`), and the same when no claim that the
  requirement reads carries an assumption (`Requirement.satisfied_iff_satisfiedLevel`);
* strengthening evidence never turns "met" into "unmet": `check_mono`, `checkAllowing_mono`,
  where a stronger claim has the same id, subject and range, a status at least as strong, and
  carries no assumption that the weaker did not (`Strengthened`). The plain check needs less:
  of a claim that carries nothing, that what replaces it carries nothing and is at least as
  strong, and of every claim, that it is not replaced by a refuted one unless it is refuted
  (`StrengthenedPlain`, `check_mono_plain`; implied by `Strengthened`: `Strengthened.plain`).
  It is not enough for `checkAllowing` (an `example` at the end of this file). Each relation
  pairs claims of the same id, subject and range position by position. For one claim replaced
  by one of the same id and range, the conditions of `Strengthened` are necessary, the same
  subject included (`Strengthened.of_satisfiedAllowing_imp`); for one claim replaced by one of
  the same id, subject and range, the condition of `StrengthenedPlain` on a claim that carries
  nothing is necessary (`StrengthenedPlain.of_satisfied_imp`). That is all that is proven of
  their minimality. `StrengthenedPlain` is not the weakest relation on lists under which the
  plain check is monotone: the check is monotone on pairs of lists that it does not relate
  (`StrengthenedPlain.not_of_satisfied_imp`,
  `StrengthenedPlain.not_of_satisfied_imp_of_id_ne`,
  `StrengthenedPlain.not_of_satisfied_imp_of_subject_ne`); whether `Strengthened` is the
  weakest for `checkAllowing` is not stated here;
* a requirement reads every claim with its id and its subject, so the verdict does not depend
  on the order of the claims (`Requirement.satisfied_perm`, `check_perm`) and a refuted claim
  that it reads, whose range is not provably elsewhere, fails the requirement
  (`Requirement.not_satisfied_of_refuted`); when the supporting claims are over one range this
  is at most as permissive as reading the first supporting claim
  (`Requirement.Satisfied.satisfiedFirst`), and when ids are pairwise distinct it is that
  reading with the ranges well-formed (`Requirement.satisfied_iff_satisfiedFirst`);
* the subject is matched exactly: a requirement that names a subject is not satisfied by
  claims about other subjects or about none (`Requirement.not_satisfied_of_no_claim_about`),
  a requirement that names no subject is not satisfied by claims that name one
  (`Requirement.not_satisfied_of_only_claims_about`), and a claim that a requirement does
  not read, refuted or not, does not change its verdict
  (`Requirement.satisfied_cons_of_not_reads`, `Requirement.satisfied_cons_of_subject_ne`);
  when no claim and no requirement names a subject or states a range, the level is reached
  exactly when it is under the reading by id alone
  (`Requirement.satisfiedLevel_iff_satisfiedById`), and the
  verdict is that one when no claim that the requirement reads carries an assumption
  (`Requirement.satisfied_iff_satisfiedById`);
* the check against an inventory is sound and complete (`checkComplete_met_iff`,
  `checkSupportsComplete_eq_nil_iff`), and against an inventory that the full records match,
  removing claims, supports or conclusions never turns "unmet" into "met"
  (`Requirement.SatisfiedComplete.of_sublist`, `checkComplete_of_sublist`,
  `SupportRequirement.SatisfiedComplete.of_sublist`), and removing a conclusion with the id of a
  requirement on supports, one with no support included, is detected
  (`SupportRequirement.not_satisfiedComplete_of_sublist`);
* a requirement read with its allowed assumptions is at most as permissive as its level alone
  (`Requirement.SatisfiedAllowing.satisfiedLevel`), and a claim that it reads and that carries
  an assumption outside the list fails it whatever its status, when every supporting claim is
  over its range (`Requirement.not_satisfiedAllowing_of_not_allowed`);
* a requirement has no reason of refusal exactly when it is met
  (`Requirement.refusals_eq_nil_iff`, `Requirement.refusals_nil_eq_nil_iff`), the reasons
  do not depend on the order of the claims, up to their own order (`Requirement.refusals_perm`),
  and each reason is reported exactly when it applies (`Requirement.noClaim_mem_refusals`,
  `Requirement.noCover_mem_refusals`, `Requirement.level_mem_refusals`,
  `Requirement.assumptions_mem_refusals`): a level that is not reached is reported also when
  the assumptions of that claim are not allowed;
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
* *A guarantee accepted without its conditions.* Under `check` no claim that carries an
  assumption serves a requirement, and such a claim defeats the range that it is over
  (`Requirement.Satisfied`, `Requirement.not_serves_of_not_good`,
  `Requirement.not_satisfied_of_assumed`, `Requirement.not_satisfied_of_assumptions`); an
  assumption is accepted only by a requirement that names it
  (`Requirement.not_satisfiedAllowing_of_not_allowed`).
* *An assumption disappearing on the way to a conclusion.* `combineAssumptions_superset`
  and `combineAssumptions_assumed`.
* *A refuted premise hidden behind a conclusion.* `combineStatus_refuted`.
* *A refuted claim hidden behind another claim with the same id.* A refuted claim fails the
  requirement unless its range is provably elsewhere than the asked one, whatever the other
  claims say and wherever it stands: `Requirement.not_satisfiedWith_of_refutes`,
  `Requirement.not_satisfied_of_refuted`, `Requirement.satisfied_perm`.
* *A weaker record hidden behind a stronger one over the same range.*
  `Requirement.not_serves_of_not_good`, `Requirement.not_satisfiedWith_of_not_good`. "The same
  range" is decided by the test `Domain.same`, which is complete on well-formed ranges
  (`Domain.same_complete`); a range that is not well-formed is refused, so two records over
  equal ranges are compared however the ranges are written
  (`Requirement.not_satisfiedWith_of_not_good_of_same_points`,
  `Requirement.not_satisfied_of_range_not_recognised`).
* *A refutation set aside, or a record skipped, by a range that cannot be compared.* An empty
  asked range, which `Domain.disjoint` places elsewhere than every refutation, and a claim over
  a range that is not well-formed are refused: `Requirement.not_satisfiedWith_of_illFormed`,
  `Requirement.not_satisfiedWith_of_illFormed_claim`.
* *Evidence over one range accepted for another.*
  `Requirement.not_satisfiedWith_of_no_claim_over`,
  `Requirement.not_satisfiedWith_of_claims_without_domain`,
  `Requirement.not_satisfiedWith_of_only_claims_over`.
* *A requirement met by a claim about something else.* A proof about a model does not meet a
  requirement on the code generated from it, and a requirement that names no subject is not
  met by a claim about some subject: `Requirement.not_satisfied_of_no_claim_about`,
  `Requirement.not_satisfied_of_only_claims_about`.
* *A refuted claim or support removed from the records.* Detected only against an inventory
  that the issuer issued with the records: `Requirement.SatisfiedComplete.of_sublist`,
  `SupportRequirement.SatisfiedComplete.of_sublist`.
* *A refuted claim replaced by another record with the same id and subject.* Detected only
  against a content inventory that the issuer issued with the records:
  `Requirement.not_matchesContent_of_replace`, `check_of_checkContent_ofClaims`.

What the model does not contain: whether a claim's evidence is what its status says
(that a theorem exists, that a test ran) is outside it, and so is the meaning of a
claim's scope. A range written in a claim's scope is text and is not read; the range that the
checks read is `Claim.domain`, and whether the evidence covers that range is outside the model.
The integrity
of an inventory (that it was not changed together with the records) is outside it too. The
check of supports and `Conclusion.deriveFrom` read every conclusion with an id, so nothing
asks that ids of conclusions be unique: with two conclusions under one id the weaker decides,
in either order (`SupportRequirement.satisfied_perm`, `checkSupports_perm`,
`Conclusion.deriveFrom_perm`), and a refuted support of either fails every requirement on the
id (`not_satisfied_of_refuted`, `Conclusion.deriveFrom_refuted`). Supports given as two
conclusions under one id are not read as one conclusion with both: `[⟨x, [s]⟩, ⟨x, [t]⟩]`
needs each of `s` and `t` to meet a requirement that `[⟨x, [s, t]⟩]` meets with one of them,
and a conclusion with the id and no support fails it. The inventory of supports counts the
supports of every conclusion with the id, a conclusion with no support counting as one
(`supportCount`), so removing any conclusion with the id is detected against it
(`SupportRequirement.not_satisfiedComplete_of_sublist`); removing the only support of a
conclusion keeps the count and leaves a conclusion that fails the requirement, and a support
replaced by another keeps the count, as for claims. `deriveFrom` and `deriveFromAbout`
read every claim with the key of a premise,
but only the claims they are given: there is no inventory for a derivation, so removing the
refuted record of two records under one key turns a refuted conclusion into a proven one
(`deriveFromAbout_refutation_deleted`), and a premise that is not named, or not passed to
`derive` at all, is not missed. An inventory counts records: a refuted record replaced by a
copy of another record keeps the count, and so does a record whose range is rewritten. A content
inventory of claims (`checkContent`) detects both; there is none for supports.
`check`, `checkComplete` and `checkAllowing` read the
assumptions of the claims they are given, and a `Claim` has no way to say that its assumptions
are not known: `assumptions = []` reads as "rests on no named assumption", so a claim built
with an assumption left out is read as resting on none, and no inventory counts assumptions.
This is the one way left to have `check` accept a conditional guarantee: to state the claim
without its condition. A caller that may not know the assumptions of a claim keeps that state
outside `Claim` and refuses such a claim before this check, as evidentc's requirement checker
does: there, forgetting what is known about a claim never turns "unmet" into "met". What
remains there too is a caller that states "no assumption" falsely. An assumption is a name, a
string compared exactly with the names a requirement allows; names have no canonical form. No
check decides whether an allowed assumption holds. A conclusion of `derive` that rests on a
tested claim and on an assumed claim together is `unknown` under every check; `deriveUnder` is
the derivation that reads it as `tested` under the name of the assumption. The reasons of refusal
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
support with its own status (`Claim.support_of_no_subject`). Since every conclusion with the id
is read, the conclusion of a claim about a subject beside one of a claim with the same id and
no subject lowers the verdict on supports above `unknown` where the check of claims, which
reads the subject, may meet it: on that path the key by id refuses more, never accepts more (a
`#guard` at the end of this file). The checks of claims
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

/-! ## Input ranges

A claim may state over which inputs it holds, and a requirement over which inputs it asks for
the claim: a `Domain`, a box of closed integer intervals. The two tests on domains,
`Domain.sub` and `Domain.disjoint`, are sufficient tests, proven sound against the meaning of a
domain (`Domain.Holds`): a `false` answer of either for domains that are inside one another, or
disjoint, makes a claim not support a requirement, or a refutation apply to it. `Domain.same`
is `Domain.sub` in both directions; a `false` answer of it for two equal ranges would make a
check accept, and it gives one only for a range that is not well formed, which a check refuses
(`Domain.same_complete`, `Requirement.WellRanged`). There is no union and no difference of
domains.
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
  simp only [sub, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨Int.le_refl _, Int.le_refl _⟩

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
a claim not support a requirement. The test is reflexive and transitive (`Domain.sub_refl`,
`Domain.sub_trans`). -/
def Domain.sub (d e : Domain) : Bool :=
  e.constraints.all fun q => d.constraints.any fun p => decide (p.1 = q.1) && p.2.sub q.2

/-- `d.disjoint e`: one constraint of `d` and one of `e` on the same variable have disjoint
intervals. It is a sufficient test (`Domain.disjoint_sound`) and not a complete one: it answers
`false`, "may overlap", for some domains with no common point (an empty domain, or domains
separated only by several constraints together). A `false` answer is the safe one: a
refutation is then taken to apply. -/
def Domain.disjoint (d e : Domain) : Bool :=
  d.constraints.any fun p =>
    e.constraints.any fun q => decide (p.1 = q.1) && p.2.disjoint q.2

/-- Soundness of `Domain.sub`: every point of `d` is a point of `e`. -/
theorem Domain.sub_sound {d e : Domain} (h : d.sub e = true) (x : String → Int)
    (hd : d.Holds x) : e.Holds x := fun q hq => by
  simp only [sub, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨p, hp, hpq, hsub⟩ := h q hq
  rw [← hpq]
  exact Interval.sub_sound hsub (hd p hp)

/-- Soundness of `Domain.disjoint`: no point is in both. -/
theorem Domain.disjoint_sound {d e : Domain} (h : d.disjoint e = true) :
    ¬ ∃ x, d.Holds x ∧ e.Holds x := by
  rintro ⟨x, hd, he⟩
  simp only [disjoint, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨p, hp, q, hq, hpq, hdis⟩ := h
  have hqx := he q hq
  rw [← hpq] at hqx
  exact Interval.disjoint_sound hdis (hd p hp) hqx

private theorem Domain.any_of_mem {f : String × Interval → Bool} :
    ∀ {l : List (String × Interval)} {q : String × Interval}, q ∈ l → f q = true →
      l.any f = true
  | _ :: _, _, .head _, h => by
    show (f _ || _) = true
    rw [h]
    rfl
  | _ :: l, _, .tail _ hm, h => by
    show (f _ || l.any f) = true
    rw [any_of_mem hm h]
    exact Bool.or_true _

private theorem Domain.sub_of_subset (cs : List (String × Interval)) :
    ∀ l : List (String × Interval), (∀ q ∈ l, q ∈ cs) →
      (l.all fun q => cs.any fun p => decide (p.1 = q.1) && p.2.sub q.2) = true
  | [], _ => rfl
  | q :: l, h => by
    show ((cs.any fun p => decide (p.1 = q.1) && p.2.sub q.2) && l.all _) = true
    rw [any_of_mem (h q (.head _)) (by rw [decide_eq_true rfl, Interval.sub_refl]; rfl),
      sub_of_subset cs l fun r hr => h r (.tail _ hr)]
    rfl

theorem Domain.sub_refl (d : Domain) : d.sub d = true :=
  sub_of_subset d.constraints d.constraints fun _ h => h

theorem Domain.sub_trans {d e f : Domain} (h1 : d.sub e = true) (h2 : e.sub f = true) :
    d.sub f = true := by
  simp only [sub, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at *
  intro r hr
  obtain ⟨q, hq, hqr, hsub2⟩ := h2 r hr
  obtain ⟨p, hp, hpq, hsub1⟩ := h1 q hq
  exact ⟨p, hp, hpq.trans hqr, Interval.sub_trans hsub1 hsub2⟩

/-- A domain inside one that is disjoint from `f` is disjoint from `f`: narrowing a range never
makes a refutation elsewhere apply. -/
theorem Domain.disjoint_of_sub {d e f : Domain} (h1 : d.sub e = true)
    (h2 : e.disjoint f = true) : d.disjoint f = true := by
  simp only [sub, disjoint, List.all_eq_true, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at *
  obtain ⟨q, hq, r, hr, hqr, hdis⟩ := h2
  obtain ⟨p, hp, hpq, hsub⟩ := h1 q hq
  exact ⟨p, hp, r, hr, hpq.trans hqr, Interval.disjoint_of_sub hsub hdis⟩

/-- `d.same e`, "the same range, possibly written differently": each is inside the other, as
`Domain.sub` decides. It is an equivalence (`Domain.same_refl`, `Domain.same_symm`,
`Domain.same_trans`), and two domains that it relates have the same points
(`Domain.same_sound`).

It answers `true` exactly when every constraint of each domain is implied by one constraint of
the other on the same variable. So it recognises the constraints in another order, a constraint
repeated, and a constraint added that one constraint already present implies. On well-formed
domains (`Domain.wellFormed`: no variable constrained twice, no empty interval) it is complete:
two well-formed domains with the same points are related (`Domain.same_complete`,
`Domain.same_iff_of_wellFormed`). It answers `false` for two domains with the same points only
when one of them is not well-formed: when a constraint of one follows only from two constraints
of the other together (`0 ≤ v ≤ 10` with `5 ≤ v ≤ 20`, against `5 ≤ v ≤ 10`), and when both are
empty and written differently (the `#guard`s at the end of this file). The check of a
requirement compares records over the same range only (`Requirement.Serves`), so a `false`
answer for two equal ranges would make it not compare two records that it should compare. The
check therefore refuses a range that is not well-formed (`Requirement.WellRanged`,
`Requirement.not_satisfiedWith_of_illFormed`), and on the ranges that it accepts `Domain.same`
decides whether two ranges have the same points. -/
def Domain.same (d e : Domain) : Bool := d.sub e && e.sub d

theorem Domain.same_refl (d : Domain) : d.same d = true := by
  simp [same, Domain.sub_refl]

theorem Domain.same_symm (d e : Domain) : d.same e = e.same d := by
  simp [same, Bool.and_comm]

theorem Domain.same_trans {d e f : Domain} (h1 : d.same e = true) (h2 : e.same f = true) :
    d.same f = true := by
  simp only [same, Bool.and_eq_true] at *
  exact ⟨Domain.sub_trans h1.1 h2.1, Domain.sub_trans h2.2 h1.2⟩

/-- Soundness of `Domain.same`: the two domains have the same points. -/
theorem Domain.same_sound {d e : Domain} (h : d.same e = true) (x : String → Int) :
    d.Holds x ↔ e.Holds x := by
  simp only [same, Bool.and_eq_true] at h
  exact ⟨Domain.sub_sound h.1 x, Domain.sub_sound h.2 x⟩

/-- No variable is constrained twice in the list of constraints. -/
def Domain.distinctVariables : List (String × Interval) → Bool
  | [] => true
  | p :: l => l.all (fun q => decide (p.1 ≠ q.1)) && distinctVariables l

/-- `d.wellFormed`: the domain is written in the normal form in which the tests on domains are
complete. No variable is constrained twice, and no interval is empty (`lo ≤ hi` in each). A
well-formed domain has a point (`Domain.exists_holds_of_wellFormed`), `Domain.sub` is complete
for a well-formed domain on the left (`Domain.sub_complete`), and `Domain.same` decides whether
two well-formed domains have the same points (`Domain.same_iff_of_wellFormed`). Every box with
a point can be written in this form, and the empty box cannot. The checks of a requirement
refuse a range that is not in this form (`Requirement.WellRanged`). -/
def Domain.wellFormed (d : Domain) : Bool :=
  Domain.distinctVariables d.constraints &&
    d.constraints.all fun p => decide (p.2.lo ≤ p.2.hi)

/-- A stated range is well-formed, or no range is stated: `Domain.wellFormed` for an optional
range. -/
def Domain.wellFormedOpt : Option Domain → Bool
  | none => true
  | some d => d.wellFormed

private theorem Domain.eq_of_distinctVariables :
    ∀ {l : List (String × Interval)}, Domain.distinctVariables l = true →
      ∀ {p q : String × Interval}, p ∈ l → q ∈ l → p.1 = q.1 → p = q
  | [], _, _, _, hp, _, _ => nomatch hp
  | a :: l, hd, p, q, hp, hq, hpq => by
    simp only [distinctVariables, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hd
    rcases List.mem_cons.1 hp with hp | hp <;> rcases List.mem_cons.1 hq with hq | hq
    · rw [hp, hq]
    · exact absurd (hp ▸ hpq) (hd.1 q hq)
    · exact absurd (hq ▸ hpq.symm) (hd.1 p hp)
    · exact eq_of_distinctVariables hd.2 hp hq hpq

/-- A point of a list of constraints with distinct variables and no empty interval, with the
value `t` at the variable `v`, for a `t` that every constraint on `v` admits. -/
private theorem Domain.exists_point :
    ∀ (l : List (String × Interval)), Domain.distinctVariables l = true →
      (∀ p ∈ l, p.2.lo ≤ p.2.hi) → ∀ (v : String) (t : Int),
      (∀ p ∈ l, p.1 = v → p.2.Mem t) →
      ∃ x : String → Int, x v = t ∧ ∀ p ∈ l, p.2.Mem (x p.1)
  | [], _, _, _, t, _ => ⟨fun _ => t, rfl, fun _ h => nomatch h⟩
  | a :: l, hd, hne, v, t, hv => by
    simp only [distinctVariables, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hd
    obtain ⟨x, hx, hall⟩ := exists_point l hd.2
      (fun q hq => hne q (List.mem_cons_of_mem _ hq)) v t
      (fun q hq => hv q (List.mem_cons_of_mem _ hq))
    by_cases hav : a.1 = v
    · refine ⟨x, hx, fun q hq => ?_⟩
      rcases List.mem_cons.1 hq with hq | hq
      · rw [hq, hav, hx]
        exact hv a (List.mem_cons_self ..) hav
      · exact hall q hq
    · refine ⟨fun w => if w = a.1 then a.2.lo else x w, ?_, fun q hq => ?_⟩
      · show (if v = a.1 then a.2.lo else x v) = t
        rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hav h.symm)]
        exact hx
      · show q.2.Mem (if q.1 = a.1 then a.2.lo else x q.1)
        rcases List.mem_cons.1 hq with hq | hq
        · rw [hq, ite_eq_left_of_eq_true _ _ (eq_self _)]
          exact ⟨Int.le_refl _, hne a (List.mem_cons_self ..)⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hd.1 q hq h.symm)]
          exact hall q hq

/-- A well-formed domain has a point. -/
theorem Domain.exists_holds_of_wellFormed {d : Domain} (h : d.wellFormed = true) :
    ∃ x, d.Holds x := by
  simp only [wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  cases hc : d.constraints with
  | nil => exact ⟨fun _ => 0, fun p hp => by rw [hc] at hp; cases hp⟩
  | cons a l =>
    have ha : a ∈ d.constraints := by rw [hc]; exact List.mem_cons_self ..
    obtain ⟨x, _, hall⟩ := exists_point d.constraints h.1 h.2 a.1 a.2.lo (fun p hp hpv => by
      rw [eq_of_distinctVariables h.1 hp ha hpv]
      exact ⟨Int.le_refl _, h.2 a ha⟩)
    exact ⟨x, hall⟩

/-- Completeness of `Domain.sub` for a well-formed domain on the left: when every point of the
well-formed `d` is a point of `e`, the test answers `true`. Nothing is asked of `e`. With
`Domain.sub_sound`: for a well-formed `d`, `d.sub e = true` exactly when every point of `d` is a
point of `e`. -/
theorem Domain.sub_complete {d e : Domain} (hd : d.wellFormed = true)
    (h : ∀ x, d.Holds x → e.Holds x) : d.sub e = true := by
  simp only [wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hd
  obtain ⟨hdist, hne⟩ := hd
  simp only [sub, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  intro q hq
  cases hany : d.constraints.any (fun p => decide (p.1 = q.1)) with
  | true =>
    obtain ⟨p, hp, hpq⟩ := List.any_eq_true.1 hany
    have hpq : p.1 = q.1 := of_decide_eq_true hpq
    have huniq : ∀ t, p.2.Mem t → ∀ p' ∈ d.constraints, p'.1 = q.1 → p'.2.Mem t :=
      fun t ht p' hp' h' => by
        rw [eq_of_distinctVariables hdist hp' hp (h'.trans hpq.symm)]
        exact ht
    obtain ⟨x, hx, hallx⟩ := exists_point _ hdist hne q.1 p.2.lo
      (huniq _ ⟨Int.le_refl _, hne p hp⟩)
    obtain ⟨y, hy, hally⟩ := exists_point _ hdist hne q.1 p.2.hi
      (huniq _ ⟨hne p hp, Int.le_refl _⟩)
    have h1 := h x hallx q hq
    have h2 := h y hally q hq
    rw [hx] at h1
    rw [hy] at h2
    refine ⟨p, hp, hpq, ?_⟩
    simp only [Interval.sub, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h1.1, h2.2⟩
  | false =>
    have hno : ∀ p ∈ d.constraints, p.1 = q.1 → p.2.Mem (q.2.hi + 1) := fun p hp hpq => by
      have hf := List.any_eq_false.1 hany p hp
      rw [decide_eq_true hpq] at hf
      exact absurd rfl hf
    obtain ⟨x, hx, hallx⟩ := exists_point _ hdist hne q.1 (q.2.hi + 1) hno
    have h1 := h x hallx q hq
    rw [hx] at h1
    have h2 : q.2.hi + 1 ≤ q.2.hi := h1.2
    omega

/-- Completeness of `Domain.same` on well-formed domains: two well-formed domains with the same
points are related. -/
theorem Domain.same_complete {d e : Domain} (hd : d.wellFormed = true)
    (he : e.wellFormed = true) (h : ∀ x, d.Holds x ↔ e.Holds x) : d.same e = true := by
  simp only [same, Bool.and_eq_true]
  exact ⟨Domain.sub_complete hd fun x => (h x).1, Domain.sub_complete he fun x => (h x).2⟩

/-- On well-formed domains `Domain.same` decides whether two domains have the same points
(`Domain.same_sound`, `Domain.same_complete`). -/
theorem Domain.same_iff_of_wellFormed {d e : Domain} (hd : d.wellFormed = true)
    (he : e.wellFormed = true) : d.same e = true ↔ ∀ x, d.Holds x ↔ e.Holds x :=
  ⟨Domain.same_sound, Domain.same_complete hd he⟩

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

/-- `c.sameRange d`: the two claims are over the same range. Both state none, or both state one
and `Domain.same` relates the two. A claim that states no range and a claim over a range are
not over the same range, whatever the range. For two well-formed ranges the answer is `true`
exactly when they have the same points (`Domain.same_iff_of_wellFormed`); two equal ranges of
which one is not well-formed can get the answer `false`, and the checks refuse such a range
(`Requirement.WellRanged`). -/
def Claim.sameRange (c d : Claim) : Bool :=
  match c.domain, d.domain with
  | none, none => true
  | some D, some E => D.same E
  | none, some _ => false
  | some _, none => false

theorem Claim.sameRange_refl (c : Claim) : c.sameRange c = true := by
  unfold sameRange
  cases c.domain with
  | none => rfl
  | some D => exact Domain.same_refl D

theorem Claim.sameRange_symm (c d : Claim) : c.sameRange d = d.sameRange c := by
  unfold sameRange
  cases c.domain <;> cases d.domain <;> first | rfl | exact Domain.same_symm _ _

theorem Claim.sameRange_trans {c d e : Claim} (h1 : c.sameRange d = true)
    (h2 : d.sameRange e = true) : c.sameRange e = true := by
  unfold sameRange at *
  cases hc : c.domain <;> cases hd : d.domain <;> cases he : e.domain <;>
    simp only [hc, hd, he] at h1 h2 ⊢ <;> try contradiction
  exact Domain.same_trans h1 h2

/-- Two claims that state no range are over the same range. -/
theorem Claim.sameRange_of_no_domain {c d : Claim} (hc : c.domain = none)
    (hd : d.domain = none) : c.sameRange d = true := by
  simp [sameRange, hc, hd]

/-- Two claims that state the same range, written the same, are over the same range. -/
theorem Claim.sameRange_of_domain_eq {c d : Claim} (h : c.domain = d.domain) :
    c.sameRange d = true := by
  unfold sameRange
  rw [h]
  cases d.domain with
  | none => rfl
  | some D => exact Domain.same_refl D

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
`some ⟨[]⟩`, since `D.sub ⟨[]⟩ = true` for every `D`. A range that is not well-formed
(`Domain.wellFormed`) is within nothing and contains nothing: the answer is `false` when the
stated range of the conclusion, or the range of a premise, is not well-formed
(`domainWithin_wellFormed`). -/
def domainWithin (domain : Option Domain) (ps : List Claim) : Bool :=
  Domain.wellFormedOpt domain && ps.all fun p =>
    Domain.wellFormedOpt p.domain &&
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
A conclusion over a range that is not well-formed, or from a premise over one, is at most
`unknown` too (`deriveAbout_status_le_unknown_of_illFormed`,
`deriveAbout_status_le_unknown_of_illFormed_premise`). The range is the author's statement and
is checked only in that way: the ranges of the premises are not intersected. -/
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
  have hw : domainWithin domain ps = false := Bool.eq_false_iff.2 fun hw => by
    simp only [domainWithin, Bool.and_eq_true, List.all_eq_true] at hw
    have hm := (hw.2 p hp).2
    cases hd : domain with
    | none => simp [hE, hd] at hm
    | some D => simp [hE, hd, h D hd] at hm
  simp only [deriveAbout, hw, Bool.false_eq_true, ↓reduceIte]
  exact Status.meet_le_right _ _

/-- Security: a missing statement is not read as the strongest one by a derivation. A
conclusion of `deriveAbout` over a range is at most `unknown` when a premise states no range,
whatever the status of that premise. -/
theorem deriveAbout_status_le_unknown_of_no_domain {ps : List Claim} {p : Claim} (hp : p ∈ ps)
    (hd : p.domain = none) (subject : Option String) (D : Domain)
    (id evidence scope : String) :
    (deriveAbout subject (some D) id evidence scope ps).status ≤ .unknown := by
  have hw : domainWithin (some D) ps = false := Bool.eq_false_iff.2 fun hw => by
    simp only [domainWithin, Bool.and_eq_true, List.all_eq_true] at hw
    have hm := (hw.2 p hp).2
    simp [hd] at hm
  simp only [deriveAbout, hw, Bool.false_eq_true, ↓reduceIte]
  exact Status.meet_le_right _ _

/-- The check of a derivation's range passes only for ranges that are well-formed
(`Domain.wellFormed`): the stated range of the conclusion, and the range of every premise. -/
theorem domainWithin_wellFormed {domain : Option Domain} {ps : List Claim}
    (h : domainWithin domain ps = true) :
    Domain.wellFormedOpt domain = true ∧ ∀ p ∈ ps, Domain.wellFormedOpt p.domain = true := by
  simp only [domainWithin, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨h.1, fun p hp => (h.2 p hp).1⟩

/-- Security: a range that is not well-formed is not compared by a derivation. A conclusion of
`deriveAbout` whose stated range is not well-formed is at most `unknown`. -/
theorem deriveAbout_status_le_unknown_of_illFormed {domain : Option Domain}
    (hd : Domain.wellFormedOpt domain = false) (subject : Option String)
    (id evidence scope : String) (ps : List Claim) :
    (deriveAbout subject domain id evidence scope ps).status ≤ .unknown := by
  have hw : domainWithin domain ps = false := Bool.eq_false_iff.2 fun hw => by
    rw [(domainWithin_wellFormed hw).1] at hd
    cases hd
  simp only [deriveAbout, hw, Bool.false_eq_true, ↓reduceIte]
  exact Status.meet_le_right _ _

/-- Security: a conclusion of `deriveAbout` is at most `unknown` when the range of a premise is
not well-formed, whatever the stated range of the conclusion. -/
theorem deriveAbout_status_le_unknown_of_illFormed_premise {ps : List Claim} {p : Claim}
    (hp : p ∈ ps) (hd : Domain.wellFormedOpt p.domain = false) (subject : Option String)
    (domain : Option Domain) (id evidence scope : String) :
    (deriveAbout subject domain id evidence scope ps).status ≤ .unknown := by
  have hw : domainWithin domain ps = false := Bool.eq_false_iff.2 fun hw => by
    rw [(domainWithin_wellFormed hw).2 p hp] at hd
    cases hd
  simp only [deriveAbout, hw, Bool.false_eq_true, ↓reduceIte]
  exact Status.meet_le_right _ _

/-- What the check of a derivation's range means: when it passes for the stated range `D`,
every premise states a range, and every point of `D` is a point of it. -/
theorem domainWithin_sound {ps : List Claim} {p : Claim} {D : Domain}
    (h : domainWithin (some D) ps = true) (hp : p ∈ ps) :
    ∃ E, p.domain = some E ∧ ∀ x, D.Holds x → E.Holds x := by
  simp only [domainWithin, Bool.and_eq_true, List.all_eq_true] at h
  have := (h.2 p hp).2
  cases hE : p.domain with
  | none => simp [hE] at this
  | some E =>
    rw [hE] at this
    exact ⟨E, rfl, Domain.sub_sound this⟩

theorem domainWithin_perm {ps ps' : List Claim} (h : ps.Perm ps') (domain : Option Domain) :
    domainWithin domain ps = domainWithin domain ps' :=
  Bool.eq_iff_iff.2 (by
    simp only [domainWithin, Bool.and_eq_true, List.all_eq_true, h.mem_iff])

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
      simp only [domainWithin, Domain.wellFormedOpt, Bool.true_and, List.all_cons] at ih ⊢
      rw [ih fun q hq => h q (List.mem_cons_of_mem _ hq), hp]
      cases p.domain <;> simp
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
    domainWithin, Domain.wellFormedOpt]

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
    (domain : Option Domain) (evidence scope : String)
    (premises : List (String × Option String)) :
    deriveFromAbout (cs.filter fun c => premises.contains (c.id, c.subject)) id subject domain
        evidence scope premises =
      deriveFromAbout cs id subject domain evidence scope premises := by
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
(`AllowingRequirement`). The `domain` is the range of inputs over which the claim is asked for,
or `none` when no range is asked: of the claims that the requirement reads, the range decides
which support it (`Requirement.Supports`) and which refuted ones apply to it
(`Requirement.Refutes`). -/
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

/-- A claim over the same range as a claim whose range covers the asked one covers it too. -/
theorem Requirement.covers_of_sameRange {r : Requirement} {c d : Claim}
    (h : d.sameRange c = true) (hc : r.covers c = true) : r.covers d = true := by
  unfold covers at *
  unfold Claim.sameRange at h
  cases hr : r.domain <;> cases hcd : c.domain <;> cases hdd : d.domain <;>
    simp only [hr, hcd, hdd] at h hc ⊢ <;> try contradiction
  simp only [Domain.same, Bool.and_eq_true] at h
  exact Domain.sub_trans hc h.2

/-- A claim whose range is the asked one, written the same, covers it. -/
theorem Requirement.covers_of_domain_eq {r : Requirement} {c : Claim}
    (h : r.domain = c.domain) : r.covers c = true := by
  unfold covers
  rw [h]
  cases c.domain with
  | none => rfl
  | some D => exact Domain.sub_refl D

/-- When no claim of `cs` states a range and `r` asks for none, every claim that `r` reads
supports it. -/
theorem Requirement.supports_of_no_domain {r : Requirement} {c : Claim} (hc : c.domain = none)
    (hr : r.domain = none) (h : r.Reads c) : r.Supports c :=
  ⟨h, by simp [covers, hr, hc]⟩

/-- A claim that states no range is elsewhere than no requirement. -/
theorem Requirement.elsewhere_of_claim_no_domain {r : Requirement} {c : Claim}
    (h : c.domain = none) : r.elsewhere c = false := by
  cases hr : r.domain <;> simp [elsewhere, hr, h]

/-- No claim is elsewhere than a requirement that asks for no range. -/
theorem Requirement.elsewhere_of_no_domain {r : Requirement} {c : Claim}
    (h : r.domain = none) : r.elsewhere c = false := by
  simp [elsewhere, h]

/-- Security: `Domain.disjoint` does not set aside a refutation that overlaps. A refuted claim
that `r` reads over a range with a point in the range that `r` asks for is a refutation that
applies (`Domain.disjoint_sound`). -/
theorem Requirement.refutes_of_overlap {r : Requirement} {c : Claim} {D E : Domain}
    (hid : r.Reads c) (hs : c.status = .refuted) (hr : r.domain = some D)
    (hc : c.domain = some E) (h : ∃ x, D.Holds x ∧ E.Holds x) : r.Refutes c := by
  refine ⟨hid, hs, ?_⟩
  cases hdis : D.disjoint E with
  | false => simp [elsewhere, hr, hc, hdis]
  | true => exact absurd h (Domain.disjoint_sound hdis)

/-- The ranges that `r` compares in `cs` are well-formed (`Domain.wellFormed`: no variable
constrained twice, no empty interval): the range that `r` asks for, if any, and the range of
every claim of `cs` that `r` reads, if it states one. A requirement and claims that state no
range are well-ranged (`Requirement.wellRanged_of_no_domain`).

The tests on ranges are sufficient tests, and `Domain.same`, which decides which records are
over one range, is complete only on well-formed ranges (`Domain.same_complete`). A range that
is not well-formed therefore cannot be compared reliably, and it is refused, not skipped: a
requirement is satisfied only when it is well-ranged (`Requirement.SatisfiedWith`). The
condition is on every claim that `r` reads, supporting or not, which is the most conservative
choice. -/
def Requirement.WellRanged (cs : List Claim) (r : Requirement) : Prop :=
  Domain.wellFormedOpt r.domain = true ∧
    ∀ c ∈ cs, r.Reads c → Domain.wellFormedOpt c.domain = true

/-- The computable form of `Requirement.WellRanged`. -/
def Requirement.wellRanged (cs : List Claim) (r : Requirement) : Bool :=
  Domain.wellFormedOpt r.domain && cs.all fun c => !r.reads c || Domain.wellFormedOpt c.domain

theorem Requirement.wellRanged_iff (cs : List Claim) (r : Requirement) :
    r.wellRanged cs = true ↔ r.WellRanged cs := by
  simp only [wellRanged, WellRanged, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true']
  refine and_congr_right fun _ => forall_congr' fun c => forall_congr' fun _ => ?_
  constructor
  · intro h hr
    exact h.resolve_left (by simp [(r.reads_iff c).2 hr])
  · intro h
    by_cases hr : r.reads c = true
    · exact .inr (h ((r.reads_iff c).1 hr))
    · exact .inl (by simpa using hr)

/-- A requirement that asks for no range is well-ranged in claims that state none. -/
theorem Requirement.wellRanged_of_no_domain {cs : List Claim} {r : Requirement}
    (hcs : ∀ c ∈ cs, r.Reads c → c.domain = none) (hr : r.domain = none) : r.WellRanged cs :=
  ⟨by rw [hr]; rfl, fun c hc hrc => by rw [hcs c hc hrc]; rfl⟩

theorem Requirement.wellRanged_perm {cs cs' : List Claim} {r : Requirement} (hp : cs.Perm cs') :
    r.WellRanged cs ↔ r.WellRanged cs' := by
  simp only [WellRanged, hp.mem_iff]

/-- The range of the claim `c` serves `r` in `cs`, for a condition `good` on a claim: `c`
supports `r` (it has the id and the subject of `r`, and its range covers the asked one), `c`
meets the condition, and so does every claim of `cs` that `r` reads over the same range as `c`
(`Claim.sameRange`). The records over one range are records about the same proposition over
the same inputs, so the weakest of them decides whether that range serves. A record over
another range, wider, narrower or overlapping, is not compared. -/
def Requirement.Serves (good : Claim → Prop) (cs : List Claim) (r : Requirement) (c : Claim) :
    Prop :=
  r.Supports c ∧ good c ∧ ∀ d ∈ cs, r.Reads d → d.sameRange c = true → good d

/-- The computable form of `Requirement.Serves`. -/
def Requirement.serves (good : Claim → Bool) (cs : List Claim) (r : Requirement) (c : Claim) :
    Bool :=
  r.supports c && (good c && cs.all fun d => !(r.reads d && d.sameRange c) || good d)

theorem Requirement.serves_iff {good : Claim → Bool} {Good : Claim → Prop}
    (hg : ∀ c, good c = true ↔ Good c) (cs : List Claim) (r : Requirement) (c : Claim) :
    r.serves good cs c = true ↔ r.Serves Good cs c := by
  simp only [serves, Serves, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', supports_iff, hg]
  refine and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun d => forall_congr' fun _ => ?_
  constructor
  · intro h hr hs
    exact h.resolve_left (by simp [(r.reads_iff d).2 hr, hs])
  · intro h
    by_cases hr : r.reads d = true
    · by_cases hs : d.sameRange c = true
      · exact .inr (h ((r.reads_iff d).1 hr) hs)
      · exact .inl (by simp [hs])
    · exact .inl (by simp [hr])

/-- `r` is satisfied by `cs`, for a condition `good` on a claim. Three things are asked, and
they are independent:

1. the range of some claim of `cs` serves `r` (`Requirement.Serves`): among the ranges that
   cover the asked one, some range has a record that meets the condition, and every record
   over that same range meets it;
2. no refutation of `cs` applies to `r` (`Requirement.Refutes`: a refuted claim that `r` reads
   and whose range is not provably elsewhere), unless the level required is `refuted`, which
   every status reaches;
3. the ranges compared are well-formed (`Requirement.WellRanged`): the range that `r` asks for,
   and the range of every claim of `cs` that `r` reads. A requirement over a range that is not
   well-formed is not satisfied, and a claim that `r` reads over such a range makes `r` not
   satisfied, whatever else `cs` holds (`Requirement.not_satisfiedWith_of_illFormed`,
   `Requirement.not_satisfiedWith_of_illFormed_claim`). Claims and a requirement that state no
   range meet this clause.

The three readings of a requirement are this definition with their own condition:
`Requirement.SatisfiedLevel` (the claim reaches the level), `Requirement.Satisfied` (it reaches
the level and carries no assumption) and `Requirement.SatisfiedAllowing` (it reaches the level
and carries no assumption outside a list). A theorem stated for `SatisfiedWith` therefore holds
for each of them.

What follows from the three clauses:

* a record that does not meet the condition defeats the range that it is over, and no other: a
  weaker record over a wider, a narrower or an overlapping range does not turn "satisfied" into
  "not satisfied" (`Requirement.SatisfiedWith.cons_of_other_range`), and two records over one
  range, one of which does not meet the condition, do not serve
  (`Requirement.not_serves_of_not_good`);
* a refutation that applies defeats the requirement whatever supports it, also when its range
  only overlaps the asked one (`Requirement.not_satisfiedWith_of_refutes`);
* evidence is not reused beyond its range: a claim over a range that the test `Domain.sub` does
  not place around the asked range does not support
  (`Requirement.not_satisfiedWith_of_no_claim_over`), and there is no union of ranges, so two
  claims that cover the asked range only together do not support;
* for claims and requirements that state no range, every claim that the requirement reads is
  over the one range "none", and the definition is the reading by id and subject: some claim is
  read, and every claim read meets the condition (`Requirement.satisfiedWith_iff_of_no_domain`).

"The same range" is `Claim.sameRange`, which is decided by `Domain.same`. By the third clause
every range compared is well-formed, and on well-formed ranges `Domain.same` answers `true`
exactly when the two ranges have the same points (`Domain.same_iff_of_wellFormed`): two records
that `r` reads over equal ranges are compared, and the weaker defeats the stronger
(`Requirement.not_satisfiedWith_of_not_good_of_same_points`). A weaker record over an equal
range that `Domain.same` does not recognise needs a range that is not well-formed, which is
refused (`Requirement.not_satisfied_of_range_not_recognised`). -/
def Requirement.SatisfiedWith (good : Claim → Prop) (cs : List Claim) (r : Requirement) :
    Prop :=
  (∃ c ∈ cs, r.Serves good cs c) ∧ (∀ c ∈ cs, r.Refutes c → r.required = .refuted) ∧
    r.WellRanged cs

/-- The computable form of `Requirement.SatisfiedWith`. -/
def Requirement.holdsWith (good : Claim → Bool) (cs : List Claim) (r : Requirement) : Bool :=
  cs.any (r.serves good cs) && ((cs.all fun c => !r.refutes c || r.required == .refuted) &&
    r.wellRanged cs)

theorem Requirement.holdsWith_iff {good : Claim → Bool} {Good : Claim → Prop}
    (hg : ∀ c, good c = true ↔ Good c) (cs : List Claim) (r : Requirement) :
    r.holdsWith good cs = true ↔ r.SatisfiedWith Good cs := by
  simp only [holdsWith, SatisfiedWith, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, serves_iff hg, wellRanged_iff]
  refine and_congr_right fun _ => and_congr_left fun _ =>
    forall_congr' fun c => forall_congr' fun _ => ?_
  constructor
  · intro h hr
    exact h.resolve_left (by simp [(r.refutes_iff c).2 hr])
  · intro h
    by_cases hr : r.refutes c = true
    · exact .inr (h ((r.refutes_iff c).1 hr))
    · exact .inl (by simpa using hr)

/-- Security: a requirement over a range that is not well-formed is not satisfied, whatever the
claims and the condition. In particular a requirement over an empty range, from which
`Domain.disjoint` would set every refutation aside, is not satisfied. -/
theorem Requirement.not_satisfiedWith_of_illFormed {good : Claim → Prop} {cs : List Claim}
    {r : Requirement} (h : Domain.wellFormedOpt r.domain = false) : ¬ r.SatisfiedWith good cs :=
  fun hs => Bool.false_ne_true (h.symm.trans hs.2.2.1)

/-- Security: a record that cannot be compared is not skipped. A claim that `r` reads over a
range that is not well-formed makes `r` not satisfied, whatever its status, whatever the other
claims say and whatever the condition. -/
theorem Requirement.not_satisfiedWith_of_illFormed_claim {good : Claim → Prop}
    {cs : List Claim} {r : Requirement} {c : Claim} (hc : c ∈ cs) (hid : r.Reads c)
    (h : Domain.wellFormedOpt c.domain = false) : ¬ r.SatisfiedWith good cs :=
  fun hs => Bool.false_ne_true (h.symm.trans (hs.2.2.2 c hc hid))

/-- What a satisfied requirement says of the ranges: they are well-formed. -/
theorem Requirement.SatisfiedWith.wellRanged {good : Claim → Prop} {cs : List Claim}
    {r : Requirement} (h : r.SatisfiedWith good cs) : r.WellRanged cs :=
  h.2.2

/-- A condition that the claims read by `r` meet whenever they meet another gives a requirement
that is satisfied whenever it is for the other. -/
theorem Requirement.SatisfiedWith.imp {good good' : Claim → Prop} {cs : List Claim}
    {r : Requirement} (himp : ∀ c ∈ cs, r.Reads c → good c → good' c)
    (h : r.SatisfiedWith good cs) : r.SatisfiedWith good' cs := by
  obtain ⟨⟨c, hc, hs, hg, hall⟩, href⟩ := h
  exact ⟨⟨c, hc, hs, himp c hc hs.1 hg, fun d hd hr hsr => himp d hd hr (hall d hd hr hsr)⟩,
    href⟩

/-- A requirement is satisfied by a list of claims exactly when it is satisfied by any
reordering of it. -/
theorem Requirement.satisfiedWith_perm {good : Claim → Prop} {cs cs' : List Claim}
    {r : Requirement} (hp : cs.Perm cs') : r.SatisfiedWith good cs ↔ r.SatisfiedWith good cs' := by
  simp only [SatisfiedWith, Serves, WellRanged, hp.mem_iff]

/-- Security, an applicable refutation is not ignored: a refuted claim that `r` reads and whose
range is not provably elsewhere than the asked one fails `r`, whatever supports it, whatever the
condition and wherever the claim stands. Its range need not cover the asked one or be inside it:
an overlap that `Domain.disjoint` does not exclude is enough. The level `refuted` is reached by
every status, so it is excepted. -/
theorem Requirement.not_satisfiedWith_of_refutes {good : Claim → Prop} {cs : List Claim}
    {r : Requirement} {c : Claim} (hc : c ∈ cs) (hrf : r.Refutes c)
    (hreq : r.required ≠ .refuted) : ¬ r.SatisfiedWith good cs :=
  fun h => hreq (h.2.1 c hc hrf)

/-- Contradictory records over one range are not ignored: when a claim that `r` reads over the
same range as `c` does not meet the condition, the range of `c` does not serve `r`, whatever
`c` says. -/
theorem Requirement.not_serves_of_not_good {good : Claim → Prop} {cs : List Claim}
    {r : Requirement} {c d : Claim} (hd : d ∈ cs) (hid : r.Reads d)
    (hsame : d.sameRange c = true) (hng : ¬ good d) : ¬ r.Serves good cs c :=
  fun h => hng (h.2.2 d hd hid hsame)

/-- Contradictory records over one range are not ignored: a claim `c` that `r` reads and that
does not meet the condition fails `r` when every supporting claim of `cs` is over the range of
`c`. The last hypothesis is needed: a supporting claim over another range that serves `r` is not
defeated by `c` (`Requirement.SatisfiedWith.cons_of_other_range`). It holds for every `c` when
no claim of `cs` states a range (`Claim.sameRange_of_no_domain`). -/
theorem Requirement.not_satisfiedWith_of_not_good {good : Claim → Prop} {cs : List Claim}
    {r : Requirement} {c : Claim} (hc : c ∈ cs) (hid : r.Reads c) (hng : ¬ good c)
    (hone : ∀ d ∈ cs, r.Supports d → c.sameRange d = true) : ¬ r.SatisfiedWith good cs := by
  rintro ⟨⟨w, hw, hs⟩, _⟩
  exact not_serves_of_not_good hc hid (hone w hw hs.1) hng hs

/-- Contradictory records over equal ranges are not ignored, however the ranges are written: a
claim `c` that `r` reads and that does not meet the condition fails `r` when every supporting
claim of `cs` states a range with the points of the range of `c`. This is
`Requirement.not_satisfiedWith_of_not_good` with "the same points" in place of the test
`Claim.sameRange`: a satisfied requirement compares well-formed ranges only, and on those
`Domain.same` is complete (`Domain.same_complete`). -/
theorem Requirement.not_satisfiedWith_of_not_good_of_same_points {good : Claim → Prop}
    {cs : List Claim} {r : Requirement} {c : Claim} {D : Domain} (hc : c ∈ cs)
    (hid : r.Reads c) (hng : ¬ good c) (hD : c.domain = some D)
    (hone : ∀ d ∈ cs, r.Supports d → ∃ E, d.domain = some E ∧ ∀ x, D.Holds x ↔ E.Holds x) :
    ¬ r.SatisfiedWith good cs := fun h =>
  not_satisfiedWith_of_not_good hc hid hng (fun d hd hsd => by
    obtain ⟨E, hE, hpts⟩ := hone d hd hsd
    have hwc := h.2.2.2 c hc hid
    have hwd := h.2.2.2 d hd hsd.1
    rw [hD] at hwc
    rw [hE] at hwd
    simp only [Claim.sameRange, hD, hE]
    exact Domain.same_complete hwc hwd hpts) h
/-- Compatibility, with no hypothesis but the absence of ranges: when no claim of `cs` states a
range and `r` asks for none, `r` is satisfied exactly when it reads some claim of `cs` and every
claim of `cs` that it reads meets the condition. This is the reading by id and subject, which is
what the three readings were before claims and requirements could state a range
(`Requirement.satisfiedLevel_iff_satisfiedByKey`, `Requirement.satisfied_iff_satisfiedByKey`,
`Requirement.satisfiedAllowing_iff_satisfiedByKey`). The condition is one that asks at least the
level, as the condition of each of the three readings does. -/
theorem Requirement.satisfiedWith_iff_of_no_domain {good : Claim → Prop} {cs : List Claim}
    {r : Requirement} (hlevel : ∀ c, good c → r.required ≤ c.status)
    (hcs : ∀ c ∈ cs, c.domain = none) (hr : r.domain = none) :
    r.SatisfiedWith good cs ↔ (∃ c ∈ cs, r.Reads c) ∧ ∀ c ∈ cs, r.Reads c → good c := by
  constructor
  · rintro ⟨⟨c, hc, hs, _, hall⟩, _⟩
    exact ⟨⟨c, hc, hs.1⟩, fun d hd hrd =>
      hall d hd hrd (Claim.sameRange_of_no_domain (hcs d hd) (hcs c hc))⟩
  · rintro ⟨⟨c, hc, hrc⟩, hall⟩
    refine ⟨⟨c, hc, supports_of_no_domain (hcs c hc) hr hrc, hall c hc hrc,
      fun d hd hrd _ => hall d hd hrd⟩, fun d hd hrf => ?_,
      wellRanged_of_no_domain (fun d hd _ => hcs d hd) hr⟩
    have hle := hlevel d (hall d hd hrf.1)
    rw [hrf.2.1] at hle
    exact Status.le_antisymm hle (Status.refuted_le _)

/-- A claim that neither supports `r` nor is a refutation that applies to `r`, and whose range
is well-formed if `r` reads it, changes nothing for `r`. The last hypothesis is needed: a claim
that `r` reads over a range that is not well-formed fails `r`
(`Requirement.not_satisfiedWith_of_illFormed_claim`). -/
theorem Requirement.satisfiedWith_cons_of_not_supports_of_not_refutes {good : Claim → Prop}
    {cs : List Claim} {r : Requirement} {c : Claim} (hs : ¬ r.Supports c)
    (hr : ¬ r.Refutes c) (hwf : r.Reads c → Domain.wellFormedOpt c.domain = true) :
    r.SatisfiedWith good (c :: cs) ↔ r.SatisfiedWith good cs := by
  have hnot : ∀ w, r.Supports w → ¬ (r.Reads c ∧ c.sameRange w = true) := fun w hw h =>
    hs ⟨h.1, covers_of_sameRange h.2 hw.2⟩
  simp only [SatisfiedWith, Serves, WellRanged, List.mem_cons]
  constructor
  · rintro ⟨⟨w, rfl | hw, hsw, hg, hall⟩, href, hwr, hwc⟩
    · exact absurd hsw hs
    · exact ⟨⟨w, hw, hsw, hg, fun d hd => hall d (.inr hd)⟩, fun d hd => href d (.inr hd),
        hwr, fun d hd => hwc d (.inr hd)⟩
  · rintro ⟨⟨w, hw, hsw, hg, hall⟩, href, hwr, hwc⟩
    exact ⟨⟨w, .inr hw, hsw, hg, fun d hd hrd hsd =>
        hd.elim (fun e => absurd ⟨e ▸ hrd, e ▸ hsd⟩ (hnot w hsw)) fun hd => hall d hd hrd hsd⟩,
      fun d hd hrd => hd.elim (fun e => absurd (e ▸ hrd) hr) fun hd => href d hd hrd,
      hwr, fun d hd hrd => hd.elim (fun e => by rw [e] at hrd ⊢; exact hwf hrd)
        fun hd => hwc d hd hrd⟩

/-- A claim that `r` does not read changes nothing for `r`, whatever its status and its
range. -/
theorem Requirement.satisfiedWith_cons_of_not_reads {good : Claim → Prop} {cs : List Claim}
    {r : Requirement} {c : Claim} (h : ¬ r.Reads c) :
    r.SatisfiedWith good (c :: cs) ↔ r.SatisfiedWith good cs :=
  satisfiedWith_cons_of_not_supports_of_not_refutes (fun hs => h hs.1) (fun hr => h hr.1)
    fun hr => absurd hr h

/-- A record over another range does not defeat a range that serves: when the range of `w`
serves `r` in `cs`, it serves `r` in `cs` with a claim `c` added that is not over the range of
`w`, whatever `c` says. -/
theorem Requirement.Serves.cons_of_other_range {good : Claim → Prop} {cs : List Claim}
    {r : Requirement} {w c : Claim} (h : r.Serves good cs w) (hdiff : c.sameRange w = false) :
    r.Serves good (c :: cs) w :=
  ⟨h.1, h.2.1, fun d hd hrd hsd => (List.mem_cons.1 hd).elim
    (fun e => by rw [e, hdiff] at hsd; cases hsd) fun hd => h.2.2 d hd hrd hsd⟩

/-- Adding a record over another range keeps a satisfied requirement satisfied: a claim that is
not a refutation that applies, that is over the range of no supporting claim of `cs`, and whose
range is well-formed if `r` reads it, may be added, whatever its status and whatever it carries.
It may support `r` itself, over a wider range. The three hypotheses are needed: a refutation
that applies fails the requirement (`Requirement.not_satisfiedWith_of_refutes`), a record over
the range that serves, which does not meet the condition, defeats that range
(`Requirement.not_serves_of_not_good`), and a record that `r` reads over a range that is not
well-formed fails the requirement (`Requirement.not_satisfiedWith_of_illFormed_claim`). Since
the ranges are then well-formed, "over the range of no supporting claim" is decided by the
points of the ranges (`Domain.same_iff_of_wellFormed`). Under the reading in which every
supporting claim must meet the condition, which is not the one of this module, the weaker claim
over a wider range would fail the requirement (a `#guard` at the end of this file). -/
theorem Requirement.SatisfiedWith.cons_of_other_range {good : Claim → Prop} {cs : List Claim}
    {r : Requirement} {c : Claim} (h : r.SatisfiedWith good cs) (hnr : ¬ r.Refutes c)
    (hdiff : ∀ d ∈ cs, r.Supports d → c.sameRange d = false)
    (hwf : r.Reads c → Domain.wellFormedOpt c.domain = true) :
    r.SatisfiedWith good (c :: cs) := by
  obtain ⟨⟨w, hw, hs⟩, href, hwr, hwc⟩ := h
  exact ⟨⟨w, List.mem_cons_of_mem _ hw, hs.cons_of_other_range (hdiff w hw hs.1)⟩,
    fun d hd hrf => (List.mem_cons.1 hd).elim (fun e => absurd (e ▸ hrf) hnr)
      fun hd => href d hd hrf,
    hwr, fun d hd hrd => (List.mem_cons.1 hd).elim (fun e => by rw [e] at hrd ⊢; exact hwf hrd)
      fun hd => hwc d hd hrd⟩

theorem Claim.sameRange_congr {c c' d d' : Claim} (hc : c.domain = c'.domain)
    (hd : d.domain = d'.domain) : c.sameRange d = c'.sameRange d' := by
  unfold sameRange
  rw [hc, hd]

theorem Requirement.covers_congr (r : Requirement) {c d : Claim} (h : c.domain = d.domain) :
    r.covers c = r.covers d := by
  unfold covers
  rw [h]

theorem Requirement.elsewhere_congr (r : Requirement) {c d : Claim} (h : c.domain = d.domain) :
    r.elsewhere c = r.elsewhere d := by
  unfold elsewhere
  rw [h]

/-- Replacing claims keeps "satisfied" when every claim that `r` reads of each list has a partner
in the other with the same id, subject and range, the partner of a claim that meets the first
condition meets the second, and the partner of a claim that is not refuted is not refuted. The
monotonicity theorems (`Requirement.Satisfied.mono_plain`, `Requirement.SatisfiedAllowing.mono`)
are instances. -/
theorem Requirement.SatisfiedWith.of_paired {good good' : Claim → Prop} {cs cs' : List Claim}
    {r : Requirement} {R : Claim → Claim → Prop}
    (hl : ∀ x ∈ cs, r.Reads x → ∃ x' ∈ cs', R x x')
    (hr : ∀ x' ∈ cs', r.Reads x' → ∃ x ∈ cs, R x x')
    (hkey : ∀ x x', R x x' → x.id = x'.id ∧ x.subject = x'.subject ∧ x.domain = x'.domain)
    (hgood : ∀ x x', R x x' → r.Reads x → good x → good' x')
    (href : ∀ x x', R x x' → x'.status = .refuted → x.status = .refuted)
    (h : r.SatisfiedWith good cs) : r.SatisfiedWith good' cs' := by
  obtain ⟨⟨c, hc, ⟨hrc, hcov⟩, hg, hall⟩, hrf, hwr, hwc⟩ := h
  obtain ⟨c', hc', hcc⟩ := hl c hc hrc
  obtain ⟨hid, hsb, hdm⟩ := hkey c c' hcc
  refine ⟨⟨c', hc', ⟨⟨hid.symm.trans hrc.1, hsb.symm.trans hrc.2⟩, ?_⟩, hgood c c' hcc hrc hg,
    fun d' hd' hrd' hsd' => ?_⟩, fun d' hd' hrf' => ?_, hwr, fun d' hd' hrd' => ?_⟩
  · rw [← r.covers_congr hdm]
    exact hcov
  · obtain ⟨d, hd, hdd⟩ := hr d' hd' hrd'
    obtain ⟨hid2, hsb2, hdm2⟩ := hkey d d' hdd
    have hrd : r.Reads d := ⟨hid2.trans hrd'.1, hsb2.trans hrd'.2⟩
    exact hgood d d' hdd hrd (hall d hd hrd (by rw [Claim.sameRange_congr hdm2 hdm]; exact hsd'))
  · obtain ⟨d, hd, hdd⟩ := hr d' hd' hrf'.1
    obtain ⟨hid2, hsb2, hdm2⟩ := hkey d d' hdd
    exact hrf d hd ⟨⟨hid2.trans hrf'.1.1, hsb2.trans hrf'.1.2⟩, href d d' hdd hrf'.2.1,
      by rw [r.elsewhere_congr hdm2]; exact hrf'.2.2⟩
  · obtain ⟨d, hd, hdd⟩ := hr d' hd' hrd'
    obtain ⟨hid2, hsb2, hdm2⟩ := hkey d d' hdd
    rw [← hdm2]
    exact hwc d hd ⟨hid2.trans hrd'.1, hsb2.trans hrd'.2⟩

/-- A sublist that has as many claims with the id and the subject of `r` as the whole list has
every claim that `r` reads, so `r` is satisfied by the whole list when it is by the sublist.
Every record with the id and the subject is counted, whatever range it states. -/
theorem Requirement.SatisfiedWith.of_sublist {good : Claim → Prop} {cs cs' : List Claim}
    {r : Requirement} (hsub : cs'.Sublist cs) (hcount : cs'.countP r.reads = cs.countP r.reads)
    (h : r.SatisfiedWith good cs') : r.SatisfiedWith good cs := by
  have hf : cs'.filter r.reads = cs.filter r.reads :=
    (hsub.filter _).eq_of_length (by
      rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter, hcount])
  have hmem : ∀ d ∈ cs, r.Reads d → d ∈ cs' := fun d hd hdid => by
    have hd' : d ∈ cs.filter r.reads := List.mem_filter.2 ⟨hd, (r.reads_iff d).2 hdid⟩
    rw [← hf] at hd'
    exact (List.mem_filter.1 hd').1
  obtain ⟨⟨c, hc, hs, hg, hall⟩, href, hwr, hwc⟩ := h
  exact ⟨⟨c, hsub.subset hc, hs, hg, fun d hd hrd => hall d (hmem d hd hrd) hrd⟩,
    fun d hd hrf => href d (hmem d hd hrf.1) hrf, hwr, fun d hd hrd => hwc d (hmem d hd hrd) hrd⟩

/-! ### Ranges -/

/-- Security: evidence is not reused beyond its range. A requirement over the range `D` is not
satisfied when the test `D.sub E` fails for every claim that it reads and that states a range
`E`, whatever those claims and the claims that state no range say. -/
theorem Requirement.not_satisfiedWith_of_no_claim_over {good : Claim → Prop} {cs : List Claim}
    {r : Requirement} {D : Domain} (hr : r.domain = some D)
    (h : ∀ c ∈ cs, r.Reads c → ∀ E, c.domain = some E → D.sub E = false) :
    ¬ r.SatisfiedWith good cs := by
  rintro ⟨⟨c, hc, ⟨hid, hcov⟩, _⟩, _⟩
  cases hd : c.domain with
  | none => simp [covers, hr, hd] at hcov
  | some E => simp [covers, hr, hd, h c hc hid E hd] at hcov

/-- Security: a missing statement is not read as the strongest one. A requirement over a range
is not satisfied when every claim that it reads states no range. -/
theorem Requirement.not_satisfiedWith_of_claims_without_domain {good : Claim → Prop}
    {cs : List Claim} {r : Requirement} {D : Domain} (hr : r.domain = some D)
    (h : ∀ c ∈ cs, r.Reads c → c.domain = none) : ¬ r.SatisfiedWith good cs :=
  not_satisfiedWith_of_no_claim_over hr fun c hc hid E hE => by
    rw [h c hc hid] at hE
    cases hE

/-- Security: a requirement that asks for no range is not satisfied when every claim that it
reads states one. A claim over some range never meets a requirement that does not say over
which range it asks. -/
theorem Requirement.not_satisfiedWith_of_only_claims_over {good : Claim → Prop}
    {cs : List Claim} {r : Requirement} (hr : r.domain = none)
    (h : ∀ c ∈ cs, r.Reads c → c.domain ≠ none) : ¬ r.SatisfiedWith good cs := by
  rintro ⟨⟨c, hc, ⟨hid, hcov⟩, _⟩, _⟩
  cases hd : c.domain with
  | none => exact h c hc hid hd
  | some E => simp [covers, hr, hd] at hcov

/-- What a satisfied requirement over a range means: some claim of `cs` with its id and its
subject meets the condition over a range that contains every point of the asked range. -/
theorem Requirement.SatisfiedWith.exists_covering {good : Claim → Prop} {cs : List Claim}
    {r : Requirement} {D : Domain} (h : r.SatisfiedWith good cs) (hr : r.domain = some D) :
    ∃ c ∈ cs, r.Reads c ∧ good c ∧ ∃ E, c.domain = some E ∧ ∀ x, D.Holds x → E.Holds x := by
  obtain ⟨⟨c, hc, ⟨hid, hcov⟩, hg, _⟩, _⟩ := h
  cases hd : c.domain with
  | none => simp [covers, hr, hd] at hcov
  | some E =>
    have hsub : D.sub E = true := by simpa [covers, hr, hd] using hcov
    exact ⟨c, hc, hid, hg, E, hd, Domain.sub_sound hsub⟩

/-- Narrowing the asked range keeps "satisfied": a requirement satisfied over `D` is satisfied
over every well-formed range `D'` that `Domain.sub` places inside `D`, which for a well-formed
`D'` is every one whose points are points of `D` (`Domain.sub_complete`). The range that serves
over `D` covers `D'` (`Domain.sub_trans`) and is compared with the same records, and a
refutation that applies to `D'` applies to `D` (`Domain.disjoint_of_sub`). A weaker record over
a range between `D'` and `D` supports the narrower requirement and does not defeat it, being
over another range. The narrower range must be well-formed: a requirement over a range that is
not is never satisfied (`Requirement.not_satisfiedWith_of_illFormed`). -/
theorem Requirement.SatisfiedWith.narrow {good : Claim → Prop} {cs : List Claim}
    {r : Requirement} {D D' : Domain} (h : r.SatisfiedWith good cs) (hr : r.domain = some D)
    (hsub : D'.sub D = true) (hwf : D'.wellFormed = true) :
    ({ r with domain := some D' } : Requirement).SatisfiedWith good cs := by
  obtain ⟨⟨c, hc, ⟨hid, hcov⟩, hg, hall⟩, href, _, hwc⟩ := h
  refine ⟨⟨c, hc, ⟨hid, ?_⟩, hg, hall⟩, fun d hd hrf => href d hd ⟨hrf.1, hrf.2.1, ?_⟩,
    hwf, hwc⟩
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

/-- The control of `Requirement.not_satisfiedWith_of_refutes`: a claim over a well-formed range
that is provably elsewhere than a non-empty asked range (`D.disjoint E = true`), refuted or
not, changes nothing for the requirement. (For an empty asked range the test `Domain.sub` can
place it inside a range that `Domain.disjoint` places elsewhere; an empty asked range is not
well-formed, and the requirement over it is not satisfied.) -/
theorem Requirement.satisfiedWith_cons_of_disjoint {good : Claim → Prop} {cs : List Claim}
    {r : Requirement} {c : Claim} {D E : Domain} (hr : r.domain = some D)
    (hc : c.domain = some E) (hd : D.disjoint E = true) (hne : ∃ x, D.Holds x)
    (hwf : E.wellFormed = true) :
    r.SatisfiedWith good (c :: cs) ↔ r.SatisfiedWith good cs :=
  satisfiedWith_cons_of_not_supports_of_not_refutes
    (fun hs => by
      have hsub : D.sub E = true := by simpa [covers, hr, hc] using hs.2
      obtain ⟨x, hx⟩ := hne
      exact Domain.disjoint_sound hd ⟨x, hx, Domain.sub_sound hsub x hx⟩)
    (fun hrf => by simpa [elsewhere, hr, hc, hd] using hrf.2.2)
    (fun _ => by rw [hc]; exact hwf)

/-! ### The three readings -/

/-- The level of `r` alone: `Requirement.SatisfiedWith` for the condition that a claim is at
least as strong as `r.required`. The range of some supporting claim of `cs` serves `r`: that
claim, and every claim that `r` reads over the same range, reaches the level; and no refutation
applies. The assumptions that the claims carry are not read, so it is not a guarantee on its
own: it accepts a claim that is `proven` or `tested` under a named assumption, for example the
conclusion of `deriveUnder` from one `assumed` premise, which is `proven` under the name of
that premise. Use `check` or `checkAllowing` to decide a requirement. No check uses this
reading: it is the half
of `Requirement.Satisfied` and of `Requirement.SatisfiedAllowing` that is about the status
(`Requirement.Satisfied.satisfiedLevel`, `Requirement.SatisfiedAllowing.satisfiedLevel`). -/
def Requirement.SatisfiedLevel (cs : List Claim) (r : Requirement) : Prop :=
  r.SatisfiedWith (fun c => r.required ≤ c.status) cs

/-- The computable form of `Requirement.SatisfiedLevel`. -/
def Requirement.holdsLevel (cs : List Claim) (r : Requirement) : Bool :=
  r.holdsWith (fun c => r.required.ble c.status) cs

theorem Requirement.holdsLevel_iff (cs : List Claim) (r : Requirement) :
    r.holdsLevel cs = true ↔ r.SatisfiedLevel cs :=
  holdsWith_iff (fun _ => Iff.rfl) cs r

instance (cs : List Claim) (r : Requirement) : Decidable (r.SatisfiedLevel cs) :=
  decidable_of_iff _ (r.holdsLevel_iff cs)

/-- `r` is satisfied by `cs`: `Requirement.SatisfiedWith` for the condition that a claim is at
least as strong as `r.required` and carries no assumption (`Claim.carried`: it is not `assumed`,
and it names none). So:

1. the range of some claim of `cs` serves `r`: that claim has the id `r.claim` and the subject
   `r.subject`, its range covers the range that `r` asks for, it reaches the level and carries
   nothing, and so does every claim with that id and subject over the same range;
2. no refuted claim with that id and subject applies to `r`, unless `r.required` is `refuted`:
   a refuted claim applies unless its range is provably elsewhere than the asked one;
3. the range that `r` asks for and the range of every claim with that id and subject are
   well-formed (`Requirement.WellRanged`).

"The same range" is decided by the test `Domain.same`. On the well-formed ranges that the third
clause leaves, it answers `true` exactly when the two ranges have the same points
(`Domain.same_iff_of_wellFormed`), so no limit of that test remains on the accepting side; a
range that is not well-formed fails the requirement
(`Requirement.not_satisfied_of_range_not_recognised`).

No assumption is allowed: it is `Requirement.SatisfiedAllowing` with the empty list
(`Requirement.satisfied_iff_satisfiedAllowing_nil`). The level and the assumptions are
independent: a requirement for `assumed` does not allow an `assumed` claim
(`Requirement.not_satisfied_of_assumed`); a requirement that accepts an assumption names it, with
`checkAllowing`.

An id, a subject and a range name one proposition over one set of inputs, so two claims with one
id and one subject over one range are two records about the same thing, and the weakest of them
decides: the check does not rest on the convention that ids are unique, which it does not
verify. A record over another range does not decide: a test over `[0, 20]` beside a proof over
`[0, 10]` does not fail a requirement for `proven` over `[2, 5]`, which the proof meets. A
refuted claim is not set aside in that way: one that `r` reads and whose range is not provably
elsewhere fails every requirement on it except one for `refuted`
(`Requirement.not_satisfied_of_refuted`), wherever it stands in `cs`
(`Requirement.satisfied_perm`). A claim with the id and another subject is not read.

For claims and requirements that state no range this is the reading by id and subject: `r` reads
some claim, and every claim that it reads reaches the level and carries nothing
(`Requirement.satisfied_iff_satisfiedByKey`). -/
def Requirement.Satisfied (cs : List Claim) (r : Requirement) : Prop :=
  r.SatisfiedWith (fun c => r.required ≤ c.status ∧ c.carried = []) cs

/-- The computable form of `Requirement.Satisfied`. -/
def Requirement.holds (cs : List Claim) (r : Requirement) : Bool :=
  r.holdsWith (fun c => r.required.ble c.status && c.carried.isEmpty) cs

theorem Requirement.holds_iff (cs : List Claim) (r : Requirement) :
    r.holds cs = true ↔ r.Satisfied cs :=
  holdsWith_iff (fun c => by
    simp only [Bool.and_eq_true, List.isEmpty_iff]
    exact Iff.rfl) cs r

instance (cs : List Claim) (r : Requirement) : Decidable (r.Satisfied cs) :=
  decidable_of_iff _ (r.holds_iff cs)

/-- The check is at most as permissive as the level alone: what it adds is that the claims that
decide carry no assumption. -/
theorem Requirement.Satisfied.satisfiedLevel {cs : List Claim} {r : Requirement}
    (h : r.Satisfied cs) : r.SatisfiedLevel cs :=
  SatisfiedWith.imp (fun _ _ _ hg => hg.1) h

/-- Compatibility: when no claim of `cs` that `r` reads carries an assumption, the check and the
level alone are the same. -/
theorem Requirement.satisfied_iff_satisfiedLevel {cs : List Claim} {r : Requirement}
    (hno : ∀ c ∈ cs, r.Reads c → c.carried = []) :
    r.Satisfied cs ↔ r.SatisfiedLevel cs :=
  ⟨Satisfied.satisfiedLevel, SatisfiedWith.imp fun c hc hid hg => ⟨hg, hno c hc hid⟩⟩

/-- Compatibility for a required status of `proven` or `tested`: when no claim of `cs` that `r`
reads names an assumption (`Claim.assumptions`), the check and the level alone are the same. A
claim that `r` reads may be `assumed`, and so carry its own id: it meets the condition of
neither, since `assumed` is below neither `proven` nor `tested`. -/
theorem Requirement.satisfied_iff_satisfiedLevel_of_floor {cs : List Claim} {r : Requirement}
    (hreq : r.required = .proven ∨ r.required = .tested)
    (hno : ∀ c ∈ cs, r.Reads c → c.assumptions = []) :
    r.Satisfied cs ↔ r.SatisfiedLevel cs := by
  refine ⟨Satisfied.satisfiedLevel, SatisfiedWith.imp fun c hc hid hle => ⟨hle, ?_⟩⟩
  refine Claim.carried_eq_nil_iff.2 ⟨fun hs => ?_, hno c hc hid⟩
  have hle : r.required ≤ c.status := hle
  rw [hs] at hle
  rcases hreq with hr | hr <;> rw [hr] at hle <;> exact absurd hle (by decide)

/-- Security, no assumption is allowed: a claim that a requirement reads and that carries an
assumption fails it, whatever its status and whatever the level required, when every supporting
claim of `cs` is over its range. The last hypothesis is needed since claims can state a range: a
record over another range does not decide (`Requirement.SatisfiedWith.cons_of_other_range`; a
`#guard` at the end of this file). It holds when no claim of `cs` states a range
(`Claim.sameRange_of_no_domain`). -/
theorem Requirement.not_satisfied_of_carried {cs : List Claim} {r : Requirement} {c : Claim}
    (hc : c ∈ cs) (hid : r.Reads c) (hne : c.carried ≠ [])
    (hone : ∀ d ∈ cs, r.Supports d → c.sameRange d = true) : ¬ r.Satisfied cs :=
  not_satisfiedWith_of_not_good hc hid (fun h => hne h.2) hone

/-- Security: an `assumed` claim that a requirement reads fails it, for every level required,
`assumed`, `unknown` and `refuted` included, when every supporting claim of `cs` is over its
range. Asking for the level `assumed` does not allow an assumption. -/
theorem Requirement.not_satisfied_of_assumed {cs : List Claim} {r : Requirement} {c : Claim}
    (hc : c ∈ cs) (hid : r.Reads c) (hs : c.status = .assumed)
    (hone : ∀ d ∈ cs, r.Supports d → c.sameRange d = true) : ¬ r.Satisfied cs :=
  not_satisfied_of_carried hc hid (fun h => (Claim.carried_eq_nil_iff.1 h).1 hs) hone

/-- Security: a claim that a requirement reads and that names an assumption fails it, whatever
its status and the level required, when every supporting claim of `cs` is over its range. -/
theorem Requirement.not_satisfied_of_assumptions {cs : List Claim} {r : Requirement} {c : Claim}
    (hc : c ∈ cs) (hid : r.Reads c) (ha : c.assumptions ≠ [])
    (hone : ∀ d ∈ cs, r.Supports d → c.sameRange d = true) : ¬ r.Satisfied cs :=
  not_satisfied_of_carried hc hid (fun h => ha (Claim.carried_eq_nil_iff.1 h).2) hone

/-- `Requirement.not_satisfied_of_carried` for claims that state no range, with no hypothesis
on the supporting claims: the statement that it had before claims could state a range. -/
theorem Requirement.not_satisfied_of_carried_of_no_domain {cs : List Claim} {r : Requirement}
    {c : Claim} (hcs : ∀ c ∈ cs, c.domain = none) (hc : c ∈ cs) (hid : r.Reads c)
    (hne : c.carried ≠ []) : ¬ r.Satisfied cs :=
  not_satisfied_of_carried hc hid hne fun d hd _ =>
    Claim.sameRange_of_no_domain (hcs c hc) (hcs d hd)

/-- `Requirement.not_satisfied_of_assumed` for claims that state no range, with no hypothesis
on the supporting claims. -/
theorem Requirement.not_satisfied_of_assumed_of_no_domain {cs : List Claim} {r : Requirement}
    {c : Claim} (hcs : ∀ c ∈ cs, c.domain = none) (hc : c ∈ cs) (hid : r.Reads c)
    (hs : c.status = .assumed) : ¬ r.Satisfied cs :=
  not_satisfied_of_assumed hc hid hs fun d hd _ =>
    Claim.sameRange_of_no_domain (hcs c hc) (hcs d hd)

/-- `Requirement.not_satisfied_of_assumptions` for claims that state no range, with no
hypothesis on the supporting claims. -/
theorem Requirement.not_satisfied_of_assumptions_of_no_domain {cs : List Claim}
    {r : Requirement} {c : Claim} (hcs : ∀ c ∈ cs, c.domain = none) (hc : c ∈ cs)
    (hid : r.Reads c) (ha : c.assumptions ≠ []) : ¬ r.Satisfied cs :=
  not_satisfied_of_assumptions hc hid ha fun d hd _ =>
    Claim.sameRange_of_no_domain (hcs c hc) (hcs d hd)

/-- Security: an applicable refutation is not ignored. A refuted claim that a requirement reads
(one with its id and its subject) and whose range is not provably elsewhere fails it, whatever
the other claims say and wherever the refuted claim stands (the level `refuted` is reached by
every status, so it is excepted). The hypothesis on the range is needed: a refutation over a
range that `Domain.disjoint` places elsewhere than the asked one does not apply (a `#guard` at
the end of this file). -/
theorem Requirement.not_satisfied_of_refuted {cs : List Claim} {r : Requirement} {c : Claim}
    (hc : c ∈ cs) (hid : r.Reads c) (hr : c.status = .refuted)
    (hel : r.elsewhere c = false) (hreq : r.required ≠ .refuted) : ¬ r.Satisfied cs :=
  not_satisfiedWith_of_refutes hc ⟨hid, hr, hel⟩ hreq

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
    r.Satisfied cs ↔ r.Satisfied cs' :=
  satisfiedWith_perm hp

/-- Narrowing the asked range to a well-formed one keeps "satisfied"
(`Requirement.SatisfiedWith.narrow`). -/
theorem Requirement.Satisfied.narrow {cs : List Claim} {r : Requirement} {D D' : Domain}
    (h : r.Satisfied cs) (hr : r.domain = some D) (hsub : D'.sub D = true)
    (hwf : D'.wellFormed = true) :
    ({ r with domain := some D' } : Requirement).Satisfied cs :=
  SatisfiedWith.narrow h hr hsub hwf

/-- Two equal ranges that `Domain.same` does not recognise are not compared as two ranges: one
of them is not well-formed, and the requirement is not satisfied. The claims are a proof over
`5 ≤ v ≤ 10` and a test over `0 ≤ v ≤ 10` with `5 ≤ v ≤ 20`, which is the same set of inputs
written with two constraints on one variable, and `Domain.same` does not relate the two. The
requirement for `proven` over `6 ≤ v ≤ 7` is not satisfied: the test is over a range that is not
well-formed. The other two clauses of `Requirement.SatisfiedWith` hold for these claims, the
test being read as a record over another range (a `#guard` at the end of this file). With the
test written over `5 ≤ v ≤ 10` the requirement is not satisfied either, the test then defeating
the proof. -/
theorem Requirement.not_satisfied_of_range_not_recognised :
    (∀ x, (Domain.mk [("v", ⟨0, 10⟩), ("v", ⟨5, 20⟩)]).Holds x ↔
      (Domain.mk [("v", ⟨5, 10⟩)]).Holds x) ∧
    (Domain.mk [("v", ⟨0, 10⟩), ("v", ⟨5, 20⟩)]).same ⟨[("v", ⟨5, 10⟩)]⟩ = false ∧
    ¬ (Requirement.mk "x" .proven none (some ⟨[("v", ⟨6, 7⟩)]⟩)).Satisfied
      [⟨"x", .proven, "", "", [], [], none, some ⟨[("v", ⟨5, 10⟩)]⟩⟩,
       ⟨"x", .tested, "", "", [], [], none, some ⟨[("v", ⟨0, 10⟩), ("v", ⟨5, 20⟩)]⟩⟩] ∧
    ¬ (Requirement.mk "x" .proven none (some ⟨[("v", ⟨6, 7⟩)]⟩)).Satisfied
      [⟨"x", .proven, "", "", [], [], none, some ⟨[("v", ⟨5, 10⟩)]⟩⟩,
       ⟨"x", .tested, "", "", [], [], none, some ⟨[("v", ⟨5, 10⟩)]⟩⟩] := by
  refine ⟨fun x => ?_, by decide, by decide, by decide⟩
  simp only [Domain.Holds, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, Interval.Mem]
  omega

/-- The first-claim reading of a requirement: the first claim of `cs` that supports `r` (with
the id `r.claim` and the subject `r.subject`, over a range that covers the asked one) exists,
is at least as strong as `r.required` and carries no assumption; later such claims are not
read. It takes the first supporting claim, not the first claim that `r` reads: for claims and
requirements without ranges the two are the same claim. No check uses it. It is defined to state
how `Requirement.Satisfied` relates to it: `Satisfied` implies it when the supporting claims of
`cs` are over one range (`Requirement.Satisfied.satisfiedFirst`), and not in general, since a
weaker record over another range may come first
(`Requirement.satisfied_not_satisfiedFirst`); when the ids of `cs` are pairwise distinct,
`Satisfied` is this reading with the ranges well-formed, which this reading does not ask
(`Requirement.satisfied_iff_satisfiedFirst`). -/
def Requirement.SatisfiedFirst (cs : List Claim) (r : Requirement) : Prop :=
  ∃ c, cs.find? r.supports = some c ∧ r.required ≤ c.status ∧ c.carried = []

/-- When the supporting claims of `cs` are over one range, reading every claim with the id and
the subject is at most as permissive as reading the first supporting one. The hypothesis holds
when no claim of `cs` states a range (`Claim.sameRange_of_no_domain`). It is needed
(`Requirement.satisfied_not_satisfiedFirst`). -/
theorem Requirement.Satisfied.satisfiedFirst {cs : List Claim} {r : Requirement}
    (hone : ∀ c ∈ cs, ∀ d ∈ cs, r.Supports c → r.Supports d → d.sameRange c = true)
    (h : r.Satisfied cs) : r.SatisfiedFirst cs := by
  obtain ⟨⟨c, hc, hs, _, hall⟩, _⟩ := h
  cases hf : cs.find? r.supports with
  | none => exact absurd ((r.supports_iff c).2 hs) (List.find?_eq_none.1 hf c hc)
  | some d =>
    have hd := List.mem_of_find?_eq_some hf
    have hds := (r.supports_iff d).1 (List.find?_some hf)
    exact ⟨d, hf, hall d hd hds.1 (hone c hc d hd hs hds)⟩

/-- For claims that state no range, the first-claim reading leaves nothing to ask of the ranges:
its supporting claim states none, so the requirement asks for none. -/
theorem Requirement.SatisfiedFirst.wellRanged_of_no_domain {cs : List Claim} {r : Requirement}
    (hcs : ∀ c ∈ cs, c.domain = none) (h : r.SatisfiedFirst cs) : r.WellRanged cs := by
  obtain ⟨c, hf, _⟩ := h
  have hc := List.mem_of_find?_eq_some hf
  have hcov := ((r.supports_iff c).1 (List.find?_some hf)).2
  refine Requirement.wellRanged_of_no_domain (fun d hd _ => hcs d hd) ?_
  cases hr : r.domain with
  | none => rfl
  | some D => simp [covers, hr, hcs c hc] at hcov

/-- The limit of `Requirement.Satisfied.satisfiedFirst`: with a test over `[0, 20]` followed by
a proof over `[0, 10]`, the requirement for `proven` over `[2, 5]` is satisfied, by the range of
the proof, and the first supporting claim is the test. -/
theorem Requirement.satisfied_not_satisfiedFirst :
    (Requirement.mk "x" .proven none (some ⟨[("v", ⟨2, 5⟩)]⟩)).Satisfied
      [⟨"x", .tested, "", "", [], [], none, some ⟨[("v", ⟨0, 20⟩)]⟩⟩,
       ⟨"x", .proven, "", "", [], [], none, some ⟨[("v", ⟨0, 10⟩)]⟩⟩] ∧
    ¬ (Requirement.mk "x" .proven none (some ⟨[("v", ⟨2, 5⟩)]⟩)).SatisfiedFirst
      [⟨"x", .tested, "", "", [], [], none, some ⟨[("v", ⟨0, 20⟩)]⟩⟩,
       ⟨"x", .proven, "", "", [], [], none, some ⟨[("v", ⟨0, 10⟩)]⟩⟩] := by
  refine ⟨by decide, ?_⟩
  rintro ⟨c, hc, hle, _⟩
  have hf : (List.find? (Requirement.mk "x" .proven none (some ⟨[("v", ⟨2, 5⟩)]⟩)).supports
      [⟨"x", .tested, "", "", [], [], none, some ⟨[("v", ⟨0, 20⟩)]⟩⟩,
       ⟨"x", .proven, "", "", [], [], none, some ⟨[("v", ⟨0, 10⟩)]⟩⟩]).map (·.status) =
      some .tested := by decide
  rw [hc] at hf
  have hst : c.status = .tested := Option.some.inj hf
  rw [hst] at hle
  exact absurd hle (by decide)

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
claim with the id and the subject is reading the first supporting one, with the ranges
well-formed (`Requirement.WellRanged`), which the first-claim reading does not ask. For claims
that state no range the last clause adds nothing
(`Requirement.SatisfiedFirst.wellRanged_of_no_domain`). -/
theorem Requirement.satisfied_iff_satisfiedFirst_of_keys {cs : List Claim} {r : Requirement}
    (hnd : (cs.map fun c => (c.id, c.subject)).Nodup) :
    r.Satisfied cs ↔ r.SatisfiedFirst cs ∧ r.WellRanged cs := by
  have huniq : ∀ c ∈ cs, ∀ d ∈ cs, r.Reads c → r.Reads d → d = c := fun c hc d hd hrc hrd =>
    eq_of_nodup_map hnd hd hc (by rw [hrc.1, hrc.2, hrd.1, hrd.2])
  refine ⟨fun h => ⟨Satisfied.satisfiedFirst (fun c hc d hd hsc hsd => by
    rw [huniq c hc d hd hsc.1 hsd.1]; exact c.sameRange_refl) h, h.wellRanged⟩, ?_⟩
  rintro ⟨⟨d, hd, hreq⟩, hwr⟩
  have hds : r.Supports d := (r.supports_iff d).1 (List.find?_some hd)
  have hdm : d ∈ cs := List.mem_of_find?_eq_some hd
  refine ⟨⟨d, hdm, hds, hreq, fun c hc hrc _ => ?_⟩, fun c hc hrf => ?_, hwr⟩
  · rw [huniq d hdm c hc hds.1 hrc]; exact hreq
  · have hle := hreq.1
    rw [← huniq d hdm c hc hds.1 hrf.1, hrf.2.1] at hle
    exact Status.le_antisymm hle (Status.refuted_le _)

/-- Compatibility: when the ids of `cs` are pairwise distinct, reading every claim with the id
and the subject is reading the first, with the ranges well-formed. -/
theorem Requirement.satisfied_iff_satisfiedFirst {cs : List Claim} {r : Requirement}
    (hnd : (cs.map (·.id)).Nodup) : r.Satisfied cs ↔ r.SatisfiedFirst cs ∧ r.WellRanged cs :=
  satisfied_iff_satisfiedFirst_of_keys (by
    rw [List.Nodup, List.pairwise_map] at hnd ⊢
    exact hnd.imp fun h e => h (congrArg Prod.fst e))

/-! ### Subjects -/

/-- The reading of a requirement by id alone, whatever the subjects: some claim of `cs` has
the id `r.claim`, and every claim of `cs` with that id is at least as strong as `r.required`.
The assumptions that the claims carry are not read, so it is not a guarantee on its own: it
accepts a claim that is `proven` under a named assumption, as a conclusion of `deriveUnder` can
be. No check uses it. It is the reading of the
level before claims and requirements could name a subject, and it is defined to state that
nothing changes for claims and requirements that name none
(`Requirement.satisfiedLevel_iff_satisfiedById`, `Requirement.satisfied_iff_satisfiedById`). -/
def Requirement.SatisfiedById (cs : List Claim) (r : Requirement) : Prop :=
  (∃ c ∈ cs, c.id = r.claim) ∧ ∀ c ∈ cs, c.id = r.claim → r.required ≤ c.status

/-- Compatibility, with no hypothesis but the absence of ranges: when no claim of `cs` states a
range and `r` asks for none, the level of `r` is reached exactly when `r` reads some claim of
`cs` and every claim of `cs` that it reads is at least as strong as `r.required`, which is what
`Requirement.SatisfiedLevel` was before claims and requirements could state a range. -/
theorem Requirement.satisfiedLevel_iff_satisfiedByKey {cs : List Claim} {r : Requirement}
    (hcs : ∀ c ∈ cs, c.domain = none) (hr : r.domain = none) :
    r.SatisfiedLevel cs ↔
      (∃ c ∈ cs, r.Reads c) ∧ ∀ c ∈ cs, r.Reads c → r.required ≤ c.status :=
  satisfiedWith_iff_of_no_domain (fun _ h => h) hcs hr

/-- Compatibility, with no hypothesis but the absence of ranges: when no claim of `cs` states a
range and `r` asks for none, `r` is satisfied exactly when it reads some claim of `cs` and
every claim of `cs` that it reads is at least as strong as `r.required` and carries no
assumption, which is what `Requirement.Satisfied` was before claims and requirements could
state a range. Every verdict of `check` on claims and requirements without ranges is therefore
kept (`check_met_iff`, `mem_failing`). -/
theorem Requirement.satisfied_iff_satisfiedByKey {cs : List Claim} {r : Requirement}
    (hcs : ∀ c ∈ cs, c.domain = none) (hr : r.domain = none) :
    r.Satisfied cs ↔
      (∃ c ∈ cs, r.Reads c) ∧ ∀ c ∈ cs, r.Reads c → r.required ≤ c.status ∧ c.carried = [] :=
  satisfiedWith_iff_of_no_domain (fun _ h => h.1) hcs hr

/-- Compatibility: when no claim of `cs` names a subject or states a range, and `r` names no
subject and asks for no range, the level of `r` is reached exactly when it is under the reading
by id alone. -/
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
subject and asks for no range, and no claim that `r` reads carries an assumption, `r` is
satisfied exactly when it is under the reading by id alone. The last hypothesis is needed: that
reading does not read assumptions, and the check allows none. -/
theorem Requirement.satisfied_iff_satisfiedById {cs : List Claim} {r : Requirement}
    (hcs : ∀ c ∈ cs, c.subject = none) (hr : r.subject = none)
    (hcd : ∀ c ∈ cs, c.domain = none) (hrd : r.domain = none)
    (hno : ∀ c ∈ cs, r.Reads c → c.carried = []) :
    r.Satisfied cs ↔ r.SatisfiedById cs :=
  (satisfied_iff_satisfiedLevel hno).trans (satisfiedLevel_iff_satisfiedById hcs hr hcd hrd)

/-- Security: a requirement about the subject `s` is not satisfied when no claim with its id
is about `s`, whatever the claims with its id about other subjects, or about none, say. -/
theorem Requirement.not_satisfied_of_no_claim_about {cs : List Claim} {r : Requirement}
    {s : String} (hr : r.subject = some s)
    (h : ∀ c ∈ cs, c.id = r.claim → c.subject ≠ some s) : ¬ r.Satisfied cs := by
  rintro ⟨⟨c, hc, ⟨⟨hid, hsub⟩, _⟩, _⟩, _⟩
  exact h c hc hid (hsub.trans hr)

/-- Security: a requirement that names no subject is not satisfied when every claim with its
id names one. A claim about some subject never meets a requirement that does not say which
subject it is about. -/
theorem Requirement.not_satisfied_of_only_claims_about {cs : List Claim} {r : Requirement}
    (hr : r.subject = none) (h : ∀ c ∈ cs, c.id = r.claim → c.subject ≠ none) :
    ¬ r.Satisfied cs := by
  rintro ⟨⟨c, hc, ⟨⟨hid, hsub⟩, _⟩, _⟩, _⟩
  exact h c hc hid (hsub.trans hr)

/-- A claim that `r` does not read changes nothing for `r`, whatever its status. -/
theorem Requirement.satisfied_cons_of_not_reads {cs : List Claim} {r : Requirement} {c : Claim}
    (h : ¬ r.Reads c) : r.Satisfied (c :: cs) ↔ r.Satisfied cs :=
  satisfiedWith_cons_of_not_reads h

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
`checkAllowing`. Which records are over the same range is decided by the test `Domain.same`,
which on well-formed ranges answers exactly whether two ranges have the same points
(`Domain.same_iff_of_wellFormed`); a requirement over a range that is not well-formed, or that
reads a claim over one, is unmet (`Requirement.WellRanged`), so no limit of that test is left
on the side of "met". -/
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

/-- Compatibility, with no hypothesis but the absence of ranges: when no claim of `cs` states a
range and no requirement of `p` asks for one, `check` is met exactly when every requirement
reads some claim and every claim that it reads reaches its level and carries no assumption, as
before claims and requirements could state a range. -/
theorem check_met_iff_of_no_domain {cs : List Claim} {p : Profile}
    (hcs : ∀ c ∈ cs, c.domain = none) (hp : ∀ r ∈ p, r.domain = none) :
    check cs p = .met ↔ ∀ r ∈ p, (∃ c ∈ cs, r.Reads c) ∧
      ∀ c ∈ cs, r.Reads c → r.required ≤ c.status ∧ c.carried = [] :=
  check_met_iff.trans (forall_congr' fun r => forall_congr' fun hr =>
    Requirement.satisfied_iff_satisfiedByKey hcs (hp r hr))

/-! ## Monotonicity -/

/-- `Strengthened cs cs'`: `cs'` lists the same ids, subjects and ranges in the same order as
`cs`, each with a status at least as strong and carrying (`Claim.carried`) no assumption that
the claim of `cs` did not carry. Evidence, scope and premises may change, and assumptions may be
dropped.

A status at least as strong is not enough: a claim that gains an assumption is not stronger. A
`tested` claim that names no assumption meets a requirement for `tested`, and the `proven`
claim that names the assumption `h` does not; an `unknown` claim meets a requirement for
`unknown`, and the `assumed` claim, which carries its own id, does not (the `#guard`s at the
end of this file).

The range is kept, written the same: a claim moved to another range no longer supports what it
supported, whatever its status (a `#guard` at the end of this file). -/
inductive Strengthened : List Claim → List Claim → Prop
  | nil : Strengthened [] []
  | cons {c c' : Claim} {cs cs' : List Claim} :
      c.id = c'.id → c.subject = c'.subject → c.domain = c'.domain → c.status ≤ c'.status →
      (∀ a ∈ c'.carried, a ∈ c.carried) → Strengthened cs cs' →
      Strengthened (c :: cs) (c' :: cs')

/-- Every claim of the stronger list has a claim of the weaker list with its id, its subject
and its range, a status at most as strong, and every assumption that it carries. -/
theorem Strengthened.exists_of_mem_right {cs cs' : List Claim} (hs : Strengthened cs cs')
    {x' : Claim} (hx' : x' ∈ cs') :
    ∃ x ∈ cs, x.id = x'.id ∧ x.subject = x'.subject ∧ x.domain = x'.domain ∧
      x.status ≤ x'.status ∧ ∀ a ∈ x'.carried, a ∈ x.carried := by
  induction hs with
  | nil => exact nomatch hx'
  | cons hid hsb hdm hle hsub _ ih =>
    rcases List.mem_cons.1 hx' with rfl | hx'
    · exact ⟨_, List.mem_cons_self .., hid, hsb, hdm, hle, hsub⟩
    · obtain ⟨x, hx, h⟩ := ih hx'
      exact ⟨x, List.mem_cons_of_mem _ hx, h⟩

/-- Every claim of the weaker list has a claim of the stronger list with its id, its subject
and its range, a status at least as strong, and no assumption that it does not carry. -/
theorem Strengthened.exists_of_mem_left {cs cs' : List Claim} (hs : Strengthened cs cs')
    {x : Claim} (hx : x ∈ cs) :
    ∃ x' ∈ cs', x.id = x'.id ∧ x.subject = x'.subject ∧ x.domain = x'.domain ∧
      x.status ≤ x'.status ∧ ∀ a ∈ x'.carried, a ∈ x.carried := by
  induction hs with
  | nil => exact nomatch hx
  | cons hid hsb hdm hle hsub _ ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, List.mem_cons_self .., hid, hsb, hdm, hle, hsub⟩
    · obtain ⟨x', hx', h⟩ := ih hx
      exact ⟨x', List.mem_cons_of_mem _ hx', h⟩

/-- `StrengthenedPlain cs cs'`: the relation that the monotonicity of the plain `check` uses
(`check_mono_plain`). `cs'` lists the same ids, subjects and ranges in the same order as `cs`,
each claim of `cs` that carries no assumption is replaced by one that carries none and has a
status at least as strong, and no claim that is not refuted is replaced by a refuted one. A
claim of `cs` that carries an assumption serves no requirement under `check`, so nothing more
is asked of what replaces it: its status may be lower, but not `refuted`.

The last condition is needed since claims can state a range. A claim that carries an assumption
defeats only the range that it is over, so a requirement can be satisfied by a claim over
another range; the same claim made `refuted` is a refutation that applies to that requirement (a
`#guard` at the end of this file). For a claim that carries no assumption it follows from the
condition on the status.

Use it for a statement about `check` alone; use `Strengthened` for a statement that must also
hold for `checkAllowing`.

It is implied by `Strengthened` (`Strengthened.plain`) and it is enough for `check`
(`check_mono_plain`). Among relations that pair claims of the same id, subject and range
position by position, its condition on a claim that carries no assumption is necessary for one
claim: if replacing `c` by `c'` of the same id, subject and range turns no satisfied
requirement into an unsatisfied one, that condition holds
(`StrengthenedPlain.of_satisfied_imp`).
It is not the weakest relation on lists under which `check` is monotone: `check` is monotone on
a pair of lists of two claims with one id that it does not relate, since a claim of the first
list that carries an assumption makes it meet no requirement
(`StrengthenedPlain.not_of_satisfied_imp`), on a pair of single claims with different ids
(`StrengthenedPlain.not_of_satisfied_imp_of_id_ne`), and on a pair of single claims with one id
and different subjects (`StrengthenedPlain.not_of_satisfied_imp_of_subject_ne`).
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
  | @cons c c' _ _ hid hsb hdm hle hsub _ ih =>
    refine .cons hid hsb hdm (fun hnil => ⟨hle, ?_⟩) (fun hr => ?_) ih
    · cases hc : c'.carried with
      | nil => rfl
      | cons a l =>
        have := hsub a (hc ▸ List.mem_cons_self ..)
        rw [hnil] at this
        cases this
    · have hle' : c.status ≤ c'.status := hle
      rw [hr] at hle'
      exact Status.le_antisymm hle' (Status.refuted_le _)

theorem StrengthenedPlain.exists_of_mem_right {cs cs' : List Claim}
    (hs : StrengthenedPlain cs cs') {x' : Claim} (hx' : x' ∈ cs') :
    ∃ x ∈ cs, x.id = x'.id ∧ x.subject = x'.subject ∧ x.domain = x'.domain ∧
      (x.carried = [] → x.status ≤ x'.status ∧ x'.carried = []) ∧
      (x'.status = .refuted → x.status = .refuted) := by
  induction hs with
  | nil => exact nomatch hx'
  | cons hid hsb hdm h hr _ ih =>
    rcases List.mem_cons.1 hx' with rfl | hx'
    · exact ⟨_, List.mem_cons_self .., hid, hsb, hdm, h, hr⟩
    · obtain ⟨x, hx, h⟩ := ih hx'
      exact ⟨x, List.mem_cons_of_mem _ hx, h⟩

theorem StrengthenedPlain.exists_of_mem_left {cs cs' : List Claim}
    (hs : StrengthenedPlain cs cs') {x : Claim} (hx : x ∈ cs) :
    ∃ x' ∈ cs', x.id = x'.id ∧ x.subject = x'.subject ∧ x.domain = x'.domain ∧
      (x.carried = [] → x.status ≤ x'.status ∧ x'.carried = []) ∧
      (x'.status = .refuted → x.status = .refuted) := by
  induction hs with
  | nil => exact nomatch hx
  | cons hid hsb hdm h hr _ ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, List.mem_cons_self .., hid, hsb, hdm, h, hr⟩
    · obtain ⟨x', hx', h⟩ := ih hx
      exact ⟨x', List.mem_cons_of_mem _ hx', h⟩

/-- A requirement satisfied under the plain check stays satisfied under `StrengthenedPlain`. -/
theorem Requirement.Satisfied.mono_plain {cs cs' : List Claim} {r : Requirement}
    (hs : StrengthenedPlain cs cs') (h : r.Satisfied cs) : r.Satisfied cs' :=
  SatisfiedWith.of_paired (fun _ hx _ => hs.exists_of_mem_left hx)
    (fun _ hx' _ => hs.exists_of_mem_right hx') (fun _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
    (fun _ _ h _ hg => ⟨Status.le_trans hg.1 (h.2.2.2.1 hg.2).1, (h.2.2.2.1 hg.2).2⟩)
    (fun _ _ h => h.2.2.2.2) h

/-- Monotonicity of the plain check under `StrengthenedPlain`, which asks less than
`Strengthened`: it never turns "met" into "unmet". -/
theorem check_mono_plain {cs cs' : List Claim} {p : Profile} (hs : StrengthenedPlain cs cs')
    (h : check cs p = .met) : check cs' p = .met :=
  check_met_iff.2 fun r hr => (check_met_iff.1 h r hr).mono_plain hs

/-- Necessity, for one claim: if replacing `c` by `c'`, with the same id, subject and range,
turns no satisfied requirement into an unsatisfied one, and `c'` is not refuted unless `c` is,
the two are related as `StrengthenedPlain` asks. The hypothesis on the subject is needed, like
the one on the id (`StrengthenedPlain.not_of_satisfied_imp_of_subject_ne`). The hypothesis on
`refuted` is not implied by the others for one claim: an `assumed` claim satisfies no
requirement, so replacing it by a refuted one turns no satisfied requirement into an
unsatisfied one. The range of `c` is well-formed: a claim over a range that is not satisfies no
requirement that reads it, so nothing follows from replacing it. -/
theorem StrengthenedPlain.of_satisfied_imp {c c' : Claim} (hid : c.id = c'.id)
    (hsb : c.subject = c'.subject) (hdm : c.domain = c'.domain)
    (hwf : Domain.wellFormedOpt c.domain = true)
    (href : c'.status = .refuted → c.status = .refuted)
    (h : ∀ r : Requirement, r.Satisfied [c] → r.Satisfied [c']) :
    StrengthenedPlain [c] [c'] :=
  .cons hid hsb hdm (fun hnil => by
    have hsat : (Requirement.mk c.id c.status c.subject c.domain).Satisfied [c] :=
      ⟨⟨c, List.mem_singleton.2 rfl, ⟨⟨rfl, rfl⟩, Requirement.covers_of_domain_eq rfl⟩,
        ⟨Status.le_refl _, hnil⟩,
        fun d hd _ _ => by rw [List.mem_singleton.1 hd]; exact ⟨Status.le_refl _, hnil⟩⟩,
        fun d hd hrf => by rw [List.mem_singleton.1 hd] at hrf; exact hrf.2.1,
        hwf, fun d hd _ => by rw [List.mem_singleton.1 hd]; exact hwf⟩
    obtain ⟨⟨d, hd, _, hg, _⟩, _⟩ := h _ hsat
    rw [List.mem_singleton.1 hd] at hg
    exact hg) href .nil

/-- The limit of `StrengthenedPlain.of_satisfied_imp`, for lists: `StrengthenedPlain` is not
necessary for the monotonicity of the plain check. The list of a `tested` claim `x` and a
`proven` claim `x` that names `h` meets no requirement, so replacing the first claim by a
`refuted` one turns no satisfied requirement into an unsatisfied one; the two lists are not
related, since the first claim carries nothing and its status is lowered. -/
theorem StrengthenedPlain.not_of_satisfied_imp :
    (∀ r : Requirement,
      r.Satisfied [⟨"x", .tested, "", "", [], [], none, none⟩,
        ⟨"x", .proven, "", "", [], ["h"], none, none⟩] →
      r.Satisfied [⟨"x", .refuted, "", "", [], [], none, none⟩,
        ⟨"x", .proven, "", "", [], ["h"], none, none⟩]) ∧
    ¬ StrengthenedPlain
      [⟨"x", .tested, "", "", [], [], none, none⟩,
        ⟨"x", .proven, "", "", [], ["h"], none, none⟩]
      [⟨"x", .refuted, "", "", [], [], none, none⟩,
        ⟨"x", .proven, "", "", [], ["h"], none, none⟩] := by
  refine ⟨fun r h => ?_, fun h => ?_⟩
  · obtain ⟨⟨d, hd, hs, _, hall⟩, _⟩ := h
    have hx : r.Reads ⟨"x", .proven, "", "", [], ["h"], none, none⟩ ∧
        Claim.sameRange ⟨"x", .proven, "", "", [], ["h"], none, none⟩ d = true := by
      rcases List.mem_cons.1 hd with rfl | hd
      · exact ⟨hs.1, rfl⟩
      · obtain rfl := List.mem_singleton.1 hd
        exact ⟨hs.1, rfl⟩
    exact absurd (hall ⟨"x", .proven, "", "", [], ["h"], none, none⟩
      (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)) hx.1 hx.2).2 (by simp [Claim.carried])
  · cases h with
    | cons _ _ _ h _ _ => exact absurd (h (by simp [Claim.carried])).1 (by decide)

/-- The limit of `StrengthenedPlain.of_satisfied_imp`, for one claim: its hypothesis that the
ids are equal is not implied by monotonicity. An `assumed` claim `x` meets no requirement, so
replacing it by a `proven` claim `y` turns no satisfied requirement into an unsatisfied one; the
two are not related, since their ids differ. -/
theorem StrengthenedPlain.not_of_satisfied_imp_of_id_ne :
    (∀ r : Requirement, r.Satisfied [⟨"x", .assumed, "", "", [], [], none, none⟩] →
      r.Satisfied [⟨"y", .proven, "", "", [], [], none, none⟩]) ∧
    ¬ StrengthenedPlain [⟨"x", .assumed, "", "", [], [], none, none⟩]
      [⟨"y", .proven, "", "", [], [], none, none⟩] := by
  refine ⟨fun r h => ?_, fun h => ?_⟩
  · obtain ⟨⟨d, hd, _, hg, _⟩, _⟩ := h
    exact absurd hg.2 (by rw [List.mem_singleton.1 hd]; simp [Claim.carried])
  · cases h with
    | cons hid _ _ _ _ _ => exact absurd hid (by decide)

/-- The limit of `StrengthenedPlain.of_satisfied_imp`, for one claim: its hypothesis that the
subjects are equal is not implied by monotonicity and equal ids. An `assumed` claim `x` with no
subject meets no requirement, so replacing it by a `proven` claim `x` about the subject `m`
turns no satisfied requirement into an unsatisfied one; the two are not related, since their
subjects differ. -/
theorem StrengthenedPlain.not_of_satisfied_imp_of_subject_ne :
    (∀ r : Requirement, r.Satisfied [⟨"x", .assumed, "", "", [], [], none, none⟩] →
      r.Satisfied [⟨"x", .proven, "", "", [], [], some "m", none⟩]) ∧
    ¬ StrengthenedPlain [⟨"x", .assumed, "", "", [], [], none, none⟩]
      [⟨"x", .proven, "", "", [], [], some "m", none⟩] := by
  refine ⟨fun r h => ?_, fun h => ?_⟩
  · obtain ⟨⟨d, hd, _, hg, _⟩, _⟩ := h
    exact absurd hg.2 (by rw [List.mem_singleton.1 hd]; simp [Claim.carried])
  · cases h with
    | cons _ hsb _ _ _ _ => exact nomatch hsb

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

The inventory counts by id and subject, not by range: every record with the id and the subject
is counted, whatever range it states and whatever range the requirement asks for. A removed
refutation over any range, and a removed weaker record over the range that serves, both change
the count. A record of another id or subject is not counted, and changes nothing for the
requirement (`Requirement.satisfied_cons_of_not_reads`). A record whose range is rewritten
keeps the count: a refutation moved to a range that is provably elsewhere is not detected (a
`#guard` at the end of this file). The content inventory of the next section detects it.

What the model does not contain: that the inventory is the one the issuer issued. An inventory
lowered together with the claims passes; its integrity is an assumption of every result here.
-/

/-- An inventory of supports: for each conclusion id, the number of supports that the issuer
of a set of conclusions says it issued under that id, over every conclusion with the id, a
conclusion with no support counting as one (`supportCount`,
`SupportRequirement.SatisfiedComplete`). -/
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
    (h : r.SatisfiedComplete inv cs') : r.SatisfiedComplete inv cs :=
  ⟨hinv, SatisfiedWith.of_sublist hsub (h.1.trans hinv.symm) h.2⟩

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
        [⟨x, .refuted, e, s, [], [], none, none⟩, ⟨x, .proven, e, s, [], [], none, none⟩] ∧
      (Requirement.mk x .proven none none).Satisfied
        [⟨x, .proven, e, s, [], [], none, none⟩] :=
  ⟨Requirement.not_satisfied_of_refuted (List.mem_cons_self ..) ⟨rfl, rfl⟩ rfl rfl nofun,
    ⟨_, List.mem_cons_self .., ⟨⟨rfl, rfl⟩, rfl⟩, ⟨Status.le_refl _, rfl⟩, fun c hc _ _ => by
      rw [List.mem_singleton.1 hc]; exact ⟨Status.le_refl _, rfl⟩⟩,
    fun c hc hrf => by
      rw [List.mem_singleton.1 hc] at hrf
      exact absurd (show Status.proven = Status.refuted from hrf.2.1) (by decide),
    rfl, fun c hc _ => by rw [List.mem_singleton.1 hc]; rfl⟩

/-! ## Completeness against a content inventory

A `ClaimInventory` counts records, and a count does not tell one record from another with the
same id and subject: a refuted record replaced by a proven one keeps the count, and
`checkComplete` then accepts records on which `check` of the issued records fails
(`checkComplete_accepts_replaced_refutation`). A record whose range is rewritten keeps the count
too. A content inventory lists what the records are: for each id and subject, the keys of the
records issued under them (`ContentInventory`), compared with the keys of the claims given as a
multiset (`Requirement.MatchesContent`, `List.Perm`), so that the order of the records does not
matter and each key counts as many times as it is listed. `checkContent` checks as `check`
does, with a requirement also failing when the keys of the claims with its id and its subject
are not those that the inventory lists under them. It is opt-in: `check`, `checkComplete` and
every other check are unchanged.

The key, `key : Claim → κ`, is what the inventory pins of a record. With `key := id` it pins the
whole record: id, status, evidence, scope, premises, assumptions, subject and range. A key that
is a digest of the record pins it only as far as two records issued with different contents get
different digests; that is an assumption on the digest, not a theorem here. The count inventory
is the content inventory whose key pins nothing (`checkContent_unit`).

What is proven, by theorem:

* the content check is at least as strict as the count check against the counts of the same
  inventory (`Requirement.SatisfiedContent.satisfiedComplete`, `checkComplete_of_checkContent`),
  and the count check is the content check with a key that pins nothing (`checkContent_unit`);
* the keys are compared as a multiset (`Requirement.matchesContent_iff_count`), and the verdict
  does not depend on the order of the claims (`Requirement.matchesContent_perm`,
  `Requirement.satisfiedContent_perm`, `checkContent_perm`);
* against an inventory that the issued records match, a list that leaves out or adds records
  with the id and the subject is refused (`Requirement.not_matchesContent_of_sublist`,
  `Requirement.not_matchesContent_of_sublist_right`), and so is a list in which one such record is
  replaced by a record with another key (`Requirement.not_matchesContent_of_replace`), a copy of
  another issued record included (`Requirement.not_matchesContent_of_copy`);
* removing claims never turns "unmet" into "met" (`Requirement.SatisfiedContent.of_sublist`,
  `checkContent_of_sublist`), and, when the key pins the status, the assumptions and the range of
  the records that a requirement reads, no list that matches the inventory is "met" unless the
  issued records are (`Requirement.SatisfiedContent.satisfied_of_matches`,
  `checkContent_met_of_matches`); with an injective key and the inventory of the issued records
  (`ContentInventory.ofClaims`), this holds for every requirement
  (`check_of_checkContent_ofClaims`).

What it still trusts, and does not contain:

* that the inventory is the one the issuer issued. An inventory regenerated from changed records
  (`ContentInventory.ofClaims` of them) matches them, and the check passes (a `#guard` at the end
  of this file). The integrity of the inventory, for example that it is committed and reviewed
  with every change that regenerates it, is outside the model;
* that the key pins what the reader relies on. A key that leaves out the status accepts a refuted
  record replaced by a proven one (a `#guard` at the end of this file); a key that leaves out the
  evidence or the scope keeps the verdict (`Requirement.SatisfiedContent.satisfied_of_matches`
  needs only the status, the assumptions and the range) but lets that text change unseen;
* the records of an id and a subject that no requirement of the profile reads. They are checked
  against no inventory, as under `checkComplete`;
* whether the evidence of a record is what its status says, as everywhere in this module.

Five roles are kept apart:

1. *The expected inventory*, written by the issuer of the evidence: a `ContentInventory`, made
   from the records as issued by `ContentInventory.ofClaims` with a chosen key. It is the one
   input that must not come from the records under check: every list matches the inventory made
   from itself (`Requirement.matchesContent_ofClaims`, `Requirement.matchesContent_ofClaims_perm`).
2. *The collection of the actual evidence*: the list given to the check. The model does not say
   where it comes from; the order in which it is read changes nothing (`checkContent_perm`), and
   neither does the order in which the inventory lists its keys (`checkContent_inv_perm`).
3. *Content matching*: `Requirement.MatchesContent`, for each id and subject that a requirement
   reads, as a multiset of keys. It reads no status and judges nothing.
4. *The assurance judgement*: `Requirement.Satisfied`, as under `check`. `checkContent` asks 3
   and 4 of each requirement. The two are coupled through the key alone: the judgement on the
   given records stands for the judgement on the issued ones when the key pins what the
   judgement reads (`Requirement.SatisfiedContent.satisfied_of_matches`, and its form for
   assumptions compared up to order, `Requirement.SatisfiedContent.satisfied_of_matches_perm`).
5. *The review of a change to the expected inventory*: outside the model. Records and an
   inventory changed together pass 3 and 4, so the diff of the inventory, read by someone other
   than its author, is the only check of such a change.

The pin of claim records (`scripts/claims-pin.py`, a unit's `claims.pin`) serves roles 1, 3 and 5
for the manifests of a unit. It writes one line per record (its id and subject, digests of its
range, evidence and scope, its status, its own assumptions sorted, its premises, and its entry in
the assumption table) and compares the lines as a multiset, over every record of the manifests
rather than the ids that a profile reads. A manifest may state no subject and no range (a
manifest written by `Evidentc.Claim` has no field for them, and the pin writes `-`): then the
assumptions, the subject and the range that the check reads are pinned only by the lines of the
assumption table, the subject table and the range table (`--table`, `--subjects`, `--domains`),
and the requirements only by `--requires`. In a unit that passes those options, the pin is a
content inventory whose key pins every field the judgement reads, up to the order of the
assumptions; without them a change of a table alone can turn "unmet" into "met" with the pin
unchanged. Of the fields the judgement reads only the range is pinned by a digest (SHA-256 of its
normalised JSON); the evidence and the scope are digests too, but the judgement does not read
them. Against an issuer that does not seek collisions, second-preimage resistance of the digest
suffices. The pin does not judge (role 4): the unit's own check does, on the records as
generated. Its report names the kind of change (a record added or removed, a field replaced, a
refuted record removed), which the content check does not: an unmet requirement is all it
reports. The pin's expectation (`--expect`), written by hand, counts the records of each id, not
of each id and subject, and is the counterpart of `ClaimInventory` for role 1, with its limit
(`checkComplete_accepts_replaced_refutation`). Unlike an inventory here it covers every id: an id
with records and no line fails, so it records which ids exist. The pin and the content inventory
rest on the same
boundary: either one changed together with the records passes, and role 5 is what remains.

What a key that collides loses. A key need not be injective, and what holds depends on it:

* for every key: the order of the records and of the inventory is not read; keys are counted with
  their multiplicity, so a record given twice, or one copy of a record issued twice, is refused
  (`Requirement.not_matchesContent_of_duplicate`,
  `Requirement.not_matchesContent_of_dropped_duplicate`); a record left out, added, or moved to
  another id or subject is refused (`Requirement.not_matchesContent_of_sublist`,
  `Requirement.not_matchesContent_of_sublist_right`,
  `Requirement.not_matchesContent_of_replace_unread`,
  `Requirement.not_matchesContent_of_subject_ne`); records of the same id about another subject
  are not read (`Requirement.matchesContent_cons_of_not_reads`,
  `ContentInventory.ofClaims_cons_of_not_reads`); the content check implies the count check, and
  removing records never turns "unmet" into "met";
* what is lost: a record replaced by another with the same key that the requirement reads is not
  seen (`Requirement.matchesContent_replace_same_key`), whatever else differs. When a refuted and
  a proven record collide, the refutation replaced by the proof is accepted while the issued
  records fail (`checkContent_accepts_replaced_refutation_of_collision`). The id as the key
  (`Claim.id`, not the identity `id`) makes every two records of one id collide, and the content
  check is then the count check (`Requirement.matchesContent_claimId_iff`,
  `checkContent_claimId_accepts_replaced_refutation`). A key that leaves out the range, or the
  assumptions, lets a refutation move elsewhere, or an assumption disappear, unseen (`#guard`s at
  the end of this file);
* the premise that keeps the verdict: two records that a requirement reads and that have one key
  agree on the status, the assumptions and the range. Under it no list is "met" unless the issued
  records are (with the assumptions compared up to order too), a refutation that applies is never
  lost (`checkContent_ne_met_of_refutes`), and a changed range or changed assumptions are refused
  (`Requirement.not_matchesContent_of_domain_ne`,
  `Requirement.not_matchesContent_of_assumptions_ne`, in general
  `Requirement.not_matchesContent_of_pins`). An injective key meets it, and tells any two
  different claims of one id and subject apart
  (`Requirement.not_matchesContent_of_replace_of_injective`). Records that differ only in
  evidence, scope or premises may share a key without changing a verdict, but a change between
  them is not seen.

An empty entry and an absent one. `ContentInventory κ` is a total function: under every id and
subject it lists keys, possibly none, and it cannot say "not inventoried". An empty list says that
no record was issued, and it fails every requirement that reads it, whatever is given
(`Requirement.matchesContent_nil_iff`, `Requirement.not_satisfiedContent_of_nil`,
`checkContent_ne_met_of_nil`), since `Requirement.Satisfied` needs a record. An entry left out is
therefore refused, but it is reported as an unmet requirement and not as a missing entry. The
smallest type that tells the two apart per id and subject lists an option, with `none` refused by
the matching:

    String → Option String → Option (List κ)

It is described, not implemented. The subsection "An inventory per id, over every subject" below
(`IdInventory`) is a different granularity: it tells an absent entry from an empty one per id
only, and cannot say that one subject of an id is not inventoried.

A missing inventory as a whole is the use of `check` instead of `checkContent`, a choice of the
caller that the model does not see. Nor does a `ContentInventory` list which ids exist: a record
of an id that no requirement reads is checked against nothing. The pin's expectation, which has a
line for every id, is what records the ids that exist.
-/

/-- A content inventory: for each id and subject, the keys of the claims with that id and that
subject that the issuer of a set of claims says it issued, as a multiset (the order of the list
is not read). `κ` is what is pinned of each record: the whole `Claim`, or a digest of it. -/
abbrev ContentInventory (κ : Type) := String → Option String → List κ

-- Claims compared field by field, so that the whole record can be the key (`key := id`).
deriving instance DecidableEq for Claim

/-- The content inventory of the claims `cs`: under each id and subject, the keys of the claims of
`cs` with them, in the order of `cs`. -/
def ContentInventory.ofClaims {κ : Type} (key : Claim → κ) (cs : List Claim) :
    ContentInventory κ :=
  fun i s => (cs.filter fun c => c.id == i && c.subject == s).map key

/-- The count inventory that a content inventory gives: the number of keys under each id and
subject. -/
def ContentInventory.count {κ : Type} (inv : ContentInventory κ) : ClaimInventory :=
  fun i s => (inv i s).length

/-- The keys of the claims of `cs` that `r` reads (its id and its subject) are the keys that `inv`
lists under them, as a multiset. -/
def Requirement.MatchesContent {κ : Type} (key : Claim → κ) (inv : ContentInventory κ)
    (cs : List Claim) (r : Requirement) : Prop :=
  ((cs.filter r.reads).map key).Perm (inv r.claim r.subject)

instance {κ : Type} [DecidableEq κ] (key : Claim → κ) (inv : ContentInventory κ)
    (cs : List Claim) (r : Requirement) : Decidable (r.MatchesContent key inv cs) :=
  inferInstanceAs (Decidable (List.Perm _ _))

/-- `r` is satisfied by `cs`, and the claims of `cs` with the id `r.claim` and the subject
`r.subject` have the keys that the content inventory `inv` lists under them. -/
def Requirement.SatisfiedContent {κ : Type} (key : Claim → κ) (inv : ContentInventory κ)
    (cs : List Claim) (r : Requirement) : Prop :=
  r.MatchesContent key inv cs ∧ r.Satisfied cs

/-- The computable form of `Requirement.SatisfiedContent`. -/
def Requirement.holdsContent {κ : Type} [DecidableEq κ] (key : Claim → κ)
    (inv : ContentInventory κ) (cs : List Claim) (r : Requirement) : Bool :=
  decide (r.MatchesContent key inv cs) && r.holds cs

theorem Requirement.holdsContent_iff {κ : Type} [DecidableEq κ] (key : Claim → κ)
    (inv : ContentInventory κ) (cs : List Claim) (r : Requirement) :
    r.holdsContent key inv cs = true ↔ r.SatisfiedContent key inv cs := by
  simp only [holdsContent, SatisfiedContent, Bool.and_eq_true, decide_eq_true_eq, holds_iff]

/-- Check the claims `cs` against the profile `p` and the content inventory `inv`: as `check`,
with a requirement also failing when the keys of the claims with its id and its subject are not
those that the inventory lists under them, as a multiset. -/
def checkContent {κ : Type} [DecidableEq κ] (key : Claim → κ) (inv : ContentInventory κ)
    (cs : List Claim) (p : Profile) : Verdict :=
  match p.filter fun r => !r.holdsContent key inv cs with
  | [] => .met
  | f@(_ :: _) => .unmet f

/-- Soundness and completeness of "met" against a content inventory. -/
theorem checkContent_met_iff {κ : Type} [DecidableEq κ] {key : Claim → κ}
    {inv : ContentInventory κ} {cs : List Claim} {p : Profile} :
    checkContent key inv cs p = .met ↔ ∀ r ∈ p, r.SatisfiedContent key inv cs := by
  have hnil : (p.filter fun r => !r.holdsContent key inv cs) = [] ↔
      ∀ r ∈ p, r.SatisfiedContent key inv cs := by
    simp [List.filter_eq_nil_iff, Requirement.holdsContent_iff]
  rw [← hnil]
  unfold checkContent
  split <;> simp_all

/-- The issued claims match the inventory made from them, on every requirement. -/
theorem Requirement.matchesContent_ofClaims {κ : Type} (key : Claim → κ) (cs : List Claim)
    (r : Requirement) : r.MatchesContent key (ContentInventory.ofClaims key cs) cs :=
  List.Perm.refl _

/-- The keys are compared as a multiset: each key is listed as many times among the claims that
`r` reads as in the inventory. A copy of one record therefore does not stand for another. -/
theorem Requirement.matchesContent_iff_count {κ : Type} [DecidableEq κ] {key : Claim → κ}
    {inv : ContentInventory κ} {cs : List Claim} {r : Requirement} :
    r.MatchesContent key inv cs ↔
      ∀ k, ((cs.filter r.reads).map key).count k = (inv r.claim r.subject).count k :=
  List.perm_iff_count

/-- Matching a content inventory does not depend on the order of the claims. -/
theorem Requirement.matchesContent_perm {κ : Type} {key : Claim → κ}
    {inv : ContentInventory κ} {cs cs' : List Claim} {r : Requirement} (hp : cs.Perm cs') :
    r.MatchesContent key inv cs ↔ r.MatchesContent key inv cs' := by
  have h : ((cs.filter r.reads).map key).Perm ((cs'.filter r.reads).map key) :=
    (hp.filter _).map _
  exact ⟨fun hm => h.symm.trans hm, fun hm => h.trans hm⟩

theorem Requirement.satisfiedContent_perm {κ : Type} {key : Claim → κ}
    {inv : ContentInventory κ} {cs cs' : List Claim} {r : Requirement} (hp : cs.Perm cs') :
    r.SatisfiedContent key inv cs ↔ r.SatisfiedContent key inv cs' := by
  rw [SatisfiedContent, SatisfiedContent, matchesContent_perm hp, satisfied_perm hp]

/-- The verdict against a content inventory does not depend on the order of the claims. -/
theorem checkContent_perm {κ : Type} [DecidableEq κ] {key : Claim → κ}
    {inv : ContentInventory κ} {cs cs' : List Claim} (hp : cs.Perm cs') (p : Profile) :
    checkContent key inv cs p = checkContent key inv cs' p := by
  have hf : (p.filter fun r => !r.holdsContent key inv cs) =
      p.filter fun r => !r.holdsContent key inv cs' :=
    List.filter_congr fun r _ => congrArg (!·) (Bool.eq_iff_iff.2 (by
      rw [Requirement.holdsContent_iff, Requirement.holdsContent_iff]
      exact Requirement.satisfiedContent_perm hp))
  unfold checkContent
  rw [hf]

/-- Matching a content inventory implies matching its counts. -/
theorem Requirement.MatchesContent.countP_eq {κ : Type} {key : Claim → κ}
    {inv : ContentInventory κ} {cs : List Claim} {r : Requirement}
    (h : r.MatchesContent key inv cs) : cs.countP r.reads = inv.count r.claim r.subject := by
  rw [List.countP_eq_length_filter, ContentInventory.count, ← h.length_eq, List.length_map]

/-- The content check is at least as strict as the count check against the counts of the same
inventory. -/
theorem Requirement.SatisfiedContent.satisfiedComplete {κ : Type} {key : Claim → κ}
    {inv : ContentInventory κ} {cs : List Claim} {r : Requirement}
    (h : r.SatisfiedContent key inv cs) : r.SatisfiedComplete inv.count cs :=
  ⟨h.1.countP_eq, h.2⟩

theorem checkComplete_of_checkContent {κ : Type} [DecidableEq κ] {key : Claim → κ}
    {inv : ContentInventory κ} {cs : List Claim} {p : Profile}
    (h : checkContent key inv cs p = .met) : checkComplete inv.count cs p = .met :=
  checkComplete_met_iff.2 fun r hr => (checkContent_met_iff.1 h r hr).satisfiedComplete

private theorem perm_unit_iff {l₁ l₂ : List Unit} : l₁.Perm l₂ ↔ l₁.length = l₂.length := by
  refine ⟨List.Perm.length_eq, fun h => ?_⟩
  have h₁ : l₁ = List.replicate l₁.length () := List.eq_replicate_iff.2 ⟨rfl, fun _ _ => rfl⟩
  have h₂ : l₂ = List.replicate l₂.length () := List.eq_replicate_iff.2 ⟨rfl, fun _ _ => rfl⟩
  rw [h₁, h₂, h]

/-- The count check is the content check whose key pins nothing of a record: against the
inventory that lists, under each id and subject, as many units as `inv` counts, the two checks
give the same verdict. -/
theorem checkContent_unit (inv : ClaimInventory) (cs : List Claim) (p : Profile) :
    checkContent (fun _ => ()) (fun i s => List.replicate (inv i s) ()) cs p =
      checkComplete inv cs p := by
  have hf : (p.filter fun r =>
      !r.holdsContent (fun _ => ()) (fun i s => List.replicate (inv i s) ()) cs) =
      p.filter fun r => !r.holdsComplete inv cs :=
    List.filter_congr fun r _ => congrArg (!·) (Bool.eq_iff_iff.2 (by
      rw [Requirement.holdsContent_iff, Requirement.holdsComplete_iff,
        Requirement.SatisfiedContent, Requirement.SatisfiedComplete, Requirement.MatchesContent,
        perm_unit_iff, List.length_map, List.length_replicate, List.countP_eq_length_filter]))
  unfold checkContent checkComplete
  rw [hf]

/-- Two lists, one a sublist of the other, that match one content inventory on the key of `r`
have the same claims with that key, in the same order. -/
theorem Requirement.MatchesContent.filter_eq_of_sublist {κ : Type} {key : Claim → κ}
    {inv : ContentInventory κ} {cs cs' : List Claim} {r : Requirement} (hsub : cs'.Sublist cs)
    (hm : r.MatchesContent key inv cs) (hm' : r.MatchesContent key inv cs') :
    cs'.filter r.reads = cs.filter r.reads :=
  (hsub.filter _).eq_of_length (by
    have := hm'.length_eq.trans hm.length_eq.symm
    rwa [List.length_map, List.length_map] at this)

/-- Security, a missing record is detected: against an inventory that `cs` matches on the key of
`r`, a sublist of `cs` that leaves out a claim with the id and the subject of `r` does not match,
whatever the key. -/
theorem Requirement.not_matchesContent_of_sublist {κ : Type} {key : Claim → κ}
    {inv : ContentInventory κ} {cs cs' : List Claim} {r : Requirement} (hsub : cs'.Sublist cs)
    (hm : r.MatchesContent key inv cs) (hne : cs'.filter r.reads ≠ cs.filter r.reads) :
    ¬ r.MatchesContent key inv cs' :=
  fun hm' => hne (MatchesContent.filter_eq_of_sublist hsub hm hm')

/-- Security, an added record is detected: against an inventory that `cs` matches on the key of
`r`, a list that contains `cs` as a sublist and has another claim with the id and the subject of
`r` does not match, whatever the key. -/
theorem Requirement.not_matchesContent_of_sublist_right {κ : Type} {key : Claim → κ}
    {inv : ContentInventory κ} {cs cs' : List Claim} {r : Requirement} (hsub : cs.Sublist cs')
    (hm : r.MatchesContent key inv cs) (hne : cs.filter r.reads ≠ cs'.filter r.reads) :
    ¬ r.MatchesContent key inv cs' :=
  fun hm' => hne (MatchesContent.filter_eq_of_sublist hsub hm' hm)

/-- Security, a changed record is detected: against an inventory that `l₁ ++ c :: l₂` matches on
the key of `r`, where `r` reads `c`, the list with `c` replaced by a claim `d` of another key does
not match. This holds whatever `d` is: a claim that `r` reads with another key changes the
multiset of keys, and a claim that `r` does not read (another id or subject) changes their
number. With `key := id` every change of a field of `c` is detected, the refuted record replaced
by a proven one with the same id and subject among them. -/
theorem Requirement.not_matchesContent_of_replace {κ : Type} [DecidableEq κ] {key : Claim → κ}
    {inv : ContentInventory κ} {l₁ l₂ : List Claim} {c d : Claim} {r : Requirement}
    (hm : r.MatchesContent key inv (l₁ ++ c :: l₂)) (hc : r.Reads c) (hk : key d ≠ key c) :
    ¬ r.MatchesContent key inv (l₁ ++ d :: l₂) := fun hm' => by
  have hc' : r.reads c = true := (r.reads_iff c).2 hc
  unfold MatchesContent at hm hm'
  simp only [List.filter_append, List.filter_cons, hc', ↓reduceIte, List.map_append,
    List.map_cons] at hm
  by_cases hd : r.reads d = true
  · simp only [List.filter_append, List.filter_cons, hd, ↓reduceIte, List.map_append,
      List.map_cons] at hm'
    have := (hm'.trans hm.symm).count_eq (key d)
    simp [List.count_append, Ne.symm hk] at this
  · simp only [List.filter_append, List.filter_cons, hd, Bool.false_eq_true, ↓reduceIte,
      List.map_append] at hm'
    have := hm'.length_eq.trans hm.length_eq.symm
    simp at this

/-- Security, a copy does not stand for a missing record: against an inventory that
`l₁ ++ c :: l₂` matches on the key of `r`, where `r` reads `c`, replacing `c` by a copy of a claim
`e` with another key (for example another issued record) does not match. The keys are a multiset,
so `e` listed twice is not `e` and `c`. -/
theorem Requirement.not_matchesContent_of_copy {κ : Type} [DecidableEq κ] {key : Claim → κ}
    {inv : ContentInventory κ} {l₁ l₂ : List Claim} {c e : Claim} {r : Requirement}
    (hm : r.MatchesContent key inv (l₁ ++ c :: l₂)) (hc : r.Reads c) (hk : key e ≠ key c) :
    ¬ r.MatchesContent key inv (l₁ ++ e :: l₂) :=
  not_matchesContent_of_replace hm hc hk

/-- Security: against a content inventory that the claims `cs` match on the key of `r`, a sublist
of `cs` satisfies `r` only if `cs` does, whatever the key. Removing claims never turns "unmet"
into "met". -/
theorem Requirement.SatisfiedContent.of_sublist {κ : Type} {key : Claim → κ}
    {inv : ContentInventory κ} {cs cs' : List Claim} {r : Requirement} (hsub : cs'.Sublist cs)
    (hm : r.MatchesContent key inv cs) (h : r.SatisfiedContent key inv cs') :
    r.SatisfiedContent key inv cs :=
  ⟨hm, SatisfiedWith.of_sublist hsub (by
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter,
      MatchesContent.filter_eq_of_sublist hsub hm h.1]) h.2⟩

/-- Security: against a content inventory that the claims `cs` match on every id and subject of
the profile, a sublist of `cs` is "met" only if `cs` is. -/
theorem checkContent_of_sublist {κ : Type} [DecidableEq κ] {key : Claim → κ}
    {inv : ContentInventory κ} {cs cs' : List Claim} {p : Profile} (hsub : cs'.Sublist cs)
    (hm : ∀ r ∈ p, r.MatchesContent key inv cs) (h : checkContent key inv cs' p = .met) :
    checkContent key inv cs p = .met :=
  checkContent_met_iff.2 fun r hr => (checkContent_met_iff.1 h r hr).of_sublist hsub (hm r hr)

/-- Security, for any change of the records: when the key pins the status, the assumptions and
the range of the claims that `r` reads, a list `cs'` that satisfies `r` against a content
inventory that `cs` matches makes `cs` satisfy `r`. Removing, adding, replacing and reordering
claims never turns "unmet" into "met". The key need not pin the evidence, the scope or the
premises, which `r` does not read; a key that does not pin the status does not give this (a
`#guard` at the end of this file). -/
theorem Requirement.SatisfiedContent.satisfied_of_matches {κ : Type} {key : Claim → κ}
    {inv : ContentInventory κ} {cs cs' : List Claim} {r : Requirement}
    (hk : ∀ c d, r.Reads c → r.Reads d → key c = key d →
      c.status = d.status ∧ c.assumptions = d.assumptions ∧ c.domain = d.domain)
    (hm : r.MatchesContent key inv cs) (h : r.SatisfiedContent key inv cs') : r.Satisfied cs := by
  have hp : ((cs'.filter r.reads).map key).Perm ((cs.filter r.reads).map key) := h.1.trans hm.symm
  have pair : ∀ {l l' : List Claim},
      ((l.filter r.reads).map key).Perm ((l'.filter r.reads).map key) →
        ∀ x ∈ l, r.Reads x → ∃ y ∈ l', r.Reads y ∧ key x = key y := by
    intro l l' hl x hx hrx
    have hkx : key x ∈ (l.filter r.reads).map key :=
      List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, (r.reads_iff x).2 hrx⟩, rfl⟩
    obtain ⟨y, hy, hyk⟩ := List.mem_map.1 (hl.mem_iff.1 hkx)
    obtain ⟨hy, hry⟩ := List.mem_filter.1 hy
    exact ⟨y, hy, (r.reads_iff y).1 hry, hyk.symm⟩
  refine SatisfiedWith.of_paired (R := fun x y => r.Reads x ∧ r.Reads y ∧ key x = key y)
    (fun x hx hrx => ?_) (fun y hy hry => ?_) (fun x y hxy => ?_) (fun x y hxy _ hg => ?_)
    (fun x y hxy hy => ?_) h.2
  · obtain ⟨y, hy, hry, hk'⟩ := pair hp x hx hrx
    exact ⟨y, hy, hrx, hry, hk'⟩
  · obtain ⟨x, hx, hrx, hk'⟩ := pair hp.symm y hy hry
    exact ⟨x, hx, hrx, hry, hk'.symm⟩
  · obtain ⟨hrx, hry, hkxy⟩ := hxy
    exact ⟨hrx.1.trans hry.1.symm, hrx.2.trans hry.2.symm, (hk x y hrx hry hkxy).2.2⟩
  · obtain ⟨hrx, hry, hkxy⟩ := hxy
    obtain ⟨hs, ha, _⟩ := hk x y hrx hry hkxy
    have hid : x.id = y.id := hrx.1.trans hry.1.symm
    have hcar : y.carried = x.carried := by simp only [Claim.carried, hs, ha, hid]
    exact ⟨hs ▸ hg.1, hcar.trans hg.2⟩
  · obtain ⟨hrx, hry, hkxy⟩ := hxy
    exact (hk x y hrx hry hkxy).1.trans hy

/-- Security, for any change of the records, on a profile: when the key pins the status, the
assumptions and the range of the claims that each requirement reads, a list that is "met"
against a content inventory that `cs` matches makes `cs` meet the profile under `check`. -/
theorem checkContent_met_of_matches {κ : Type} [DecidableEq κ] {key : Claim → κ}
    {inv : ContentInventory κ} {cs cs' : List Claim} {p : Profile}
    (hk : ∀ r ∈ p, ∀ c d, r.Reads c → r.Reads d → key c = key d →
      c.status = d.status ∧ c.assumptions = d.assumptions ∧ c.domain = d.domain)
    (hm : ∀ r ∈ p, r.MatchesContent key inv cs) (h : checkContent key inv cs' p = .met) :
    check cs p = .met :=
  check_met_iff.2 fun r hr =>
    (checkContent_met_iff.1 h r hr).satisfied_of_matches (hk r hr) (hm r hr)

/-- Security, against the inventory of the issued claims: with an injective key (`key := id`
among them), whatever list `cs'` is presented, it is "met" against the content inventory of the
issued claims `cs` only if `cs` meets the profile under `check`. -/
theorem check_of_checkContent_ofClaims {κ : Type} [DecidableEq κ] {key : Claim → κ}
    (hinj : Function.Injective key) {cs cs' : List Claim} {p : Profile}
    (h : checkContent key (ContentInventory.ofClaims key cs) cs' p = .met) : check cs p = .met :=
  checkContent_met_of_matches (fun _ _ c d _ _ hcd => by rw [hinj hcd]; exact ⟨rfl, rfl, rfl⟩)
    (fun r _ => r.matchesContent_ofClaims key cs) h

/-- The case that the count does not detect: of two records `x` with no subject, the refuted one
replaced by a copy of the proven one. `check` of the issued records fails, `checkComplete`
against their count accepts the changed records, and `checkContent` against their contents
refuses them. -/
theorem checkComplete_accepts_replaced_refutation (x e s : String) :
    check [⟨x, .refuted, e, s, [], [], none, none⟩, ⟨x, .proven, e, s, [], [], none, none⟩]
        [⟨x, .proven, none, none⟩] ≠ .met ∧
      checkComplete (ContentInventory.ofClaims id
        [⟨x, .refuted, e, s, [], [], none, none⟩, ⟨x, .proven, e, s, [], [], none, none⟩]).count
        [⟨x, .proven, e, s, [], [], none, none⟩, ⟨x, .proven, e, s, [], [], none, none⟩]
        [⟨x, .proven, none, none⟩] = .met ∧
      checkContent id (ContentInventory.ofClaims id
        [⟨x, .refuted, e, s, [], [], none, none⟩, ⟨x, .proven, e, s, [], [], none, none⟩])
        [⟨x, .proven, e, s, [], [], none, none⟩, ⟨x, .proven, e, s, [], [], none, none⟩]
        [⟨x, .proven, none, none⟩] ≠ .met := by
  refine ⟨fun h => ?_, ?_, fun h => ?_⟩
  · exact Requirement.not_satisfied_of_refuted (List.mem_cons_self ..) ⟨rfl, rfl⟩ rfl rfl
      (show Status.proven ≠ .refuted by decide)
      (check_met_iff.1 h _ (List.mem_singleton_self _))
  · refine checkComplete_met_iff.2 fun r hr => ?_
    rw [List.mem_singleton.1 hr]
    refine ⟨by simp [ContentInventory.count, ContentInventory.ofClaims, Requirement.reads], ?_⟩
    refine (Requirement.satisfied_iff_satisfiedByKey (fun c hc => ?_) rfl).2
      ⟨⟨_, List.mem_cons_self .., rfl, rfl⟩, fun c hc _ => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> exact ⟨Status.le_refl _, rfl⟩
  · exact Requirement.not_matchesContent_of_replace (l₁ := []) (key := id)
      (Requirement.matchesContent_ofClaims id _ _) ⟨rfl, rfl⟩
      (by intro h; simp at h)
      (checkContent_met_iff.1 h _ (List.mem_singleton_self _)).1

/-! ### Properties of the content check under a given key -/

/-- The count does not see a replacement among the records that `r` reads: replacing one such
record by another that `r` reads keeps the number. -/
theorem Requirement.countP_replace {l₁ l₂ : List Claim} {c d : Claim} {r : Requirement}
    (hc : r.Reads c) (hd : r.Reads d) :
    (l₁ ++ d :: l₂).countP r.reads = (l₁ ++ c :: l₂).countP r.reads := by
  simp [List.countP_append, (r.reads_iff c).2 hc, (r.reads_iff d).2 hd]

/-- Security, a changed record is detected on a profile: against an inventory that
`l₁ ++ c :: l₂` matches on the key of a requirement `r` of `p` that reads `c`, the list with `c`
replaced by a claim of another key is not "met", also when the number of records is the same
(`Requirement.countP_replace`). -/
theorem checkContent_ne_met_of_replace {κ : Type} [DecidableEq κ] {key : Claim → κ}
    {inv : ContentInventory κ} {l₁ l₂ : List Claim} {c d : Claim} {r : Requirement}
    {p : Profile} (hr : r ∈ p) (hm : r.MatchesContent key inv (l₁ ++ c :: l₂))
    (hc : r.Reads c) (hk : key d ≠ key c) : checkContent key inv (l₁ ++ d :: l₂) p ≠ .met :=
  fun h => Requirement.not_matchesContent_of_replace hm hc hk (checkContent_met_iff.1 h r hr).1

/-- Matching does not depend on the order of the keys that the inventory lists. -/
theorem Requirement.matchesContent_inv_perm {κ : Type} {key : Claim → κ}
    {inv inv' : ContentInventory κ} {cs : List Claim} {r : Requirement}
    (hp : (inv r.claim r.subject).Perm (inv' r.claim r.subject)) :
    r.MatchesContent key inv cs ↔ r.MatchesContent key inv' cs :=
  ⟨fun h => h.trans hp, fun h => h.trans hp.symm⟩

/-- The verdict against a content inventory does not depend on the order of the keys it lists. -/
theorem checkContent_inv_perm {κ : Type} [DecidableEq κ] {key : Claim → κ}
    {inv inv' : ContentInventory κ} (hp : ∀ i s, (inv i s).Perm (inv' i s)) (cs : List Claim)
    (p : Profile) : checkContent key inv cs p = checkContent key inv' cs p := by
  have hf : (p.filter fun r => !r.holdsContent key inv cs) =
      p.filter fun r => !r.holdsContent key inv' cs :=
    List.filter_congr fun r _ => congrArg (!·) (Bool.eq_iff_iff.2 (by
      rw [Requirement.holdsContent_iff, Requirement.holdsContent_iff, Requirement.SatisfiedContent,
        Requirement.SatisfiedContent, Requirement.matchesContent_inv_perm (hp _ _)]))
  unfold checkContent
  rw [hf]

/-- The issued claims, in any order, match the inventory made from them. -/
theorem Requirement.matchesContent_ofClaims_perm {κ : Type} (key : Claim → κ)
    {cs cs' : List Claim} (hp : cs.Perm cs') (r : Requirement) :
    r.MatchesContent key (ContentInventory.ofClaims key cs) cs' :=
  ((hp.filter r.reads).map key).symm

/-- Security, a duplicate is counted, whatever the key: against an inventory that
`l₁ ++ c :: l₂` matches on the key of `r`, where `r` reads `c`, the list with `c` given twice does
not match. -/
theorem Requirement.not_matchesContent_of_duplicate {κ : Type} {key : Claim → κ}
    {inv : ContentInventory κ} {l₁ l₂ : List Claim} {c : Claim} {r : Requirement}
    (hm : r.MatchesContent key inv (l₁ ++ c :: l₂)) (hc : r.Reads c) :
    ¬ r.MatchesContent key inv (l₁ ++ c :: c :: l₂) := fun hm' => by
  have := hm'.length_eq.trans hm.length_eq.symm
  simp [List.filter_append, (r.reads_iff c).2 hc] at this

/-- Security, a dropped copy is detected, whatever the key: against an inventory that lists a
record twice (`l₁ ++ c :: c :: l₂` matches it on the key of `r`, where `r` reads `c`), the list
with one copy does not match. The keys are a multiset, not a set. -/
theorem Requirement.not_matchesContent_of_dropped_duplicate {κ : Type} {key : Claim → κ}
    {inv : ContentInventory κ} {l₁ l₂ : List Claim} {c : Claim} {r : Requirement}
    (hm : r.MatchesContent key inv (l₁ ++ c :: c :: l₂)) (hc : r.Reads c) :
    ¬ r.MatchesContent key inv (l₁ ++ c :: l₂) := fun hm' => by
  have := hm.length_eq.trans hm'.length_eq.symm
  simp [List.filter_append, (r.reads_iff c).2 hc] at this

/-- Security, a missing refutation is detected: when the key pins the status, the assumptions and
the range of the claims that `r` reads, and the claims `cs` that match the inventory contain a
refutation that applies to `r` (a requirement of `p` that does not ask for `refuted`), no list
is "met" against that inventory, whichever records it leaves out or replaces. -/
theorem checkContent_ne_met_of_refutes {κ : Type} [DecidableEq κ] {key : Claim → κ}
    {inv : ContentInventory κ} {cs cs' : List Claim} {p : Profile} {r : Requirement} {c : Claim}
    (hk : ∀ c d, r.Reads c → r.Reads d → key c = key d →
      c.status = d.status ∧ c.assumptions = d.assumptions ∧ c.domain = d.domain)
    (hm : r.MatchesContent key inv cs) (hr : r ∈ p) (hc : c ∈ cs) (hrf : r.Refutes c)
    (hreq : r.required ≠ .refuted) : checkContent key inv cs' p ≠ .met := fun h =>
  Requirement.not_satisfiedWith_of_refutes hc hrf hreq
    ((checkContent_met_iff.1 h r hr).satisfied_of_matches hk hm)

/-- Security, a record moved out of what `r` reads is detected, whatever the key: replacing a
claim that `r` reads by one with another id or another subject changes the number of keys. -/
theorem Requirement.not_matchesContent_of_replace_unread {κ : Type} {key : Claim → κ}
    {inv : ContentInventory κ} {l₁ l₂ : List Claim} {c d : Claim} {r : Requirement}
    (hm : r.MatchesContent key inv (l₁ ++ c :: l₂)) (hc : r.Reads c) (hd : ¬ r.Reads d) :
    ¬ r.MatchesContent key inv (l₁ ++ d :: l₂) := fun hm' => by
  have hd' : r.reads d = false := Bool.eq_false_iff.2 fun h => hd ((r.reads_iff d).1 h)
  have := hm'.length_eq.trans hm.length_eq.symm
  simp [List.filter_append, (r.reads_iff c).2 hc, hd'] at this

/-- Security, a changed field is detected when the key pins it: if two claims that `r` reads
and that have one key agree on `f`, replacing a claim that `r` reads by one with another value
of `f` does not match. -/
theorem Requirement.not_matchesContent_of_pins {κ β : Type} [DecidableEq κ] {key : Claim → κ}
    {inv : ContentInventory κ} {l₁ l₂ : List Claim} {c d : Claim} {r : Requirement}
    (f : Claim → β) (hf : ∀ c d, r.Reads c → r.Reads d → key c = key d → f c = f d)
    (hm : r.MatchesContent key inv (l₁ ++ c :: l₂)) (hc : r.Reads c) (hne : f d ≠ f c) :
    ¬ r.MatchesContent key inv (l₁ ++ d :: l₂) := by
  by_cases hd : r.Reads d
  · exact not_matchesContent_of_replace hm hc fun hk => hne (hf d c hd hc hk)
  · exact not_matchesContent_of_replace_unread hm hc hd

/-- Security, a changed subject is detected, whatever the key: the inventory is partitioned by
subject. -/
theorem Requirement.not_matchesContent_of_subject_ne {κ : Type} {key : Claim → κ}
    {inv : ContentInventory κ} {l₁ l₂ : List Claim} {c d : Claim} {r : Requirement}
    (hm : r.MatchesContent key inv (l₁ ++ c :: l₂)) (hc : r.Reads c)
    (hne : d.subject ≠ c.subject) : ¬ r.MatchesContent key inv (l₁ ++ d :: l₂) :=
  not_matchesContent_of_replace_unread hm hc fun hd => hne (hd.2.trans hc.2.symm)

/-- Security, a changed range is detected when the key pins the range. -/
theorem Requirement.not_matchesContent_of_domain_ne {κ : Type} [DecidableEq κ]
    {key : Claim → κ} {inv : ContentInventory κ} {l₁ l₂ : List Claim} {c d : Claim}
    {r : Requirement} (hf : ∀ c d, r.Reads c → r.Reads d → key c = key d → c.domain = d.domain)
    (hm : r.MatchesContent key inv (l₁ ++ c :: l₂)) (hc : r.Reads c)
    (hne : d.domain ≠ c.domain) : ¬ r.MatchesContent key inv (l₁ ++ d :: l₂) :=
  not_matchesContent_of_pins Claim.domain hf hm hc hne

/-- Security, changed assumptions are detected when the key pins them. -/
theorem Requirement.not_matchesContent_of_assumptions_ne {κ : Type} [DecidableEq κ]
    {key : Claim → κ} {inv : ContentInventory κ} {l₁ l₂ : List Claim} {c d : Claim}
    {r : Requirement}
    (hf : ∀ c d, r.Reads c → r.Reads d → key c = key d → c.assumptions = d.assumptions)
    (hm : r.MatchesContent key inv (l₁ ++ c :: l₂)) (hc : r.Reads c)
    (hne : d.assumptions ≠ c.assumptions) : ¬ r.MatchesContent key inv (l₁ ++ d :: l₂) :=
  not_matchesContent_of_pins Claim.assumptions hf hm hc hne

/-- Security, with an injective key two different claims are never taken for one another, also
when they have the same id and the same subject. -/
theorem Requirement.not_matchesContent_of_replace_of_injective {κ : Type} [DecidableEq κ]
    {key : Claim → κ} (hinj : Function.Injective key) {inv : ContentInventory κ}
    {l₁ l₂ : List Claim} {c d : Claim} {r : Requirement}
    (hm : r.MatchesContent key inv (l₁ ++ c :: l₂)) (hc : r.Reads c) (hne : d ≠ c) :
    ¬ r.MatchesContent key inv (l₁ ++ d :: l₂) :=
  not_matchesContent_of_replace hm hc fun hk => hne (hinj hk)

/-- A claim that `r` does not read (another id, or the same id about another subject) changes
nothing of the matching for `r`. -/
theorem Requirement.matchesContent_cons_of_not_reads {κ : Type} {key : Claim → κ}
    {inv : ContentInventory κ} {cs : List Claim} {d : Claim} {r : Requirement}
    (hd : ¬ r.Reads d) : r.MatchesContent key inv (d :: cs) ↔ r.MatchesContent key inv cs := by
  have hd' : r.reads d = false := Bool.eq_false_iff.2 fun h => hd ((r.reads_iff d).1 h)
  simp only [MatchesContent, List.filter_cons, hd', Bool.false_eq_true, ↓reduceIte]

/-- An issued claim that `r` does not read is not listed under the id and the subject of `r`. -/
theorem ContentInventory.ofClaims_cons_of_not_reads {κ : Type} (key : Claim → κ)
    (cs : List Claim) {d : Claim} {r : Requirement} (hd : ¬ r.Reads d) :
    ContentInventory.ofClaims key (d :: cs) r.claim r.subject =
      ContentInventory.ofClaims key cs r.claim r.subject := by
  have hd' : r.reads d = false := Bool.eq_false_iff.2 fun h => hd ((r.reads_iff d).1 h)
  show ((d :: cs).filter r.reads).map key = (cs.filter r.reads).map key
  simp only [List.filter_cons, hd', Bool.false_eq_true, ↓reduceIte]

/-- The id as the key (`Claim.id`, not the identity `id`) pins nothing beyond the count: the
claims match exactly when the inventory lists the id as many times as `r` reads claims. -/
theorem Requirement.matchesContent_claimId_iff {inv : ContentInventory String}
    {cs : List Claim} {r : Requirement} :
    r.MatchesContent Claim.id inv cs ↔
      (inv r.claim r.subject).length = cs.countP r.reads ∧
        ∀ k ∈ inv r.claim r.subject, k = r.claim := by
  have hrep : (cs.filter r.reads).map Claim.id = List.replicate (cs.countP r.reads) r.claim := by
    refine List.eq_replicate_iff.2 ⟨by simp [List.countP_eq_length_filter], fun k hk => ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
    exact ((r.reads_iff c).1 (List.mem_filter.1 hc).2).1
  rw [MatchesContent, hrep, List.perm_comm, List.perm_replicate, List.eq_replicate_iff]

/-- An inventory that lists no key under the id and the subject of `r` is matched exactly by the
lists with no claim that `r` reads. -/
theorem Requirement.matchesContent_nil_iff {κ : Type} {key : Claim → κ}
    {inv : ContentInventory κ} {cs : List Claim} {r : Requirement}
    (h : inv r.claim r.subject = []) : r.MatchesContent key inv cs ↔ ∀ c ∈ cs, ¬ r.Reads c := by
  rw [MatchesContent, h, List.perm_nil, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  exact forall₂_congr fun c _ => by rw [← r.reads_iff c]

/-- Fail-closed on an empty entry: a requirement under whose id and subject the inventory lists no
key is not satisfied against it, whatever is given, since `Requirement.Satisfied` needs a claim
that `r` reads. -/
theorem Requirement.not_satisfiedContent_of_nil {κ : Type} {key : Claim → κ}
    {inv : ContentInventory κ} {cs : List Claim} {r : Requirement}
    (h : inv r.claim r.subject = []) : ¬ r.SatisfiedContent key inv cs := fun ⟨hm, hs⟩ => by
  obtain ⟨⟨c, hc, ⟨hrc, _⟩, _⟩, _⟩ := hs
  exact (matchesContent_nil_iff h).1 hm c hc hrc

/-- Fail-closed on an empty entry, on a profile. -/
theorem checkContent_ne_met_of_nil {κ : Type} [DecidableEq κ] {key : Claim → κ}
    {inv : ContentInventory κ} {cs : List Claim} {p : Profile} {r : Requirement} (hr : r ∈ p)
    (h : inv r.claim r.subject = []) : checkContent key inv cs p ≠ .met := fun hm =>
  Requirement.not_satisfiedContent_of_nil h (checkContent_met_iff.1 hm r hr)

/-- What a colliding key loses: replacing a claim that `r` reads by one with the same key that
`r` reads is not seen, whatever else differs. -/
theorem Requirement.matchesContent_replace_same_key {κ : Type} {key : Claim → κ}
    {inv : ContentInventory κ} {l₁ l₂ : List Claim} {c d : Claim} {r : Requirement}
    (hc : r.Reads c) (hd : r.Reads d) (hk : key d = key c) :
    r.MatchesContent key inv (l₁ ++ d :: l₂) ↔ r.MatchesContent key inv (l₁ ++ c :: l₂) := by
  simp only [MatchesContent, List.filter_append, List.filter_cons, (r.reads_iff c).2 hc,
    (r.reads_iff d).2 hd, ↓reduceIte, List.map_append, List.map_cons, hk]

/-- The counterexample for a key under which a refuted record and a proven one collide: of two
records `x` with no subject, the refuted one replaced by a copy of the proven one. `check` of the
issued records fails, and `checkContent` against their contents accepts the changed records. The
premise that excludes it is a key that pins the status
(`Requirement.SatisfiedContent.satisfied_of_matches`). -/
theorem checkContent_accepts_replaced_refutation_of_collision {κ : Type} [DecidableEq κ]
    (key : Claim → κ) (x e s : String)
    (hk : key ⟨x, .proven, e, s, [], [], none, none⟩ =
      key ⟨x, .refuted, e, s, [], [], none, none⟩) :
    check [⟨x, .refuted, e, s, [], [], none, none⟩, ⟨x, .proven, e, s, [], [], none, none⟩]
        [⟨x, .proven, none, none⟩] ≠ .met ∧
      checkContent key (ContentInventory.ofClaims key
        [⟨x, .refuted, e, s, [], [], none, none⟩, ⟨x, .proven, e, s, [], [], none, none⟩])
        [⟨x, .proven, e, s, [], [], none, none⟩, ⟨x, .proven, e, s, [], [], none, none⟩]
        [⟨x, .proven, none, none⟩] = .met := by
  refine ⟨(checkComplete_accepts_replaced_refutation x e s).1,
    checkContent_met_iff.2 fun r hr => ?_⟩
  rw [List.mem_singleton.1 hr]
  refine ⟨(Requirement.matchesContent_replace_same_key (l₁ := []) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ hk).2
    (Requirement.matchesContent_ofClaims key _ _), ?_⟩
  exact ((checkComplete_met_iff.1 (checkComplete_accepts_replaced_refutation x e s).2.1) _
    (List.mem_singleton_self _)).2

/-- The same counterexample with the id as the key (`Claim.id`): every two records of one id
collide. -/
theorem checkContent_claimId_accepts_replaced_refutation (x e s : String) :
    check [⟨x, .refuted, e, s, [], [], none, none⟩, ⟨x, .proven, e, s, [], [], none, none⟩]
        [⟨x, .proven, none, none⟩] ≠ .met ∧
      checkContent Claim.id (ContentInventory.ofClaims Claim.id
        [⟨x, .refuted, e, s, [], [], none, none⟩, ⟨x, .proven, e, s, [], [], none, none⟩])
        [⟨x, .proven, e, s, [], [], none, none⟩, ⟨x, .proven, e, s, [], [], none, none⟩]
        [⟨x, .proven, none, none⟩] = .met :=
  checkContent_accepts_replaced_refutation_of_collision Claim.id x e s rfl

/-- `Requirement.SatisfiedContent.satisfied_of_matches` for a key that pins the assumptions only
up to their order, as a key that sorts the names of the assumptions does: the verdict reads
whether a claim carries an assumption, not in which order it names them. -/
theorem Requirement.SatisfiedContent.satisfied_of_matches_perm {κ : Type} {key : Claim → κ}
    {inv : ContentInventory κ} {cs cs' : List Claim} {r : Requirement}
    (hk : ∀ c d, r.Reads c → r.Reads d → key c = key d →
      c.status = d.status ∧ c.assumptions.Perm d.assumptions ∧ c.domain = d.domain)
    (hm : r.MatchesContent key inv cs) (h : r.SatisfiedContent key inv cs') : r.Satisfied cs := by
  have hp : ((cs'.filter r.reads).map key).Perm ((cs.filter r.reads).map key) := h.1.trans hm.symm
  have pair : ∀ {l l' : List Claim},
      ((l.filter r.reads).map key).Perm ((l'.filter r.reads).map key) →
        ∀ x ∈ l, r.Reads x → ∃ y ∈ l', r.Reads y ∧ key x = key y := by
    intro l l' hl x hx hrx
    have hkx : key x ∈ (l.filter r.reads).map key :=
      List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, (r.reads_iff x).2 hrx⟩, rfl⟩
    obtain ⟨y, hy, hyk⟩ := List.mem_map.1 (hl.mem_iff.1 hkx)
    obtain ⟨hy, hry⟩ := List.mem_filter.1 hy
    exact ⟨y, hy, (r.reads_iff y).1 hry, hyk.symm⟩
  refine SatisfiedWith.of_paired (R := fun x y => r.Reads x ∧ r.Reads y ∧ key x = key y)
    (fun x hx hrx => ?_) (fun y hy hry => ?_) (fun x y hxy => ?_) (fun x y hxy _ hg => ?_)
    (fun x y hxy hy => ?_) h.2
  · obtain ⟨y, hy, hry, hk'⟩ := pair hp x hx hrx
    exact ⟨y, hy, hrx, hry, hk'⟩
  · obtain ⟨x, hx, hrx, hk'⟩ := pair hp.symm y hy hry
    exact ⟨x, hx, hrx, hry, hk'.symm⟩
  · obtain ⟨hrx, hry, hkxy⟩ := hxy
    exact ⟨hrx.1.trans hry.1.symm, hrx.2.trans hry.2.symm, (hk x y hrx hry hkxy).2.2⟩
  · obtain ⟨hrx, hry, hkxy⟩ := hxy
    obtain ⟨hs, ha, _⟩ := hk x y hrx hry hkxy
    obtain ⟨hna, hnil⟩ := Claim.carried_eq_nil_iff.1 hg.2
    exact ⟨hs ▸ hg.1, Claim.carried_eq_nil_iff.2
      ⟨hs ▸ hna, by rw [hnil] at ha; exact ha.symm.eq_nil⟩⟩
  · obtain ⟨hrx, hry, hkxy⟩ := hxy
    exact (hk x y hrx hry hkxy).1.trans hy

/-! ### An inventory per id, over every subject

A draft beside `ContentInventory`, to compare the two; neither replaces the other, and every
check above is unchanged. `IdInventory κ` lists, under each id, `none` when the issuer gives no
inventory of the id, or `some l`: the keys of every record that the issuer issued with the id,
over every subject, as a multiset. The key is the one of `ContentInventory`: the whole record
(`key := id`, the identity function, not `key := Claim.id`), or a digest of it. `checkIdContent`
checks as `check` does, with a requirement also failing when its id has no entry, or when the
keys of the records with its id, about any subject, are not that entry. `IdInventory.finding`
names what the matching of one id found: `absent`, `mismatch` or `matched`. The verdict, as
everywhere in this module, names only the requirements that fail: `checkIdContent` does not
return the finding, so (i) and (ii) below give the same verdict (`.unmet [r]`, a `#guard` at
the end of this file), and a caller that needs to tell them apart calls `IdInventory.finding`.

Six changes to the records, against `ContentInventory` (per id and subject); the `#guard`s at the
end of this file show each case for both. "Refused" means: when a requirement of the profile reads
that id (for `ContentInventory`, that id and subject); an id that no requirement reads is checked
against nothing.

* (i) no inventory of an id: refused, with the finding `absent`
  (`IdInventory.not_matches_of_none`, `checkIdContent_ne_met_of_none`,
  `IdInventory.finding_eq_absent_iff`). `ContentInventory` cannot say it: its nearest value is the
  empty entry of (ii);
* (ii) an inventory that expects no record of an id: matched exactly by the lists with no record
  of the id about any subject (`IdInventory.matches_nil_iff`), and a requirement on the id is
  refused (`checkIdContent_ne_met_of_nil`), but the finding on the empty list is `matched`, not
  `absent`; the verdict is that of (i). Under `ContentInventory` (i) and (ii) are one value with
  one verdict;
* (iii) the records about one subject deleted entirely: refused when a requirement reads the id,
  whatever the subject and the key
  (`IdInventory.not_matches_of_sublist`). `ContentInventory` refuses it for a subject that a
  requirement reads (`Requirement.not_matchesContent_of_sublist`), and does not see it for a
  subject that no requirement reads;
* (iv) a record replaced, with the same count: refused when the key tells the two records apart
  (`IdInventory.not_matches_of_replace`), as under `ContentInventory`. One difference: the
  inventory per id is not partitioned by subject, so under a key that does not pin the subject a
  record moved to another subject of its id is not seen (`IdInventory.matches_replace_same_key`),
  where `ContentInventory` refuses it whatever the key
  (`Requirement.not_matchesContent_of_subject_ne`). The whole record (`key := id`, the identity)
  pins the subject;
* (v) an identical record duplicated: refused, whatever the key
  (`IdInventory.not_matches_of_duplicate`), as under `ContentInventory`
  (`Requirement.not_matchesContent_of_duplicate`); `check` alone accepts it;
* (vi) only refutations deleted: a deletion, so as (iii), refused about any subject when a
  requirement reads the id.
  `ContentInventory` refuses it about a subject that a requirement reads; about another subject it
  does not see it. `check` does not read such a refutation either, but a judgement that reads the
  refutations of an id about every subject does.

Deleting records. `IdInventory.judgement_iff_of_sublist`: a judgement that reads only the records
whose ids are in a list `S` answers alike on the issued list and on a sublist of it when both
match the inventory on every id of `S`, whatever the key, so a deletion never turns a failing
judgement into a passing one. `Requirement.SatisfiedIdContent.of_sublist` and
`checkIdContent_of_sublist` are the instance for `check`, which reads the id of each requirement.
Its three premises, each needed (a counterexample for each is a `#guard` at the end of this
file):

1. the change is a deletion, the given list a sublist of the issued one. A replacement under a key
   that collides is accepted: with `key := Claim.id`, the refutation replaced by a copy of the
   proof;
2. the issued list matches the inventory. An inventory regenerated from the list left after the
   deletion accepts that list;
3. every id that the judgement reads is matched. A derivation of `x` from the premise `h` reads
   `h`: against an inventory matched on `x` alone, deleting the refutation of `h` turns the
   derived status from `refuted` to `proven`.

A note, not a premise: an id with no inventory fails closed, since `IdInventory.Matches` needs an
entry (`IdInventory.not_matches_of_none`); premise 2 and premise 3 already ask for an entry.

For `ContentInventory` the corresponding result is proven for `check` only
(`checkContent_of_sublist`), over the pairs of id and subject that the profile reads; no
judgement-generic form is stated for it. A judgement that reads the records of an id about every
subject, as one that reads every refutation of an id does, would need every subject of the id
matched, and a `ContentInventory` cannot list the subjects of an id: the inventory per id is what
meets premise 3 for it.

What neither checks: that the inventory is the one the issuer issued (premise 2, and role 5
above); the records of an id that no requirement reads; that the key pins what the judgement reads
(for the inventory per id, the subject too); and what a record says. `check` does not read the
evidence, the scope or the premises of a claim, so neither inventory tells whether an id names the
proposition that a requirement means, or whether a record's evidence and premises ground its
status. An inventory made from the issued records pins those fields as issued, not as true.
-/

/-- An inventory per id: under each id, `none` when the issuer gives no inventory of it, and
`some l` when it does, `l` being the keys of every record that it issued with the id, over every
subject, as a multiset (the order of `l` is not read). `some []` says that no record with the id
was issued. The key is the one of `ContentInventory`. -/
abbrev IdInventory (κ : Type) := String → Option (List κ)

/-- The records of `cs` with the id `i`, over every subject, in the order of `cs`. -/
def recordsOfId (cs : List Claim) (i : String) : List Claim :=
  cs.filter fun c => c.id == i

/-- The inventory that the issuer of `cs` gives for the ids `ids`: under each of them the keys
of every record of `cs` with it, and `none` under every other id. An id of `ids` with no record
gets `some []`. -/
def IdInventory.ofClaims {κ : Type} (key : Claim → κ) (ids : List String) (cs : List Claim) :
    IdInventory κ :=
  fun i => if i ∈ ids then some ((recordsOfId cs i).map key) else none

/-- `cs` matches `inv` on the id `i`: `inv` has an entry for `i`, and the keys of the records
of `cs` with the id `i`, over every subject, are that entry as a multiset. -/
def IdInventory.Matches {κ : Type} (key : Claim → κ) (inv : IdInventory κ) (cs : List Claim)
    (i : String) : Prop :=
  ∃ l, inv i = some l ∧ ((recordsOfId cs i).map key).Perm l

/-- What the matching of one id finds: no inventory of the id, an inventory that the records do
not match, or an inventory that they match. -/
inductive IdFinding where
  | absent
  | mismatch
  | matched
  deriving DecidableEq, Repr

/-- The finding of the matching of `cs` against `inv` on the id `i`. -/
def IdInventory.finding {κ : Type} [DecidableEq κ] (key : Claim → κ) (inv : IdInventory κ)
    (cs : List Claim) (i : String) : IdFinding :=
  match inv i with
  | none => .absent
  | some l => if ((recordsOfId cs i).map key).Perm l then .matched else .mismatch

theorem IdInventory.finding_eq_matched_iff {κ : Type} [DecidableEq κ] {key : Claim → κ}
    {inv : IdInventory κ} {cs : List Claim} {i : String} :
    inv.finding key cs i = .matched ↔ inv.Matches key cs i := by
  unfold finding Matches
  cases h : inv i with
  | none => simp
  | some l => by_cases hp : ((recordsOfId cs i).map key).Perm l <;> simp [hp]

/-- (i) No inventory of an id is told apart from every inventory of it, the empty one included. -/
theorem IdInventory.finding_eq_absent_iff {κ : Type} [DecidableEq κ] {key : Claim → κ}
    {inv : IdInventory κ} {cs : List Claim} {i : String} :
    inv.finding key cs i = .absent ↔ inv i = none := by
  unfold finding
  cases h : inv i with
  | none => simp
  | some l => by_cases hp : ((recordsOfId cs i).map key).Perm l <;> simp [hp]

instance {κ : Type} [DecidableEq κ] (key : Claim → κ) (inv : IdInventory κ) (cs : List Claim)
    (i : String) : Decidable (inv.Matches key cs i) :=
  decidable_of_iff _ IdInventory.finding_eq_matched_iff

/-- `r` is satisfied by `cs`, and `cs` matches the inventory per id `inv` on the id of `r`, over
every subject. -/
def Requirement.SatisfiedIdContent {κ : Type} (key : Claim → κ) (inv : IdInventory κ)
    (cs : List Claim) (r : Requirement) : Prop :=
  inv.Matches key cs r.claim ∧ r.Satisfied cs

/-- The computable form of `Requirement.SatisfiedIdContent`. -/
def Requirement.holdsIdContent {κ : Type} [DecidableEq κ] (key : Claim → κ)
    (inv : IdInventory κ) (cs : List Claim) (r : Requirement) : Bool :=
  inv.finding key cs r.claim == .matched && r.holds cs

theorem Requirement.holdsIdContent_iff {κ : Type} [DecidableEq κ] (key : Claim → κ)
    (inv : IdInventory κ) (cs : List Claim) (r : Requirement) :
    r.holdsIdContent key inv cs = true ↔ r.SatisfiedIdContent key inv cs := by
  simp only [holdsIdContent, SatisfiedIdContent, Bool.and_eq_true, beq_iff_eq,
    IdInventory.finding_eq_matched_iff, holds_iff]

/-- Check the claims `cs` against the profile `p` and the inventory per id `inv`: as `check`,
with a requirement also failing when `inv` has no entry for its id or the keys of the records
with its id, over every subject, are not that entry as a multiset. -/
def checkIdContent {κ : Type} [DecidableEq κ] (key : Claim → κ) (inv : IdInventory κ)
    (cs : List Claim) (p : Profile) : Verdict :=
  match p.filter fun r => !r.holdsIdContent key inv cs with
  | [] => .met
  | f@(_ :: _) => .unmet f

/-- Soundness and completeness of "met" against an inventory per id. -/
theorem checkIdContent_met_iff {κ : Type} [DecidableEq κ] {key : Claim → κ}
    {inv : IdInventory κ} {cs : List Claim} {p : Profile} :
    checkIdContent key inv cs p = .met ↔ ∀ r ∈ p, r.SatisfiedIdContent key inv cs := by
  have hnil : (p.filter fun r => !r.holdsIdContent key inv cs) = [] ↔
      ∀ r ∈ p, r.SatisfiedIdContent key inv cs := by
    simp [List.filter_eq_nil_iff, Requirement.holdsIdContent_iff]
  rw [← hnil]
  unfold checkIdContent
  split <;> simp_all

/-- The issued claims match the inventory made from them, on every id that it lists. -/
theorem IdInventory.matches_ofClaims {κ : Type} (key : Claim → κ) {ids : List String}
    (cs : List Claim) {i : String} (hi : i ∈ ids) :
    (IdInventory.ofClaims key ids cs).Matches key cs i :=
  ⟨_, by simp [ofClaims, hi], List.Perm.refl _⟩

/-- (i) No inventory: nothing matches an id that the inventory does not list. -/
theorem IdInventory.not_matches_of_none {κ : Type} {key : Claim → κ} {inv : IdInventory κ}
    {cs : List Claim} {i : String} (h : inv i = none) : ¬ inv.Matches key cs i :=
  fun ⟨_, hl, _⟩ => by rw [h] at hl; cases hl

/-- (i) No inventory fails closed, on a profile. -/
theorem checkIdContent_ne_met_of_none {κ : Type} [DecidableEq κ] {key : Claim → κ}
    {inv : IdInventory κ} {cs : List Claim} {p : Profile} {r : Requirement} (hr : r ∈ p)
    (h : inv r.claim = none) : checkIdContent key inv cs p ≠ .met := fun hm =>
  IdInventory.not_matches_of_none h (checkIdContent_met_iff.1 hm r hr).1

/-- (ii) An inventory that expects no record with the id is matched exactly by the lists with no
record with the id, about any subject. -/
theorem IdInventory.matches_nil_iff {κ : Type} {key : Claim → κ} {inv : IdInventory κ}
    {cs : List Claim} {i : String} (h : inv i = some []) :
    inv.Matches key cs i ↔ ∀ c ∈ cs, c.id ≠ i := by
  constructor
  · rintro ⟨l, hl, hp⟩ c hc hci
    rw [h] at hl
    cases hl
    have hm : key c ∈ (recordsOfId cs i).map key :=
      List.mem_map.2 ⟨c, List.mem_filter.2 ⟨hc, by simp [hci]⟩, rfl⟩
    rw [List.perm_nil.1 hp] at hm
    cases hm
  · intro hn
    refine ⟨[], h, ?_⟩
    rw [List.perm_nil, List.map_eq_nil_iff, recordsOfId, List.filter_eq_nil_iff]
    intro c hc
    simpa using hn c hc

/-- (ii) An inventory that expects no record with the id of `r` fails `r`, whatever is given,
since `Requirement.Satisfied` needs a record that `r` reads. Unlike (i), the finding on the empty
list is `matched` (a `#guard` at the end of this file). -/
theorem checkIdContent_ne_met_of_nil {κ : Type} [DecidableEq κ] {key : Claim → κ}
    {inv : IdInventory κ} {cs : List Claim} {p : Profile} {r : Requirement} (hr : r ∈ p)
    (h : inv r.claim = some []) : checkIdContent key inv cs p ≠ .met := fun hm => by
  obtain ⟨hmat, hs⟩ := checkIdContent_met_iff.1 hm r hr
  obtain ⟨⟨c, hc, ⟨hrc, _⟩, _⟩, _⟩ := hs
  exact (IdInventory.matches_nil_iff h).1 hmat c hc hrc.1

/-- Two lists, one a sublist of the other, that match one inventory on the id `i` have the same
records with that id, over every subject, in the same order. -/
theorem IdInventory.Matches.records_eq_of_sublist {κ : Type} {key : Claim → κ}
    {inv : IdInventory κ} {cs cs' : List Claim} {i : String} (hsub : cs'.Sublist cs)
    (hm : inv.Matches key cs i) (hm' : inv.Matches key cs' i) :
    recordsOfId cs' i = recordsOfId cs i := by
  obtain ⟨l, hl, hp⟩ := hm
  obtain ⟨l', hl', hp'⟩ := hm'
  rw [hl] at hl'
  cases hl'
  exact (hsub.filter _).eq_of_length (by
    have := hp'.length_eq.trans hp.length_eq.symm
    rwa [List.length_map, List.length_map] at this)

/-- (iii), (vi) A deleted record is detected, whatever its subject and its status, and whatever
the key: against an inventory that `cs` matches on `i`, a sublist of `cs` with other records of
the id `i` does not match. -/
theorem IdInventory.not_matches_of_sublist {κ : Type} {key : Claim → κ} {inv : IdInventory κ}
    {cs cs' : List Claim} {i : String} (hsub : cs'.Sublist cs) (hm : inv.Matches key cs i)
    (hne : recordsOfId cs' i ≠ recordsOfId cs i) : ¬ inv.Matches key cs' i :=
  fun hm' => hne (hm.records_eq_of_sublist hsub hm')

/-- A record with the id `i` of the whole list is kept by a sublist that matches the same
inventory on `i`. -/
theorem IdInventory.Matches.mem_of_sublist {κ : Type} {key : Claim → κ} {inv : IdInventory κ}
    {cs cs' : List Claim} {i : String} (hsub : cs'.Sublist cs) (hm : inv.Matches key cs i)
    (hm' : inv.Matches key cs' i) {d : Claim} (hd : d ∈ cs) (hdi : d.id = i) : d ∈ cs' := by
  have h : d ∈ recordsOfId cs i := List.mem_filter.2 ⟨hd, by simp [hdi]⟩
  rw [← hm.records_eq_of_sublist hsub hm'] at h
  exact (List.mem_filter.1 h).1

/-- (iv) A replaced record is detected when the key tells it apart: against an inventory that
`l₁ ++ c :: l₂` matches on the id of `c`, the list with `c` replaced by a record `d` of another
key does not match, whatever the id and the subject of `d`. -/
theorem IdInventory.not_matches_of_replace {κ : Type} [DecidableEq κ] {key : Claim → κ}
    {inv : IdInventory κ} {l₁ l₂ : List Claim} {c d : Claim}
    (hm : inv.Matches key (l₁ ++ c :: l₂) c.id) (hk : key d ≠ key c) :
    ¬ inv.Matches key (l₁ ++ d :: l₂) c.id := fun hm' => by
  obtain ⟨l, hl, hp⟩ := hm
  obtain ⟨l', hl', hp'⟩ := hm'
  rw [hl] at hl'
  cases hl'
  simp only [recordsOfId, List.filter_append, List.filter_cons, beq_self_eq_true, ↓reduceIte,
    List.map_append, List.map_cons] at hp hp'
  by_cases hd : (d.id == c.id) = true
  · simp only [hd, ↓reduceIte, List.map_cons] at hp'
    have := (hp'.trans hp.symm).count_eq (key d)
    simp [List.count_append, Ne.symm hk] at this
  · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hp'
    have := hp'.length_eq.trans hp.length_eq.symm
    simp at this

/-- (iv) What a key that does not pin the subject loses: a record of the id `i` replaced by one of
the same key, of the id `i` and about another subject, keeps the match. The inventory per id is
not partitioned by subject, so the key has to pin the subject; the content inventory per id and
subject detects the move whatever the key (`Requirement.not_matchesContent_of_subject_ne`). -/
theorem IdInventory.matches_replace_same_key {κ : Type} {key : Claim → κ} {inv : IdInventory κ}
    {l₁ l₂ : List Claim} {c d : Claim} {i : String} (hc : c.id = i) (hd : d.id = i)
    (hk : key d = key c) :
    inv.Matches key (l₁ ++ d :: l₂) i ↔ inv.Matches key (l₁ ++ c :: l₂) i := by
  simp only [Matches, recordsOfId, List.filter_append, List.filter_cons, hc, hd,
    beq_self_eq_true, ↓reduceIte, List.map_append, List.map_cons, hk]

/-- (v) A duplicated record is detected, whatever the key. -/
theorem IdInventory.not_matches_of_duplicate {κ : Type} {key : Claim → κ} {inv : IdInventory κ}
    {l₁ l₂ : List Claim} {c : Claim} (hm : inv.Matches key (l₁ ++ c :: l₂) c.id) :
    ¬ inv.Matches key (l₁ ++ c :: c :: l₂) c.id := fun hm' => by
  obtain ⟨l, hl, hp⟩ := hm
  obtain ⟨l', hl', hp'⟩ := hm'
  rw [hl] at hl'
  cases hl'
  have := hp'.length_eq.trans hp.length_eq.symm
  simp [recordsOfId, List.filter_append] at this

private theorem filter_ids_eq_of_sublist {S : List String} {cs cs' : List Claim}
    (hsub : cs'.Sublist cs)
    (hl : ∀ i ∈ S, (recordsOfId cs' i).length = (recordsOfId cs i).length) :
    cs'.filter (fun c => decide (c.id ∈ S)) = cs.filter (fun c => decide (c.id ∈ S)) := by
  induction hsub with
  | slnil => rfl
  | @cons l₁ l₂ a h ih =>
    have ha : a.id ∉ S := fun ha => by
      have h1 := hl a.id ha
      have h2 := (h.filter (fun c => c.id == a.id)).length_le
      simp only [recordsOfId, List.filter_cons, beq_self_eq_true, ↓reduceIte,
        List.length_cons] at h1
      omega
    rw [List.filter_cons_of_neg (by simpa using ha)]
    refine ih fun i hi => ?_
    have h1 := hl i hi
    have hne : (a.id == i) = false := by
      simp only [beq_eq_false_iff_ne]
      exact fun e => ha (e ▸ hi)
    simpa only [recordsOfId, List.filter_cons, hne, Bool.false_eq_true, ↓reduceIte] using h1
  | @cons_cons l₁ l₂ a h ih =>
    have := ih fun i hi => by
      have h1 := hl i hi
      by_cases e : (a.id == i) = true
      · simpa only [recordsOfId, List.filter_cons, e, ↓reduceIte, List.length_cons,
          Nat.add_right_cancel_iff] using h1
      · simpa only [recordsOfId, List.filter_cons, e, Bool.false_eq_true, ↓reduceIte] using h1
    simp only [List.filter_cons, this]

/-- Deleting records is invisible to every judgement that reads only the ids that are matched.
`J` reads only the records whose id is in `S` (it gives one answer on two lists with the same
such records, in the same order); the issued list `cs` and the given list `cs'`, a sublist of
`cs`, both match `inv` on every id of `S`. Then `J` answers alike on both, whatever the key:
removing records never turns a failing judgement into a passing one, nor the other way. -/
theorem IdInventory.judgement_iff_of_sublist {κ : Type} {key : Claim → κ} {inv : IdInventory κ}
    {S : List String} {J : List Claim → Prop}
    (hJ : ∀ l l', l.filter (fun c => decide (c.id ∈ S)) =
      l'.filter (fun c => decide (c.id ∈ S)) → (J l ↔ J l'))
    {cs cs' : List Claim} (hsub : cs'.Sublist cs) (hm : ∀ i ∈ S, inv.Matches key cs i)
    (hm' : ∀ i ∈ S, inv.Matches key cs' i) : J cs' ↔ J cs :=
  hJ _ _ (filter_ids_eq_of_sublist hsub fun i hi => by
    rw [(hm i hi).records_eq_of_sublist hsub (hm' i hi)])

/-- Security: against an inventory per id that the issued claims `cs` match on the id of `r`, a
sublist of `cs` satisfies `r` only if `cs` does, whatever the key. -/
theorem Requirement.SatisfiedIdContent.of_sublist {κ : Type} {key : Claim → κ}
    {inv : IdInventory κ} {cs cs' : List Claim} {r : Requirement} (hsub : cs'.Sublist cs)
    (hm : inv.Matches key cs r.claim) (h : r.SatisfiedIdContent key inv cs') :
    r.SatisfiedIdContent key inv cs := by
  have hc : ∀ l : List Claim, l.countP r.reads = (recordsOfId l r.claim).countP r.reads :=
    fun l => by
      rw [recordsOfId, List.countP_filter]
      exact List.countP_congr fun c _ => by
        simp only [reads, Bool.and_eq_true, beq_iff_eq]
        exact ⟨fun h => ⟨h, h.1⟩, fun h => h.1⟩
  exact ⟨hm, SatisfiedWith.of_sublist hsub (by
    rw [hc cs', hc cs, hm.records_eq_of_sublist hsub h.1]) h.2⟩

/-- Security: against an inventory per id that the issued claims `cs` match on the id of every
requirement of `p`, a sublist of `cs` is "met" only if `cs` is. -/
theorem checkIdContent_of_sublist {κ : Type} [DecidableEq κ] {key : Claim → κ}
    {inv : IdInventory κ} {cs cs' : List Claim} {p : Profile} (hsub : cs'.Sublist cs)
    (hm : ∀ r ∈ p, inv.Matches key cs r.claim) (h : checkIdContent key inv cs' p = .met) :
    checkIdContent key inv cs p = .met :=
  checkIdContent_met_iff.2 fun r hr =>
    (checkIdContent_met_iff.1 h r hr).of_sublist hsub (hm r hr)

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
* security, fail closed: a conclusion with a refuted support makes every requirement on its id
  unmet, whatever the other conclusions with the id say (`not_satisfied_of_refuted`), so adding
  a refuted support makes every requirement on that conclusion unmet
  (`checkSupports_addSupports_refuted`), and a conclusion derived from it meets no requirement
  (`Conclusion.deriveFrom_refuted`);
* every conclusion with the id of a requirement is read, so the verdict does not depend on the
  order of the conclusions (`SupportRequirement.satisfied_perm`, `checkSupports_perm`,
  `SupportRequirement.satisfiedComplete_perm`, `checkSupportsComplete_perm`,
  `Conclusion.deriveFrom_perm`); this is at most as permissive as reading the first conclusion
  with the id (`SupportRequirement.Satisfied.satisfiedFirst`), strictly so
  (`SupportRequirement.satisfiedFirst_not_satisfied`), and the same when the ids are pairwise
  distinct (`SupportRequirement.satisfied_iff_satisfiedFirst`,
  `SupportRequirement.satisfiedComplete_iff_first`, `Conclusion.deriveFrom_eq_first`);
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

/-- The support of a claim rests on everything the claim carries, whatever its subject: the
subject lowers the status of the support and drops no assumption. -/
theorem Claim.support_assumptions (c : Claim) : c.support.assumptions = c.carried := rfl

/-- A conclusion: an id and its independent supports. A conclusion with no support is not
established. The id is the whole key of a conclusion: a conclusion carries no subject and no
range, so the support of a claim about a subject or over a range is lowered (`Claim.support`).
Nothing asks that ids be unique within a list of conclusions: the checks of supports and
`Conclusion.deriveFrom` read every conclusion with an id. -/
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
`none` when no conclusion has one of the ids: a missing premise is refused, not dropped. Every
conclusion with a named id is a premise, not the first, so with two conclusions under one id
both are needed and the weaker decides: the verdict on the result does not depend on the order
of `cs` (`Conclusion.deriveFrom_perm`), and a refuted support of any of them is not hidden
(`Conclusion.deriveFrom_refuted`). -/
def Conclusion.deriveFrom (cs : List Conclusion) (id evidence scope : String)
    (premiseIds : List String) : Option Conclusion :=
  if premiseIds.all fun i => cs.any (·.id == i) then
    some (Conclusion.derive id evidence scope (premiseIds.flatMap fun i => cs.filter (·.id == i)))
  else none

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

/-- `r` is satisfied by `cs`: some conclusion of `cs` has the id `r.conclusion`, and every
conclusion of `cs` with that id has no refuted support (fail closed) and a support that meets
`r`. Every conclusion with the id is read, not the first, as the checks of claims read every
claim with the key of a requirement: with two conclusions under one id the weaker decides, the
verdict does not depend on the order of `cs` (`SupportRequirement.satisfied_perm`), and a
refuted support of any of them fails `r` (`not_satisfied_of_refuted`). A conclusion with the id
and no support meets nothing, so it fails `r` too. -/
def SupportRequirement.Satisfied (cs : List Conclusion) (r : SupportRequirement) : Prop :=
  (∃ c ∈ cs, c.id = r.conclusion) ∧ ∀ c ∈ cs, c.id = r.conclusion →
    (∀ s ∈ c.supports, s.status ≠ .refuted) ∧ ∃ s ∈ c.supports, r.Meets s

/-- The computable form of `SupportRequirement.Satisfied`. -/
def SupportRequirement.holds (cs : List Conclusion) (r : SupportRequirement) : Bool :=
  cs.any (·.id == r.conclusion) &&
    cs.all fun c => c.id != r.conclusion ||
      (c.supports.all (·.status != .refuted) && c.supports.any r.meets)

theorem SupportRequirement.holds_iff (cs : List Conclusion) (r : SupportRequirement) :
    r.holds cs = true ↔ r.Satisfied cs := by
  simp only [holds, Satisfied, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, meets_iff]
  refine and_congr Iff.rfl (forall_congr' fun c => forall_congr' fun _ => ?_)
  by_cases h : c.id = r.conclusion <;> simp [h]

/-- The first-conclusion reading of a requirement on supports: the first conclusion of `cs`
with the id `r.conclusion` exists, none of its supports is refuted, and one of them meets `r`;
later conclusions with the id are not read. No check uses it. It is defined to state how
`SupportRequirement.Satisfied` relates to it: `Satisfied` implies it
(`SupportRequirement.Satisfied.satisfiedFirst`), the converse is false
(`SupportRequirement.satisfiedFirst_not_satisfied`), and the two are the same when the ids of
`cs` are pairwise distinct (`SupportRequirement.satisfied_iff_satisfiedFirst`). -/
def SupportRequirement.SatisfiedFirst (cs : List Conclusion) (r : SupportRequirement) : Prop :=
  ∃ c, cs.find? (·.id == r.conclusion) = some c ∧
    (∀ s ∈ c.supports, s.status ≠ .refuted) ∧ ∃ s ∈ c.supports, r.Meets s

/-- Reading every conclusion with the id is at most as permissive as reading the first. -/
theorem SupportRequirement.Satisfied.satisfiedFirst {cs : List Conclusion}
    {r : SupportRequirement} (h : r.Satisfied cs) : r.SatisfiedFirst cs := by
  obtain ⟨⟨c, hc, hci⟩, hall⟩ := h
  cases hf : cs.find? (·.id == r.conclusion) with
  | none => exact absurd (by simpa using hci) (List.find?_eq_none.1 hf c hc)
  | some d =>
    exact ⟨d, hf, hall d (List.mem_of_find?_eq_some hf) (by simpa using List.find?_some hf)⟩

/-- The converse is false: a refuted conclusion after a proven one with the same id is not read
by the first-conclusion reading. -/
theorem SupportRequirement.satisfiedFirst_not_satisfied (x e s : String) :
    (SupportRequirement.mk x .proven []).SatisfiedFirst
        [⟨x, [⟨.proven, e, s, []⟩]⟩, ⟨x, [⟨.refuted, e, s, []⟩]⟩] ∧
      ¬ (SupportRequirement.mk x .proven []).Satisfied
        [⟨x, [⟨.proven, e, s, []⟩]⟩, ⟨x, [⟨.refuted, e, s, []⟩]⟩] := by
  refine ⟨⟨⟨x, [⟨.proven, e, s, []⟩]⟩, by simp, fun t ht hr => ?_, ⟨.proven, e, s, []⟩,
    List.mem_singleton_self _, Status.le_refl _, fun _ h => nomatch h⟩, ?_⟩
  · rw [List.mem_singleton.1 ht] at hr
    cases hr
  rintro ⟨_, hall⟩
  exact (hall _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)) rfl).1 _
    (List.mem_singleton_self _) rfl

private theorem filter_eq_find?_toList {α : Type} (f : α → String) {l : List α}
    (hnd : (l.map f).Nodup) (i : String) :
    l.filter (fun a => f a == i) = (l.find? fun a => f a == i).toList := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    by_cases hai : f a = i
    · simp only [List.filter_cons, List.find?_cons, hai, beq_self_eq_true, ↓reduceIte,
        Option.toList_some, List.cons.injEq, true_and]
      refine List.filter_eq_nil_iff.2 fun c hc hci => hnd.1 ?_
      rw [hai, ← (beq_iff_eq.1 hci)]
      exact List.mem_map_of_mem hc
    · have hf : (f a == i) = false := by simpa using hai
      simp only [List.filter_cons, List.find?_cons, hf]
      exact ih hnd.2

/-- Compatibility: when the ids of `cs` are pairwise distinct, reading every conclusion with
the id is reading the first one. -/
theorem SupportRequirement.satisfied_iff_satisfiedFirst {cs : List Conclusion}
    {r : SupportRequirement} (hnd : (cs.map (·.id)).Nodup) :
    r.Satisfied cs ↔ r.SatisfiedFirst cs := by
  refine ⟨Satisfied.satisfiedFirst, fun ⟨c, hc, hm⟩ => ⟨⟨c, List.mem_of_find?_eq_some hc,
    by simpa using List.find?_some hc⟩, fun d hd hdi => ?_⟩⟩
  have hfl := filter_eq_find?_toList Conclusion.id hnd r.conclusion
  rw [hc] at hfl
  have : d ∈ cs.filter (fun a => a.id == r.conclusion) := List.mem_filter.2 ⟨hd, by simpa⟩
  rw [hfl, Option.toList_some, List.mem_singleton] at this
  exact this ▸ hm

/-- The verdict does not depend on the order of the conclusions. -/
theorem SupportRequirement.satisfied_perm {cs cs' : List Conclusion} {r : SupportRequirement}
    (hp : cs.Perm cs') : r.Satisfied cs ↔ r.Satisfied cs' := by
  simp only [Satisfied, hp.mem_iff]

/-- Security, fail closed: a conclusion with a refuted support makes every requirement on its
id unsatisfied, whatever its other supports, whatever the other conclusions with the id say,
and wherever it stands. -/
theorem not_satisfied_of_refuted {cs : List Conclusion} {r : SupportRequirement}
    {c : Conclusion} {s : Support} (hc : c ∈ cs) (hci : c.id = r.conclusion)
    (hs : s ∈ c.supports) (hr : s.status = .refuted) : ¬ r.Satisfied cs :=
  fun ⟨_, hall⟩ => (hall c hc hci).1 s hs hr

/-- A requirement is satisfied by `cs` exactly when it is by the conclusions of `cs` with its
id: no other conclusion is read. -/
theorem SupportRequirement.satisfied_filter {cs : List Conclusion} {r : SupportRequirement} :
    r.Satisfied (cs.filter (·.id == r.conclusion)) ↔ r.Satisfied cs := by
  simp only [Satisfied, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨⟨c, ⟨hc, _⟩, hci⟩, hall⟩
    exact ⟨⟨c, hc, hci⟩, fun d hd hdi => hall d ⟨hd, hdi⟩ hdi⟩
  · rintro ⟨⟨c, hc, hci⟩, hall⟩
    exact ⟨⟨c, ⟨hc, hci⟩, hci⟩, fun d hd hdi => hall d hd.1 hdi⟩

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
requirement on it unmet, wherever the conclusion stands and whatever the other conclusions with
its id say. -/
theorem checkSupports_addSupports_refuted {cs ds : List Conclusion} {c : Conclusion}
    {ss : List Support} {s : Support} {p : SupportProfile} {r : SupportRequirement}
    (hs : s ∈ ss) (hr : s.status = .refuted) (hrp : r ∈ p)
    (hrc : r.conclusion = c.id) : r ∈ checkSupports (cs ++ c.addSupports ss :: ds) p :=
  mem_checkSupports.2 ⟨hrp, not_satisfied_of_refuted (List.mem_append_right _
    (List.mem_cons_self ..)) hrc.symm (mem_addSupports.2 (.inr hs)) hr⟩

/-- The requirements reported do not depend on the order of the conclusions. -/
theorem checkSupports_perm {cs cs' : List Conclusion} (hp : cs.Perm cs') (p : SupportProfile) :
    checkSupports cs p = checkSupports cs' p :=
  List.filter_congr fun r _ => congrArg (!·) (Bool.eq_iff_iff.2 (by
    rw [SupportRequirement.holds_iff, SupportRequirement.holds_iff]
    exact SupportRequirement.satisfied_perm hp))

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

/-- `Extended` keeps the ids: a conclusion of the extended list has the id of one of the
original list. -/
theorem Extended.exists_id_of_mem_right {cs cs' : List Conclusion} (hx : Extended cs cs')
    {d : Conclusion} (hd : d ∈ cs') {k : String} (hdk : d.id = k) : ∃ e ∈ cs, e.id = k := by
  induction hx with
  | nil => cases hd
  | cons hid _ _ _ ih =>
    rcases List.mem_cons.1 hd with rfl | hd
    · exact ⟨_, List.mem_cons_self .., hid.trans hdk⟩
    · obtain ⟨e, he, hek⟩ := ih hd
      exact ⟨e, List.mem_cons_of_mem _ he, hek⟩

theorem SupportRequirement.Satisfied.mono {cs cs' : List Conclusion} {r : SupportRequirement}
    (hx : Extended cs cs') (h : r.Satisfied cs) : r.Satisfied cs' := by
  induction hx with
  | nil => exact h
  | @cons c c' cs cs' hid hsub hnew hx ih =>
    obtain ⟨⟨e, he, hei⟩, hall⟩ := h
    have hc : c.id = r.conclusion → (∀ s ∈ c'.supports, s.status ≠ .refuted) ∧
        ∃ s ∈ c'.supports, r.Meets s := fun hci => by
      obtain ⟨hno, s, hs, hm⟩ := hall c (List.mem_cons_self ..) hci
      exact ⟨fun t ht hr => hno t (hnew t ht hr) hr, s, hsub s hs, hm⟩
    by_cases hrest : ∃ d ∈ cs, d.id = r.conclusion
    · obtain ⟨⟨e', he', hei'⟩, hall'⟩ :=
        ih ⟨hrest, fun d hd => hall d (List.mem_cons_of_mem _ hd)⟩
      refine ⟨⟨e', List.mem_cons_of_mem _ he', hei'⟩, fun d hd hdi => ?_⟩
      rcases List.mem_cons.1 hd with rfl | hd
      · exact hc (hid.trans hdi)
      · exact hall' d hd hdi
    · have hci : c.id = r.conclusion := by
        rcases List.mem_cons.1 he with rfl | he
        · exact hei
        · exact absurd ⟨e, he, hei⟩ hrest
      refine ⟨⟨c', List.mem_cons_self .., hid.symm.trans hci⟩, fun d hd hdi => ?_⟩
      rcases List.mem_cons.1 hd with rfl | hd
      · exact hc hci
      · exact absurd (Extended.exists_id_of_mem_right hx hd hdi) hrest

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

theorem choices_eq_nil_of_nil_mem {α : Type} {ls : List (List α)} (h : [] ∈ ls) :
    choices ls = [] := by
  induction ls with
  | nil => cases h
  | cons m ms ih =>
    rcases List.mem_cons.1 h with rfl | h
    · rfl
    · simp [choices, ih h]

/-- When every list is nonempty, every element of every list is in some choice. -/
theorem exists_mem_choices {α : Type} {ls : List (List α)} (hne : ∀ l ∈ ls, l ≠ [])
    {l : List α} (hl : l ∈ ls) {a : α} (ha : a ∈ l) : ∃ c ∈ choices ls, a ∈ c := by
  have hany : ∀ {ms : List (List α)}, (∀ m ∈ ms, m ≠ []) → ∃ c, c ∈ choices ms := by
    intro ms
    induction ms with
    | nil => exact fun _ => ⟨[], List.mem_singleton_self _⟩
    | cons m ms ih =>
      intro h
      obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil m (h m (List.mem_cons_self ..))
      obtain ⟨c, hc⟩ := ih fun m' hm' => h m' (List.mem_cons_of_mem _ hm')
      exact ⟨b :: c, List.mem_flatMap.2 ⟨b, hb, List.mem_map.2 ⟨c, hc, rfl⟩⟩⟩
  induction ls with
  | nil => cases hl
  | cons m ms ih =>
    have hms : ∀ m' ∈ ms, m' ≠ [] := fun m' hm' => hne m' (List.mem_cons_of_mem _ hm')
    rcases List.mem_cons.1 hl with rfl | hl
    · obtain ⟨c, hc⟩ := hany hms
      exact ⟨a :: c, List.mem_flatMap.2 ⟨a, ha, List.mem_map.2 ⟨c, hc, rfl⟩⟩,
        List.mem_cons_self ..⟩
    · obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil m (hne m (List.mem_cons_self ..))
      obtain ⟨c, hc, hac⟩ := ih hms hl
      exact ⟨b :: c, List.mem_flatMap.2 ⟨b, hb, List.mem_map.2 ⟨c, hc, rfl⟩⟩,
        List.mem_cons_of_mem _ hac⟩

/-- Reordering the lists reorders each choice. -/
theorem choices_perm {α : Type} {ls ls' : List (List α)} (h : ls.Perm ls') {c : List α}
    (hc : c ∈ choices ls) : ∃ c' ∈ choices ls', c.Perm c' := by
  induction h generalizing c with
  | nil => exact ⟨c, hc, .refl _⟩
  | cons l _ ih =>
    obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
    obtain ⟨c0', hc0', hp⟩ := ih hc0
    exact ⟨a :: c0', List.mem_flatMap.2 ⟨a, ha, List.mem_map.2 ⟨c0', hc0', rfl⟩⟩, hp.cons a⟩
  | swap x y l =>
    obtain ⟨b, hb, hc⟩ := List.mem_flatMap.1 hc
    obtain ⟨c1, hc1, rfl⟩ := List.mem_map.1 hc
    obtain ⟨a, ha, hc1⟩ := List.mem_flatMap.1 hc1
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc1
    exact ⟨a :: b :: c0, List.mem_flatMap.2 ⟨a, ha, List.mem_map.2 ⟨b :: c0,
      List.mem_flatMap.2 ⟨b, hb, List.mem_map.2 ⟨c0, hc0, rfl⟩⟩, rfl⟩⟩, .swap a b c0⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨c1, h1, p1⟩ := ih1 hc
    obtain ⟨c2, h2, p2⟩ := ih2 h1
    exact ⟨c2, h2, p1.trans p2⟩

theorem combine_status_perm {e sc : String} {ss ss' : List Support} (h : ss.Perm ss') :
    (Support.combine e sc ss).status = (Support.combine e sc ss').status := by
  simp only [Support.combine]
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.foldr_cons, ih]
  | swap _ _ _ => exact Status.meet_left_comm _ _ _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Reordering the premises reorders the derived supports: each derived support has one from
the reordered premises with the same status and the same assumptions. -/
theorem deriveSupports_perm {e sc : String} {ps ps' : List Conclusion} (hp : ps.Perm ps')
    {s : Support} (hs : s ∈ deriveSupports e sc ps) :
    ∃ t ∈ deriveSupports e sc ps', s.status = t.status ∧
      ∀ a, a ∈ s.assumptions ↔ a ∈ t.assumptions := by
  obtain ⟨hne, c, hc, rfl⟩ := mem_deriveSupports.1 hs
  obtain ⟨c', hc', hcc⟩ := choices_perm (hp.map (·.supports)) hc
  have hne' : ps' ≠ [] := fun h =>
    hne (List.eq_nil_of_length_eq_zero (by rw [hp.length_eq, h]; rfl))
  exact ⟨_, combine_mem_deriveSupports hne' hc', combine_status_perm hcc, fun a => by
    simp only [Support.combine, List.mem_flatMap, hcc.mem_iff]⟩

/-- The verdict of a requirement on a derived conclusion does not depend on the order of the
premises. -/
theorem holds_derive_perm {ps ps' : List Conclusion} (hp : ps.Perm ps') (id e sc : String)
    (r : SupportRequirement) :
    r.holds [Conclusion.derive id e sc ps] = r.holds [Conclusion.derive id e sc ps'] := by
  have half : ∀ {qs qs' : List Conclusion}, qs.Perm qs' →
      ((∀ s ∈ deriveSupports e sc qs, s.status ≠ .refuted) ∧
        ∃ s ∈ deriveSupports e sc qs, r.Meets s) →
      ((∀ s ∈ deriveSupports e sc qs', s.status ≠ .refuted) ∧
        ∃ s ∈ deriveSupports e sc qs', r.Meets s) := by
    intro qs qs' hq ⟨hno, s, hs, hm⟩
    refine ⟨fun t ht hr => ?_, ?_⟩
    · obtain ⟨u, hu, hst, _⟩ := deriveSupports_perm hq.symm ht
      exact hno u hu (hst ▸ hr)
    · obtain ⟨t, ht, hst, hat⟩ := deriveSupports_perm hq hs
      exact ⟨t, ht, hst ▸ hm.1, fun a ha => hm.2 a ((hat a).2 ha)⟩
  refine Bool.eq_iff_iff.2 ?_
  rw [SupportRequirement.holds_iff, SupportRequirement.holds_iff]
  simp only [SupportRequirement.Satisfied, List.mem_singleton, exists_eq_left, forall_eq,
    Conclusion.derive]
  exact and_congr Iff.rfl (imp_congr_right fun _ => ⟨half hp, half hp.symm⟩)

/-- The verdict of a requirement on a conclusion derived with `Conclusion.deriveFrom` does not
depend on the order of the conclusions it reads, and neither does whether it is refused. -/
theorem Conclusion.deriveFrom_perm {cs cs' : List Conclusion} (hp : cs.Perm cs')
    (id e sc : String) (premiseIds : List String) (r : SupportRequirement) :
    (Conclusion.deriveFrom cs id e sc premiseIds).map (fun d => r.holds [d]) =
      (Conclusion.deriveFrom cs' id e sc premiseIds).map (fun d => r.holds [d]) := by
  have hflat : (premiseIds.flatMap fun i => cs.filter (·.id == i)).Perm
      (premiseIds.flatMap fun i => cs'.filter (·.id == i)) := by
    induction premiseIds with
    | nil => exact .refl _
    | cons i is ih =>
      simp only [List.flatMap_cons]
      exact (hp.filter _).append ih
  have hall : (premiseIds.all fun i => cs.any (·.id == i)) =
      premiseIds.all fun i => cs'.any (·.id == i) := by
    simp only [List.all_eq, List.any_eq, hp.mem_iff]
  simp only [Conclusion.deriveFrom, hall]
  split
  · simp only [Option.map_some, holds_derive_perm hflat]
  · rfl

/-- Security: a refuted support of any conclusion with the id of a premise makes the conclusion
derived with `Conclusion.deriveFrom` satisfy no requirement on its id, in any list, whatever
the other conclusions with that id say and wherever it stands. -/
theorem Conclusion.deriveFrom_refuted {cs : List Conclusion} {id e sc : String}
    {premiseIds : List String} {d c : Conclusion} {s : Support}
    (h : Conclusion.deriveFrom cs id e sc premiseIds = some d) (hc : c ∈ cs)
    (hk : c.id ∈ premiseIds) (hs : s ∈ c.supports) (hr : s.status = .refuted)
    {r : SupportRequirement} {ds : List Conclusion} (hd : d ∈ ds) (hrc : r.conclusion = id) :
    ¬ r.Satisfied ds := by
  simp only [Conclusion.deriveFrom] at h
  split at h
  · cases h
    rintro ⟨_, hall⟩
    obtain ⟨hno, t, ht, _⟩ := hall _ hd hrc.symm
    have hcp : c ∈ premiseIds.flatMap fun i => cs.filter (·.id == i) :=
      List.mem_flatMap.2 ⟨c.id, hk, List.mem_filter.2 ⟨hc, by simp⟩⟩
    obtain ⟨hne, ch, hch, _⟩ := mem_deriveSupports.1 ht
    have hnn : ∀ l ∈ (premiseIds.flatMap fun i => cs.filter (·.id == i)).map (·.supports),
        l ≠ [] := fun l hl hl0 => by
      rw [choices_eq_nil_of_nil_mem (hl0 ▸ hl)] at hch
      cases hch
    obtain ⟨ch', hch', hsc⟩ := exists_mem_choices hnn (List.mem_map_of_mem hcp) hs
    have hle := combine_status_le (e := e) (sc := sc) hsc
    rw [hr] at hle
    exact hno _ (combine_mem_deriveSupports hne hch')
      (Status.le_antisymm hle (Status.refuted_le _))
  · cases h

/-- Compatibility: when the ids of `cs` are pairwise distinct, `Conclusion.deriveFrom` reads the
first conclusion with each id, as it did before it read every one. -/
theorem Conclusion.deriveFrom_eq_first {cs : List Conclusion} (hnd : (cs.map (·.id)).Nodup)
    (id e sc : String) (premiseIds : List String) :
    Conclusion.deriveFrom cs id e sc premiseIds =
      (premiseIds.mapM fun i => cs.find? (·.id == i)).map (Conclusion.derive id e sc) := by
  have hf := filter_eq_find?_toList Conclusion.id hnd
  have ha : ∀ i, cs.any (·.id == i) = (cs.find? (·.id == i)).isSome := fun i =>
    Bool.eq_iff_iff.2 (by simp [List.find?_isSome])
  rw [mapM_option_eq]
  simp only [Conclusion.deriveFrom, ha, hf]
  split <;> rfl

/-! ## Completeness of supports against an inventory

The check of supports fails closed on a refuted support, so removing that support from a
conclusion can turn "unmet" into "met". As for claims, this is detected only against an
`Inventory`, which here gives the count of each conclusion id (`supportCount`): the number of
supports of every conclusion with that id, where a conclusion with no support counts as one.
Every conclusion with the id is read and counted, and each counts at least one, so against an
inventory that the full list matches, removing supports never turns "unmet" into "met"
(`SupportRequirement.SatisfiedComplete.of_sublist`), and removing any conclusion with the id,
with supports or without, is detected (`SupportRequirement.not_satisfiedComplete_of_sublist`).
A conclusion with no support is not established and fails every requirement on its id, and
`Conclusion.derive` gives one when a premise has no support, so its removal must not pass
unnoticed. Removing the only support of a conclusion keeps the count, and leaves a conclusion
with no support, which fails the requirement. The integrity of the inventory is assumed, as for
claims.
-/

/-- The count of the conclusions of `cs` with the id `k`, as an inventory gives it: the number
of supports of each, where a conclusion with no support counts as one, summed over every
conclusion with the id. -/
def supportCount (cs : List Conclusion) (k : String) : Nat :=
  ((cs.filter (·.id == k)).map fun c => max 1 c.supports.length).sum

/-- `r` is satisfied by `cs`, and the count of the conclusions of `cs` with id `r.conclusion`
(`supportCount`: every conclusion with the id, one with no support counting as one) is the
inventory's. -/
def SupportRequirement.SatisfiedComplete (inv : Inventory) (cs : List Conclusion)
    (r : SupportRequirement) : Prop :=
  supportCount cs r.conclusion = inv r.conclusion ∧ r.Satisfied cs

/-- The computable form of `SupportRequirement.SatisfiedComplete`. -/
def SupportRequirement.holdsComplete (inv : Inventory) (cs : List Conclusion)
    (r : SupportRequirement) : Bool :=
  supportCount cs r.conclusion == inv r.conclusion && r.holds cs

theorem SupportRequirement.holdsComplete_iff (inv : Inventory) (cs : List Conclusion)
    (r : SupportRequirement) : r.holdsComplete inv cs = true ↔ r.SatisfiedComplete inv cs := by
  rw [holdsComplete, SatisfiedComplete, Bool.and_eq_true, beq_iff_eq, holds_iff]

/-- Compatibility: when the ids of `cs` are pairwise distinct, the check against an inventory
counts the supports of the first conclusion with the id and reads that conclusion only. (A
conclusion with no support counts as one, and fails the requirement on either side.) -/
theorem SupportRequirement.satisfiedComplete_iff_first {inv : Inventory} {cs : List Conclusion}
    {r : SupportRequirement} (hnd : (cs.map (·.id)).Nodup) :
    r.SatisfiedComplete inv cs ↔
      (∃ c, cs.find? (·.id == r.conclusion) = some c ∧ c.supports.length = inv r.conclusion) ∧
        r.SatisfiedFirst cs := by
  rw [SatisfiedComplete, satisfied_iff_satisfiedFirst hnd, supportCount,
    filter_eq_find?_toList Conclusion.id hnd r.conclusion]
  unfold SatisfiedFirst
  cases hf : cs.find? (·.id == r.conclusion) with
  | none => simp
  | some c =>
    simp only [Option.toList_some, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero, Option.some.injEq, exists_eq_left']
    constructor
    · rintro ⟨h1, h2, s, hs, hm⟩
      exact ⟨(Nat.max_eq_right (List.length_pos_of_mem hs)).symm.trans h1, h2, s, hs, hm⟩
    · rintro ⟨h1, h2, s, hs, hm⟩
      exact ⟨(Nat.max_eq_right (List.length_pos_of_mem hs)).trans h1, h2, s, hs, hm⟩

/-- The verdict against an inventory does not depend on the order of the conclusions. -/
theorem SupportRequirement.satisfiedComplete_perm {inv : Inventory} {cs cs' : List Conclusion}
    {r : SupportRequirement} (hp : cs.Perm cs') :
    r.SatisfiedComplete inv cs ↔ r.SatisfiedComplete inv cs' := by
  rw [SatisfiedComplete, SatisfiedComplete, satisfied_perm hp, supportCount, supportCount,
    ((hp.filter _).map _).sum_nat]

/-- Check the conclusions `cs` against the profile `p` and the inventory `inv`: as
`checkSupports`, with a requirement also reported when the count of the conclusions with its
id (`supportCount`) is not the inventory's. -/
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

/-- The requirements reported against an inventory do not depend on the order of the
conclusions. -/
theorem checkSupportsComplete_perm {inv : Inventory} {cs cs' : List Conclusion}
    (hp : cs.Perm cs') (p : SupportProfile) :
    checkSupportsComplete inv cs p = checkSupportsComplete inv cs' p :=
  List.filter_congr fun r _ => congrArg (!·) (Bool.eq_iff_iff.2 (by
    rw [SupportRequirement.holdsComplete_iff, SupportRequirement.holdsComplete_iff]
    exact SupportRequirement.satisfiedComplete_perm hp))

/-- Removing conclusions lowers the count, by at least one for each conclusion removed. -/
private theorem count_sublist {l' l : List Conclusion} (h : l'.Sublist l) :
    (l'.map fun c => max 1 c.supports.length).sum ≤ (l.map fun c => max 1 c.supports.length).sum ∧
      ((l'.map fun c => max 1 c.supports.length).sum =
        (l.map fun c => max 1 c.supports.length).sum → l' = l) := by
  induction h with
  | slnil => exact ⟨Nat.le_refl _, fun _ => rfl⟩
  | cons a _ ih =>
    simp only [List.map_cons, List.sum_cons]
    have := ih.1
    have := Nat.le_max_left 1 a.supports.length
    exact ⟨by omega, fun h => absurd h (by omega)⟩
  | cons_cons a _ ih =>
    simp only [List.map_cons, List.sum_cons]
    have := ih.1
    exact ⟨by omega, fun h => by rw [ih.2 (by omega)]⟩

private theorem zip_sublist_count_le : ∀ {l' l : List Conclusion}, l'.length = l.length →
    (∀ p ∈ l'.zip l, p.1.supports.Sublist p.2.supports) →
    (l'.map fun c => max 1 c.supports.length).sum ≤ (l.map fun c => max 1 c.supports.length).sum
  | [], [], _, _ => Nat.le_refl _
  | a :: as, b :: bs, hl, h => by
    have hab : a.supports.Sublist b.supports := h (a, b) (by simp)
    have ih := zip_sublist_count_le (l' := as) (l := bs) (by simpa using hl)
      fun p hp => h p (by simp [hp])
    simp only [List.map_cons, List.sum_cons]
    have := hab.length_le
    have : max 1 a.supports.length ≤ max 1 b.supports.length := by
      simp only [Nat.max_def]
      split <;> split <;> omega
    omega
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

private theorem zip_sublist_eq {k : String} : ∀ {l' l : List Conclusion},
    l'.length = l.length → (∀ p ∈ l'.zip l, p.1.supports.Sublist p.2.supports) →
    (∀ c ∈ l', c.supports ≠ []) → (∀ c ∈ l', c.id = k) → (∀ c ∈ l, c.id = k) →
    (l'.map fun c => max 1 c.supports.length).sum =
      (l.map fun c => max 1 c.supports.length).sum → l' = l
  | [], [], _, _, _, _, _, _ => rfl
  | a :: as, b :: bs, hl, h, hne, hk', hk, hlen => by
    have hab : a.supports.Sublist b.supports := h (a, b) (by simp)
    have hrest : ∀ p ∈ as.zip bs, p.1.supports.Sublist p.2.supports :=
      fun p hp => h p (by simp [hp])
    have hl' : as.length = bs.length := by simpa using hl
    simp only [List.map_cons, List.sum_cons] at hlen
    have h1 := hab.length_le
    have h2 := zip_sublist_count_le hl' hrest
    have ha : 1 ≤ a.supports.length :=
      List.length_pos_iff.2 (hne a (List.mem_cons_self ..))
    have e1 : max 1 a.supports.length = a.supports.length := Nat.max_eq_right ha
    have e2 := Nat.le_max_right 1 b.supports.length
    have e3 : max 1 a.supports.length ≤ max 1 b.supports.length := by
      simp only [Nat.max_def]
      split <;> split <;> omega
    have hs : a.supports = b.supports := hab.eq_of_length (by omega)
    have hid : a.id = b.id :=
      (hk' a (List.mem_cons_self ..)).trans (hk b (List.mem_cons_self ..)).symm
    have hab' : a = b := by
      cases a
      cases b
      dsimp only at hs hid
      rw [hs, hid]
    rw [hab', zip_sublist_eq hl' hrest (fun c hc => hne c (List.mem_cons_of_mem _ hc))
      (fun c hc => hk' c (List.mem_cons_of_mem _ hc))
      (fun c hc => hk c (List.mem_cons_of_mem _ hc)) (by omega)]
  | [], _ :: _, hl, _, _, _, _, _ => by simp at hl
  | _ :: _, [], hl, _, _, _, _, _ => by simp at hl

/-- Security: against an inventory that `cs` matches on the id of `r`, a list `cs'` whose
conclusions with that id are some of those of `cs` (a sublist `l`), in the same order, each with
a sublist of its supports, satisfies `r` only if `cs` does. Removing supports, or conclusions
with the id, with supports or without, never turns "unmet" into "met". -/
theorem SupportRequirement.SatisfiedComplete.of_sublist {inv : Inventory}
    {cs cs' : List Conclusion} {r : SupportRequirement} {l : List Conclusion}
    (hl : l.Sublist (cs.filter (·.id == r.conclusion)))
    (hn : (cs'.filter (·.id == r.conclusion)).length = l.length)
    (hsub : ∀ p ∈ (cs'.filter (·.id == r.conclusion)).zip l, p.1.supports.Sublist p.2.supports)
    (hinv : supportCount cs r.conclusion = inv r.conclusion)
    (h : r.SatisfiedComplete inv cs') : r.SatisfiedComplete inv cs := by
  obtain ⟨hlen, hsat⟩ := h
  have hne : ∀ c ∈ cs'.filter (·.id == r.conclusion), c.supports ≠ [] := fun c hc h0 => by
    obtain ⟨_, s, hs, _⟩ := hsat.2 c (List.mem_filter.1 hc).1 (by simpa using (List.mem_filter.1 hc).2)
    rw [h0] at hs
    cases hs
  have h1 := zip_sublist_count_le hn hsub
  have h2 := count_sublist hl
  unfold supportCount at hlen hinv
  have hlf : l = cs.filter (·.id == r.conclusion) := h2.2 (by omega)
  subst hlf
  have heq := zip_sublist_eq hn hsub hne
    (fun c hc => by simpa using (List.mem_filter.1 hc).2)
    (fun c hc => by simpa using (List.mem_filter.1 hc).2) (by omega)
  exact ⟨hinv, satisfied_filter.1 (by rw [← heq]; exact satisfied_filter.2 hsat)⟩

/-- Security: against an inventory that `cs` matches on the id of `r`, removing any conclusion
with that id from `cs`, with supports or without, is detected: what remains does not satisfy `r`
against the inventory. A conclusion with no support counts as one (`supportCount`). -/
theorem SupportRequirement.not_satisfiedComplete_of_sublist {inv : Inventory}
    {cs cs' : List Conclusion} {r : SupportRequirement} (hsub : cs'.Sublist cs)
    (hinv : supportCount cs r.conclusion = inv r.conclusion)
    (hne : cs'.filter (·.id == r.conclusion) ≠ cs.filter (·.id == r.conclusion)) :
    ¬ r.SatisfiedComplete inv cs' := by
  rintro ⟨hlen, _⟩
  have h2 := count_sublist (hsub.filter (·.id == r.conclusion))
  unfold supportCount at hlen hinv
  exact hne (h2.2 (by omega))

/-! ## Requirements with allowed assumptions

`Requirement.Satisfied` allows no assumption. A claim that names assumptions
(`Claim.assumptions`), or that is itself an assumption (`assumed`), is accepted only by a
requirement that names what it carries (`Claim.carried`): `Requirement.SatisfiedAllowing` is
`Requirement.SatisfiedWith` for the condition that a claim reaches the level of the requirement
and that each assumption it carries is in a list `allowed` that the requirement states. The
condition is asked of the supporting claim and of every claim that the requirement reads
(`Requirement.Reads`: its id and its subject) over the same range; a claim over another range is
not asked, so an assumption that is not allowed defeats the range that it is over, and no other.
It reads the status of the claim itself. For claims that name no subject and state no range it
is `SupportRequirement.Meets` applied to every claim that the requirement reads, read as a
support (`Claim.support`, `Requirement.satisfiedAllowing_iff_meets_support`); the support of a
claim about a subject or over a range is lowered, so that path would refuse every such claim
above `unknown`. With `allowed = []` it is `Requirement.Satisfied`, and `checkAllowing` is
`check`.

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
  assumption outside `allowed` fails the requirement, whatever its status, when every supporting
  claim is over its range (`Requirement.not_satisfiedAllowing_of_not_allowed`), as is the case
  when no claim states a range;
* allowing more assumptions never turns "satisfied" into "not satisfied"
  (`Requirement.SatisfiedAllowing.mono_allowed`);
* a refuted claim that the requirement reads, and whose range is not provably elsewhere, still
  fails it (`Requirement.not_satisfiedAllowing_of_refuted`), wherever it stands
  (`Requirement.satisfiedAllowing_perm`, `checkAllowing_perm`);
* allowing the name of an `assumed` claim does not lower the status that is required: for
  `proven` or `tested`, an `assumed` claim that the requirement reads fails it for every
  `allowed`, when every supporting claim is over its range
  (`Requirement.not_satisfiedAllowing_of_assumed`);
* for claims and requirements that state no range it is the reading by id and subject
  (`Requirement.satisfiedAllowing_iff_satisfiedByKey`);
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
reach `tested`; the derivation that reads such a chain as `tested` under the name of the
assumption is `deriveUnder` (the section "Derivation under named assumptions" below). Whether
an allowed assumption holds is outside the model.
-/

/-- `r` is satisfied by `cs` under the allowed assumptions `allowed`: `Requirement.SatisfiedWith`
for the condition that a claim is at least as strong as `r.required` and carries
(`Claim.carried`) no assumption outside `allowed`. So the range of some claim of `cs` serves
`r` (that claim has the id `r.claim` and the subject `r.subject`, its range covers the asked
one, it meets the condition, and so does every claim with that id and subject over the same
range), no refutation applies, and the ranges compared are well-formed
(`Requirement.WellRanged`). "The same range" is decided by the test `Domain.same`, which on
those well-formed ranges answers exactly whether two ranges have the same points
(`Domain.same_iff_of_wellFormed`), so no limit of that test remains on the accepting side. It
is `Requirement.Satisfied` with "carries no assumption
outside `allowed`" in place of "carries no assumption", and it reads the status of the claim
itself, whatever its subject and its range. It does not go through `Claim.support`, which lowers
the status of a claim about a subject or over a range; for claims that name no subject and
state no range the two agree (`Requirement.satisfiedAllowing_iff_meets_support`). -/
def Requirement.SatisfiedAllowing (allowed : List String) (cs : List Claim) (r : Requirement) :
    Prop :=
  r.SatisfiedWith (fun c => r.required ≤ c.status ∧ ∀ a ∈ c.carried, a ∈ allowed) cs

/-- `Requirement.SatisfiedAllowing` in terms of statuses, carried assumptions and ranges. -/
theorem Requirement.satisfiedAllowing_iff {allowed : List String} {cs : List Claim}
    {r : Requirement} :
    r.SatisfiedAllowing allowed cs ↔
      (∃ c ∈ cs, r.Supports c ∧ (r.required ≤ c.status ∧ ∀ a ∈ c.carried, a ∈ allowed) ∧
        ∀ d ∈ cs, r.Reads d → d.sameRange c = true →
          r.required ≤ d.status ∧ ∀ a ∈ d.carried, a ∈ allowed) ∧
      (∀ c ∈ cs, r.Refutes c → r.required = .refuted) ∧ r.WellRanged cs :=
  Iff.rfl

/-- Compatibility, with no hypothesis but the absence of ranges: when no claim of `cs` states a
range and `r` asks for none, `r` is satisfied under `allowed` exactly when it reads some claim
of `cs` and every claim of `cs` that it reads is at least as strong as `r.required` and carries
no assumption outside `allowed`, which is what `Requirement.SatisfiedAllowing` was before
claims and requirements could state a range. -/
theorem Requirement.satisfiedAllowing_iff_satisfiedByKey {allowed : List String}
    {cs : List Claim} {r : Requirement} (hcs : ∀ c ∈ cs, c.domain = none)
    (hr : r.domain = none) :
    r.SatisfiedAllowing allowed cs ↔ (∃ c ∈ cs, r.Reads c) ∧
      ∀ c ∈ cs, r.Reads c →
        r.required ≤ c.status ∧ ∀ a ∈ c.carried, a ∈ allowed :=
  satisfiedWith_iff_of_no_domain (fun _ h => h.1) hcs hr

/-- The relation to the requirements on supports: when every claim that `r` reads names no
subject, no claim states a range and `r` asks for none, `Requirement.SatisfiedAllowing` asks
`SupportRequirement.Meets` of every claim that `r` reads, read as a support (`Claim.support`).
The hypotheses are needed: the support of a claim about a subject or over a range is at most
`unknown` (`Claim.support_status_le_unknown`, `Claim.support_status_le_unknown_of_domain`), so
through `Claim.support` such a claim would meet no requirement above `unknown` (a `#guard` at
the end of this file). -/
theorem Requirement.satisfiedAllowing_iff_meets_support {allowed : List String}
    {cs : List Claim} {r : Requirement} (hns : ∀ c ∈ cs, r.Reads c → c.subject = none)
    (hcd : ∀ c ∈ cs, c.domain = none) (hrd : r.domain = none) :
    r.SatisfiedAllowing allowed cs ↔ (∃ c ∈ cs, r.Reads c) ∧
      ∀ c ∈ cs, r.Reads c →
        SupportRequirement.Meets ⟨r.claim, r.required, allowed⟩ c.support :=
  (satisfiedAllowing_iff_satisfiedByKey hcd hrd).trans
    (and_congr_right fun _ => forall_congr' fun c => forall_congr' fun hc =>
      forall_congr' fun hr => by
        rw [Claim.support_of_no_subject (hns c hc hr) (hcd c hc)]
        exact Iff.rfl)

/-- The computable form of `Requirement.SatisfiedAllowing`. -/
def Requirement.holdsAllowing (allowed : List String) (cs : List Claim) (r : Requirement) : Bool :=
  r.holdsWith (fun c => r.required.ble c.status && c.carried.all (· ∈ allowed)) cs

theorem Requirement.holdsAllowing_iff (allowed : List String) (cs : List Claim) (r : Requirement) :
    r.holdsAllowing allowed cs = true ↔ r.SatisfiedAllowing allowed cs :=
  holdsWith_iff (fun c => by
    rw [Bool.and_eq_true]
    exact and_congr Iff.rfl (by simp)) cs r

instance (allowed : List String) (cs : List Claim) (r : Requirement) :
    Decidable (r.SatisfiedAllowing allowed cs) :=
  decidable_of_iff _ (r.holdsAllowing_iff allowed cs)

/-- Allowing assumptions never lowers the level: a requirement satisfied under any `allowed`
list reaches its level (`Requirement.SatisfiedLevel`). It need not be satisfied in the sense of
`Requirement.Satisfied`, which allows nothing: a `proven` claim that names `h` meets the
requirement that allows `h`, and not the plain one (a `#guard` at the end of this file). -/
theorem Requirement.SatisfiedAllowing.satisfiedLevel {allowed : List String} {cs : List Claim}
    {r : Requirement} (h : r.SatisfiedAllowing allowed cs) : r.SatisfiedLevel cs :=
  SatisfiedWith.imp (fun _ _ _ hg => hg.1) h

/-- The plain check is the check with nothing allowed. -/
theorem Requirement.satisfied_iff_satisfiedAllowing_nil {cs : List Claim} {r : Requirement} :
    r.Satisfied cs ↔ r.SatisfiedAllowing [] cs :=
  ⟨SatisfiedWith.imp fun _ _ _ hg => ⟨hg.1, fun a ha => by rw [hg.2] at ha; cases ha⟩,
    SatisfiedWith.imp fun _ _ _ hg =>
      ⟨hg.1, List.eq_nil_iff_forall_not_mem.2 fun a ha => by cases hg.2 a ha⟩⟩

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
  SatisfiedWith.imp (fun _ _ _ hg => ⟨hg.1, fun a ha => hsub (hg.2 a ha)⟩) h

/-- Narrowing the asked range to a well-formed one keeps "satisfied" under an allowed list
(`Requirement.SatisfiedWith.narrow`). -/
theorem Requirement.SatisfiedAllowing.narrow {allowed : List String} {cs : List Claim}
    {r : Requirement} {D D' : Domain} (h : r.SatisfiedAllowing allowed cs)
    (hr : r.domain = some D) (hsub : D'.sub D = true) (hwf : D'.wellFormed = true) :
    ({ r with domain := some D' } : Requirement).SatisfiedAllowing allowed cs :=
  SatisfiedWith.narrow h hr hsub hwf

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
assumption outside `allowed` fails the requirement, whatever its status, when every supporting
claim of `cs` is over its range. The last hypothesis is needed since claims can state a range:
an assumption that is not allowed defeats the range that it is over, and a supporting claim
over another range is not defeated (a `#guard` at the end of this file). It holds when no claim
of `cs` states a range (`Claim.sameRange_of_no_domain`). -/
theorem Requirement.not_satisfiedAllowing_of_not_allowed {allowed : List String}
    {cs : List Claim} {r : Requirement} {c : Claim} {a : String} (hc : c ∈ cs)
    (hid : r.Reads c) (ha : a ∈ c.carried) (hna : a ∉ allowed)
    (hone : ∀ d ∈ cs, r.Supports d → c.sameRange d = true) :
    ¬ r.SatisfiedAllowing allowed cs :=
  not_satisfiedWith_of_not_good hc hid (fun h => hna (h.2 a ha)) hone

/-- `Requirement.not_satisfiedAllowing_of_not_allowed` for claims that state no range, with no
hypothesis on the supporting claims: the statement that it had before claims could state a
range. -/
theorem Requirement.not_satisfiedAllowing_of_not_allowed_of_no_domain {allowed : List String}
    {cs : List Claim} {r : Requirement} {c : Claim} {a : String}
    (hcs : ∀ c ∈ cs, c.domain = none) (hc : c ∈ cs) (hid : r.Reads c) (ha : a ∈ c.carried)
    (hna : a ∉ allowed) : ¬ r.SatisfiedAllowing allowed cs :=
  not_satisfiedAllowing_of_not_allowed hc hid ha hna fun d hd _ =>
    Claim.sameRange_of_no_domain (hcs c hc) (hcs d hd)

/-- Security: a refuted claim that a requirement reads and whose range is not provably
elsewhere fails it under every `allowed` list (a requirement for `refuted` is excepted, as in
`Requirement.not_satisfied_of_refuted`). -/
theorem Requirement.not_satisfiedAllowing_of_refuted {allowed : List String} {cs : List Claim}
    {r : Requirement} {c : Claim} (hc : c ∈ cs) (hid : r.Reads c)
    (hr : c.status = .refuted) (hel : r.elsewhere c = false) (hreq : r.required ≠ .refuted) :
    ¬ r.SatisfiedAllowing allowed cs :=
  not_satisfiedWith_of_refutes hc ⟨hid, hr, hel⟩ hreq

/-- `Requirement.not_satisfiedAllowing_of_refuted` for a requirement that asks for no range,
with no hypothesis on the range of the refuted claim: the statement that it had before claims
could state a range. The form for the plain check is
`Requirement.not_satisfied_of_refuted_of_no_domain`. -/
theorem Requirement.not_satisfiedAllowing_of_refuted_of_no_domain {allowed : List String}
    {cs : List Claim} {r : Requirement} {c : Claim} (hc : c ∈ cs) (hid : r.Reads c)
    (hr : c.status = .refuted) (hd : r.domain = none) (hreq : r.required ≠ .refuted) :
    ¬ r.SatisfiedAllowing allowed cs :=
  not_satisfiedAllowing_of_refuted hc hid hr (elsewhere_of_no_domain hd) hreq

/-- Security: the subject is matched exactly under every `allowed` list. A requirement is not
satisfied when no claim with its id has its subject, whatever the claims with its id about
other subjects, or about none, say and whatever is allowed. -/
theorem Requirement.not_satisfiedAllowing_of_no_claim_about {allowed : List String}
    {cs : List Claim} {r : Requirement}
    (h : ∀ c ∈ cs, c.id = r.claim → c.subject ≠ r.subject) :
    ¬ r.SatisfiedAllowing allowed cs := by
  rintro ⟨⟨c, hc, ⟨⟨hid, hsub⟩, _⟩, _⟩, _⟩
  exact h c hc hid hsub

/-- Monotonicity under an allowed list: strengthening the evidence (`Strengthened`) never turns
"satisfied" into "not satisfied", whatever is allowed. This is why a stronger claim carries no
assumption that the weaker did not: for one claim replaced by one of the same id and range, the
list that allows exactly what the weaker claim carries makes that condition necessary
(`Strengthened.of_satisfiedAllowing_imp`). -/
theorem Requirement.SatisfiedAllowing.mono {allowed : List String} {cs cs' : List Claim}
    {r : Requirement} (hs : Strengthened cs cs') (h : r.SatisfiedAllowing allowed cs) :
    r.SatisfiedAllowing allowed cs' :=
  SatisfiedWith.of_paired (fun _ hx _ => hs.exists_of_mem_left hx)
    (fun _ hx' _ => hs.exists_of_mem_right hx') (fun _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
    (fun _ _ h _ hg => ⟨Status.le_trans hg.1 h.2.2.2.1, fun a ha => hg.2 a (h.2.2.2.2 a ha)⟩)
    (fun x x' h hr => by
      have hle : x.status ≤ x'.status := h.2.2.2.1
      rw [hr] at hle
      exact Status.le_antisymm hle (Status.refuted_le _)) h

/-- Necessity, for one claim: if replacing `c` by `c'`, with the same id and the same range,
turns no requirement satisfied under an allowed list into an unsatisfied one, whatever the
list, the two are related as `Strengthened` asks. The list that allows exactly what `c` carries
shows that `c'` carries nothing else, and the requirement about the subject of `c` shows that
`c'` has that subject. The hypothesis on the range is not implied: the requirement over the
range of `c` shows only that the range of `c'` covers it. The range of `c` is well-formed: a
claim over a range that is not satisfies no requirement that reads it. Like
`StrengthenedPlain.of_satisfied_imp`, this is about one claim replaced by one of the same id,
not about lists. -/
theorem Strengthened.of_satisfiedAllowing_imp {c c' : Claim} (hid : c.id = c'.id)
    (hdm : c.domain = c'.domain) (hwf : Domain.wellFormedOpt c.domain = true)
    (h : ∀ (allowed : List String) (r : Requirement),
      r.SatisfiedAllowing allowed [c] → r.SatisfiedAllowing allowed [c']) :
    Strengthened [c] [c'] := by
  have hsat : (Requirement.mk c.id c.status c.subject c.domain).SatisfiedAllowing c.carried [c] :=
    ⟨⟨c, List.mem_singleton.2 rfl, ⟨⟨rfl, rfl⟩, Requirement.covers_of_domain_eq rfl⟩,
      ⟨Status.le_refl _, fun _ ha => ha⟩,
      fun d hd _ _ => by rw [List.mem_singleton.1 hd]; exact ⟨Status.le_refl _, fun _ ha => ha⟩⟩,
      fun d hd hrf => by rw [List.mem_singleton.1 hd] at hrf; exact hrf.2.1,
      hwf, fun d hd _ => by rw [List.mem_singleton.1 hd]; exact hwf⟩
  obtain ⟨⟨d, hd, hs, hg, _⟩, _⟩ := h _ _ hsat
  rw [List.mem_singleton.1 hd] at hs hg
  exact .cons hid hs.1.2.symm hdm hg.1 hg.2 .nil

/-- A requirement is satisfied under `allowed` by a list of claims exactly when it is satisfied
under `allowed` by any reordering of it. -/
theorem Requirement.satisfiedAllowing_perm {allowed : List String} {cs cs' : List Claim}
    {r : Requirement} (hp : cs.Perm cs') :
    r.SatisfiedAllowing allowed cs ↔ r.SatisfiedAllowing allowed cs' :=
  satisfiedWith_perm hp

/-- The status that is required is not lowered by allowing a name: when `r.required` is `proven`
or `tested`, an `assumed` claim that `r` reads fails the requirement for every `allowed` list,
the one that names the claim included, when every supporting claim of `cs` is over its range
(as in `Requirement.not_satisfiedAllowing_of_not_allowed`). -/
theorem Requirement.not_satisfiedAllowing_of_assumed {allowed : List String} {cs : List Claim}
    {r : Requirement} {c : Claim} (hreq : r.required = .proven ∨ r.required = .tested)
    (hc : c ∈ cs) (hid : r.Reads c) (hs : c.status = .assumed)
    (hone : ∀ d ∈ cs, r.Supports d → c.sameRange d = true) :
    ¬ r.SatisfiedAllowing allowed cs :=
  not_satisfiedWith_of_not_good hc hid (fun h => by
    have hle : r.required ≤ c.status := h.1
    rw [hs] at hle
    rcases hreq with hr | hr <;> rw [hr] at hle <;> exact absurd hle (by decide)) hone

/-- `Requirement.not_satisfiedAllowing_of_assumed` for claims that state no range, with no
hypothesis on the supporting claims: the statement that it had before claims could state a
range. -/
theorem Requirement.not_satisfiedAllowing_of_assumed_of_no_domain {allowed : List String}
    {cs : List Claim} {r : Requirement} {c : Claim}
    (hreq : r.required = .proven ∨ r.required = .tested) (hcs : ∀ c ∈ cs, c.domain = none)
    (hc : c ∈ cs) (hid : r.Reads c) (hs : c.status = .assumed) :
    ¬ r.SatisfiedAllowing allowed cs :=
  not_satisfiedAllowing_of_assumed hreq hc hid hs fun d hd _ =>
    Claim.sameRange_of_no_domain (hcs c hc) (hcs d hd)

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
`p`. The profile is met exactly when this is empty. Which records are over the same range is
decided by the test `Domain.same`, which on well-formed ranges answers exactly whether two
ranges have the same points; a requirement over a range that is not well-formed, or that reads
a claim over one, is reported (`Requirement.WellRanged`), so no limit of that test is left on
the side of "met". -/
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

/-- Compatibility, with no hypothesis but the absence of ranges: when no claim of `cs` states a
range and no requirement of `p` asks for one, `checkAllowing` reports nothing exactly when every
requirement reads some claim and every claim that it reads reaches its level and carries no
assumption outside its allowed list, as before claims and requirements could state a range. -/
theorem checkAllowing_eq_nil_iff_of_no_domain {cs : List Claim} {p : AllowingProfile}
    (hcs : ∀ c ∈ cs, c.domain = none) (hp : ∀ r ∈ p, r.domain = none) :
    checkAllowing cs p = [] ↔ ∀ r ∈ p, (∃ c ∈ cs, r.toRequirement.Reads c) ∧
      ∀ c ∈ cs, r.toRequirement.Reads c →
        r.required ≤ c.status ∧ ∀ a ∈ c.carried, a ∈ r.allowed :=
  checkAllowing_eq_nil_iff.trans (forall_congr' fun r => forall_congr' fun hr =>
    Requirement.satisfiedAllowing_iff_satisfiedByKey hcs (hp r hr))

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
    r.SatisfiedAllowingComplete inv allowed cs :=
  ⟨hinv, SatisfiedWith.of_sublist hsub (h.1.trans hinv.symm) h.2⟩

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

/-- Why a requirement is not met: it reads no claim (none has its id and its subject); it reads
claims, and the range of none covers the asked one; a claim is below the level (with the status
of that claim); a claim carries assumptions that are not allowed (with those assumptions); or
a range that the requirement compares is not well-formed, its own or that of a claim that it
reads (`Requirement.WellRanged`). The third and the fourth are independent: one claim can give
both. The last is independent of the others. -/
inductive Refusal where
  | noClaim
  | noCover
  | level (actual : Status)
  | assumptions (notAllowed : List String)
  | illFormedRange
  deriving DecidableEq, Repr

/-- Whether the range of some claim of `cs` serves `r` under the allowed assumptions `allowed`
(`Requirement.Serves`), computed. -/
def Requirement.served (allowed : List String) (cs : List Claim) (r : Requirement) : Bool :=
  cs.any (r.serves (fun c => r.required.ble c.status && c.carried.all (allowed.contains ·)) cs)

theorem Requirement.served_iff {allowed : List String} {cs : List Claim} {r : Requirement} :
    r.served allowed cs = true ↔ ∃ c ∈ cs,
      r.Serves (fun c => r.required ≤ c.status ∧ ∀ a ∈ c.carried, a ∈ allowed) cs c := by
  simp only [served, List.any_eq_true]
  exact exists_congr fun c => and_congr_right fun _ => serves_iff (fun d => by
    rw [Bool.and_eq_true]
    exact and_congr Iff.rfl (by simp)) cs r c

theorem Requirement.served_perm {allowed : List String} {cs cs' : List Claim} {r : Requirement}
    (hp : cs.Perm cs') : r.served allowed cs = r.served allowed cs' :=
  Bool.eq_iff_iff.2 (by
    rw [served_iff, served_iff]
    simp only [Serves, hp.mem_iff])

/-- The reasons that the claim `c` gives against `r`, where `served` says whether some range
serves `r`. When none does, a supporting claim gives `level` when its status is below
`r.required` and `assumptions` when it carries assumptions outside `allowed`. A refutation that
applies gives `level` whether or not a range serves. A claim that neither supports `r` nor is a
refutation that applies gives nothing, and when a range serves, a weaker supporting claim over
another range gives nothing either: it is not why the requirement fails. -/
def Requirement.claimRefusals (allowed : List String) (served : Bool) (r : Requirement)
    (c : Claim) : List Refusal :=
  (if ((r.supports c && !served) || r.refutes c) && !r.required.ble c.status then
      [.level c.status] else []) ++
    (if r.supports c && !served && !c.carried.all (allowed.contains ·) then
      [.assumptions (c.carried.filter (!allowed.contains ·))] else [])

/-- The reasons why `cs` does not satisfy `r` under the allowed assumptions `allowed`:
`illFormedRange` when a range that `r` compares is not well-formed
(`Requirement.illFormedRange_mem_refusals`); `noClaim` when `r` reads no claim; `noCover` when
it reads claims and the range of none covers the asked one; and then, in the order of `cs`, the
reasons of each claim (`Requirement.claimRefusals`). For the plain `check`, `allowed` is `[]`.
There is none exactly when the requirement is satisfied (`Requirement.refusals_eq_nil_iff`). For
claims and requirements that state no range the list is the one of the reading by id and
subject (`Requirement.refusals_eq_of_no_domain`). -/
def Requirement.refusals (allowed : List String) (cs : List Claim) (r : Requirement) :
    List Refusal :=
  (if r.wellRanged cs then [] else [.illFormedRange]) ++
    ((if cs.any r.supports then [] else if cs.any r.reads then [.noCover] else [.noClaim]) ++
      cs.flatMap (r.claimRefusals allowed (r.served allowed cs)))

private theorem ifPos {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  simp [h]

private theorem ifNeg {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  simp [h]

private theorem ite_singleton_eq_nil {α : Type} {b : Bool} {x : α} :
    (if b = true then [x] else []) = [] ↔ b = false := by
  cases b <;> simp

theorem Requirement.claimRefusals_eq_nil_iff {allowed : List String} {served : Bool}
    {r : Requirement} {c : Claim} :
    r.claimRefusals allowed served c = [] ↔
      ((r.Supports c ∧ served = false) ∨ r.Refutes c → r.required ≤ c.status) ∧
        (r.Supports c → served = false → ∀ a ∈ c.carried, a ∈ allowed) := by
  have hall : (∀ a ∈ c.carried, a ∈ allowed) ↔ c.carried.all (allowed.contains ·) = true := by
    simp
  unfold claimRefusals
  rw [List.append_eq_nil_iff, ite_singleton_eq_nil, ite_singleton_eq_nil, hall,
    ← r.supports_iff c, ← r.refutes_iff c]
  show _ ↔ (_ → r.required.ble c.status = true) ∧ _
  cases r.supports c <;> cases r.refutes c <;> cases served <;>
    cases r.required.ble c.status <;> cases c.carried.all (allowed.contains ·) <;> decide

private theorem Requirement.rangeRefusals_eq_nil_iff {cs : List Claim} {r : Requirement} :
    (if r.wellRanged cs = true then [] else [Refusal.illFormedRange]) = [] ↔ r.WellRanged cs := by
  rw [← r.wellRanged_iff cs]
  cases r.wellRanged cs <;> simp

private theorem Requirement.eq_illFormedRange_of_mem {cs : List Claim} {r : Requirement}
    {x : Refusal} (h : x ∈ (if r.wellRanged cs = true then [] else [Refusal.illFormedRange])) :
    x = .illFormedRange := by
  split at h
  · cases h
  · exact List.mem_singleton.1 h

/-- A requirement has no reason of refusal exactly when it is satisfied. -/
theorem Requirement.refusals_eq_nil_iff {allowed : List String} {cs : List Claim}
    {r : Requirement} : r.refusals allowed cs = [] ↔ r.SatisfiedAllowing allowed cs := by
  simp only [refusals, List.append_eq_nil_iff, List.flatMap_eq_nil_iff, claimRefusals_eq_nil_iff,
    rangeRefusals_eq_nil_iff]
  constructor
  · rintro ⟨hwr, hhead, hall⟩
    have hsup : ∃ w ∈ cs, r.Supports w := by
      by_cases hb : cs.any r.supports = true
      · obtain ⟨w, hw, h⟩ := List.any_eq_true.1 hb
        exact ⟨w, hw, (r.supports_iff w).1 h⟩
      · rw [ifNeg hb] at hhead
        split at hhead <;> cases hhead
    have hserved : r.served allowed cs = true := by
      cases hsv : r.served allowed cs with
      | true => rfl
      | false =>
        obtain ⟨w, hw, hws⟩ := hsup
        have hgood : ∀ d ∈ cs, r.Supports d →
            r.required ≤ d.status ∧ ∀ a ∈ d.carried, a ∈ allowed := fun d hd hds =>
          ⟨(hall d hd).1 (.inl ⟨hds, hsv⟩), (hall d hd).2 hds hsv⟩
        have hs : r.served allowed cs = true :=
          served_iff.2 ⟨w, hw, hws, hgood w hw hws, fun d hd hrd hsd =>
            hgood d hd ⟨hrd, covers_of_sameRange hsd hws.2⟩⟩
        rw [hsv] at hs
        cases hs
    refine ⟨served_iff.1 hserved, fun c hc hrf => ?_, hwr⟩
    have hle := (hall c hc).1 (.inr hrf)
    rw [hrf.2.1] at hle
    exact Status.le_antisymm hle (Status.refuted_le _)
  · rintro ⟨hs, href, hwr⟩
    have hserved : r.served allowed cs = true := served_iff.2 hs
    obtain ⟨w, hw, hws, _⟩ := hs
    refine ⟨hwr, ?_, fun c hc => ⟨fun h => ?_, fun _ hsv => ?_⟩⟩
    · rw [ifPos (List.any_eq_true.2 ⟨w, hw, (r.supports_iff w).2 hws⟩)]
    · rcases h with h | h
      · rw [hserved] at h
        cases h.2
      · rw [href c hc h]
        exact Status.refuted_le _
    · rw [hserved] at hsv
      cases hsv

private theorem flatMap_congr_mem {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h a (List.mem_cons_self ..),
      ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- Compatibility, with no hypothesis but the absence of ranges: when no claim of `cs` states a
range and `r` asks for none, the reasons of refusal are those of the reading by id and subject,
in the same order: `noClaim` when `r` reads no claim, and then, for each claim that it reads,
`level` when its status is below `r.required` and `assumptions` when it carries assumptions
outside `allowed`. This is the list that `Requirement.refusals` was before claims and
requirements could state a range; `noCover` does not occur in it. -/
theorem Requirement.refusals_eq_of_no_domain {allowed : List String} {cs : List Claim}
    {r : Requirement} (hcs : ∀ c ∈ cs, c.domain = none) (hr : r.domain = none) :
    r.refusals allowed cs =
      (if cs.any r.reads then [] else [.noClaim]) ++
        cs.flatMap fun c =>
          if r.reads c then
            (if r.required.ble c.status then [] else [.level c.status]) ++
              (if c.carried.all (allowed.contains ·) then []
                else [.assumptions (c.carried.filter (!allowed.contains ·))])
          else [] := by
  have hsr : ∀ c ∈ cs, r.supports c = r.reads c := fun c hc => by
    simp [supports, covers, hr, hcs c hc]
  have hany : cs.any r.supports = cs.any r.reads := by
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    exact exists_congr fun c => and_congr_right fun hc => by rw [hsr c hc]
  have hwr : r.wellRanged cs = true :=
    (r.wellRanged_iff cs).2 (wellRanged_of_no_domain (fun c hc _ => hcs c hc) hr)
  unfold refusals
  rw [hany, ifPos hwr, List.nil_append]
  congr 1
  · by_cases hb : cs.any r.reads = true <;> simp [hb]
  · refine flatMap_congr_mem fun c hc => ?_
    unfold claimRefusals
    rw [hsr c hc]
    cases hsv : r.served allowed cs with
    | false =>
      have href : r.refutes c = true → r.reads c = true := fun h => by
        simp only [refutes, Bool.and_eq_true] at h
        exact h.1
      cases hrd : r.reads c <;> cases hb : r.required.ble c.status <;>
        cases ha : c.carried.all (allowed.contains ·) <;> simp_all
    | true =>
      obtain ⟨w, hw, _, _, hwall⟩ := served_iff.1 hsv
      by_cases hrd : r.reads c = true
      · have hg : r.required ≤ c.status ∧ ∀ a ∈ c.carried, a ∈ allowed :=
          hwall c hc ((r.reads_iff c).1 hrd) (Claim.sameRange_of_no_domain (hcs c hc) (hcs w hw))
        have hb : r.required.ble c.status = true := hg.1
        simpa [hrd, hb] using hg.2
      · have href : r.refutes c = false := by simp [refutes, hrd]
        simp [hrd, href]

/-- The plain check has no reason of refusal exactly when the requirement is satisfied. -/
theorem Requirement.refusals_nil_eq_nil_iff {cs : List Claim} {r : Requirement} :
    r.refusals [] cs = [] ↔ r.Satisfied cs :=
  refusals_eq_nil_iff.trans satisfied_iff_satisfiedAllowing_nil.symm

/-- The reasons of refusal of a reordering of the claims are a reordering of the reasons. -/
theorem Requirement.refusals_perm {allowed : List String} {cs cs' : List Claim}
    {r : Requirement} (hp : cs.Perm cs') :
    (r.refusals allowed cs).Perm (r.refusals allowed cs') := by
  have hw : r.wellRanged cs = r.wellRanged cs' := Bool.eq_iff_iff.2 (by
    rw [wellRanged_iff, wellRanged_iff]
    exact wellRanged_perm hp)
  unfold refusals
  rw [hp.any_eq, hp.any_eq, served_perm hp, hw]
  exact ((hp.flatMap_right _).append_left _).append_left _

theorem Requirement.level_mem_claimRefusals {allowed : List String} {served : Bool}
    {r : Requirement} {c : Claim} {s : Status} :
    Refusal.level s ∈ r.claimRefusals allowed served c ↔
      ((r.Supports c ∧ served = false) ∨ r.Refutes c) ∧ c.status = s ∧ ¬ r.required ≤ s := by
  unfold claimRefusals
  rw [List.mem_append]
  constructor
  · rintro (h | h)
    · split at h
      · rename_i hc
        have hs : s = c.status := by simpa using h
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hc
        subst hs
        exact ⟨hc.1.imp (fun h => ⟨(r.supports_iff c).1 h.1, h.2⟩) (r.refutes_iff c).1, rfl,
          fun h => Bool.false_ne_true (hc.2.symm.trans h)⟩
      · cases h
    · split at h
      · simp at h
      · cases h
  · rintro ⟨h, rfl, hl⟩
    refine .inl ?_
    have hc : (((r.supports c && !served) || r.refutes c) && !r.required.ble c.status) = true := by
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
      exact ⟨h.imp (fun h => ⟨(r.supports_iff c).2 h.1, h.2⟩) (r.refutes_iff c).2, by
        cases hb : r.required.ble c.status with
        | false => rfl
        | true => exact absurd hb hl⟩
    rw [ifPos hc]
    exact List.mem_singleton.2 rfl

theorem Requirement.assumptions_mem_claimRefusals {allowed : List String} {served : Bool}
    {r : Requirement} {c : Claim} {as : List String} :
    Refusal.assumptions as ∈ r.claimRefusals allowed served c ↔
      r.Supports c ∧ served = false ∧
        as = c.carried.filter (!allowed.contains ·) ∧ as ≠ [] := by
  have hne : c.carried.all (allowed.contains ·) = true ↔
      c.carried.filter (!allowed.contains ·) = [] := by
    simp [List.filter_eq_nil_iff]
  unfold claimRefusals
  rw [List.mem_append]
  constructor
  · rintro (h | h)
    · split at h
      · simp at h
      · cases h
    · split at h
      · rename_i hc
        have hs : as = c.carried.filter (!allowed.contains ·) := by simpa using h
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        exact ⟨(r.supports_iff c).1 hc.1.1, hc.1.2, hs, fun hnil => by
          rw [hs, ← hne, hc.2] at hnil
          cases hnil⟩
      · cases h
  · rintro ⟨hsup, hsv, rfl, ha⟩
    refine .inr ?_
    have hc : (r.supports c && !served && !c.carried.all (allowed.contains ·)) = true := by
      simp only [Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨⟨(r.supports_iff c).2 hsup, hsv⟩, by
        cases hb : c.carried.all (allowed.contains ·) with
        | false => rfl
        | true => exact absurd (hne.1 hb) ha⟩
    rw [ifPos hc]
    exact List.mem_singleton.2 rfl

private theorem Requirement.noClaim_not_mem_claimRefusals {allowed : List String}
    {served : Bool} {r : Requirement} {c : Claim} :
    Refusal.noClaim ∉ r.claimRefusals allowed served c := by
  unfold claimRefusals
  split <;> split <;> simp

private theorem Requirement.noCover_not_mem_claimRefusals {allowed : List String}
    {served : Bool} {r : Requirement} {c : Claim} :
    Refusal.noCover ∉ r.claimRefusals allowed served c := by
  unfold claimRefusals
  split <;> split <;> simp

/-- `noClaim` is a reason exactly when the requirement reads no claim: none has its id and its
subject. -/
theorem Requirement.noClaim_mem_refusals {allowed : List String} {cs : List Claim}
    {r : Requirement} :
    Refusal.noClaim ∈ r.refusals allowed cs ↔ ∀ c ∈ cs, ¬ r.Reads c := by
  simp only [refusals, List.mem_append, List.mem_flatMap]
  constructor
  · rintro (h | h | ⟨c, _, hc⟩)
    · cases eq_illFormedRange_of_mem h
    · by_cases hs : cs.any r.supports = true
      · rw [ifPos hs] at h
        cases h
      · rw [ifNeg hs] at h
        by_cases hany : cs.any r.reads = true
        · rw [ifPos hany] at h
          simp at h
        · exact fun c hc hrc => hany (List.any_eq_true.2 ⟨c, hc, (r.reads_iff c).2 hrc⟩)
    · exact absurd hc noClaim_not_mem_claimRefusals
  · intro h
    have hany : ¬ cs.any r.reads = true := fun hb => by
      obtain ⟨c, hc, hrc⟩ := List.any_eq_true.1 hb
      exact h c hc ((r.reads_iff c).1 hrc)
    have hs : ¬ cs.any r.supports = true := fun hb => by
      obtain ⟨c, hc, hrc⟩ := List.any_eq_true.1 hb
      exact h c hc ((r.supports_iff c).1 hrc).1
    exact .inr (.inl (by rw [ifNeg hs, ifNeg hany]; exact List.mem_singleton.2 rfl))

/-- `noCover` is a reason exactly when the requirement reads some claim and the range of no
claim that it reads covers the asked one: no claim supports it. -/
theorem Requirement.noCover_mem_refusals {allowed : List String} {cs : List Claim}
    {r : Requirement} :
    Refusal.noCover ∈ r.refusals allowed cs ↔
      (∃ c ∈ cs, r.Reads c) ∧ ∀ c ∈ cs, ¬ r.Supports c := by
  simp only [refusals, List.mem_append, List.mem_flatMap]
  constructor
  · rintro (h | h | ⟨c, _, hc⟩)
    · cases eq_illFormedRange_of_mem h
    · by_cases hs : cs.any r.supports = true
      · rw [ifPos hs] at h
        cases h
      · rw [ifNeg hs] at h
        by_cases hany : cs.any r.reads = true
        · obtain ⟨c, hc, hrc⟩ := List.any_eq_true.1 hany
          exact ⟨⟨c, hc, (r.reads_iff c).1 hrc⟩, fun d hd hsd =>
            hs (List.any_eq_true.2 ⟨d, hd, (r.supports_iff d).2 hsd⟩)⟩
        · rw [ifNeg hany] at h
          simp at h
    · exact absurd hc noCover_not_mem_claimRefusals
  · rintro ⟨⟨c, hc, hrc⟩, h⟩
    have hany : cs.any r.reads = true := List.any_eq_true.2 ⟨c, hc, (r.reads_iff c).2 hrc⟩
    have hs : ¬ cs.any r.supports = true := fun hb => by
      obtain ⟨d, hd, hsd⟩ := List.any_eq_true.1 hb
      exact h d hd ((r.supports_iff d).1 hsd)
    exact .inr (.inl (by rw [ifNeg hs, ifPos hany]; exact List.mem_singleton.2 rfl))

private theorem Requirement.refusals_head_mem {cs : List Claim} {r : Requirement} {x : Refusal}
    (h : x ∈ (if cs.any r.supports = true then []
      else if cs.any r.reads = true then [Refusal.noCover] else [Refusal.noClaim])) :
    x = .noCover ∨ x = .noClaim := by
  split at h
  · cases h
  · split at h
    · exact .inl (List.mem_singleton.1 h)
    · exact .inr (List.mem_singleton.1 h)

/-- `level s` is a reason exactly when a claim of status `s`, below the level required, either
supports the requirement while no range serves it, or is a refutation that applies. A weaker
claim is not reported when some range serves: it is over another range, and is not why the
requirement fails. For claims and requirements that state no range these are the claims that
the requirement reads (`Requirement.refusals_eq_of_no_domain`). The level is reported whether
or not the assumptions of that claim are allowed. -/
theorem Requirement.level_mem_refusals {allowed : List String} {cs : List Claim}
    {r : Requirement} {s : Status} : Refusal.level s ∈ r.refusals allowed cs ↔
      ∃ c ∈ cs, ((r.Supports c ∧ r.served allowed cs = false) ∨ r.Refutes c) ∧
        c.status = s ∧ ¬ r.required ≤ s := by
  simp only [refusals, List.mem_append, List.mem_flatMap, level_mem_claimRefusals]
  constructor
  · rintro (h | h | h)
    · cases eq_illFormedRange_of_mem h
    · rcases refusals_head_mem h with h | h <;> cases h
    · exact h
  · exact fun h => .inr (.inr h)

/-- `assumptions as` is a reason exactly when a claim that supports the requirement, while no
range serves it, carries assumptions outside `allowed`, and `as` lists them, in the order in
which the claim carries them. -/
theorem Requirement.assumptions_mem_refusals {allowed : List String} {cs : List Claim}
    {r : Requirement} {as : List String} : Refusal.assumptions as ∈ r.refusals allowed cs ↔
      ∃ c ∈ cs, r.Supports c ∧ r.served allowed cs = false ∧
        as = c.carried.filter (!allowed.contains ·) ∧ as ≠ [] := by
  simp only [refusals, List.mem_append, List.mem_flatMap, assumptions_mem_claimRefusals]
  constructor
  · rintro (h | h | h)
    · cases eq_illFormedRange_of_mem h
    · rcases refusals_head_mem h with h | h <;> cases h
    · exact h
  · exact fun h => .inr (.inr h)

private theorem Requirement.illFormedRange_not_mem_claimRefusals {allowed : List String}
    {served : Bool} {r : Requirement} {c : Claim} :
    Refusal.illFormedRange ∉ r.claimRefusals allowed served c := by
  unfold claimRefusals
  split <;> split <;> simp

/-- `illFormedRange` is a reason exactly when a range that the requirement compares is not
well-formed: the range that it asks for, or the range of a claim that it reads. It is reported
whatever the statuses and the assumptions of the claims. -/
theorem Requirement.illFormedRange_mem_refusals {allowed : List String} {cs : List Claim}
    {r : Requirement} : Refusal.illFormedRange ∈ r.refusals allowed cs ↔ ¬ r.WellRanged cs := by
  simp only [refusals, List.mem_append, List.mem_flatMap]
  rw [← r.wellRanged_iff cs]
  constructor
  · rintro (h | h | ⟨c, _, hc⟩)
    · intro hw
      rw [ifPos hw] at h
      cases h
    · rcases refusals_head_mem h with h | h <;> cases h
    · exact absurd hc illFormedRange_not_mem_claimRefusals
  · intro h
    exact .inl (by rw [ifNeg h]; exact List.mem_singleton.2 rfl)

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
`Requirement.SatisfiedAllowing` asks for separately. `derive`, `deriveAbout`, `deriveFrom`,
`deriveFromAbout`, `combineStatus` and `Claim.carried` are unchanged.

Subjects and ranges. This derivation is for claims that name no subject and state no range. The
conclusion of `deriveUnder` names no subject and states no range (`deriveUnder_subject`,
`deriveUnder_domain`), and evidence about a subject or over a range is not reused by it: when a
premise names a subject or states a range, the conclusion is at most `unknown`
(`deriveUnder_status_le_unknown`, `deriveUnder_status_le_unknown_of_domain`), as for `derive`.
`deriveFromUnder` gives no conclusion when a named id has no claim without a subject, as
`deriveFrom` does, and when the id of the conclusion is among the ids named, where `deriveFrom`
gives one when each named id has a claim without a subject (`deriveFromUnder_eq_none_iff`,
`deriveFromUnder_eq_none_iff_deriveFrom`,
`deriveFromUnder_eq_none_of_self`); it
reads every claim with a named id, whatever its subject and its range, so its conclusion is at
most `unknown` when one of them names a subject or states a range
(`deriveFromUnder_status_le_unknown`), and `refuted` when one of them is refuted
(`deriveFromUnder_refuted`). In this it is stricter than `deriveFrom`, which does not read a
claim about a subject. There is no derivation under named assumptions whose conclusion names a
subject or states a range.

What is proven, by theorem:

* the assumptions are kept: the conclusion carries exactly what its premises carry
  (`mem_deriveUnder_carried`, `deriveUnder_carried`), whatever their subjects and ranges;
* the level is that of the evidence that is not an assumption: with at least one premise, the
  status of `combineStatusUnder` is the strongest status that no premise other than an `assumed`
  one is below (`combineStatusUnder_le`, `le_combineStatusUnder`, `le_combineStatusUnder_iff`);
  for no premise it is `unknown`, and for premises that are all `assumed` it is `proven`, under
  their names; a refuted premise gives `refuted` (`combineStatusUnder_refuted`), an `unknown`
  premise gives at most `unknown` (`combineStatusUnder_le_unknown`), and the status is never
  `assumed` (`combineStatusUnder_ne_assumed`, `deriveUnder_status_ne_assumed`). The status of
  `deriveUnder` is that status for premises that name no subject and state no range, none of
  which has the id of the conclusion (`deriveUnder_status_of_plain`,
  `deriveUnder_status_of_not_self`), and never above it (`deriveUnder_status_le`); premise by
  premise it is `le_deriveUnder_status_iff`;
* security, a premise with the id of the conclusion is refused: a conclusion with a premise
  that has its id is
  at most `unknown`, still carrying the names (`deriveUnder_status_le_unknown_of_self`), and
  `deriveFromUnder` gives no conclusion when the id of the conclusion is among the ids named
  (`deriveFromUnder_eq_none_of_self`). So the conclusion `x` from the `assumed` premise `x` is
  not "`proven`, under `x`", and the requirement "`x`, `proven`, allowing `x`" is not met by it
  (a `#guard` at the end of this file);
* security, an assumption that is not allowed is never an unconditional guarantee: when a
  premise carries an assumption, the conclusion fails every requirement on its id, with no
  subject and no range, under the plain `check` (`Requirement.not_satisfied_deriveUnder`), and
  when a premise carries an assumption outside the allowed list, it fails every such
  requirement under that list (`Requirement.not_satisfiedAllowing_deriveUnder`). Both hold
  whatever the other claims say. No hypothesis on the other records is needed: a requirement
  that asks for no range is supported only by claims that state none, which are over the range
  of the conclusion (`Requirement.sameRange_deriveUnder`). The requirement names no subject
  and asks for no range because the conclusion has none. For the other requirements two
  statements hold. The conclusion supports no requirement that names a subject or asks for a
  range, so alone it satisfies none, under any condition on the claims
  (`Requirement.not_supports_deriveUnder`,
  `Requirement.not_satisfiedWith_singleton_deriveUnder`). And with no hypothesis on the
  requirement, whatever else is in the list: a conclusion with a premise that carries an
  assumption never serves a requirement under the plain condition, and one with a premise
  that carries an assumption outside the allowed list never serves a requirement under that
  list (`Requirement.not_serves_deriveUnder_of_carried`,
  `Requirement.not_serves_deriveUnder_of_not_allowed`). These exclude that the conclusion is
  the claim by which a requirement is met. They do not exclude that the requirement is met:
  another claim of the list may serve it (`#guard`s at the end of this file), and that is a
  guarantee of that other claim, by its own status and by what it carries, not of the
  conclusion;
* premise by premise: the conclusion of at least one premise, none of which has its id, alone,
  meets "level `lvl`,
  allowing `allowed`" exactly when every premise is `assumed` or reaches `lvl`, every premise
  names no subject and states no range unless `lvl` is `unknown` or `refuted`, and every
  assumption that a premise carries is in `allowed`
  (`Requirement.satisfiedAllowing_deriveUnder_iff`). This holds for every level; for the level
  `assumed` it asks that every premise that is not `assumed` be `proven`;
* allowing a name does not raise the level: a conclusion among claims that meet a requirement
  on its id, with no subject and no range, under any allowed list, has every premise that is
  not `assumed` at the level required
  (`Requirement.SatisfiedAllowing.le_premise_of_deriveUnder`);
* `derive` is a view of `deriveUnder` that loses information and is never stronger: the status
  of `combineStatus` is at most that of `combineStatusUnder`
  (`combineStatus_le_combineStatusUnder`), equal to it when no premise is `assumed`
  (`combineStatus_eq_of_no_assumed`), and its meet with `assumed` when one is
  (`combineStatus_eq_of_assumed`);
* the flat status (`Claim.flatStatus`) of a conclusion of `deriveUnder` is at most the status
  that `derive` gives (`flatStatus_deriveUnder_le`), and it is that status when every premise
  that names an assumption is `assumed` and no premise has the id of the conclusion
  (`flatStatus_deriveUnder`). Without the first hypothesis no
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
* `deriveFromUnder` reads every claim with a named id: its conclusion is `deriveUnder` of
  exactly those claims (`deriveFromUnder_eq_some_iff`, `deriveFromUnder_eq_some`), a named id
  without a claim that names no subject, or the id of the conclusion among the ids named,
  gives `none`, and nothing else does (`deriveFromUnder_eq_none_iff`), a refuted
  claim with a named id gives `refuted` wherever it stands and whatever its subject and its
  range (`deriveFromUnder_refuted`, `deriveFromUnder_status_le`), every assumption that such a
  claim carries is carried (`mem_deriveFromUnder_carried`), and the result does not depend on
  the order of the claims (`deriveFromUnder_perm`: the same id, status, evidence and scope, and
  the same premises and assumptions up to their order) or on the order or repetition of the ids
  named (`deriveFromUnder_congr_ids`, `deriveFromUnder_perm_ids`: equal in every field). Two
  claims with one named id that both carry a name give that name twice.

What this section does not contain:

* the status of a conclusion of `deriveUnder`, read alone, is not a guarantee. From the one
  premise `h`, `assumed`, the conclusion is `proven` under the name `h`. Three definitions of
  this module accept a claim by its status without reading what it carries (`Claim.carried`):
  `Requirement.SatisfiedLevel`, its computable form `Requirement.holdsLevel`, and
  `Requirement.SatisfiedById`. (`Requirement.Refutes` reads a status alone too, but only to
  block a requirement, never to accept a claim.) Each of the three accepts that conclusion at
  the level `proven` (`#guard`s
  and an `example` at the end of this file). No check uses them. For a claim built by `derive`
  from claims that name no assumption (as claims read from a manifest), the status alone was a
  safe reading, since an assumption lowered it; for `deriveUnder` it is not. The readings that
  are guarantees are `check`, `checkAllowing` and their inventory forms, which read what the
  claim carries. The derivations (`combineStatus`, `derive`, `deriveAbout`, `deriveFrom`,
  `deriveFromAbout`, `deriveFromById`) and `Claim.support` read the status of a premise too,
  and keep what it carries in the assumptions of their result: `derive` applied to a conclusion
  of `deriveUnder` does not flatten it, and keeps `proven` or `tested` with the names
  (`#guard`s at the end of this file). `Claim.flatStatus` is the reading as a single status
  that is never above the reading without conditions: it is at most the status that `derive`
  gives (`flatStatus_deriveUnder_le`), and at most `assumed` for a claim that carries a name
  (`Claim.flatStatus_le_assumed`). A record written with the flat status and no assumptions
  is another record than the conclusion: "`tested`, under `h`" flattens to `unknown`, and a
  plain requirement for `unknown` is met by the flattened record while the plain `check`
  refuses the conclusion itself, which carries `h` (a `#guard` at the end of this file);
* only a premise with the id of the conclusion is refused. `deriveUnder` sees a premise with
  the id of its conclusion, and `deriveFromUnder` sees that id among the ids named. A premise
  with another id that names the id of the conclusion among its assumptions is not seen, in
  one step or more: from a `proven` premise `p` that names `x`, the conclusion `x` is `proven`
  under `x`. No check of a list of claims for cycles exists in this
  module: from the assumption `y`, the conclusion `x` is `proven` under `y`, and from that `x`
  the conclusion `y` is `proven` under `y`, which the requirement "`y`, `proven`, allowing `y`"
  accepts (a `#guard` at the end of this file). Either step of such a cycle can be `derive`:
  `derive` of `y` from that `x` is `proven` under `y` too. With `derive` at both steps the two
  conclusions are `assumed`, since `derive` lowers the status by an `assumed` premise. The
  caller has to ensure that the steps have
  an order in which every conclusion is derived only from claims that do not rest on it,
  directly or through other steps: for example that the id of every conclusion is new, the id
  of no claim built before it and no name that such a claim carries. The plain `check` refuses
  every conclusion that carries its own id, because it carries a name; only a requirement that
  itself allows that name accepts it;
* a check does not look up the status of an assumption that it allows. Allowing a name is the
  decision of the requirement, and the check of a requirement on `x` reads the claims with the
  id `x` only. So with a refuted record of `h` in the same list, the conclusion `x` built by
  `deriveUnder` from the `assumed` premise `h` given by hand still meets "`x`, `proven`,
  allowing `h`" (a `#guard` at the end of this file). A caller that wants "allowed and not
  refuted" derives the conclusion with `deriveFromUnder` from the full list, which reads every
  record with the id `h`, whatever it is about, and gives `refuted`
  (`deriveFromUnder_refuted`). A requirement added on `h` itself is narrower: it reads only
  the records with the id `h` and the subject of that requirement, and it has to ask for a
  level above `refuted`, since a requirement for `refuted` is met by a refuted claim;
* generated output has no field for the names: a manifest of evidentc records a claim with a
  status and without assumptions. No generator may therefore emit a claim built with
  `deriveUnder` that carries a name: its status alone would read as a guarantee without
  conditions. What may be written as a single status is `Claim.flatStatus`; otherwise the
  claim is kept and checked with `checkAllowing`. Nothing in this module enforces this;
* a conclusion about a subject or over a range: `deriveUnder` and `deriveFromUnder` state
  neither, and lower to `unknown` a conclusion that rests on such evidence;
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
(`Requirement.not_satisfied_deriveUnder`).

A premise with the id of the conclusion is refused: when a premise has that id,
whatever its subject and its range, the conclusion is at most `unknown`
(`deriveUnder_status_le_unknown_of_self`), and it still carries the names. Only the ids of the
premises are compared. A premise with another id that names the id of the conclusion among its
assumptions is not seen (so `x` under `y`, then `y` from that `x`), and
the caller has to derive in an order without one.

Its status read alone is not a guarantee: the conclusion from one `assumed` premise is `proven`
under the name of that premise. A definition that accepts a claim by its status without
reading `Claim.carried` (`Requirement.SatisfiedLevel`, `Requirement.holdsLevel`,
`Requirement.SatisfiedById`) accepts it at `proven`, and an output with no field for the names
must not record it by its status: the single status to record is `Claim.flatStatus`.

The premises are the claims given. A check of a requirement that allows the name of an
`assumed` premise does not look up the other records of that name: a refuted record of it
elsewhere is read only by `deriveFromUnder` over a list that holds it
(`deriveFromUnder_refuted`), or by a requirement on the assumption itself for a level above
`refuted`, which reads the records with the subject of that requirement only. -/
def deriveUnder (id evidence scope : String) (ps : List Claim) : Claim where
  id := id
  status :=
    if ps.all (fun p => p.subject.isNone && p.domain.isNone && p.id != id) then
      combineStatusUnder ps
    else (combineStatusUnder ps).meet .unknown
  evidence := evidence
  scope := scope
  premises := ps.map Claim.key
  assumptions := combineAssumptions ps

/-- `deriveUnder` from the claims of `cs` named by `premiseIds`, or `none` when some named id
has no claim in `cs` that names no subject (`deriveFromUnder_eq_none_iff`): a missing premise
is refused, not dropped, and a claim about a subject is not a premise by its id alone, as for
`deriveFrom` (`deriveFromUnder_eq_none_iff_deriveFrom`). It is `none` too when `id`, the id of
the conclusion, is among `premiseIds` (`deriveFromUnder_eq_none_of_self`): a premise with the
id of the conclusion is refused. Only the ids are compared; a claim of `cs` with another id
that names `id` among its assumptions is not seen.

The premises are every claim of `cs` whose id is in `premiseIds`, in the order of `cs`,
whatever its subject and its range. Every record of a named id is read, so a refuted record of
a premise is not hidden by another record with its id, about a subject or over a range or not
(`deriveFromUnder_refuted`), and the result does not depend on the order of `cs`
(`deriveFromUnder_perm`). A record with a named id that names a subject or states a range
makes the conclusion at most `unknown` (`deriveFromUnder_status_le_unknown`). This is stricter
than `deriveFrom`, which does not read a claim about a subject.

Only the set of the ids named matters, so their order and a repeated id change nothing
(`deriveFromUnder_congr_ids`). The field `premises` of the conclusion holds the key of each
premise read (`Claim.key`), one for each record. -/
def deriveFromUnder (cs : List Claim) (id evidence scope : String) (premiseIds : List String) :
    Option Claim :=
  if id ∉ premiseIds ∧ ∀ i ∈ premiseIds, ∃ c ∈ cs, c.id = i ∧ c.subject = none then
    some (deriveUnder id evidence scope (cs.filter (·.id ∈ premiseIds)))
  else none

/-- The status of a claim read without its assumptions, as a single status has to be: the status
itself for a claim that carries nothing, and its meet with `assumed` for one that carries an
assumption (`assumed` for `proven`, `unknown` for `tested`). For a conclusion of `deriveUnder`
it is at most the status that `derive` gives (`flatStatus_deriveUnder_le`). A record that holds
this status and no assumption is another record than the claim: a plain requirement for
`unknown` is met by the flattened record of a `tested` claim that carries a name, and not by
that claim itself. -/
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

/-- A conclusion of `deriveUnder` names no subject. -/
theorem deriveUnder_subject (id e s : String) (ps : List Claim) :
    (deriveUnder id e s ps).subject = none := rfl

/-- A conclusion of `deriveUnder` states no range. -/
theorem deriveUnder_domain (id e s : String) (ps : List Claim) :
    (deriveUnder id e s ps).domain = none := rfl

/-- When no premise has the id of the conclusion, the status of a conclusion of `deriveUnder` is
decided by the subjects and the ranges of the premises alone: `combineStatusUnder` when no
premise names a subject or states a range, and its meet with `unknown` otherwise. -/
theorem deriveUnder_status_of_not_self {ps : List Claim} {id : String}
    (hself : ∀ p ∈ ps, p.id ≠ id) (e s : String) :
    (deriveUnder id e s ps).status =
      if ps.all (fun p => p.subject.isNone && p.domain.isNone) then combineStatusUnder ps
      else (combineStatusUnder ps).meet .unknown := by
  have hall : ps.all (fun p => p.subject.isNone && p.domain.isNone && p.id != id) =
      ps.all (fun p => p.subject.isNone && p.domain.isNone) :=
    Bool.eq_iff_iff.2 (by
      simp only [List.all_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq]
      exact ⟨fun h p hp => (h p hp).1, fun h p hp => ⟨h p hp, hself p hp⟩⟩)
  simp only [deriveUnder, hall]

/-- Compatibility: for premises that name no subject and state no range, none of which has the
id of the conclusion, the status of a conclusion of `deriveUnder` is `combineStatusUnder`. The
last hypothesis is needed: from the one `proven` premise `x`, the conclusion `x` is `unknown`
(`deriveUnder_status_le_unknown_of_self`). -/
theorem deriveUnder_status_of_plain {ps : List Claim}
    (h : ∀ p ∈ ps, p.subject = none ∧ p.domain = none) (id e s : String)
    (hself : ∀ p ∈ ps, p.id ≠ id) :
    (deriveUnder id e s ps).status = combineStatusUnder ps := by
  have hall : ps.all (fun p => p.subject.isNone && p.domain.isNone) = true :=
    List.all_eq_true.2 fun p hp => by simp [(h p hp).1, (h p hp).2]
  simp [deriveUnder_status_of_not_self hself, hall]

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
  have hall : ps.all (fun p => p.subject.isNone && p.domain.isNone && p.id != id) = false :=
    List.all_eq_false.2 ⟨p, hp, by cases h : p.subject <;> simp_all⟩
  simp only [deriveUnder, hall, Bool.false_eq_true, ↓reduceIte]
  exact Status.meet_le_right _ _

/-- Security: evidence over a range is not reused implicitly under named assumptions. A
conclusion of `deriveUnder`, which states no range, is at most `unknown` when one of its
premises states a range. -/
theorem deriveUnder_status_le_unknown_of_domain {ps : List Claim} {p : Claim} (hp : p ∈ ps)
    (hd : p.domain ≠ none) (id e s : String) :
    (deriveUnder id e s ps).status ≤ .unknown := by
  have hall : ps.all (fun p => p.subject.isNone && p.domain.isNone && p.id != id) = false :=
    List.all_eq_false.2 ⟨p, hp, by cases h : p.domain <;> simp_all⟩
  simp only [deriveUnder, hall, Bool.false_eq_true, ↓reduceIte]
  exact Status.meet_le_right _ _

/-- Security, a premise with the id of the conclusion is refused: a conclusion of `deriveUnder`
is at most
`unknown` when one of its premises has its id, whatever the subject and the range of that
premise, and `refuted` when a premise is refuted (`deriveUnder_status_le`). The names are still
carried (`mem_deriveUnder_carried`). So the conclusion `x` from the `assumed` premise `x` is
not "`proven`, under `x`", and a requirement that allows the name `x` is not met by it above
`unknown`. Only a premise with the id of the conclusion is seen: a premise with another id that
names the id of the conclusion among its assumptions is not, see the section documentation. -/
theorem deriveUnder_status_le_unknown_of_self {ps : List Claim} {p : Claim} {id : String}
    (hp : p ∈ ps) (hid : p.id = id) (e s : String) :
    (deriveUnder id e s ps).status ≤ .unknown := by
  have hall : ps.all (fun p => p.subject.isNone && p.domain.isNone && p.id != id) = false :=
    List.all_eq_false.2 ⟨p, hp, by simp [hid]⟩
  simp only [deriveUnder, hall, Bool.false_eq_true, ↓reduceIte]
  exact Status.meet_le_right _ _

/-- The level of a conclusion of `deriveUnder`, premise by premise: with at least one premise,
none of which has the id of the conclusion, it reaches `lvl` exactly when every premise is
`assumed` or reaches `lvl`, and every premise names no subject and states no range unless `lvl`
is at most `unknown`. With a premise that has the id of the conclusion the right side can hold
for `proven` while the conclusion is `unknown` (`deriveUnder_status_le_unknown_of_self`; the
one `assumed` premise `x` of the conclusion `x`). -/
theorem le_deriveUnder_status_iff {id e s : String} {ps : List Claim} {lvl : Status}
    (hne : ps ≠ []) (hself : ∀ p ∈ ps, p.id ≠ id) :
    lvl ≤ (deriveUnder id e s ps).status ↔
      (∀ p ∈ ps, p.status = .assumed ∨ lvl ≤ p.status) ∧
        ((∀ p ∈ ps, p.subject = none ∧ p.domain = none) ∨ lvl ≤ .unknown) := by
  by_cases hpl : ∀ p ∈ ps, p.subject = none ∧ p.domain = none
  · rw [deriveUnder_status_of_plain hpl id e s hself, le_combineStatusUnder_iff hne]
    exact ⟨fun h => ⟨h, .inl hpl⟩, fun h => h.1⟩
  · have hall : ps.all (fun p => p.subject.isNone && p.domain.isNone) = false := by
      rw [Bool.eq_false_iff]
      intro h
      exact hpl fun p hp => by
        have := List.all_eq_true.1 h p hp
        simpa [Option.isNone_iff_eq_none] using this
    simp only [deriveUnder_status_of_not_self hself, hall, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro h
      exact ⟨(le_combineStatusUnder_iff hne).1 (Status.le_trans h (Status.meet_le_left _ _)),
        .inr (Status.le_trans h (Status.meet_le_right _ _))⟩
    · intro h
      exact Status.le_meet ((le_combineStatusUnder_iff hne).2 h.1) (h.2.resolve_left hpl)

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
exactly what its premises carry, the id of each `assumed` premise included, whatever the
subjects and the ranges of the premises. -/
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
  -- With and without its assumptions, in the three cases of the two definitions: no lowering,
  -- a lowering of `deriveUnder` alone (a premise with the id of the conclusion), and both.
  have key : (deriveUnder id e s ps).status.meet .assumed ≤ (derive id e s ps).status ∧
      ((∀ p ∈ ps, p.status ≠ .assumed) →
        (deriveUnder id e s ps).status ≤ (derive id e s ps).status) := by
    by_cases h1 : ps.all (fun p => p.subject.isNone && p.domain.isNone && p.id != id) = true
    · have h2 : ps.all (fun p => p.subject.isNone && p.domain.isNone) = true :=
        List.all_eq_true.2 fun p hp => by
          have := List.all_eq_true.1 h1 p hp
          simp only [Bool.and_eq_true] at this ⊢
          exact this.1
      simp only [deriveUnder, derive, h1, h2, ↓reduceIte]
      exact ⟨meet_assumed_le_combineStatus ps, fun hno => by
        rw [combineStatus_eq_of_no_assumed hno]
        exact Status.le_refl _⟩
    · by_cases h2 : ps.all (fun p => p.subject.isNone && p.domain.isNone) = true
      · simp only [deriveUnder, derive, h1, h2, ↓reduceIte]
        exact ⟨Status.le_trans (hlow _ _ (meet_assumed_le_combineStatus ps))
          (Status.meet_le_left _ _), fun hno => by
            rw [combineStatus_eq_of_no_assumed hno]
            exact Status.meet_le_left _ _⟩
      · simp only [deriveUnder, derive, h1, h2]
        exact ⟨hlow _ _ (meet_assumed_le_combineStatus ps), fun hno => by
          rw [combineStatus_eq_of_no_assumed hno]
          exact Status.le_refl _⟩
  by_cases hc : (deriveUnder id e s ps).carried = []
  · rw [Claim.flatStatus_of_carried_eq_nil hc]
    exact key.2 fun p hp ha => by
      have hm : p.id ∈ (deriveUnder id e s ps).carried :=
        mem_deriveUnder_carried.2 ⟨p, hp, by simp [Claim.carried, ha]⟩
      rw [hc] at hm
      cases hm
  · rw [Claim.flatStatus_of_carried_ne_nil hc]
    exact key.1

/-- `derive` is the flat view of `deriveUnder`: when every premise that names an assumption is
`assumed` (as for premises read from a manifest, which name none) and no premise has the id of
the conclusion, the flat status of the conclusion of `deriveUnder` is the status that `derive`
gives. Without the first hypothesis it is at most that status (`flatStatus_deriveUnder_le`),
and no function of the conclusion gives it (`not_exists_flat_of_deriveUnder`). Without the
second it is at most that status too: from the one `proven` premise `x`, the conclusion `x` of
`deriveUnder` is `unknown` (`deriveUnder_status_le_unknown_of_self`) and that of `derive` is
`proven`. -/
theorem flatStatus_deriveUnder {ps : List Claim} (id e s : String)
    (hwf : ∀ p ∈ ps, p.status ≠ .assumed → p.assumptions = [])
    (hself : ∀ p ∈ ps, p.id ≠ id) :
    (deriveUnder id e s ps).flatStatus = (derive id e s ps).status := by
  have hcomm : ∀ a : Status, (a.meet .unknown).meet .assumed = (a.meet .assumed).meet .unknown := by
    intro a
    cases a <;> rfl
  by_cases hc : (deriveUnder id e s ps).carried = []
  · exact Status.le_antisymm (flatStatus_deriveUnder_le id e s ps) (by
      rw [Claim.flatStatus_of_carried_eq_nil hc]
      have hle := combineStatus_le_combineStatusUnder ps
      simp only [deriveUnder_status_of_not_self hself, derive]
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
    simp only [deriveUnder_status_of_not_self hself, derive, combineStatus_eq_of_assumed hp hpa]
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

/-- Every supporting claim of a requirement that asks for no range is over the range of a
conclusion of `deriveUnder`: both state none. So such a conclusion is compared with every
supporting claim, and no record over another range can serve in its place. -/
theorem Requirement.sameRange_deriveUnder {r : Requirement} {d : Claim} (id e s : String)
    (ps : List Claim) (hdom : r.domain = none) (hd : r.Supports d) :
    (deriveUnder id e s ps).sameRange d = true := by
  cases hdd : d.domain with
  | none => simp [Claim.sameRange, deriveUnder, hdd]
  | some E =>
    have := hd.2
    simp [covers, hdom, hdd] at this

/-- A conclusion of `deriveUnder` supports no requirement that names a subject or asks for a
range: it names no subject and states no range. Whatever its status and whatever it carries, it
is not the claim that serves such a requirement. -/
theorem Requirement.not_supports_deriveUnder {r : Requirement} {id e s : String}
    {ps : List Claim} (h : r.subject ≠ none ∨ r.domain ≠ none) :
    ¬ r.Supports (deriveUnder id e s ps) := by
  rintro ⟨⟨_, hsb⟩, hcov⟩
  rcases h with h | h
  · exact h hsb.symm
  · cases hd : r.domain with
    | none => exact h hd
    | some D => simp [covers, hd, deriveUnder] at hcov

/-- A conclusion of `deriveUnder`, alone, satisfies no requirement that names a subject or asks
for a range, under any condition `good` on the claims (so under the plain `check` and under
every allowed list). Among other claims such a requirement can be satisfied, by a claim that
supports it; the conclusion is not that claim (`Requirement.not_supports_deriveUnder`). -/
theorem Requirement.not_satisfiedWith_singleton_deriveUnder {good : Claim → Prop}
    {r : Requirement} {id e s : String} {ps : List Claim}
    (h : r.subject ≠ none ∨ r.domain ≠ none) :
    ¬ r.SatisfiedWith good [deriveUnder id e s ps] := by
  rintro ⟨⟨c, hc, hsup, _⟩, _⟩
  rw [List.mem_singleton.1 hc] at hsup
  exact not_supports_deriveUnder h hsup

/-- Security, for every requirement: a conclusion of `deriveUnder` with a premise that carries
an assumption never serves a requirement under the plain condition (the level, and nothing
carried), whatever the id, the subject and the range of the requirement and whatever the other
claims of the list are. It excludes that the conclusion is the claim by which a requirement is
met. It does not exclude that the requirement is met: another claim of the list may serve it,
and that is a guarantee of that claim, by what it carries, not of the conclusion. -/
theorem Requirement.not_serves_deriveUnder_of_carried {cs : List Claim} {r : Requirement}
    {id e s : String} {ps : List Claim} {p : Claim} (hp : p ∈ ps) (hcar : p.carried ≠ []) :
    ¬ r.Serves (fun c => r.required ≤ c.status ∧ c.carried = []) cs (deriveUnder id e s ps) := by
  rintro ⟨_, hg, _⟩
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hcar
  have hm : a ∈ (deriveUnder id e s ps).carried := mem_deriveUnder_carried.2 ⟨p, hp, ha⟩
  rw [hg.2] at hm
  cases hm

/-- Security, for every requirement: a conclusion of `deriveUnder` with a premise that carries
an assumption outside `allowed` never serves a requirement under `allowed`, whatever the id,
the subject and the range of the requirement and whatever the other claims of the list are. As
for `Requirement.not_serves_deriveUnder_of_carried`, it excludes that the conclusion is the
claim by which a requirement is met, and not that another claim of the list serves it. -/
theorem Requirement.not_serves_deriveUnder_of_not_allowed {allowed : List String}
    {cs : List Claim} {r : Requirement} {id e s : String} {ps : List Claim} {p : Claim}
    {a : String} (hp : p ∈ ps) (ha : a ∈ p.carried) (hna : a ∉ allowed) :
    ¬ r.Serves (fun c => r.required ≤ c.status ∧ ∀ a ∈ c.carried, a ∈ allowed) cs
      (deriveUnder id e s ps) := by
  rintro ⟨_, hg, _⟩
  exact hna (hg.2 a (mem_deriveUnder_carried.2 ⟨p, hp, ha⟩))

/-- Security, no unconditional guarantee: when a premise is `assumed` or names an assumption,
the conclusion of `deriveUnder` fails every requirement on its id that names no subject and
asks for no range under the plain `check`, whatever its status, whatever the level required and
whatever the other claims say. The two hypotheses on the requirement say that it reads the
conclusion as a supporting claim. For a requirement that names a subject or asks for a range
the statement is another one: the conclusion does not support it
(`Requirement.not_supports_deriveUnder`) and, for every requirement, does not serve it
(`Requirement.not_serves_deriveUnder_of_carried`), while other claims can satisfy it (`#guard`s
at the end of this file). -/
theorem Requirement.not_satisfied_deriveUnder {cs : List Claim} {r : Requirement}
    {id e s : String} {ps : List Claim} {p : Claim} (hc : deriveUnder id e s ps ∈ cs)
    (hid : id = r.claim) (hsb : r.subject = none) (hdom : r.domain = none) (hp : p ∈ ps)
    (hcar : p.carried ≠ []) : ¬ r.Satisfied cs :=
  not_satisfied_of_carried hc ⟨hid, hsb.symm⟩ (fun h => by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hcar
    have hm : a ∈ (deriveUnder id e s ps).carried := mem_deriveUnder_carried.2 ⟨p, hp, ha⟩
    rw [h] at hm
    cases hm) fun _ _ hd => sameRange_deriveUnder id e s ps hdom hd

/-- Security, no acceptance outside the allowed list: when a premise carries an assumption that
is not in `allowed`, the conclusion of `deriveUnder` fails every requirement on its id that
names no subject and asks for no range under `allowed`, whatever its status, the level required
and the other claims. For the other requirements see `Requirement.not_supports_deriveUnder` and
`Requirement.not_serves_deriveUnder_of_not_allowed`. -/
theorem Requirement.not_satisfiedAllowing_deriveUnder {allowed : List String} {cs : List Claim}
    {r : Requirement} {id e s : String} {ps : List Claim} {p : Claim} {a : String}
    (hc : deriveUnder id e s ps ∈ cs) (hid : id = r.claim) (hsb : r.subject = none)
    (hdom : r.domain = none) (hp : p ∈ ps) (ha : a ∈ p.carried)
    (hna : a ∉ allowed) : ¬ r.SatisfiedAllowing allowed cs :=
  not_satisfiedAllowing_of_not_allowed hc ⟨hid, hsb.symm⟩
    (mem_deriveUnder_carried.2 ⟨p, hp, ha⟩) hna
    fun _ _ hd => sameRange_deriveUnder id e s ps hdom hd

/-- Premise by premise: the conclusion of `deriveUnder` from at least one premise, none of which
has its id, alone, meets
"level `lvl`, allowing `allowed`" (with no subject and no range) exactly when every premise is
`assumed` or reaches `lvl`, every premise names no subject and states no range unless `lvl` is
at most `unknown`, and every assumption that a premise carries is in `allowed`. It holds for
every level: for `lvl = assumed`, a premise that is not `assumed` reaches it only when it is
`proven`. For premises that name no subject and state no range the second condition holds, and
the two others are the whole statement. Without a premise the conclusion is `unknown` and the
right side holds for every level (a `#guard` at the end of this file). With a premise that has
the id of the conclusion the right side can hold while the conclusion is `unknown`: the
conclusion `x` from the one `assumed` premise `x` does not meet "`proven`, allowing `x`"
(`deriveUnder_status_le_unknown_of_self`, and a `#guard`). -/
theorem Requirement.satisfiedAllowing_deriveUnder_iff {allowed : List String} {id e s : String}
    {ps : List Claim} {lvl : Status} (hne : ps ≠ []) (hself : ∀ p ∈ ps, p.id ≠ id) :
    (Requirement.mk id lvl none none).SatisfiedAllowing allowed [deriveUnder id e s ps] ↔
      (∀ p ∈ ps, p.status = .assumed ∨ lvl ≤ p.status) ∧
        ((∀ p ∈ ps, p.subject = none ∧ p.domain = none) ∨ lvl ≤ .unknown) ∧
          ∀ p ∈ ps, ∀ a ∈ p.carried, a ∈ allowed := by
  have hsup : (Requirement.mk id lvl none none).Supports (deriveUnder id e s ps) :=
    supports_deriveUnder rfl rfl rfl
  rw [satisfiedAllowing_iff]
  constructor
  · rintro ⟨⟨c, hc, _, hgood, _⟩, _, _⟩
    rw [List.mem_singleton.1 hc] at hgood
    obtain ⟨hl, hpl⟩ := (le_deriveUnder_status_iff hne hself).1 hgood.1
    exact ⟨hl, hpl, fun p hp a hap => hgood.2 a (mem_deriveUnder_carried.2 ⟨p, hp, hap⟩)⟩
  · rintro ⟨hl, hpl, ha⟩
    have hlvl : lvl ≤ (deriveUnder id e s ps).status :=
      (le_deriveUnder_status_iff hne hself).2 ⟨hl, hpl⟩
    have hgood : lvl ≤ (deriveUnder id e s ps).status ∧
        ∀ a ∈ (deriveUnder id e s ps).carried, a ∈ allowed :=
      ⟨hlvl, fun a hac => by
        obtain ⟨p, hp, hap⟩ := mem_deriveUnder_carried.1 hac
        exact ha p hp a hap⟩
    refine ⟨⟨_, List.mem_singleton.2 rfl, hsup, hgood, fun d hd _ _ => ?_⟩,
      fun c hc href => ?_, rfl, fun c hc _ => ?_⟩
    · rw [List.mem_singleton.1 hd]
      exact hgood
    · rw [List.mem_singleton.1 hc] at href
      have hle : lvl ≤ .refuted := by
        rw [← href.2.1]
        exact hlvl
      exact Status.le_antisymm hle (Status.refuted_le _)
    · rw [List.mem_singleton.1 hc]
      rfl

/-- Allowing a name does not raise the level: when a conclusion of `deriveUnder` is among claims
that satisfy a requirement on its id that names no subject and asks for no range, under any
allowed list, every premise that is not `assumed` reaches the level required. The hypotheses on
the requirement are needed as in `Requirement.not_satisfied_deriveUnder`. -/
theorem Requirement.SatisfiedAllowing.le_premise_of_deriveUnder {allowed : List String}
    {cs : List Claim} {r : Requirement} {id e s : String} {ps : List Claim} {p : Claim}
    (h : r.SatisfiedAllowing allowed cs) (hc : deriveUnder id e s ps ∈ cs) (hid : id = r.claim)
    (hsb : r.subject = none) (hdom : r.domain = none)
    (hp : p ∈ ps) (hna : p.status ≠ .assumed) : r.required ≤ p.status := by
  obtain ⟨⟨_, _, hsup, _, hall⟩, _, _⟩ := h
  have hle : r.required ≤ (deriveUnder id e s ps).status :=
    (hall _ hc ⟨hid, hsb.symm⟩ (sameRange_deriveUnder id e s ps hdom hsup)).1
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
    obtain ⟨x, hx, _, _, _, hxle, _⟩ :=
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
  obtain ⟨x, hx, _, _, _, _, hsub⟩ := hs.exists_of_mem_right hx'
  exact mem_combineAssumptions.2 ⟨x, hx, hsub a hax'⟩

/-- Monotonicity of `deriveUnder`: from strengthened premises it gives a strengthened
conclusion, so by `checkAllowing_mono` and `check_mono` no check turns from "met" to "unmet". -/
theorem deriveUnder_strengthened {ps ps' : List Claim} (hs : Strengthened ps ps')
    (id e s e' s' : String) :
    Strengthened [deriveUnder id e s ps] [deriveUnder id e' s' ps'] := by
  have hmeet : ∀ a b : Status, a ≤ b → a.meet .unknown ≤ b.meet .unknown := by
    intro a b
    cases a <;> cases b <;> decide
  have hall : ps.all (fun p => p.subject.isNone && p.domain.isNone && p.id != id) =
      ps'.all (fun p => p.subject.isNone && p.domain.isNone && p.id != id) := by
    induction hs with
    | nil => rfl
    | cons hid hsb hdom _ _ _ ih => simp only [List.all_cons, hid, hsb, hdom, ih]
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

/-- `deriveFromUnder` gives a conclusion exactly when the id of the conclusion is not among the
ids named and every named id has a claim in `cs` that names no subject, and the conclusion is
then `deriveUnder` of every claim of `cs` with a named id, in the order of `cs`. -/
theorem deriveFromUnder_eq_some_iff {cs : List Claim} {id e s : String} {premiseIds : List String}
    {d : Claim} :
    deriveFromUnder cs id e s premiseIds = some d ↔
      id ∉ premiseIds ∧ (∀ i ∈ premiseIds, ∃ c ∈ cs, c.id = i ∧ c.subject = none) ∧
        d = deriveUnder id e s (cs.filter (·.id ∈ premiseIds)) := by
  unfold deriveFromUnder
  split
  · rename_i h
    exact ⟨fun hd => ⟨h.1, h.2, (Option.some.inj hd).symm⟩, fun hd => congrArg some hd.2.2.symm⟩
  · rename_i h
    exact ⟨fun hd => (nomatch hd), fun hd => absurd ⟨hd.1, hd.2.1⟩ h⟩

/-- A conclusion of `deriveFromUnder` is `deriveUnder` of premises that are exactly the claims
of `cs` with a named id: every record of each named id, whatever its subject and its range, and
nothing else. -/
theorem deriveFromUnder_eq_some {cs : List Claim} {id e s : String} {premiseIds : List String}
    {d : Claim} (h : deriveFromUnder cs id e s premiseIds = some d) :
    ∃ ps, d = deriveUnder id e s ps ∧ ∀ p, p ∈ ps ↔ p ∈ cs ∧ p.id ∈ premiseIds :=
  ⟨_, (deriveFromUnder_eq_some_iff.1 h).2.2, fun p => by simp [List.mem_filter]⟩

/-- A claim is not derived from itself, a missing premise is refused, and a claim about a
subject is not a premise by its id alone: `deriveFromUnder` gives `none` exactly when the id of
the conclusion is among the ids named or some named id has no claim in `cs` that names no
subject. -/
theorem deriveFromUnder_eq_none_iff {cs : List Claim} {id e s : String}
    {premiseIds : List String} :
    deriveFromUnder cs id e s premiseIds = none ↔
      id ∈ premiseIds ∨ ∃ i ∈ premiseIds, ∀ c ∈ cs, c.id = i → c.subject ≠ none := by
  unfold deriveFromUnder
  split
  · rename_i h
    refine ⟨fun hd => (nomatch hd), ?_⟩
    rintro (hs | ⟨i, hi, hno⟩)
    · exact absurd hs h.1
    · obtain ⟨c, hc, hid, hsb⟩ := h.2 i hi
      exact absurd hsb (hno c hc hid)
  · rename_i h
    refine ⟨fun _ => ?_, fun _ => rfl⟩
    exact Classical.byContradiction fun hne => h ⟨fun hs => hne (.inl hs), fun i hi =>
      Classical.byContradiction fun hno =>
        hne (.inr ⟨i, hi, fun c hc hid hsb => hno ⟨c, hc, hid, hsb⟩⟩)⟩

/-- Security, a premise with the id of the conclusion is refused: `deriveFromUnder` gives no
conclusion when the
id of the conclusion is among the ids of the premises named, whatever the claims are. Only
the ids are compared: a claim with another id that names the id of the conclusion among its
assumptions is not seen, see the section documentation. -/
theorem deriveFromUnder_eq_none_of_self {cs : List Claim} {id e s : String}
    {premiseIds : List String} (h : id ∈ premiseIds) :
    deriveFromUnder cs id e s premiseIds = none :=
  deriveFromUnder_eq_none_iff.2 (.inl h)

/-- When the id of the conclusion is not among the ids named, `deriveFromUnder` refuses exactly
the premise ids that `deriveFrom` refuses: it gives `none` exactly when `deriveFrom` does. The
hypothesis is needed: `deriveFrom` gives the conclusion `x` from the premise `x`, and
`deriveFromUnder` gives none (`deriveFromUnder_eq_none_of_self`). -/
theorem deriveFromUnder_eq_none_iff_deriveFrom {cs : List Claim} {id e s : String}
    {premiseIds : List String} (hself : id ∉ premiseIds) :
    deriveFromUnder cs id e s premiseIds = none ↔ deriveFrom cs id e s premiseIds = none := by
  rw [deriveFromUnder_eq_none_iff, or_iff_right hself]
  unfold deriveFrom deriveFromAbout
  by_cases h : ((premiseIds.map fun i => (i, (none : Option String))).all fun k =>
      !(recordsWith cs k).isEmpty) = true
  · rw [ifPos h]
    refine ⟨fun ⟨i, hi, hno⟩ => ?_, fun hd => (nomatch hd)⟩
    have := List.all_eq_true.1 h (i, none) (List.mem_map.2 ⟨i, hi, rfl⟩)
    simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem] at this
    obtain ⟨c, hc⟩ := this
    obtain ⟨hc, hk⟩ := List.mem_filter.1 hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    exact absurd hk.2 (hno c hc hk.1)
  · rw [ifNeg h]
    refine ⟨fun _ => rfl, fun _ => ?_⟩
    exact Classical.byContradiction fun hne => h (List.all_eq_true.2 fun k hk => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hk
      have hex : ∃ c ∈ cs, c.id = i ∧ c.subject = none :=
        Classical.byContradiction fun hno =>
          hne ⟨i, hi, fun c hc hid hsb => hno ⟨c, hc, hid, hsb⟩⟩
      obtain ⟨c, hc, hid, hsb⟩ := hex
      simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem]
      exact ⟨c, List.mem_filter.2 ⟨hc, by simp [hid, hsb]⟩⟩)

/-- Security: a refuted claim of `cs` with a named id makes the conclusion of `deriveFromUnder`
refuted, wherever it stands in `cs`, whatever its subject and its range, and whatever the other
claims with that id say. -/
theorem deriveFromUnder_refuted {cs : List Claim} {id e s : String} {premiseIds : List String}
    {d c : Claim} (h : deriveFromUnder cs id e s premiseIds = some d) (hc : c ∈ cs)
    (hid : c.id ∈ premiseIds) (hr : c.status = .refuted) : d.status = .refuted := by
  obtain ⟨_, _, rfl⟩ := deriveFromUnder_eq_some_iff.1 h
  have hle := deriveUnder_status_le id e s (cs.filter (·.id ∈ premiseIds))
  rw [combineStatusUnder_refuted (List.mem_filter.2 ⟨hc, by simpa using hid⟩) hr] at hle
  exact Status.le_antisymm hle (Status.refuted_le _)

/-- The level of a conclusion of `deriveFromUnder`: it is never stronger than a claim of `cs`
with a named id that is not `assumed`. -/
theorem deriveFromUnder_status_le {cs : List Claim} {id e s : String}
    {premiseIds : List String} {d c : Claim} (h : deriveFromUnder cs id e s premiseIds = some d)
    (hc : c ∈ cs) (hid : c.id ∈ premiseIds) (hna : c.status ≠ .assumed) :
    d.status ≤ c.status := by
  obtain ⟨_, _, rfl⟩ := deriveFromUnder_eq_some_iff.1 h
  exact Status.le_trans (deriveUnder_status_le ..)
    (combineStatusUnder_le (List.mem_filter.2 ⟨hc, by simpa using hid⟩) hna)

/-- Security: evidence about a subject or over a range is not reused by its id. A claim of `cs`
with a named id that names a subject or states a range makes the conclusion of
`deriveFromUnder` at most `unknown`, whatever the other claims with that id say. -/
theorem deriveFromUnder_status_le_unknown {cs : List Claim} {id e s : String}
    {premiseIds : List String} {d c : Claim} (h : deriveFromUnder cs id e s premiseIds = some d)
    (hc : c ∈ cs) (hid : c.id ∈ premiseIds) (hsd : c.subject ≠ none ∨ c.domain ≠ none) :
    d.status ≤ .unknown := by
  obtain ⟨_, _, rfl⟩ := deriveFromUnder_eq_some_iff.1 h
  have hm : c ∈ cs.filter (·.id ∈ premiseIds) := List.mem_filter.2 ⟨hc, by simpa using hid⟩
  rcases hsd with hsb | hdm
  · exact deriveUnder_status_le_unknown hm hsb id e s
  · exact deriveUnder_status_le_unknown_of_domain hm hdm id e s

/-- The assumptions are kept, and nothing is added: a conclusion of `deriveFromUnder` carries
exactly what the claims of `cs` with a named id carry, every record of each id included. -/
theorem mem_deriveFromUnder_carried {cs : List Claim} {id e s : String}
    {premiseIds : List String} {d : Claim} {a : String}
    (h : deriveFromUnder cs id e s premiseIds = some d) :
    a ∈ d.carried ↔ ∃ c ∈ cs, c.id ∈ premiseIds ∧ a ∈ c.carried := by
  obtain ⟨_, _, rfl⟩ := deriveFromUnder_eq_some_iff.1 h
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
    rcases deriveFromUnder_eq_none_iff.1 hr with hs | ⟨i, hi, hno⟩
    · exact deriveFromUnder_eq_none_iff.2 (.inl ((h id).2 hs))
    · exact deriveFromUnder_eq_none_iff.2 (.inr ⟨i, (h i).2 hi, hno⟩)
  | some d =>
    obtain ⟨hs, hall, hd⟩ := deriveFromUnder_eq_some_iff.1 hr
    exact deriveFromUnder_eq_some_iff.2
      ⟨fun hm => hs ((h id).1 hm), fun i hi => hall i ((h i).1 hi), by rw [hf]; exact hd⟩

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
  obtain ⟨hs, hall, rfl⟩ := deriveFromUnder_eq_some_iff.1 h
  have hf : (cs'.filter (·.id ∈ premiseIds)).Perm (cs.filter (·.id ∈ premiseIds)) :=
    (hp.filter _).symm
  have hplain :
      (cs'.filter (·.id ∈ premiseIds)).all
          (fun p => p.subject.isNone && p.domain.isNone && p.id != id) =
        (cs.filter (·.id ∈ premiseIds)).all
          (fun p => p.subject.isNone && p.domain.isNone && p.id != id) :=
    Bool.eq_iff_iff.2 (by simp only [List.all_eq_true, hf.mem_iff])
  refine ⟨_, deriveFromUnder_eq_some_iff.2 ⟨hs, fun i hi => ?_, rfl⟩, rfl,
    ?_, rfl, rfl, hf.map _, ?_⟩
  · obtain ⟨c, hc, hid, hsb⟩ := hall i hi
    exact ⟨c, hp.mem_iff.1 hc, hid, hsb⟩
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
/-- The claim `x` over the range `lo ≤ v ≤ hi` that names the assumption `a`. -/
private def testClaimOverNaming (lo hi : Int) (s : Status) (a : String) : Claim :=
  { testClaimOver lo hi s with assumptions := [a] }
/-- The requirement that `x` is proven over the range `lo ≤ v ≤ hi`. -/
private def testRequirementOver (lo hi : Int) : Requirement :=
  ⟨"x", .proven, none, some (testRange lo hi)⟩
/-- Whether the claims `cs` meet the requirement `r`. -/
private def testMet (cs : List Claim) (r : Requirement) : Bool := check cs [r] = .met
/-- The reading that this module does not use: every claim that supports `r` reaches the level
and carries nothing, and no refutation applies. -/
private def testMetEvery (cs : List Claim) (r : Requirement) : Bool :=
  cs.any r.supports &&
    (cs.all fun c => !r.supports c || (r.required.ble c.status && c.carried.isEmpty)) &&
    cs.all fun c => !r.refutes c || r.required == .refuted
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
-- `true`, which no range with a point allows (`Requirement.satisfiedWith_cons_of_disjoint`).
#guard !(testRange 5 3).sub (testRange 0 1) && !(testRange 5 3).disjoint (testRange 0 10)
#guard (testRange 5 3).sub (testRange 4 6) && (testRange 5 3).disjoint (testRange 4 6)
-- "The same range" (`Domain.same`). Recognised: the same constraints in another order, a
-- constraint repeated, and a variable constrained to itself again.
#guard (testRange 0 10).same (testRange 0 10) && !(testRange 0 10).same (testRange 0 20)
#guard (Domain.mk [("v", ⟨0, 10⟩), ("w", ⟨0, 1⟩)]).same ⟨[("w", ⟨0, 1⟩), ("v", ⟨0, 10⟩)]⟩
#guard (Domain.mk [("v", ⟨0, 10⟩), ("v", ⟨0, 10⟩)]).same (testRange 0 10)
#guard (Domain.mk [("v", ⟨0, 10⟩), ("v", ⟨0, 20⟩)]).same (testRange 0 10)
-- Not recognised, although the sets of inputs are equal: an intersection written with two
-- constraints of which neither is the result, and two empty ranges written differently. In
-- each pair a range is not well-formed.
#guard !(Domain.mk [("v", ⟨0, 10⟩), ("v", ⟨5, 20⟩)]).same (testRange 5 10)
#guard !(testRange 5 3).same (testRange 9 8)
-- Well-formed: no variable constrained twice (also when the two constraints are the same), and
-- no empty interval. The range of every input is well-formed, and so is a range of one point.
#guard (testRange 0 10).wellFormed && (Domain.mk []).wellFormed && (testRange 3 3).wellFormed
#guard (Domain.mk [("v", ⟨0, 10⟩), ("w", ⟨0, 1⟩)]).wellFormed
#guard !(Domain.mk [("v", ⟨0, 10⟩), ("v", ⟨5, 20⟩)]).wellFormed
#guard !(Domain.mk [("v", ⟨0, 10⟩), ("v", ⟨0, 10⟩)]).wellFormed
#guard !(Domain.mk [("v", ⟨0, 10⟩), ("w", ⟨0, 1⟩), ("v", ⟨0, 10⟩)]).wellFormed
#guard !(testRange 5 3).wellFormed && !(Domain.mk [("v", ⟨0, 10⟩), ("w", ⟨1, 0⟩)]).wellFormed
-- A claim that states no range and a claim over the unconstrained range are not over the same
-- range.
#guard !(testClaim "x" .proven).sameRange { testClaim "x" .proven with domain := some ⟨[]⟩ }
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
#guard (testRequirementOver 0 10).refusals []
  [testClaimOver 0 5 .proven, testClaimOver 5 10 .proven] = [.noCover]
#guard testMet [testClaimOver 0 5 .proven, testClaimOver 5 10 .proven] (testRequirementOver 1 4)
-- (f) A refutation that only overlaps the asked range is not ignored: the refutation over
-- [4, 30] neither covers [2, 5] nor is inside it, and it fails the requirement over [2, 5], in
-- either order. So does the one over [3, 4], inside the asked range. Over [6, 8] the
-- refutation over [3, 4] is provably elsewhere and does not apply.
#guard !testMet [testClaimOver 0 10 .proven, testClaimOver 4 30 .refuted]
  (testRequirementOver 2 5)
#guard !testMet [testClaimOver 4 30 .refuted, testClaimOver 0 10 .proven]
  (testRequirementOver 2 5)
#guard !testMet [testClaimOver 0 10 .proven, testClaimOver 3 4 .refuted]
  (testRequirementOver 2 5)
#guard !testMet [testClaimOver 3 4 .refuted, testClaimOver 0 10 .proven]
  (testRequirementOver 2 5)
#guard testMet [testClaimOver 0 10 .proven, testClaimOver 3 4 .refuted] (testRequirementOver 6 8)
#guard testMet [testClaimOver 3 4 .refuted, testClaimOver 0 10 .proven] (testRequirementOver 6 8)
-- The reason reported is the refuted claim, although a range serves.
#guard (testRequirementOver 2 5).refusals []
  [testClaimOver 0 10 .proven, testClaimOver 4 30 .refuted] = [.level .refuted]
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
-- (i) A weaker record over another range does not defeat the range that serves: a proof over
-- [0, 10] with a test over [0, 20] meets the requirement for `proven` over [2, 5], in either
-- order, although both cover it. Under the reading "every supporting claim reaches the level"
-- it would not: this is a list on which the two readings differ.
#guard testMet [testClaimOver 0 10 .proven, testClaimOver 0 20 .tested] (testRequirementOver 2 5)
#guard testMet [testClaimOver 0 20 .tested, testClaimOver 0 10 .proven] (testRequirementOver 2 5)
#guard !testMetEvery [testClaimOver 0 10 .proven, testClaimOver 0 20 .tested]
  (testRequirementOver 2 5)
#guard testMet [testClaimOver 0 10 .proven, testClaimOver 3 4 .tested] (testRequirementOver 2 5)
-- Contradictory records over one range are not ignored: a proof and a test over [0, 10] do not
-- meet the requirement for `proven` over [2, 5], in either order, and the reason is the test.
#guard !testMet [testClaimOver 0 10 .proven, testClaimOver 0 10 .tested] (testRequirementOver 2 5)
#guard !testMet [testClaimOver 0 10 .tested, testClaimOver 0 10 .proven] (testRequirementOver 2 5)
#guard (testRequirementOver 2 5).refusals []
  [testClaimOver 0 10 .proven, testClaimOver 0 10 .tested] = [.level .tested]
-- With a second range that serves, the contradiction over the first does not fail the
-- requirement: the proof over [0, 30] stands alone over its range.
#guard testMet [testClaimOver 0 10 .proven, testClaimOver 0 10 .tested, testClaimOver 0 30 .proven]
  (testRequirementOver 2 5)
-- Narrowing the asked range keeps "met" (`Requirement.Satisfied.narrow`): the test over [3, 4]
-- supports the requirement over [3, 4] and does not defeat it, being over another range than
-- the proof. Under the reading "every supporting claim" narrowing would fail here.
#guard testMet [testClaimOver 0 10 .proven, testClaimOver 3 4 .tested] (testRequirementOver 3 4)
#guard !testMetEvery [testClaimOver 0 10 .proven, testClaimOver 3 4 .tested]
  (testRequirementOver 3 4)
-- A range that is not well-formed is refused. The test over `0 ≤ v ≤ 10` with `5 ≤ v ≤ 20` is
-- over the inputs of the proof over [5, 10], and `Domain.same` does not recognise it as over
-- the same range: the first two clauses of `Requirement.SatisfiedWith` hold, the test being
-- read as a record over another range, and the requirement over [6, 7] is unmet, with the
-- reason `illFormedRange`, in either order. Written over [5, 10], the test defeats the proof.
private def testClaimTwice (s : Status) : Claim :=
  { testClaim "x" s with domain := some ⟨[("v", ⟨0, 10⟩), ("v", ⟨5, 20⟩)]⟩ }
#guard [testClaimOver 5 10 .proven, testClaimTwice .tested].any
    ((testRequirementOver 6 7).serves (fun c => Status.proven.ble c.status && c.carried.isEmpty)
      [testClaimOver 5 10 .proven, testClaimTwice .tested]) &&
  [testClaimOver 5 10 .proven, testClaimTwice .tested].all fun c =>
    !(testRequirementOver 6 7).refutes c
#guard !testMet [testClaimOver 5 10 .proven, testClaimTwice .tested] (testRequirementOver 6 7)
#guard !testMet [testClaimTwice .tested, testClaimOver 5 10 .proven] (testRequirementOver 6 7)
#guard (testRequirementOver 6 7).refusals [] [testClaimOver 5 10 .proven, testClaimTwice .tested]
  = [.illFormedRange]
#guard !testMet [testClaimOver 5 10 .proven, testClaimOver 5 10 .tested] (testRequirementOver 6 7)
-- Whatever the claim over such a range says: a second proof written with two constraints on
-- one variable, alone or beside a proof over a well-formed range, meets nothing. A claim about
-- another subject, or with another id, is not read, and its range is not asked.
#guard !testMet [testClaimTwice .proven] (testRequirementOver 6 7)
#guard !testMet [testClaimOver 5 10 .proven, testClaimTwice .proven] (testRequirementOver 6 7)
#guard !checkAllowing [testClaimOver 5 10 .proven, testClaimTwice .proven]
  [{ testRequirementOver 6 7 with allowed := ["h"] }] = []
#guard !(testRequirementOver 6 7).holdsLevel [testClaimOver 5 10 .proven, testClaimTwice .proven]
#guard testMet [testClaimOver 5 10 .proven, { testClaimTwice .tested with subject := some "m" }]
  (testRequirementOver 6 7)
#guard testMet [testClaimOver 5 10 .proven, { testClaimTwice .tested with id := "y" }]
  (testRequirementOver 6 7)
-- A requirement over a range that is not well-formed is unmet, under each of the three
-- readings. Over the empty range `5 ≤ v ≤ 3` the test `Domain.disjoint` places the refutation
-- over [0, 2] elsewhere, and `Domain.sub` places the range inside [0, 10]: the first two
-- clauses hold, and the requirement is unmet with the reason `illFormedRange`.
#guard (testRange 5 3).sub (testRange 0 10) && (testRange 5 3).disjoint (testRange 0 2)
#guard !testMet [testClaimOver 0 10 .proven, testClaimOver 0 2 .refuted] (testRequirementOver 5 3)
#guard (testRequirementOver 5 3).refusals []
  [testClaimOver 0 10 .proven, testClaimOver 0 2 .refuted] = [.illFormedRange]
#guard !testMet [testClaimOver 0 10 .proven] (testRequirementOver 5 3)
#guard !(testRequirementOver 5 3).holdsLevel [testClaimOver 0 10 .proven]
#guard !(testRequirementOver 5 3).holdsAllowing ["h"] [testClaimOver 0 10 .proven]
#guard !testMet [testClaimOver 0 10 .proven]
  ⟨"x", .proven, none, some ⟨[("v", ⟨2, 5⟩), ("v", ⟨2, 5⟩)]⟩⟩
-- The other reasons are still reported beside `illFormedRange`.
#guard (testRequirementOver 5 3).refusals [] [testClaimOver 0 10 .tested] =
  [.illFormedRange, .level .tested]
-- Two equal well-formed ranges written with their variables in another order are the same
-- range, and the weaker record over one defeats the stronger over the other, in either order.
private def testClaimVW (s : Status) : Claim :=
  { testClaim "x" s with domain := some ⟨[("v", ⟨0, 10⟩), ("w", ⟨0, 1⟩)]⟩ }
private def testClaimWV (s : Status) : Claim :=
  { testClaim "x" s with domain := some ⟨[("w", ⟨0, 1⟩), ("v", ⟨0, 10⟩)]⟩ }
private def testRequirementVW : Requirement :=
  ⟨"x", .proven, none, some ⟨[("v", ⟨2, 5⟩), ("w", ⟨0, 0⟩)]⟩⟩
#guard (testClaimVW .proven).sameRange (testClaimWV .tested)
#guard testMet [testClaimVW .proven, testClaimWV .proven] testRequirementVW
#guard !testMet [testClaimVW .proven, testClaimWV .tested] testRequirementVW
#guard !testMet [testClaimWV .tested, testClaimVW .proven] testRequirementVW
#guard testRequirementVW.refusals [] [testClaimVW .proven, testClaimWV .tested] = [.level .tested]
-- Allowed assumptions and ranges. A name that is not allowed defeats the range that it is
-- over: the proof over [0, 10] that names `g` fails "`proven` over [2, 5], allowing `h`", alone
-- and beside a proof over [0, 10] that names `h`. Over another range, [0, 20], it does not
-- defeat the proof over [0, 10] that names `h`.
#guard checkAllowing [testClaimOverNaming 0 10 .proven "h"]
  [{ testRequirementOver 2 5 with allowed := ["h"] }] = []
#guard checkAllowing [testClaimOverNaming 0 10 .proven "h", testClaimOverNaming 0 10 .proven "g"]
  [{ testRequirementOver 2 5 with allowed := ["h"] }] ≠ []
#guard checkAllowing [testClaimOverNaming 0 10 .proven "h", testClaimOverNaming 0 20 .proven "g"]
  [{ testRequirementOver 2 5 with allowed := ["h"] }] = []
-- The same for the plain check, which allows nothing: a proof over [0, 20] that names `h` does
-- not defeat the proof over [0, 10], and over [0, 10] it does.
#guard testMet [testClaimOver 0 10 .proven, testClaimOverNaming 0 20 .proven "h"]
  (testRequirementOver 2 5)
#guard !testMet [testClaimOver 0 10 .proven, testClaimOverNaming 0 10 .proven "h"]
  (testRequirementOver 2 5)
-- A claim strengthened in status with its range changed is not `Strengthened`: the proof over
-- [0, 10] meets the requirement over [2, 5], and a proof with no range, or over [3, 4], does not.
#guard !testMet [testClaim "x" .proven] (testRequirementOver 2 5) &&
  !testMet [testClaimOver 3 4 .proven] (testRequirementOver 2 5)
-- `StrengthenedPlain` asks that no claim becomes refuted: the test over [0, 20] that names `h`
-- carries an assumption, and the proof over [0, 10] meets the requirement beside it; made
-- `refuted`, it is a refutation that applies.
#guard testMet [testClaimOver 0 10 .proven, testClaimOverNaming 0 20 .tested "h"]
  (testRequirementOver 2 5)
#guard !testMet [testClaimOver 0 10 .proven, testClaimOverNaming 0 20 .refuted "h"]
  (testRequirementOver 2 5)
-- Adding a claim can turn "met" into "unmet" in two ways, a refutation that applies and a
-- weaker record over the range that serves (both above); a record over another range cannot.
-- Removing a claim can turn "unmet" into "met": the refutation, or the weaker record.
#guard testMet [testClaimOver 0 10 .proven] (testRequirementOver 2 5)
-- The range is independent of the subject: a claim about another subject over the asked
-- range does not support, and its refutation does not apply.
#guard !testMet [{ testClaimOver 0 10 .proven with subject := some "model" }]
  (testRequirementOver 2 5)
#guard testMet
  [testClaimOver 0 10 .proven, { testClaimOver 3 4 .refuted with subject := some "model" }]
  (testRequirementOver 2 5)
-- The inventory counts every record with the id and the subject, whatever its range: with the
-- two records issued, removing the refutation over [3, 4] is detected, and so is removing the
-- weaker record over the range that serves.
#guard checkComplete (testClaimInventory 2) [testClaimOver 0 10 .proven, testClaimOver 3 4 .refuted]
  [testRequirementOver 2 5] = .unmet [testRequirementOver 2 5]
#guard checkComplete (testClaimInventory 2) [testClaimOver 0 10 .proven]
  [testRequirementOver 2 5] = .unmet [testRequirementOver 2 5]
#guard checkComplete (testClaimInventory 2) [testClaimOver 0 10 .proven, testClaimOver 0 10 .tested]
  [testRequirementOver 2 5] = .unmet [testRequirementOver 2 5]
#guard checkComplete (testClaimInventory 2) [testClaimOver 0 10 .proven, testClaimOver 3 4 .refuted]
  [testRequirementOver 6 8] = .met

/-- Whether `cs` meets `r` against the content inventory of the issued claims `issued`, with the
whole record as the key. -/
private def testMetContent (issued cs : List Claim) (r : Requirement) : Bool :=
  checkContent id (ContentInventory.ofClaims id issued) cs [r] = .met
/-- Whether `cs` meets `r` against the count of the issued claims `issued`. -/
private def testMetCount (issued cs : List Claim) (r : Requirement) : Bool :=
  checkComplete (ContentInventory.ofClaims id issued).count cs [r] = .met
/-- The issued records of `x`: a refutation and a proof. -/
private def testIssued : List Claim := [testClaim "x" .refuted, testClaim "x" .proven]
/-- The refutation replaced by a copy of the proof. -/
private def testReplaced : List Claim := [testClaim "x" .proven, testClaim "x" .proven]

-- Completeness against a content inventory. The count of the issued records does not see the
-- refutation replaced by a copy of the proof; their contents do.
#guard testMetCount testIssued testReplaced testRequirement
#guard !testMetContent testIssued testReplaced testRequirement
-- The issued records, in any order, fail the requirement for `proven` and meet the one for
-- `refuted`; a record of an id that no requirement reads is checked against no inventory, as
-- under `checkComplete`.
#guard !testMetContent testIssued testIssued.reverse testRequirement
#guard testMetContent testIssued testIssued.reverse ⟨"x", .refuted, none, none⟩
#guard testMetContent [testClaim "x" .proven] [testClaim "y" .refuted, testClaim "x" .proven]
  testRequirement
-- A copy does not stand for a missing record: of two issued proofs with different evidence,
-- one given twice keeps the count and changes the multiset of contents.
#guard testMetCount [{ testClaim "x" .proven with evidence := "a" }, testClaim "x" .proven]
  [testClaim "x" .proven, testClaim "x" .proven] testRequirement
#guard !testMetContent [{ testClaim "x" .proven with evidence := "a" }, testClaim "x" .proven]
  [testClaim "x" .proven, testClaim "x" .proven] testRequirement
-- A range rewritten: the refutation over [3, 4] moved to [6, 8], provably elsewhere than the
-- asked [2, 5]. The count keeps it; the contents do not.
#guard testMetCount [testClaimOver 0 10 .proven, testClaimOver 3 4 .refuted]
  [testClaimOver 0 10 .proven, testClaimOver 6 8 .refuted] (testRequirementOver 2 5)
#guard !testMetContent [testClaimOver 0 10 .proven, testClaimOver 3 4 .refuted]
  [testClaimOver 0 10 .proven, testClaimOver 6 8 .refuted] (testRequirementOver 2 5)
-- What the content inventory still trusts. An inventory regenerated from the changed records
-- matches them; and a key that does not pin the status (here the evidence alone) does not see
-- the refutation replaced by a proof.
#guard testMetContent testReplaced testReplaced testRequirement
#guard checkContent Claim.evidence (ContentInventory.ofClaims Claim.evidence testIssued)
  testReplaced [testRequirement] = .met
-- A key that leaves out the range does not see the refutation over [3, 4] moved to [6, 8],
-- provably elsewhere than the asked [2, 5]: the issued records fail, the moved ones are accepted.
#guard !testMet [testClaimOver 0 10 .proven, testClaimOver 3 4 .refuted]
    (testRequirementOver 2 5) &&
  checkContent (fun c => { c with domain := none })
    (ContentInventory.ofClaims (fun c => { c with domain := none })
      [testClaimOver 0 10 .proven, testClaimOver 3 4 .refuted])
    [testClaimOver 0 10 .proven, testClaimOver 6 8 .refuted] [testRequirementOver 2 5] = .met
-- A key that leaves out the assumptions does not see a proof under the assumption `a` replaced
-- by a proof under none: the issued record fails, the replaced one is accepted.
#guard !testMet [{ testClaim "x" .proven with assumptions := ["a"] }] testRequirement &&
  checkContent (fun c => { c with assumptions := [] })
    (ContentInventory.ofClaims (fun c => { c with assumptions := [] })
      [{ testClaim "x" .proven with assumptions := ["a"] }])
    [testClaim "x" .proven] [testRequirement] = .met
-- With the whole record as the key, both are refused.
#guard !testMetContent [testClaimOver 0 10 .proven, testClaimOver 3 4 .refuted]
    [testClaimOver 0 10 .proven, testClaimOver 6 8 .refuted] (testRequirementOver 2 5) &&
  !testMetContent [{ testClaim "x" .proven with assumptions := ["a"] }] [testClaim "x" .proven]
    testRequirement
-- An empty entry and an absent one are the same function value: no record of `x` was issued,
-- and the requirement is unmet whatever is given, the empty list included.
#guard checkContent id (ContentInventory.ofClaims id []) [] [testRequirement] ≠ .met &&
  checkContent id (ContentInventory.ofClaims id []) [testClaim "x" .proven] [testRequirement] ≠
    .met

/-- Whether `cs` meets `r` against the inventory per id of the issued claims `issued` over the
ids `ids`, with the whole record as the key. -/
private def testMetIdContent (ids : List String) (issued cs : List Claim) (r : Requirement) :
    Bool :=
  checkIdContent id (IdInventory.ofClaims id ids issued) cs [r] = .met
/-- The finding on the id `i` of `cs` against the inventory per id of `issued` over `ids`. -/
private def testFinding (ids : List String) (issued cs : List Claim) (i : String) : IdFinding :=
  (IdInventory.ofClaims id ids issued).finding id cs i
/-- The issued records of `x` about two subjects: a proof about `cpu`, a refutation about `gpu`. -/
private def testTwoSubjects : List Claim :=
  [testClaimAbout "x" "cpu" .proven, testClaimAbout "x" "gpu" .refuted]
/-- The issued records of `x` about two subjects, both proofs. -/
private def testTwoProofs : List Claim :=
  [testClaimAbout "x" "cpu" .proven, testClaimAbout "x" "gpu" .proven]

-- Completeness against an inventory per id, case by case, beside the content inventory per id
-- and subject.
-- (i) No inventory of `x`: the finding is `absent`, and the requirement is unmet whatever is
-- given.
#guard testFinding [] [testClaim "x" .proven] [testClaim "x" .proven] "x" = .absent &&
  !testMetIdContent [] [testClaim "x" .proven] [testClaim "x" .proven] testRequirement
-- (ii) An inventory of `x` that expects no record: the empty list matches it (`matched`) and is
-- unmet, since a requirement needs a record; a list with a record of `x` does not match it
-- (`mismatch`). The content inventory per id and subject has one value for (i) and (ii), the
-- empty entry, and is unmet on both alike.
#guard testFinding ["x"] [] [] "x" = .matched &&
  testFinding ["x"] [] [testClaim "x" .proven] "x" = .mismatch &&
  !testMetIdContent ["x"] [] [] testRequirement &&
  !testMetIdContent ["x"] [] [testClaim "x" .proven] testRequirement
-- The verdict does not tell (i) from (ii): both are `.unmet` with the requirement; only the
-- finding does.
#guard checkIdContent id (IdInventory.ofClaims id [] [testClaim "x" .proven]) [] [testRequirement] =
    checkIdContent id (IdInventory.ofClaims id ["x"] []) [] [testRequirement] &&
  checkIdContent id (IdInventory.ofClaims id ["x"] []) [] [testRequirement] =
    .unmet [testRequirement] &&
  testFinding [] [testClaim "x" .proven] [] "x" ≠ testFinding ["x"] [] [] "x"
#guard ContentInventory.ofClaims id [] "x" none = ([] : List Claim) &&
  !testMetContent [] [] testRequirement &&
  !testMetContent [] [testClaim "x" .proven] testRequirement
-- (iii) The records of `x` about `gpu` deleted entirely, with a requirement about `cpu`: the
-- content inventory per id and subject does not read `gpu` and accepts; the inventory per id
-- refuses. With the requirement about `gpu`, all refuse, `check` alone too.
#guard testMetContent testTwoProofs [testClaimAbout "x" "cpu" .proven]
    (testRequirementAbout "cpu") &&
  !testMetIdContent ["x"] testTwoProofs [testClaimAbout "x" "cpu" .proven]
    (testRequirementAbout "cpu") &&
  testFinding ["x"] testTwoProofs [testClaimAbout "x" "cpu" .proven] "x" = .mismatch
#guard !testMet [testClaimAbout "x" "cpu" .proven] (testRequirementAbout "gpu") &&
  !testMetContent testTwoProofs [testClaimAbout "x" "cpu" .proven] (testRequirementAbout "gpu") &&
  !testMetIdContent ["x"] testTwoProofs [testClaimAbout "x" "cpu" .proven]
    (testRequirementAbout "gpu")
-- (iv) The refutation replaced by a copy of the proof, with the same count: the count accepts,
-- both content inventories refuse.
#guard testMetCount testIssued testReplaced testRequirement &&
  !testMetContent testIssued testReplaced testRequirement &&
  !testMetIdContent ["x"] testIssued testReplaced testRequirement
-- (iv) The subjects of the two records swapped, under a key that pins the status alone: the
-- issued records fail the requirement about `gpu`, the swapped ones meet it. The inventory per
-- id, not partitioned by subject, accepts them; the one per id and subject refuses them. With
-- the whole record as the key, the inventory per id refuses them too.
#guard !testMet testTwoSubjects (testRequirementAbout "gpu") &&
  testMet [testClaimAbout "x" "gpu" .proven, testClaimAbout "x" "cpu" .refuted]
    (testRequirementAbout "gpu") &&
  checkIdContent Claim.status (IdInventory.ofClaims Claim.status ["x"] testTwoSubjects)
    [testClaimAbout "x" "gpu" .proven, testClaimAbout "x" "cpu" .refuted]
    [testRequirementAbout "gpu"] = .met &&
  checkContent Claim.status (ContentInventory.ofClaims Claim.status testTwoSubjects)
    [testClaimAbout "x" "gpu" .proven, testClaimAbout "x" "cpu" .refuted]
    [testRequirementAbout "gpu"] ≠ .met &&
  !testMetIdContent ["x"] testTwoSubjects
    [testClaimAbout "x" "gpu" .proven, testClaimAbout "x" "cpu" .refuted]
    (testRequirementAbout "gpu")
-- (v) An identical record duplicated: `check` accepts, both content inventories refuse.
#guard testMet [testClaim "x" .proven, testClaim "x" .proven] testRequirement &&
  !testMetContent [testClaim "x" .proven] [testClaim "x" .proven, testClaim "x" .proven]
    testRequirement &&
  !testMetIdContent ["x"] [testClaim "x" .proven] [testClaim "x" .proven, testClaim "x" .proven]
    testRequirement
-- (vi) Only the refutation deleted. Under the subject that the requirement reads, `check` alone
-- accepts and both inventories refuse. Under another subject, the content inventory per id and
-- subject accepts (and so does `check`, which does not read it); the inventory per id refuses.
#guard testMet [testClaim "x" .proven] testRequirement &&
  !testMetContent testIssued [testClaim "x" .proven] testRequirement &&
  !testMetIdContent ["x"] testIssued [testClaim "x" .proven] testRequirement
#guard testMetContent testTwoSubjects [testClaimAbout "x" "cpu" .proven]
    (testRequirementAbout "cpu") &&
  !testMetIdContent ["x"] testTwoSubjects [testClaimAbout "x" "cpu" .proven]
    (testRequirementAbout "cpu")
-- The premises of `IdInventory.judgement_iff_of_sublist`, each needed. A deletion, not a
-- replacement: with the id as the key, the refutation replaced by a copy of the proof is
-- accepted while the issued records fail.
#guard !testMet testIssued testRequirement &&
  checkIdContent Claim.id (IdInventory.ofClaims Claim.id ["x"] testIssued) testReplaced
    [testRequirement] = .met
-- The inventory of the issued records: an inventory regenerated from the records left after the
-- deletion accepts them.
#guard !testMet testIssued testRequirement &&
  testMetIdContent ["x"] [testClaim "x" .proven] [testClaim "x" .proven] testRequirement
-- Every id that the judgement reads is matched. A derivation of `x` from the premise `h` reads
-- `h`: with the refutation of `h` deleted, the inventory matched on `x` alone (which expects no
-- record of `x`) still matches, and the derived status turns from `refuted` to `proven`. The
-- inventory matched on `h` refuses the deletion.
#guard (deriveFromAbout [testClaim "h" .refuted, testClaim "h" .proven] "x" none none "" ""
      [("h", none)]).map (·.status) = some .refuted &&
  (deriveFromAbout [testClaim "h" .proven] "x" none none "" "" [("h", none)]).map (·.status) =
    some .proven &&
  decide ((IdInventory.ofClaims id ["x", "h"] [testClaim "h" .refuted, testClaim "h" .proven])
    |>.Matches id [testClaim "h" .proven] "x") &&
  !decide ((IdInventory.ofClaims id ["x", "h"] [testClaim "h" .refuted, testClaim "h" .proven])
    |>.Matches id [testClaim "h" .proven] "h")
-- The same premise is what the content inventory per id and subject misses for a judgement that
-- reads the records of an id about every subject, as "no record of `x` is refuted" does: with
-- the refutation about `gpu` deleted, the pair (`x`, `cpu`) still matches and the judgement
-- turns from false to true; the inventory per id refuses the deletion.
#guard testTwoSubjects.any (fun c => c.id == "x" && c.status == .refuted) &&
  ![testClaimAbout "x" "cpu" .proven].any (fun c => c.id == "x" && c.status == .refuted) &&
  decide ((testRequirementAbout "cpu").MatchesContent id
    (ContentInventory.ofClaims id testTwoSubjects) [testClaimAbout "x" "cpu" .proven]) &&
  !decide ((IdInventory.ofClaims id ["x"] testTwoSubjects).Matches id
    [testClaimAbout "x" "cpu" .proven] "x")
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
-- A refuted claim over an empty range, [10, 0]: the test `Domain.disjoint` places it elsewhere
-- than [3, 5] (0 < 3) and not elsewhere than [0, 20]. Its range is not well-formed, so it is not
-- set aside: the requirement is unmet over both.
#guard (testRange 3 5).disjoint (testRange 10 0) && !(testRange 0 20).disjoint (testRange 10 0)
#guard !testMet [testClaimOver 0 30 .proven, testClaimOver 10 0 .refuted] (testRequirementOver 3 5)
#guard (testRequirementOver 3 5).refusals []
  [testClaimOver 0 30 .proven, testClaimOver 10 0 .refuted] = [.illFormedRange]
#guard !testMet [testClaimOver 0 30 .proven, testClaimOver 10 0 .refuted]
  (testRequirementOver 0 20)
-- A derivation does not compare a range that is not well-formed: a conclusion over such a
-- range, or from a premise over one, is `unknown`, also when `Domain.sub` places the ranges
-- inside one another.
#guard (testRange 5 3).sub (testRange 0 10) && (testRange 2 5).sub ⟨[("v", ⟨0, 10⟩), ("v", ⟨0, 20⟩)]⟩
#guard (deriveAbout none (some (testRange 5 3)) "d" "" "" [testClaimOver 0 10 .proven]).status
  = .unknown
#guard (deriveAbout none (some (testRange 2 5)) "d" "" ""
  [{ testClaim "x" .proven with domain := some ⟨[("v", ⟨0, 10⟩), ("v", ⟨0, 20⟩)]⟩ }]).status
  = .unknown
#guard (deriveFromAbout
  [testClaimOver 0 10 .proven, { testClaim "x" .proven with domain := some (testRange 9 0) }]
  "d" none (some (testRange 2 5)) "" "" [("x", none)]).map (·.status) = some .unknown
#guard (deriveAbout none (some (testRange 2 5)) "d" "" "" [testClaimOver 0 10 .proven]).status
  = .proven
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
-- Two conclusions with one id: every one is read. A refuted support in either fails the
-- requirement, in either order, and the weaker decides.
#guard checkSupports [⟨"x", [testSupport .proven]⟩, ⟨"x", [testSupport .refuted]⟩]
  [testSupportRequirement] = [testSupportRequirement]
#guard checkSupports [⟨"x", [testSupport .refuted]⟩, ⟨"x", [testSupport .proven]⟩]
  [testSupportRequirement] = [testSupportRequirement]
#guard checkSupports [⟨"x", [testSupport .proven]⟩, ⟨"x", [testSupport .tested]⟩]
  [testSupportRequirement] = [testSupportRequirement]
#guard checkSupports [⟨"x", [testSupport .tested]⟩, ⟨"x", [testSupport .proven]⟩]
  [testSupportRequirement] = [testSupportRequirement]
#guard checkSupports [⟨"x", [testSupport .proven]⟩, ⟨"x", [testSupport .tested]⟩]
  [⟨"x", .tested, []⟩] = []
#guard checkSupports [⟨"x", [testSupport .proven]⟩, ⟨"x", [testSupport .proven]⟩]
  [testSupportRequirement] = []
#guard checkSupports [⟨"x", [testSupport .proven]⟩, ⟨"y", [testSupport .refuted]⟩]
  [testSupportRequirement] = []
-- A conclusion with the id and no support meets nothing, so it fails the requirement.
#guard checkSupports [⟨"x", [testSupport .proven]⟩, ⟨"x", []⟩] [testSupportRequirement] =
  [testSupportRequirement]
-- Against an inventory, every conclusion with the id is counted and read: the refuted one is
-- not passed over with an inventory of one support, in either order, and a copy is counted.
#guard checkSupportsComplete (testInventory 1)
  [⟨"x", [testSupport .proven]⟩, ⟨"x", [testSupport .refuted]⟩] [testSupportRequirement] =
  [testSupportRequirement]
#guard checkSupportsComplete (testInventory 1)
  [⟨"x", [testSupport .refuted]⟩, ⟨"x", [testSupport .proven]⟩] [testSupportRequirement] =
  [testSupportRequirement]
#guard checkSupportsComplete (testInventory 2)
  [⟨"x", [testSupport .proven]⟩, ⟨"x", [testSupport .refuted]⟩] [testSupportRequirement] =
  [testSupportRequirement]
#guard checkSupportsComplete (testInventory 2)
  [⟨"x", [testSupport .proven]⟩, ⟨"x", [testSupport .proven]⟩] [testSupportRequirement] = []
#guard checkSupportsComplete (testInventory 1)
  [⟨"x", [testSupport .proven]⟩, ⟨"x", [testSupport .proven]⟩] [testSupportRequirement] =
  [testSupportRequirement]
-- A conclusion with no support counts as one, so its removal is detected
-- (`SupportRequirement.not_satisfiedComplete_of_sublist`): the issued list fails, and so does
-- the list without the empty conclusion, in either order.
#guard supportCount [⟨"x", [testSupport .proven]⟩, ⟨"x", []⟩, ⟨"y", [testSupport .proven]⟩] "x" = 2
#guard checkSupportsComplete (testInventory 2) [⟨"x", [testSupport .proven]⟩, ⟨"x", []⟩]
  [testSupportRequirement] = [testSupportRequirement]
#guard checkSupportsComplete (testInventory 2) [⟨"x", []⟩, ⟨"x", [testSupport .proven]⟩]
  [testSupportRequirement] = [testSupportRequirement]
#guard checkSupportsComplete (testInventory 2) [⟨"x", [testSupport .proven]⟩]
  [testSupportRequirement] = [testSupportRequirement]
#guard checkSupportsComplete (testInventory 1) [⟨"x", [testSupport .proven]⟩, ⟨"x", []⟩]
  [testSupportRequirement] = [testSupportRequirement]
#guard checkSupportsComplete (testInventory 1) [⟨"x", []⟩, ⟨"x", [testSupport .proven]⟩]
  [testSupportRequirement] = [testSupportRequirement]
#guard checkSupportsComplete (testInventory 1) [⟨"x", []⟩] [testSupportRequirement] =
  [testSupportRequirement]
-- With the inventory that the issuer computes from the issued list, the list without its empty
-- conclusion is refused, in either order of the issued list.
#guard checkSupportsComplete (supportCount [⟨"x", [testSupport .proven]⟩, ⟨"x", []⟩])
  [⟨"x", [testSupport .proven]⟩] [testSupportRequirement] = [testSupportRequirement]
#guard checkSupportsComplete (supportCount [⟨"x", []⟩, ⟨"x", [testSupport .proven]⟩])
  [⟨"x", [testSupport .proven]⟩] [testSupportRequirement] = [testSupportRequirement]
#guard checkSupportsComplete (supportCount [⟨"x", [testSupport .proven]⟩])
  [⟨"x", [testSupport .proven]⟩] [testSupportRequirement] = []
-- `Conclusion.deriveFrom` takes every conclusion with the id of a premise as a premise: from a
-- proven and a refuted conclusion under one id it derives a refuted support, in either order.
#guard (Conclusion.deriveFrom [⟨"p", [testSupport .proven]⟩, ⟨"p", [testSupport .refuted]⟩]
  "x" "" "" ["p"]).map (fun c => c.supports.map (·.status)) = some [.refuted]
#guard (Conclusion.deriveFrom [⟨"p", [testSupport .refuted]⟩, ⟨"p", [testSupport .proven]⟩]
  "x" "" "" ["p"]).map (fun c => c.supports.map (·.status)) = some [.refuted]
#guard (Conclusion.deriveFrom [⟨"p", [testSupport .proven]⟩, ⟨"p", [testSupport .refuted]⟩]
  "x" "" "" ["p"]).map (fun c => checkSupports [c] [testSupportRequirement]) =
  some [testSupportRequirement]
#guard (Conclusion.deriveFrom [⟨"p", [testSupport .refuted]⟩, ⟨"p", [testSupport .proven]⟩]
  "x" "" "" ["p"]).map (fun c => checkSupports [c] [testSupportRequirement]) =
  some [testSupportRequirement]
#guard (Conclusion.deriveFrom [⟨"p", [testSupport .proven]⟩, ⟨"q", [testSupport .proven]⟩]
  "x" "" "" ["p", "q"]).map (fun c => checkSupports [c] [testSupportRequirement]) = some []
#guard (Conclusion.deriveFrom [⟨"p", [testSupport .proven]⟩] "x" "" "" ["p", "q"]).isNone
-- The key of a conclusion is its id alone. A claim about a subject becomes a conclusion with
-- that id whose support is at most `unknown`, so beside a proven claim with no subject it fails
-- a requirement on supports for `proven`, which the check of claims meets: refusing more, never
-- accepting more.
#guard checkSupports ([testClaim "x" .proven, testClaimAbout "x" "model" .proven].map
  Conclusion.ofClaim) [testSupportRequirement] = [testSupportRequirement]
#guard check [testClaim "x" .proven, testClaimAbout "x" "model" .proven] [testRequirement] = .met
-- Allowed assumptions: a proven claim that names the assumption `h` fails a requirement that
-- allows none and one that allows another, and meets one that allows `h`.
#guard checkAllowing [⟨"x", .proven, "", "", [], ["h"], none, none⟩]
  [{ claim := "x", required := .proven }] = [{ claim := "x", required := .proven }]
-- `check` allows no assumption either: that same claim is refused, and the reason is the
-- assumption that is not allowed, not the level.
#guard check [⟨"x", .proven, "", "", [], ["h"], none, none⟩] [testRequirement] =
  .unmet [testRequirement]
#guard testRequirement.refusals [] [⟨"x", .proven, "", "", [], ["h"], none, none⟩] =
  [.assumptions ["h"]]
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
#guard (Requirement.mk "x" .assumed none none).refusals [] [testClaim "x" .assumed] =
  [.assumptions ["x"]]
#guard checkAllowing [testClaim "x" .assumed]
  [{ claim := "x", required := .assumed, allowed := ["x"] }] = []
-- The reasons of refusal: no claim, the level, an assumption, and both for one claim; for two
-- claims with one id, the reasons of each.
#guard testRequirement.refusals [] [testClaim "y" .proven] = [.noClaim]
#guard testRequirement.refusals [] [testClaim "x" .tested] = [.level .tested]
#guard testRequirement.refusals ["h"] [⟨"x", .tested, "", "", [], ["g", "h"], none, none⟩] =
  [.level .tested, .assumptions ["g"]]
#guard testRequirement.refusals []
    [testClaim "x" .assumed, ⟨"x", .proven, "", "", [], ["h"], none, none⟩] =
  [.level .assumed, .assumptions ["x"], .assumptions ["h"]]
#guard testRequirement.refusals ["h"] [⟨"x", .proven, "", "", [], ["h"], none, none⟩] = []
-- A status at least as strong is not a stronger claim when an assumption is gained: `tested`
-- to `proven` naming `h`, and `unknown` to `assumed`, each turn "met" into "unmet". The second
-- claim of each pair carries an assumption that the first did not, so the pair is not in
-- `Strengthened`.
#guard check [testClaim "x" .tested] [⟨"x", .tested, none, none⟩] = .met &&
  check [⟨"x", .proven, "", "", [], ["h"], none, none⟩] [⟨"x", .tested, none, none⟩] =
    .unmet [⟨"x", .tested, none, none⟩]
#guard check [testClaim "x" .unknown] [⟨"x", .unknown, none, none⟩] = .met &&
  check [testClaim "x" .assumed] [⟨"x", .unknown, none, none⟩] =
    .unmet [⟨"x", .unknown, none, none⟩]

/-- One row of the table of the module docstring: for the claim `x` with the status `s` and the
named assumptions `as`, and each level `proven`, `tested`, `assumed`, `unknown`, `refuted`, four
marks for the allowed lists `[]`, `[h]`, `[x]`, `[h, x]`: `+` met, `-` not met. -/
private def tableRow (s : Status) (as : List String) : List String :=
  [Status.proven, .tested, .assumed, .unknown, .refuted].map fun lvl =>
    String.ofList <| [[], ["h"], ["x"], ["h", "x"]].map fun allowed =>
      if (Requirement.mk "x" lvl none none).holdsAllowing allowed
          [⟨"x", s, "", "", [], as, none, none⟩]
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
-- the `unknown` claim that names `g` are related by it, since the first carries an assumption;
-- under "`proven`, allowing `h`" the first is met and the second is not.
example : StrengthenedPlain [⟨"x", .proven, "", "", [], ["h"], none, none⟩]
    [⟨"x", .unknown, "", "", [], ["g"], none, none⟩] :=
  .cons rfl rfl rfl (fun h => absurd h (by simp [Claim.carried])) (by decide) .nil
#guard checkAllowing [⟨"x", .proven, "", "", [], ["h"], none, none⟩]
    [{ claim := "x", required := .proven, allowed := ["h"] }] = [] &&
  checkAllowing [⟨"x", .unknown, "", "", [], ["g"], none, none⟩]
    [{ claim := "x", required := .proven, allowed := ["h"] }] ≠ []
-- The first mark of each cell is the plain `check`.
#guard [Status.proven, .tested, .assumed, .unknown, .refuted].all fun s =>
  [[], ["h"]].all fun as => [Status.proven, .tested, .assumed, .unknown, .refuted].all fun lvl =>
    (check [⟨"x", s, "", "", [], as, none, none⟩] [⟨"x", lvl, none, none⟩] == .met) ==
      (Requirement.mk "x" lvl none none).holdsAllowing [] [⟨"x", s, "", "", [], as, none, none⟩]
-- The table is the same for a claim and a requirement about one subject: the status of the
-- claim itself is read, not the lowered status of its support.
#guard [Status.proven, .tested, .assumed, .unknown, .refuted].all fun s =>
  [[], ["h"]].all fun as => [Status.proven, .tested, .assumed, .unknown, .refuted].all fun lvl =>
    [[], ["h"], ["x"], ["h", "x"]].all fun allowed =>
      (Requirement.mk "x" lvl (some "m") none).holdsAllowing allowed
          [⟨"x", s, "", "", [], as, some "m", none⟩] ==
        (Requirement.mk "x" lvl none none).holdsAllowing allowed
          [⟨"x", s, "", "", [], as, none, none⟩]
-- Through `Claim.support` a proven claim about a subject would meet no requirement above
-- `unknown`: its support is `unknown`. `checkAllowing` reads the claim itself.
#guard (testClaimAbout "x" "m" .proven).support.status = .unknown
#guard checkAllowing [testClaimAbout "x" "m" .proven]
  [{ claim := "x", required := .proven, subject := some "m" }] = []
-- Allowed assumptions and subjects together: a proven claim about `m` that names `h` meets
-- "`proven` about `m`, allowing `h`", and not that requirement about another subject, about
-- none, or with nothing allowed; the plain check refuses it for the assumption.
private def testClaimAboutNaming : Claim := ⟨"x", .proven, "", "", [], ["h"], some "m", none⟩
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
    ⟨"x", .proven, "", "", [], ["g"], none, none⟩]
  [{ claim := "x", required := .proven, subject := some "m", allowed := ["h"] }] = []
-- The inventory of the check with allowed assumptions is read at the subject too.
#guard checkAllowingComplete (testClaimInventory 1)
  [testClaim "x" .proven, testClaimAbout "x" "rust" .refuted]
  [{ claim := "x", required := .proven }] = []
#guard checkAllowingComplete (testClaimInventory 1) [testClaimAbout "x" "rust" .proven]
  [{ claim := "x", required := .proven, subject := some "rust" }] ≠ []
-- `deriveFromAbout` matches the subject of a premise exactly: a claim with the id and no
-- subject is not the premise about `m`.
#guard (deriveFromAbout [testClaim "x" .proven] "d" none none "" "" [("x", some "m")]).isNone

-- Derivation under named assumptions. Tested evidence `t` and the assumption `h`: `derive`
-- gives `unknown`, `deriveUnder` gives `tested` under the name `h`.
private def underTested : Claim :=
  deriveUnder "x" "" "" [testClaim "t" .tested, testClaim "h" .assumed]
#guard underTested.status = .tested && underTested.assumptions = ["h"] &&
  underTested.premises = ["t", "h"] && underTested.subject = none && underTested.domain.isNone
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
#guard (deriveUnder "x" "" ""
    [⟨"p", .proven, "", "", [], ["h"], none, none⟩]).flatStatus = .assumed &&
  (derive "x" "" "" [⟨"p", .proven, "", "", [], ["h"], none, none⟩]).status = .proven
-- No premise: `unknown`, as for `derive`. `Requirement.satisfiedAllowing_deriveUnder_iff` needs a
-- premise: here its right side holds for every level, and `proven` is not met.
#guard (deriveUnder "x" "" "" []).status = .unknown &&
  !(Requirement.mk "x" .proven none none).holdsAllowing [] [deriveUnder "x" "" "" []]
-- `StrengthenedPlain` is not enough for `combineStatusUnder_mono`: the pair of the `example`
-- above lowers the status of the conclusion.
#guard (deriveUnder "y" "" "" [⟨"x", .proven, "", "", [], ["h"], none, none⟩]).status = .proven &&
  (deriveUnder "y" "" "" [⟨"x", .unknown, "", "", [], ["g"], none, none⟩]).status = .unknown
-- The status of a conclusion of `deriveUnder` read alone is not a guarantee. The worst case:
-- from the one premise `h`, `assumed`, the conclusion is `proven` under the name `h`. The level
-- alone (`holdsLevel`) accepts it at `proven`, and so does the reading by id alone
-- (`Requirement.SatisfiedById`); `check` refuses it, and `checkAllowing` accepts it only when
-- `h` is allowed.
private def underAssumed : Claim := deriveUnder "x" "" "" [testClaim "h" .assumed]
#guard underAssumed.status = .proven && underAssumed.assumptions = ["h"] &&
  testRequirement.holdsLevel [underAssumed] &&
  check [underAssumed] [testRequirement] = .unmet [testRequirement] &&
  checkAllowing [underAssumed] [{ claim := "x", required := .proven }] ≠ [] &&
  checkAllowing [underAssumed] [{ claim := "x", required := .proven, allowed := ["k"] }] ≠ [] &&
  checkAllowing [underAssumed] [{ claim := "x", required := .proven, allowed := ["h"] }] = [] &&
  underAssumed.flatStatus = .assumed
example : testRequirement.SatisfiedById [underAssumed] :=
  ⟨⟨_, List.mem_singleton.2 rfl, rfl⟩, fun c hc _ => by
    rw [List.mem_singleton.1 hc]
    decide⟩
-- The inventory forms read what the claim carries too.
#guard checkComplete (testClaimInventory 1) [underAssumed] [testRequirement] ≠ .met &&
  checkAllowingComplete (testClaimInventory 1) [underAssumed]
    [{ claim := "x", required := .proven }] ≠ [] &&
  checkAllowingComplete (testClaimInventory 1) [underAssumed]
    [{ claim := "x", required := .proven, allowed := ["h"] }] = []
-- Another record does not make the plain check accept it: with a `proven` claim `x` that
-- carries nothing beside it, the requirement is still not met.
#guard !testMet [underAssumed, testClaim "x" .proven] testRequirement &&
  !testMet [testClaim "x" .proven, underAssumed] testRequirement
-- The hypotheses of `Requirement.not_satisfied_deriveUnder` on the requirement are needed. A
-- requirement about a subject does not read the conclusion, and a requirement over a range is
-- not supported by it: each is met by another claim, with the conclusion among the claims.
#guard testMet [underAssumed, testClaimAbout "x" "m" .proven] (testRequirementAbout "m") &&
  testMet [underAssumed, testClaimOver 0 10 .proven] (testRequirementOver 2 5)
-- So are those of `Requirement.SatisfiedAllowing.le_premise_of_deriveUnder`: the requirement
-- over a range is met by the proof over `[0, 10]`, and the premise `u` of the conclusion is
-- `unknown`.
#guard testMet [deriveUnder "x" "" "" [testClaim "u" .unknown], testClaimOver 0 10 .proven]
  (testRequirementOver 2 5)
-- `derive` does not flatten a conclusion of `deriveUnder`: it keeps `proven` or `tested`, with
-- the names.
#guard (derive "y" "" "" [underAssumed]).status = .proven &&
  (derive "y" "" "" [underAssumed]).assumptions = ["h"] &&
  (derive "y" "" "" [underTested]).status = .tested &&
  (derive "y" "" "" [underTested]).assumptions = ["h"]
-- A chain of two steps keeps every name: the conclusion of `deriveUnder` from `underTested` and
-- the assumption `g` is `tested` under `h` and `g`. The plain check refuses it, an allowed list
-- without one of the two names refuses it, and the list of both accepts it at `tested` only.
private def underChain : Claim := deriveUnder "z" "" "" [underTested, testClaim "g" .assumed]
#guard underChain.status = .tested && underChain.assumptions = ["h", "g"] &&
  check [underChain] [⟨"z", .tested, none, none⟩] ≠ .met &&
  checkAllowing [underChain] [{ claim := "z", required := .tested, allowed := ["h"] }] ≠ [] &&
  checkAllowing [underChain] [{ claim := "z", required := .tested, allowed := ["g"] }] ≠ [] &&
  checkAllowing [underChain] [{ claim := "z", required := .tested, allowed := ["h", "g"] }] = [] &&
  checkAllowing [underChain] [{ claim := "z", required := .proven, allowed := ["h", "g"] }] ≠ []
-- `deriveFromUnder` reads every claim with a named id; a missing premise is refused.
#guard ((deriveFromUnder [testClaim "t" .tested, testClaim "h" .assumed] "x" "" ""
    ["t", "h"]).map (·.status)) = some .tested &&
  ((deriveFromUnder [testClaim "t" .tested, testClaim "h" .assumed, testClaim "o" .refuted]
    "x" "" "" ["t", "h"]).map (·.premises)) = some ["t", "h"] &&
  (deriveFromUnder [testClaim "t" .tested] "x" "" "" ["t", "h"]).isNone
-- A refuted record under the id of a premise is read wherever it stands: the conclusion is
-- refuted for both orders, and the requirement that allows `h` is not met.
#guard [[testClaim "t" .tested, testClaim "h" .assumed, testClaim "h" .refuted],
    [testClaim "t" .tested, testClaim "h" .refuted, testClaim "h" .assumed]].all fun cs =>
  match deriveFromUnder cs "x" "" "" ["t", "h"] with
  | none => false
  | some d => d.status = .refuted && d.assumptions = ["h"] && d.premises.length = 3 &&
      checkAllowing [d] [{ claim := "x", required := .tested, allowed := ["h"] }] ≠ []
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
-- when that premise is refuted; the names are kept.
#guard (deriveUnder "x" "" "" [testClaimAbout "p" "gpu" .proven, testClaim "h" .assumed]).status
    = .unknown &&
  (deriveUnder "x" "" "" [testClaimOver 0 10 .tested, testClaim "h" .assumed]).status = .unknown &&
  (deriveUnder "x" "" "" [testClaimAbout "p" "gpu" .refuted, testClaim "h" .assumed]).status
    = .refuted &&
  (deriveUnder "x" "" "" [testClaimAbout "p" "gpu" .proven, testClaim "h" .assumed]).assumptions
    = ["h"] &&
  (deriveUnder "x" "" "" [testClaimAbout "p" "gpu" .proven]).premises = ["p@gpu"]
-- Such a conclusion meets a requirement for `unknown` that allows its names, and none for
-- `tested` or `proven` (the second condition of
-- `Requirement.satisfiedAllowing_deriveUnder_iff`).
#guard [Status.proven, .tested, .assumed].all fun lvl =>
  checkAllowing [deriveUnder "x" "" "" [testClaimAbout "p" "gpu" .proven, testClaim "h" .assumed]]
    [{ claim := "x", required := lvl, allowed := ["h"] }] ≠ []
#guard checkAllowing
  [deriveUnder "x" "" "" [testClaimAbout "p" "gpu" .proven, testClaim "h" .assumed]]
  [{ claim := "x", required := .unknown, allowed := ["h"] }] = []
-- A premise that is available only about a subject is not a premise by its id:
-- `deriveFromUnder` gives no conclusion, as `deriveFrom`, also when that record is refuted.
#guard [Status.proven, .refuted].all fun st =>
  (deriveFromUnder [testClaimAbout "p" "gpu" st, testClaim "h" .assumed] "x" "" ""
    ["p", "h"]).isNone &&
  (deriveFrom [testClaimAbout "p" "gpu" st, testClaim "h" .assumed] "x" "" "" ["p", "h"]).isNone
-- A premise over a range does not support a conclusion that states none: the conclusion is
-- `unknown`, as for `deriveFrom`.
#guard ((deriveFromUnder [testClaimOver 0 10 .proven, testClaim "h" .assumed] "y" "" ""
    ["x", "h"]).map (·.status)) = some .unknown &&
  ((deriveFrom [testClaimOver 0 10 .proven, testClaim "h" .assumed] "y" "" ""
    ["x", "h"]).map (·.status)) = some .unknown
-- A record about a subject or over a range beside a record of the premise without them is
-- read: the conclusion is `unknown`. `deriveFrom` does not read the record about a subject.
#guard ((deriveFromUnder [testClaim "p" .tested, testClaimAbout "p" "gpu" .proven,
    testClaim "h" .assumed] "x" "" "" ["p", "h"]).map (·.status)) = some .unknown &&
  ((deriveFromUnder [testClaim "x" .tested, testClaimOver 0 10 .proven,
    testClaim "h" .assumed] "y" "" "" ["x", "h"]).map (·.status)) = some .unknown &&
  ((deriveFrom [testClaim "p" .tested, testClaimAbout "p" "gpu" .proven] "x" "" ""
    ["p"]).map (·.status)) = some .tested
-- A refuted record with the id of a premise blocks the derivation whatever its subject and its
-- range, and wherever it stands: the conclusion is `refuted`, and no requirement above
-- `refuted` is met under any allowed list. `deriveFrom` does not read the refuted record about
-- a subject.
#guard [[testClaim "p" .tested, testClaimAbout "p" "gpu" .refuted, testClaim "h" .assumed],
    [testClaimAbout "p" "gpu" .refuted, testClaim "h" .assumed, testClaim "p" .tested],
    [testClaim "p" .tested, { testClaim "p" .refuted with domain := some (testRange 0 10) },
      testClaim "h" .assumed]].all fun cs =>
  match deriveFromUnder cs "x" "" "" ["p", "h"] with
  | none => false
  | some d => d.status = .refuted &&
      checkAllowing [d] [{ claim := "x", required := .unknown, allowed := ["h"] }] ≠ []
#guard ((deriveFrom [testClaim "p" .tested, testClaimAbout "p" "gpu" .refuted] "x" "" ""
    ["p"]).map (·.status)) = some .tested
-- A premise with the id of the conclusion is refused. The conclusion `x` from the `assumed`
-- premise `x` is
-- `unknown` and carries the name `x`: the requirement "`proven`, allowing `x`" is not met by
-- it, alone or beside the premise, and neither is one for `tested` or `assumed`. A requirement
-- for `unknown` that allows the name is met.
private def underSelf : Claim := deriveUnder "x" "" "" [testClaim "x" .assumed]
#guard underSelf.status = .unknown && underSelf.assumptions = ["x"] &&
  ([Status.proven, .tested, .assumed].all fun lvl =>
    checkAllowing [underSelf] [{ claim := "x", required := lvl, allowed := ["x"] }] ≠ [] &&
    checkAllowing [underSelf, testClaim "x" .assumed]
      [{ claim := "x", required := lvl, allowed := ["x"] }] ≠ []) &&
  checkAllowing [underSelf] [{ claim := "x", required := .unknown, allowed := ["x"] }] = []
-- So for every status of the premise with the id of the conclusion, with other premises, and
-- for a premise with that id about a subject; a refuted premise still gives `refuted`.
#guard [Status.proven, .tested, .assumed, .unknown].all fun st =>
  (deriveUnder "x" "" "" [testClaim "x" st]).status = .unknown &&
  (deriveUnder "x" "" "" [testClaim "p" .proven, testClaim "x" st]).status = .unknown &&
  (deriveUnder "x" "" "" [testClaimAbout "x" "gpu" st]).status = .unknown
#guard (deriveUnder "x" "" "" [testClaim "x" .refuted]).status = .refuted
-- `deriveFromUnder` gives no conclusion when the id of the conclusion is among the ids named,
-- where `deriveFrom` gives one when each named id has a claim without a subject.
#guard (deriveFromUnder [testClaim "x" .assumed] "x" "" "" ["x"]).isNone &&
  (deriveFromUnder [testClaim "x" .proven, testClaim "h" .assumed] "x" "" "" ["h", "x"]).isNone &&
  (deriveFrom [testClaim "x" .assumed] "x" "" "" ["x"]).isSome
-- The limit: a premise that names the id of the conclusion among its assumptions is not seen.
-- From the assumption `y`, the conclusion `x`
-- is `proven` under `y`; from that `x`, the conclusion `y` is `proven` under `y`, a claim under
-- itself, and the requirement "`y`, `proven`, allowing `y`" is met by the two conclusions. The
-- same with `deriveFromUnder`. The conclusion carries its own id here; nothing reads that.
private def cycleX : Claim := deriveUnder "x" "" "" [testClaim "y" .assumed]
private def cycleY : Claim := deriveUnder "y" "" "" [cycleX]
#guard cycleX.status = .proven && cycleX.assumptions = ["y"] &&
  cycleY.status = .proven && cycleY.assumptions = ["y"] &&
  checkAllowing [cycleX, cycleY] [{ claim := "y", required := .proven, allowed := ["y"] },
    { claim := "x", required := .proven, allowed := ["y"] }] = [] &&
  ((deriveFromUnder [testClaim "y" .assumed] "x" "" "" ["y"]).map
    fun d => (d.status, d.assumptions)) = some (.proven, ["y"]) &&
  ((deriveFromUnder [cycleX] "y" "" "" ["x"]).map
    fun d => (d.status, d.assumptions)) = some (.proven, ["y"])
-- The limit: a check does not look up the status of an allowed assumption. With a refuted
-- record of `h` in the list, the requirement on `x` that allows `h` is still met by the
-- conclusion built by hand from the `assumed` premise `h`.
#guard checkAllowing [underAssumed, testClaim "h" .refuted]
  [{ claim := "x", required := .proven, allowed := ["h"] }] = []
-- Two ways to ask for "allowed and not refuted". `deriveFromUnder` over the same list reads
-- every record of `h` and gives `refuted`, with or without the `assumed` record; and a
-- requirement on `h` itself for a level above `refuted` (here `assumed`, with no subject) is
-- not met.
#guard ((deriveFromUnder [underAssumed, testClaim "h" .refuted] "x" "" ""
    ["h"]).map (·.status)) = some .refuted &&
  ((deriveFromUnder [testClaim "h" .assumed, testClaim "h" .refuted] "x" "" ""
    ["h"]).map (·.status)) = some .refuted &&
  checkAllowing [underAssumed, testClaim "h" .refuted]
    [{ claim := "x", required := .proven, allowed := ["h"] },
      { claim := "h", required := .assumed, allowed := ["h"] }] =
    [{ claim := "h", required := .assumed, allowed := ["h"] }]
-- A conclusion of `deriveUnder` does not support a requirement about a subject or over a
-- range (`Requirement.not_supports_deriveUnder`): alone it meets none, at any level and under
-- any allowed list.
#guard [Status.proven, .tested, .assumed, .unknown, .refuted].all fun lvl =>
  checkAllowing [underAssumed]
    [{ claim := "x", required := lvl, subject := some "m", allowed := ["h"] }] ≠ [] &&
  !(Requirement.mk "x" lvl none (some (testRange 2 5))).holdsAllowing ["h"] [underAssumed]
-- The flat status is a status for another record. A record with the flat status of
-- `underTested` (`unknown`) and no assumptions meets the plain requirement for `unknown`,
-- which the conclusion itself, carrying `h`, does not meet; no requirement above `unknown` is
-- met by either.
#guard check [⟨"x", underTested.flatStatus, "", "", [], [], none, none⟩]
    [⟨"x", .unknown, none, none⟩] = .met &&
  check [underTested] [⟨"x", .unknown, none, none⟩] ≠ .met &&
  check [⟨"x", underTested.flatStatus, "", "", [], [], none, none⟩]
    [⟨"x", .assumed, none, none⟩] ≠ .met

end
