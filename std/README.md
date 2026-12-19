# evident

evident is the Lean library of reusable definitions, contracts, assurance and their proofs,
under the namespace `Evident`. It defines the contract language
(`Evident.Verification.Contract`): what `requires` and `ensures` mean, which predicates a
contract can name, and the soundness statement that a model proves to discharge its contract.
It also defines the assurance model (`Evident.Verification.Assurance`): the statuses of a claim
(proven, tested, assumed, unknown, refuted) and their partial order, how the status and
assumptions of a conclusion follow from its premises, and the check of a set of claims against
a requirement profile. A requirement reads every claim with its key, which is its id and its
subject (below): when two claims share a key, the weakest decides, so a refuted claim fails the
requirement wherever it stands. A
requirement asks two independent things: that the claim reach a level, and that it carry no
assumption that the requirement does not allow. The plain `check` allows none: a claim that
names an assumption, or whose status is assumed (it carries its own id), meets no requirement
under it, one for the level assumed included (`Requirement.not_satisfied_of_assumptions`,
`Requirement.not_satisfied_of_assumed`). A requirement that accepts assumptions names them
(`checkAllowing`): a claim that carries an assumption outside that list fails it whatever its
status. `check` is `checkAllowing` with nothing allowed
(`Requirement.satisfied_iff_satisfiedAllowing_nil`, `check_met_iff_checkAllowing_nil`); allowing
assumptions never lowers the level (`Requirement.SatisfiedAllowing.satisfiedLevel`), so allowing
the name of an assumed claim does not make it reach proven or tested. The reasons of a refusal
(`Requirement.refusals`) tell a level that is not reached from an assumption that is not
allowed. For a claim `x`, with the allowed lists `[]` (the plain `check`), `[h]`, `[x]` and
`[h, x]` in this order (`+` met, `-` not met; the table is computed by the `#guard`s of the
module):

| claim `x`          | proven | tested | assumed | unknown | refuted |
| ------------------ | ------ | ------ | ------- | ------- | ------- |
| proven, no name    | `++++` | `++++` | `++++`  | `++++`  | `++++`  |
| proven, names `h`  | `-+-+` | `-+-+` | `-+-+`  | `-+-+`  | `-+-+`  |
| tested, no name    | `----` | `++++` | `----`  | `++++`  | `++++`  |
| tested, names `h`  | `----` | `-+-+` | `----`  | `-+-+`  | `-+-+`  |
| assumed, no name   | `----` | `----` | `--++`  | `--++`  | `--++`  |
| assumed, names `h` | `----` | `----` | `---+`  | `---+`  | `---+`  |
| unknown, no name   | `----` | `----` | `----`  | `++++`  | `++++`  |
| unknown, names `h` | `----` | `----` | `----`  | `-+-+`  | `-+-+`  |
| refuted, no name   | `----` | `----` | `----`  | `----`  | `++++`  |
| refuted, names `h` | `----` | `----` | `----`  | `----`  | `-+-+`  |

The columns are the level required. So "level assumed, allowed `[x]`" is how a named assumption
is accepted, "level proven, allowed `[h]`" is a proof that rests on `h`, and "level assumed,
nothing allowed" accepts only a proven claim that needs no assumption. The last two columns
follow from the order of the levels, which has refuted at the bottom, and can surprise: under
the plain `check` a requirement of the level refuted is met by every claim that carries
nothing, a refuted claim that names no assumption included, and a requirement of the level
unknown by the proven, tested and unknown claims that name none.

Migration from a `check` that compared statuses only. These uses change verdict, from met to
unmet: a requirement for the level assumed that an assumed claim met; a requirement for the
level unknown or refuted that an assumed claim met (an assumed claim now meets no level under
`check`); and a requirement, at any level, met by a claim that names assumptions. Write each
with `checkAllowing` and name what is accepted:
`{ claim := "x", required := .assumed, allowed := ["x"] }` for the assumed claim `x`, and
`{ claim := "x", required := .proven, allowed := ["h"] }` for a proof that rests on `h`.
Nothing else changes: for claims that are not assumed and name no assumption, `check` is the
comparison of statuses (`Requirement.satisfied_iff_satisfiedLevel`), which stays available as
`Requirement.SatisfiedLevel`. The theorem `Requirement.SatisfiedAllowing.satisfied` is removed,
since a requirement met under an allowed list need not be met by the plain check; its
replacement is `Requirement.SatisfiedAllowing.satisfiedLevel` (allowing assumptions never
lowers the level). `Strengthened`, the relation of `check_mono` and `checkAllowing_mono`, now
also asks that the stronger claim carry no assumption that the weaker did not; the plain check
alone needs only `StrengthenedPlain` (`check_mono_plain`). Both relations ask that the two
claims have the same id and the same subject.

A claim cannot say that its assumptions are not known: an empty
list reads as "none", so a caller that may not know them refuses such a claim before this
check. The check
reads the claims it is given and cannot see that one was removed; checked against an inventory
(the issuer's count of the records for each id and subject), a removal is detected, and
against an inventory that the full records match, removing a claim or a support never turns an unmet
requirement into a met one. The integrity of the inventory itself is assumed, and it counts
records without comparing them. Conclusions with supports, and the premises of a derivation
from them, are still looked up as the first with an id, so repeated conclusion ids are not
covered. A derivation from claims reads every claim with the key of a premise, but it has no
inventory: removing a refuted premise is not detected
(`deriveFromAbout_refutation_deleted`). A conclusion can
have several independent supports (for example a proof
under named assumptions and a test on a stated range); a requirement is met when one of them
meets it and none of them is refuted. Adding a support that is not refuted never turns a met
requirement into an unmet one; adding a refuted support makes every requirement on that
conclusion unmet, since a refutation is evidence that the conclusion is false.

A claim and a requirement may name a subject: what the claim is about, for example a model or
the code generated from it. The key of a requirement is the pair of its id and its subject,
matched exactly (`Requirement.Reads`): a requirement that names a subject reads only the
claims about that subject, and a requirement that names none reads only the claims that name
none, so a proof about a model does not meet a requirement on the generated code
(`Requirement.not_satisfied_of_no_claim_about`), and a claim about some subject does not meet
a requirement that does not say which subject it means
(`Requirement.not_satisfied_of_only_claims_about`). The level and the allowed assumptions are
read on the claims with the key of the requirement, so the table above is the same for a claim
and a requirement about one subject, and a claim about a subject keeps its assumptions: a
subject does not stand for "no assumption", and no allowed list makes a claim about another
subject count (`Requirement.not_satisfiedAllowing_of_no_claim_about`). For claims and
requirements without a subject, the level is that of the reading by id alone
(`Requirement.satisfiedLevel_iff_satisfiedById`), and so is the verdict of `check` when the
claims read carry no assumption (`Requirement.satisfied_iff_satisfiedById`). When
the issuer of the claims starts to give a claim a subject, the requirements that name its id
without a subject stop being met and must be rewritten to name the subject; this is
deliberate. An inventory of claims counts the records for each id and subject
(`ClaimInventory`). Evidence about a subject is never reused implicitly by a derivation:
`deriveFrom` reads only the claims that name no subject (`deriveFrom_filter_no_subject`), and
a conclusion of `derive`, which names none, is at most unknown when a premise names one
(`derive_status_le_unknown`). The explicit forms `deriveAbout` and `deriveFromAbout` state the
subject of the conclusion and name each premise by its id and subject; the conclusion records
those keys, every record with a key is a premise, so a refuted one is not hidden and the
order of the claims does not matter (`deriveFromAbout_refuted`,
`deriveFromAbout_status_perm`). That such a transfer is justified is outside the model and
must itself be a premise. The limits: a subject is a free string, compared as written and not
interpreted; there is no claim about every subject, so a refuted claim fails the requirements
with its id and its own subject and no other (`Requirement.satisfied_cons_of_subject_ne`);
and a conclusion with supports and a requirement on supports carry no subject, so a claim
about a subject becomes a support that is at most unknown
(`Claim.support_status_le_unknown`). The checks of claims, `check` and `checkAllowing`, read
the status of the claim itself and do not go through a support.

A claim may state the range of inputs over which it holds, and a requirement the range over
which it asks: a `Domain`, a list of constraints `lo ≤ variable ≤ hi` on integer variables (a
variable that is not listed is unconstrained). The range is a field of its own, beside the id
and the subject, and stating none is not "every input". A requirement is met when three
conditions hold (`Requirement.SatisfiedWith`, which `check`, the level alone and
`checkAllowing` all instantiate). First, the range of some claim serves it: the claim has the
id and the subject, its range covers the asked one (both state none, or `Domain.sub` places
the asked range inside the stated one), and that claim and every claim with the id and the
subject over the same range reach the level and carry only allowed assumptions. Second, no
refuted claim with the id and the subject applies: one applies unless `Domain.disjoint` places
its range elsewhere than the asked one, so a refuted claim with no range applies to every
range; a requirement for the level `refuted`, which every status reaches, is excepted. Third,
the ranges compared are well-formed (`Domain.wellFormed`, `Requirement.WellRanged`): in the
range that the requirement asks for, and in the range of every claim with the id and the
subject, no variable is constrained twice and no interval is empty. A requirement over a range
that is not well-formed is not met, and a claim with the id and the subject over such a range
makes it not met, whatever that claim says (`Requirement.not_satisfiedWith_of_illFormed`,
`Requirement.not_satisfiedWith_of_illFormed_claim`); the reason reported is
`Refusal.illFormedRange`. What follows:

* records over one range are records about the same inputs, and the weakest decides: a test
  beside a proof over the same range fails a requirement for proven when every supporting
  claim is over that range (`Requirement.not_satisfiedWith_of_not_good`); another range that
  serves still meets it. A record over another range does not defeat a range: a test
  over `[0, 20]` beside a proof over `[0, 10]` leaves a requirement for proven over `[2, 5]`
  met (`Requirement.SatisfiedWith.cons_of_other_range`);
* a refutation that applies fails the requirement whatever supports it, also when its range
  only overlaps the asked one (`Requirement.not_satisfiedWith_of_refutes`,
  `Requirement.not_satisfied_of_refuted`, `Requirement.refutes_of_overlap`), except a
  requirement for the level `refuted`;
* narrowing the asked range to a well-formed range keeps a met requirement met
  (`Requirement.Satisfied.narrow`, `Requirement.SatisfiedAllowing.narrow`);
* evidence is not reused beyond its range: a claim whose range does not cover the asked one
  does not support, a claim with no range does not meet a requirement over a range, and a
  claim over a range does not meet a requirement that asks for none
  (`Requirement.not_satisfiedWith_of_no_claim_over`,
  `Requirement.not_satisfiedWith_of_claims_without_domain`,
  `Requirement.not_satisfiedWith_of_only_claims_over`);
* claims and requirements without ranges keep their verdicts and refusals, with no other
  hypothesis (`Requirement.satisfied_iff_satisfiedByKey`,
  `Requirement.satisfiedLevel_iff_satisfiedByKey`,
  `Requirement.satisfiedAllowing_iff_satisfiedByKey`, `check_met_iff_of_no_domain`,
  `checkAllowing_eq_nil_iff_of_no_domain`, `Requirement.refusals_eq_of_no_domain`). When the
  issuer starts to state the range of a claim, a requirement on it that asks for no range
  stops being met and must be rewritten to ask for one.

The limits. The integers are not interpreted: the issuer and the author of the requirements
share an encoding. `Domain.sub` and `Domain.disjoint` are sufficient tests, sound
(`Domain.sub_sound`, `Domain.disjoint_sound`), and a `false` of either makes the check refuse:
a claim does not support, or a refutation applies. "The same range" is `Domain.same` (each
inside the other by `Domain.sub`), an equivalence (`Domain.same_refl`, `Domain.same_symm`,
`Domain.same_trans`). Its `false` for two equal ranges would be on the accepting side, since
two records that it does not relate are not compared; it gives that answer only when one of the
two ranges is not well-formed (`0 ≤ v ≤ 10` with `5 ≤ v ≤ 20` against `5 ≤ v ≤ 10`, or two
empty ranges written differently). On well-formed ranges `Domain.sub` and `Domain.same` are
complete (`Domain.sub_complete`, `Domain.same_complete`), so `Domain.same` decides whether two
ranges have the same inputs (`Domain.same_iff_of_wellFormed`), and the checks refuse every
other range: two records over equal ranges are compared however the ranges are written, or the
requirement is not met (`Requirement.not_satisfiedWith_of_not_good_of_same_points`,
`Requirement.not_satisfied_of_range_not_recognised`). The cost is that a range must be written
with each variable constrained once and no empty interval, and that an empty range cannot be
stated. That `Domain.disjoint` is complete on well-formed ranges is not proven; its `false` is
on the refusing side. There is no union of ranges: two
claims that cover a range only together do not support a requirement over it. A weaker record
over a wider or narrower range than the one that serves is not read as a contradiction, and
only a refutation is read across ranges. A derivation does not carry evidence beyond its range
either: a conclusion of `derive` or `deriveFrom` states no range and is at most unknown when a
premise states one (`derive_status_le_unknown_of_domain`), and `deriveAbout` and
`deriveFromAbout` state the range of the conclusion, which `Domain.sub` must place inside the
range of every premise, or the conclusion is at most unknown
(`deriveAbout_status_le_unknown`, `deriveAbout_status_le_unknown_of_no_domain`), as it is when
its range or the range of a premise is not well-formed
(`deriveAbout_status_le_unknown_of_illFormed`,
`deriveAbout_status_le_unknown_of_illFormed_premise`); a derivation
names a premise by its id and subject and cannot select a record by its range. Supports and
requirements on supports carry no range (`Claim.support_status_le_unknown_of_domain`). An
inventory counts the records for an id and a subject whatever their ranges, so it detects a
removed record and not a record whose range was rewritten. `Strengthened` and
`StrengthenedPlain` ask that the two claims state the same range, written the same, and
`StrengthenedPlain` that a claim that is not refuted be not replaced by a refuted one.
`deriveAbout` and `deriveFromAbout` take the range of the conclusion as a positional argument
after the subject (`none` for no range), so a call written before ranges does not compile. The
statements that changed are listed in the module documentation of
`Evident.Verification.Assurance`, section "Ranges".

It also defines an interface to binary32 operations (`Binary32Ops`) and a finite model of
IEEE 754 binary32 with round-to-nearest-even on bit patterns (`Binary32.rne`), with its
exactness predicates, comparison and their theorems (`Evident.Numerics.Binary32`). The
compiler names them by their former names in `Evidentc.Target.Binary32`.

Modules come in two levels. Entry modules (`Evident.Contract`, `Evident.Assurance`) are short
imports that export a curated set of short names. Implementation modules
(`Evident.Verification.*`, `Evident.Numerics.*`, `Evident.Computation.*`) hold the canonical
definitions and proofs, named after the module.
The rules for adding and moving modules are in the skill
`.agents/skills/organizing-evident-modules` at the repository root.

The former modules `EvidentStd.Contract` and `EvidentStd.Assurance` keep the old names
(`EvidentStd.*`) as deprecated aliases until no downstream consumer uses them.

It depends on Lean core only. It does not depend on mathlib, so that integer models stay
light, and it does not depend on the generator. How each predicate is represented in a
target language is part of the generator, not of this library.

Its theorems are checked by the Lean kernel alone: a proof may depend on `propext`,
`Classical.choice` and `Quot.sound` only, never on `sorryAx` or on `Lean.ofReduceBool`, which
proofs by native evaluation (`native_decide`, `bv_decide`) add. A result that needs native
evaluation is proved again without it, or stays outside this library.
`tests/library/check.sh` checks this for every theorem.

To use it from a Lake package, require it as a dependency:

```toml
[[require]]
name = "evident"
path = "path/to/std"
```

## License

This directory is licensed separately from the rest of the repository. Every file in it
is licensed under either of

- the Apache License, Version 2.0 ([LICENSE-APACHE](LICENSE-APACHE)), or
- the MIT license ([LICENSE-MIT](LICENSE-MIT)),

at your option (`SPDX-License-Identifier: MIT OR Apache-2.0`). The generator, takakazu,
is licensed under AGPL-3.0-only with the takakazu Output Exception (see `LICENSE` and
`OUTPUT-EXCEPTION.md` at the repository root); those terms do not apply to this directory.
