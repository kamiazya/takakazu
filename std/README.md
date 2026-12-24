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

Derivation under named assumptions. `derive` counts an assumed premise twice: it lowers the
status of the conclusion (proven with assumed is assumed, tested with assumed is unknown) and it
carries the id of the premise as a named assumption. Tested evidence that relies on a named
assumption is then unknown, and no requirement "tested, allowing that assumption" can be met.
`deriveUnder` counts an assumed premise once, as a name: the status of its conclusion is the
meet of the statuses of the premises that are not assumed (`combineStatusUnder`), and the
assumptions are those of `derive`. Premises that are all assumed give proven under their names,
and no premise gives unknown. So a tested premise and the assumed premise `h` give
"tested, under `h`", which meets `{ claim := "x", required := .tested, allowed := ["h"] }`
under `checkAllowing`, and meets neither the plain `check` at tested, nor proven allowing `h`,
nor tested allowing another name. `derive`, `deriveAbout`, `deriveFrom` and `deriveFromAbout`
are unchanged. `derive` is the flattened view: its status is never above that of `deriveUnder`
(`combineStatus_le_combineStatusUnder`), and it is what `Claim.flatStatus` reads from the
conclusion of `deriveUnder` when every premise that names an assumption is assumed and no
premise has the id of the conclusion (`flatStatus_deriveUnder`); for other premises the flat
status is at most the status of `derive`
(`flatStatus_deriveUnder_le`), and no function of the conclusion gives that status exactly
(`not_exists_flat_of_deriveUnder`).

Two properties are proven. The assumptions are kept while the level is handled: the conclusion
carries exactly what its premises carry (`mem_deriveUnder_carried`), and with at least one
premise, none of which has the id of the conclusion, it reaches a level exactly when every
premise is assumed or reaches it, and no premise names a subject or states a range unless the
level is unknown or refuted (`le_deriveUnder_status_iff`); a refuted premise gives refuted and
an unknown premise at most unknown (`deriveUnder_status_le`, `combineStatusUnder_le`). An
assumption that is not allowed is never an unconditional guarantee: the plain
`check` refuses the conclusion when a premise carries an assumption
(`Requirement.not_satisfied_deriveUnder`), `checkAllowing` refuses it when a premise carries
one outside the allowed list (`Requirement.not_satisfiedAllowing_deriveUnder`), and allowing a
name never raises the level (`Requirement.SatisfiedAllowing.le_premise_of_deriveUnder`); the
conditions together are exact (`Requirement.satisfiedAllowing_deriveUnder_iff`). These
theorems are about the requirements on the id of the conclusion that name no subject and ask
for no range, and they hold whatever the other claims say: such a requirement is supported only
by claims that state no range, so no record over another range can serve in place of the
conclusion (`Requirement.sameRange_deriveUnder`). For the other requirements two statements are
proven. The conclusion supports no requirement that names a subject or asks for a range, so
alone it satisfies none (`Requirement.not_supports_deriveUnder`,
`Requirement.not_satisfiedWith_singleton_deriveUnder`). And for every requirement, whatever
else is in the list, a conclusion with a premise that carries an assumption never serves it
under the plain condition, and one with a premise that carries an assumption outside the
allowed list never serves it under that list (`Requirement.not_serves_deriveUnder_of_carried`,
`Requirement.not_serves_deriveUnder_of_not_allowed`). These exclude that the conclusion is the
claim by which a requirement is met; another claim of the list may still serve the
requirement, and that is a guarantee of that claim, not of the conclusion.

A premise with the id of the conclusion is refused. It makes
the conclusion of `deriveUnder` at most unknown, still carrying the names
(`deriveUnder_status_le_unknown_of_self`), and `deriveFromUnder` gives no conclusion when the
id of the conclusion is among the ids named (`deriveFromUnder_eq_none_of_self`). So the
conclusion `x` from the assumed premise `x` is unknown, and the requirement "`x`, proven,
allowing `x`" is not met by it.

Subjects and ranges. This derivation is for claims that name no subject and state no range. The
conclusion of `deriveUnder` has neither, and a premise that names a subject or states a range
makes it at most unknown (`deriveUnder_status_le_unknown`,
`deriveUnder_status_le_unknown_of_domain`), as for `derive`. `deriveFromUnder` takes the
premises from a list of claims by their ids. It gives no conclusion when a named id has no
claim without a subject, and, the case of the conclusion's own id among the ids apart, exactly
when `deriveFrom` gives none (`deriveFromUnder_eq_none_iff`,
`deriveFromUnder_eq_none_iff_deriveFrom`): a claim about a subject is not a premise by its id
alone. It reads every claim with a named id, whatever its
subject and its range: a refuted record under the id of a premise gives refuted wherever it
stands (`deriveFromUnder_refuted`), a record about a subject or over a range gives at most
unknown (`deriveFromUnder_status_le_unknown`), and the result does not depend on the order of
the claims (`deriveFromUnder_perm`) or on the order or repetition of the ids
(`deriveFromUnder_congr_ids`). In this it is stricter than `deriveFrom`, which does not read a
claim about a subject. A derivation under named assumptions whose conclusion is about a
subject or over a range is not defined.

Six limits. The status of a conclusion of `deriveUnder`, read alone, is not a guarantee: the
conclusion from one assumed premise `h` is proven under `h`. The definitions that accept a
claim by its status without reading what it carries (`Requirement.SatisfiedLevel`,
`Requirement.holdsLevel`, `Requirement.SatisfiedById`) accept it at the level proven, while
`check` refuses it and
`checkAllowing` accepts it only when `h` is allowed. For a claim built by `derive` from claims
read from a manifest the status alone was a safe reading, since an assumption lowered it; for
`deriveUnder` it is not, and `derive` applied to a conclusion of `deriveUnder` keeps proven or
tested with the names: it does not flatten. `check`, `checkAllowing` and their inventory forms
are the readings that are guarantees. Generated output has no field for the names: a manifest
of evidentc records a claim with a status and no assumptions. No generator may therefore emit a
claim built with `deriveUnder` that carries a name, since its status alone would read as a
guarantee without conditions; the single status that may be written is `Claim.flatStatus`,
which is never above the status that `derive` gives (`flatStatus_deriveUnder_le`) and at most
assumed for a claim that carries a name (`Claim.flatStatus_le_assumed`). The flattened record
is another record than the conclusion: "tested, under `h`" flattens to unknown, and a plain
requirement for unknown is met by the flattened record while the plain `check` refuses the
conclusion itself. Nothing enforces this. A premise with another id that names the id of the
conclusion among its assumptions is not seen, in one step or more: from a proven premise that
names `x`, the conclusion `x` is proven under `x`; and from
the assumption `y`, the conclusion `x` is proven under `y`, and from that `x` the conclusion
`y` is proven under `y`, which the requirement "`y`, proven, allowing `y`" accepts. Either
step of such a cycle can be `derive`: `derive` of `y` from that `x` is proven under `y` too.
With `derive` at both steps the two conclusions are assumed, since `derive` lowers the status
by an assumed premise. `checkAllowing` does not check a list
of claims for cycles; with it the caller has to derive in an order in which no
conclusion rests on itself, for example by giving every conclusion an id that no earlier claim
has or carries. The plain `check` refuses every conclusion that carries its own id, because it
carries a name; only a requirement that itself allows that name accepts it. `checkAllowing` does
not look up the status of an assumption that it allows: allowing
a name is the decision of the requirement, and with a refuted record of `h` in the same list
the conclusion built by `deriveUnder` from the assumed premise `h` still meets "proven,
allowing `h`". A caller that wants "allowed and not refuted" derives with `deriveFromUnder`
from the full list, which reads every record with the id `h`, whatever it is about, and then
gives refuted (`deriveFromUnder_refuted`). A requirement added on `h` is narrower: it reads
only the records with the id `h` and the subject of that requirement, and it has to ask for a
level above refuted, since a requirement for refuted is met by a refuted claim. An assumption
is a string, and nothing checks that a name a requirement
allows denotes the assumption that the reader has in mind. Removing a refuted premise raises
the status of the conclusion, as for `derive`: a derivation reads the premises it is given.
The limits that an example can show have a `#guard` at the end of the module.

`checkAllowingStrict` is the stricter entry for a user who opts in, beside `checkAllowing`,
which keeps its meaning. It follows the assumption names that the records a requirement reads
carry, through the records that name them, and fails the requirement when a reached name is
not allowed, has a refuted record, has no record about the requirement's subject that covers
its range, or lies on a cycle. It goes by names only: two assumptions with the same name and
different propositions are not told apart, and premises that carry no name are not followed.
Deleting a record can still make it accept, which is what an inventory of the expected records
has to catch.

Relying on a named assumption `b` involves five responsibilities: (a) the requirement allows
`b`; (b) a record of `b` exists; (c) a record of `b` is about the requirement's subject over a
range that covers the asked one; (d) no record of `b` is refuted and `b` is on no cycle; (e)
the proposition that `b` stands for holds. The module states (a) to (d) as predicates and proves
which entry checks which ("entry"); the rest the caller guarantees ("caller"):

| | (a) name allowed | (b) record exists | (c) record covers subject and range | (d) no refutation, no cycle | (e) proposition holds |
| --- | --- | --- | --- | --- | --- |
| `checkAllowing` | entry, for the names that the claims read over the serving range carry | caller | caller | caller | caller |
| `checkAllowingStrict` | entry, for every name reached | entry, any status | entry, any status | entry, refutation by id only | caller |

`check` allows no name. No entry checks (e): a claim holds a name, a status and a statement as
text, not a proposition, and the strict entry accepts a record of the status `unknown` whose
statement is false; (b) and (c) do not read the status, so a record of any status but `refuted`
can ground a name, if it covers the subject and range. Its refutation test reads the id and the status of a record, not its subject
or range, so it can refuse more than needed, and accepts only when no refuted record of the name
is in the list. `Requirement.refusals` explains `checkAllowing` only: a requirement that fails
only the strict entry has no reason in it.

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
