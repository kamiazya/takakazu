# evident

evident is the Lean library of reusable definitions, contracts, assurance and their proofs,
under the namespace `Evident`. It defines the contract language
(`Evident.Verification.Contract`): what `requires` and `ensures` mean, which predicates a
contract can name, and the soundness statement that a model proves to discharge its contract.
It also defines the assurance model (`Evident.Verification.Assurance`): the statuses of a claim
(proven, tested, assumed, unknown, refuted) and their partial order, how the status and
assumptions of a conclusion follow from its premises, and the check of a set of claims against
a requirement profile. A requirement reads every claim with its id: when two claims share an
id, the weakest decides, so a refuted claim fails the requirement wherever it stands. A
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
alone needs only `StrengthenedPlain` (`check_mono_plain`).

A claim cannot say that its assumptions are not known: an empty
list reads as "none", so a caller that may not know them refuses such a claim before this
check. The check
reads the claims it is given and cannot see that one was removed; checked against an inventory
(the issuer's count of the records for each id), a removal is detected, and against an
inventory that the full records match, removing a claim or a support never turns an unmet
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
nor tested allowing another name. `derive` is unchanged and is the flattened view: its status is
never above that of `deriveUnder` (`combineStatus_le_combineStatusUnder`), and it is what
`Claim.flatStatus` reads from the conclusion of `deriveUnder` when every premise that names an
assumption is assumed (`flatStatus_deriveUnder`); for other premises the flat status is at most
the status of `derive` (`flatStatus_deriveUnder_le`), and no function of the conclusion gives
that status exactly (`not_exists_flat_of_deriveUnder`). Two properties are proven. The
assumptions are kept while the level is handled: the conclusion carries exactly what its
premises carry (`mem_deriveUnder_carried`), and with at least one premise it reaches a level
exactly when every premise is assumed or reaches it (`le_combineStatusUnder_iff`), so a refuted
premise gives refuted and an unknown premise at most unknown. An assumption that is not allowed
is never an unconditional guarantee: the plain `check` refuses the conclusion when a premise
carries an assumption (`Requirement.not_satisfied_deriveUnder`), `checkAllowing` refuses it when
a premise carries one outside the allowed list
(`Requirement.not_satisfiedAllowing_deriveUnder`), and allowing a name never raises the level
(`Requirement.SatisfiedAllowing.le_premise_of_deriveUnder`); the two conditions together are
exact (`Requirement.satisfiedAllowing_deriveUnder_iff`). `deriveFromUnder` takes the premises
from a list of claims by their ids, and reads every claim with a named id, not the first: a
refuted record under the id of a premise gives refuted wherever it stands
(`deriveFromUnder_refuted`), a named id without a claim gives no conclusion
(`deriveFromUnder_eq_none_iff`), and the result does not depend on the order of the claims
(`deriveFromUnder_perm`) or on the order or repetition of the ids
(`deriveFromUnder_congr_ids`). A conclusion of `deriveUnder` names no subject and states no
range, so it is at most unknown when a premise names a subject or states a range
(`deriveUnder_status_le_unknown`, `deriveUnder_status_le_unknown_of_domain`); there is no
derivation under named assumptions about a subject or over a range. Four limits. The status
of a conclusion of `deriveUnder`, read alone, is not a guarantee:
the level-only reading (`Requirement.SatisfiedLevel`, `Requirement.holdsLevel`) accepts it, so
the conclusion from one assumed premise `h`, which is proven under `h`, reaches the level proven
there, while `check` refuses it and `checkAllowing` accepts it only when `h` is allowed. For a
claim built by `derive` from claims read from a manifest the status alone was a safe reading,
since an assumption lowered it; for `deriveUnder` it is not, and `derive` applied to a
conclusion of `deriveUnder` keeps proven or tested with the names: it does not flatten. `check`
and `checkAllowing` are the readings that are guarantees. A manifest of evidentc
has no field for assumptions, so a claim built with `deriveUnder` must not be written to a
manifest by its status alone, which would read as a guarantee without conditions: write
`Claim.flatStatus`, or keep the claim and check it with `checkAllowing`; nothing enforces this.
An assumption is a string, and nothing checks that a name a requirement allows denotes the
assumption that the reader has in mind. Removing a refuted premise raises the status of the
conclusion, as for `derive`: a derivation reads the premises it is given.

A claim and a requirement may name a subject: what the claim is about, for example a model or
the code generated from it. The key of a requirement is the pair of its id and its subject,
matched exactly (`Requirement.Reads`): a requirement that names a subject reads only the
claims about that subject, and a requirement that names none reads only the claims that name
none, so a proof about a model does not meet a requirement on the generated code
(`Requirement.not_satisfied_of_no_claim_about`), and a claim about some subject does not meet
a requirement that does not say which subject it means
(`Requirement.not_satisfied_of_only_claims_about`). Claims and requirements without a subject
keep the verdict of the reading by id alone: for the level
(`Requirement.satisfiedLevel_iff_satisfiedById`), and for `check` when no claim with the id
carries an assumption (`Requirement.satisfied_iff_satisfiedById`). When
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
(`Claim.support_status_le_unknown`).

A claim may state the range of inputs over which it holds, and a requirement the range over
which it asks for the claim: a `Domain`, a box given as a list of variable names with closed
intervals of integers (an unlisted variable is unconstrained). The range is a field of its
own, beside the id and the subject. Of the claims with a requirement's id and subject, those
whose range covers the asked one support it (`Requirement.Supports`): a requirement with no
range is supported by the claims with no range, and a requirement over `D` by the claims over
some `E` with `D.sub E`. A requirement is met when some claim supports it, every supporting
claim reaches its status and carries no assumption that the requirement does not allow (none
for `check`, the listed names for `checkAllowing`; the status is the claim's own, also when
the claim names a subject or states a range), and no refuted claim with its id and subject
applies; a refuted
claim applies unless its range is provably elsewhere (`D.disjoint E`), so a refuted claim
with no range applies to every range (`Requirement.not_satisfied_of_refuted`,
`Requirement.not_satisfied_of_refuted_no_domain`). Evidence is
never reused beyond its range: a claim over a range that does not cover the asked one does not
support, a claim with no stated range is not read as a claim over every input, and a claim
over a range does not meet a requirement that asks for none
(`Requirement.not_satisfied_of_no_claim_over`,
`Requirement.not_satisfied_of_claims_without_domain`,
`Requirement.not_satisfied_of_only_claims_over`); a met requirement over a range has a claim
that reaches its status over a range containing every point of the asked one
(`Requirement.Satisfied.exists_covering`). Claims and requirements without ranges keep their
verdicts (`Requirement.satisfiedLevel_iff_satisfiedByKey` for the level, and
`Requirement.satisfied_iff_satisfiedByKey` for `check` when no claim that the requirement
reads carries an assumption), and when the issuer starts to state the
range of a claim, a requirement on it that asks for no range stops being met and must be
rewritten to ask for one. A derivation does not carry evidence beyond its range either: a
conclusion of `derive` or `deriveFrom` states no range and is at most unknown when a premise
states one (`derive_status_le_unknown_of_domain`), and the explicit forms state the range of
the conclusion, which must be inside the range of every premise, or the conclusion is at most
unknown (`deriveAbout_status_le_unknown`); a premise that states no range does not support a
conclusion over a range (`deriveAbout_status_le_unknown_of_no_domain`), and a premise that
holds for every input is issued over the range with no constraint, `some ⟨[]⟩`. The limits:
the integers are
not interpreted (the issuer and the author of the requirements share an encoding, for example
an order key for a binary32 input); `Domain.sub` and `Domain.disjoint` are sufficient tests,
sound (`Domain.sub_sound`, `Domain.disjoint_sound`) and not complete, and a wrong answer
makes the check refuse; there is no union of ranges, so two claims that cover a range only
together do not support a requirement over it; every supporting claim must reach the status,
so a weaker claim over a wider range fails the requirement, and narrowing the asked range can
turn a met requirement into an unmet one (`Requirement.narrowing_can_fail`,
`Requirement.Satisfied.narrow`); a reading per range, which compares only records whose
ranges are inside one another, is the known alternative and is not what the model does; the
ranges of the premises of a derivation are not intersected, and a derivation names a premise
by its id and subject, so it cannot select a record by its range, and a refuted record over a
range elsewhere makes the conclusion refuted; supports and requirements on supports carry no
range; and an inventory counts the records for an id and a subject whatever their ranges, so
a refuted record whose range is changed to one elsewhere keeps the count.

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
