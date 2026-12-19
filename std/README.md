# evident

evident is the Lean library of reusable definitions, contracts, assurance and their proofs,
under the namespace `Evident`. It defines the contract language
(`Evident.Verification.Contract`): what `requires` and `ensures` mean, which predicates a
contract can name, and the soundness statement that a model proves to discharge its contract.
It also defines the assurance model (`Evident.Verification.Assurance`): the statuses of a claim
(proven, tested, assumed, unknown, refuted) and their partial order, how the status and
assumptions of a conclusion follow from its premises, and the check of a set of claims against
a requirement profile. A requirement reads every claim with its id: when two claims share an
id, the weakest decides, so a refuted claim fails the requirement wherever it stands. The check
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

A claim and a requirement may name a subject: what the claim is about, for example a model or
the code generated from it. The key of a requirement is the pair of its id and its subject,
matched exactly (`Requirement.Reads`): a requirement that names a subject reads only the
claims about that subject, and a requirement that names none reads only the claims that name
none, so a proof about a model does not meet a requirement on the generated code
(`Requirement.not_satisfied_of_no_claim_about`), and a claim about some subject does not meet
a requirement that does not say which subject it means
(`Requirement.not_satisfied_of_only_claims_about`). Claims and requirements without a subject
keep the verdict of the reading by id alone (`Requirement.satisfied_iff_satisfiedById`). When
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
claim reaches its status, and no refuted claim with its id and subject applies; a refuted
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
verdicts (`Requirement.satisfied_iff_satisfiedByKey`), and when the issuer starts to state the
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
(`Evident.Verification.*`, `Evident.Numerics.*`) hold the canonical definitions and proofs,
named after the module.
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
