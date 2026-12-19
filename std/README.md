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
