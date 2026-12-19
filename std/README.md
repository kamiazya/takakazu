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
records without comparing them. Conclusions and the premises of a derivation are still looked
up as the first with an id, so repeated conclusion ids are not covered. A conclusion can
have several independent supports (for example a proof
under named assumptions and a test on a stated range); a requirement is met when one of them
meets it and none of them is refuted. Adding a support that is not refuted never turns a met
requirement into an unmet one; adding a refuted support makes every requirement on that
conclusion unmet, since a refutation is evidence that the conclusion is false.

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
