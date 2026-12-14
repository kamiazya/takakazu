# evident-std

evident-std (a working name until the final public name is chosen) is the Lean library
that model authors import. It defines the contract language: what `requires` and
`ensures` mean, which predicates a contract can name, and the soundness statement that a
model proves to discharge its contract. It also defines the assurance model
(`EvidentStd.Assurance`): the statuses of a claim (proven, tested, assumed, unknown,
refuted) and their partial order, how the status and assumptions of a conclusion follow
from its premises, and the check of a set of claims against a requirement profile. A
conclusion can have several independent supports (for example a proof under named
assumptions and a test on a stated range); a requirement is met when one of them meets it
and none of them is refuted. Adding a support that is not refuted never turns a met
requirement into an unmet one; adding a refuted support makes every requirement on that
conclusion unmet, since a refutation is evidence that the conclusion is false. Its Lean
namespace is `EvidentStd`.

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
name = "evident-std"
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
