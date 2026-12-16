# Dependencies and axioms

## Imports

- **No dependency on Evidentc.** Evident must be usable without Evidentc: no import of Evidentc, at any depth.
- **No cycles.** Lean rejects cyclic imports anyway. Also keep the area structure acyclic, so that a lower-level module never imports a higher-level one.
- **Allowed imports:** Lean core (`Init`, `Std`, `Lean`) and Evident itself. A module that needs another library (Mathlib, Batteries, CSLib, ...) needs a decision. Isolate it in its own module or package, so that the light entry modules and the contract and assurance closure stay free of it.
- **License boundaries are unchanged.** Moving code does not change its license. Do not move code across a license boundary without a review.

`tests/library/boundary.py` checks the allowed imports and the lakefile requirements. Change
it in the same pull request when a decision allows a new dependency.

## Axioms

Every theorem of Evident is checked by the Lean kernel alone. It may depend on `propext`,
`Classical.choice` and `Quot.sound`, and never on:

- `sorryAx`, which comes from an unfinished proof;
- `Lean.ofReduceBool`, or the auxiliary axioms that `native_decide` and `bv_decide` add.

A result whose only proof uses native evaluation is either proved again without it, for example
with `decide` on a smaller statement or a structural proof, or stays outside Evident (in
Evidentc, which may name such theorems in `tests/library/native.txt`, or downstream). Never add
an Evident theorem to `native.txt`; the check fails on it.

`tests/library/check.sh` lists the axioms of every theorem, private ones included, and compares
them, module by module, with the committed shards in `tests/library/axioms/`.
`scripts/check-axioms.py` then checks their aggregate against the allowed axioms, and only
then is it published as `tests/library/axioms.txt` (generated, not committed).
