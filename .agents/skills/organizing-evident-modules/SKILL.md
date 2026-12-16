---
name: organizing-evident-modules
description: Use when adding, moving, renaming or splitting Lean modules of the Evident library, deciding whether a definition or proof belongs in Evident, in Evidentc, downstream or in an archived record, creating a short entry module such as Evident.Random, or reviewing a pull request that changes Evident's module layout, imports or public names. Gives the responsibility boundary with Evidentc, the hybrid layout of entry and implementation modules, the naming and export rules, the dependency and axiom rules, and the checks to run.
---

# Organizing Evident modules

Evident holds reusable, target-independent definitions, reference algorithms, laws, contracts
and their proofs. Evidentc, the compiler, builds on it. These rules keep Evident small,
acyclic and light to import, and keep its public names stable while files move.

## Steps

1. **Decide whether it belongs in Evident at all.** Check the owner first. Evident takes
   target-independent semantics with a demonstrated consumer. Representation, IR, lowering and
   code generation go to Evidentc. Application-specific mathematics stays downstream. A result
   with no clear reuse becomes an archived record. Search Lean core, Std, Batteries and Mathlib
   first, and move a result out of an experiment only as `docs/placement-policy.md` allows
   (see AGENTS.md).
   → [Where a result belongs](resources/boundary.md)
2. **Choose the implementation module.** Put the canonical definition, with its proofs, in a
   responsibility-based module (for example `Evident.Verification.Contract` or
   `Evident.Algorithms.Random.Xorshift32`). Name declarations after that module. Import every
   new module from the root `std/Evident.lean`. Do not create empty modules or catch-all
   directories.
   → [Layout and names](resources/layout.md)
3. **Add or extend an entry module only for a concrete consumer.** An entry module such as
   `Evident.Contract` imports implementation modules and `export`s a curated set of short
   names. Implementation modules never import entry modules.
   → [Entry modules](resources/entry-modules.md)
4. **Check the dependencies and axioms.** Evident never imports Evidentc. Mathlib and other
   heavy libraries stay out of the light entry modules. No proof depends on `sorryAx` or on
   `Lean.ofReduceBool` (`native_decide`, `bv_decide`).
   → [Dependencies and axioms](resources/dependencies.md)
5. **Keep old names working when you move or rename.** Leave a deprecated alias for every
   public name that moves. Migrate the consumers in this repository in the same pull request.
   → [Moving and renaming](resources/moving.md)
6. **Run the checks, and fix until they pass.** Do not open the pull request before they pass.
   ```sh
   bash tests/library/check.sh            # boundary, entry-module rule, build, axioms
   bash tests/library/check.sh --update   # after reviewing an intended change of axioms
   ```
   Review the diff of `tests/library/axioms/`, one shard per module (`<Module>.txt`). Every
   added, removed, renamed or moved theorem, every new or removed shard, and every change of
   axioms, must be intended. A moved theorem leaves one shard and enters another.
7. **Record what you did not do.** In the pull request, list the abstractions you rejected and
   why, and any measured dependency, build or proof cost.

## Sources

The rules come from the architecture decision in
[Adopt a Lean-first Evident / Evidentc architecture](https://github.com/kamiazya/takakazu/issues/604)
and the validation criteria in
[Investigate composable mathematical libraries](https://github.com/kamiazya/takakazu/issues/516). When this skill and those
issues disagree, the issues win. Update the skill in the same pull request.
