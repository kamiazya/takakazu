# Moving and renaming

A move changes the module path and the canonical names. Consumers outside this repository may
still use the old names, so moves are done in this order, in one pull request:

1. **Move the declarations** to the new implementation module and rename them to its namespace. Change only names, namespaces, imports and docstrings, not statements or proofs.
2. **Keep the old module as a compatibility module.** It imports the new module and declares a deprecated alias for each public name:
   ```lean
   @[deprecated Evident.Verification.Assurance.check (since := "YYYY-MM-DD")]
   abbrev EvidentStd.Assurance.check := @Evident.Verification.Assurance.check
   @[deprecated Evident.Verification.Assurance.check_met_iff (since := "YYYY-MM-DD")]
   theorem EvidentStd.Assurance.check_met_iff : type_of% @Evident.Verification.Assurance.check_met_iff :=
     @Evident.Verification.Assurance.check_met_iff
   ```
   Use `abbrev` for definitions and types, and `theorem` with the type `type_of% @New` for theorems (a theorem needs its statement written out). Constructors and fields are reached through the aliased type. A fully qualified constructor name such as `Old.Type.ctor` does not survive, so say so in the pull request.
3. **Migrate every consumer in this repository** (Evidentc, governance, tests, experiments, scripts that name modules) to the new names in the same pull request. A deprecation warning left in this repository is a failure.
4. **Update `tests/library/axioms.txt`** with `bash tests/library/check.sh --update`. The diff shows the new names and the aliases.
5. **Remove the aliases only after every downstream consumer has moved,** in a separate pull request that says which consumers were checked.

Generated files that embed names (manifests, reports) must regenerate to the same bytes, or the
pull request explains each difference.
