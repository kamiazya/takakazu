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
   Use `abbrev` for definitions and types, and `theorem` with the type `type_of% @New` for theorems (a theorem needs its statement written out).
   - **Constructors** get `abbrev` aliases with `match_pattern` as well, so that `Old.Type.ctor` still works in terms and patterns.
   - **Fields and other functions on a moved type** take the old type for the argument that dot notation fills, so that `c.field` still works on a value of the old type:
     ```lean
     @[deprecated Evident.Verification.Assurance.Requirement.holds (since := "YYYY-MM-DD")]
     abbrev EvidentStd.Assurance.Requirement.holds (a0 : _) (self : EvidentStd.Assurance.Requirement) :=
       @Evident.Verification.Assurance.Requirement.holds a0 self
     ```
     A plain `abbrev Old.Type.f := @New.Type.f` breaks dot notation on values of the old type.
   - **Test the old spellings** in `tests/library/EntryModules.lean`: a constructor, a pattern, a field and dot notation.
3. **Migrate every consumer in this repository** (Evidentc, governance, tests, experiments, scripts that name modules) to the new names in the same pull request. Leave no deprecation warning in this repository. `tests/library/boundary.py` rejects an import of `EvidentStd` in Evident and Evidentc; for governance, tests and experiments, search for the old names before you open the pull request.
4. **Update the axiom shards in `tests/library/axioms/`** with `bash tests/library/check.sh --update`. The diff shows the new names and the aliases, in the shard of each module they are now declared in; a shard of a module that no longer declares theorems is removed.
5. **Remove the aliases only after every downstream consumer has moved,** in a separate pull request that says which consumers were checked.

Generated files that embed names (manifests, reports) must regenerate to the same bytes, or the
pull request explains each difference.

**Exception: a move out of Evidentc whose names are used in many places.** When the moved names
are written in many files, often as short names inside `namespace Evidentc`, and many of those
files need mathlib, the old names may instead be kept by `export` in the old namespace (as
`Evidentc/Target/Binary32.lean` does for `Evident.Numerics.Binary32`). An exported name is the
same constant, so `rw`, `simp` and instances keep working, where an `abbrev` or `theorem` alias is
a different constant; and it gives no deprecation warning. Steps 2 and 3 then become: export
every public name, check in `tests/library/EntryModules.lean` that each old name resolves to the
same constant, and migrate the consumers in later pull requests, before the export is deprecated.
The pull request names the exception and why.
