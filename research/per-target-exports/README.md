# Trial of per-target exports in `Evidentc.GenerationRequest`

This directory is research. It is the trial, in the sense of the placement policy's section
Incubation, of a change to the module `Evidentc/GenerationRequest.lean` on this branch: exports are
identified per output target. Nothing here is placed, and nothing on `main` builds on it. The
route is 3, a branch of this repository with a draft pull request. The base is
`6e531c70cece6e6f861e179bffc7575d46e41d98`, the module as on the branch that places it.

| File | What it is |
| --- | --- |
| `PerTarget.lean` | a neutral two-target fixture (Rust and WESL), 4 accepted cases and the negative controls N1 to N10; its build fails unless each case gives exactly the expected list of violations |
| `Earlier.lean` | the trial of draft pull request #841 (`research/generation-request/Trial.lean` at `b54f31d`), with one mechanical change (N16's list names the target) |
| `Compat.lean` | the theorem that a request whose files all have one target is accepted exactly when the earlier `Valid` holds |
| `mutants.sh` | the mutation check: three mutants of the per-target rules, and a control |
| `PREDICTION.md` | the prediction, written before the module was changed (hash and time below) |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | the Lake package of the trial; it requires evidentc at the repository root by path |

## The change

- **Output target.** A file's output target is the extension of its path (`File.target`), so the
  target is stated once, by the path. It names the language of the file, not where its code runs:
  Rust host code may drive a shader's execution, and a `.rs` file is a Rust output whatever it
  drives. A field `target` on `File` was not added: it would state the target a second time, next
  to the suffix, and need a check that the two agree.
- **Logical export.** One logical export is identified by its emitted name and its source; emitted
  to several targets, it is the same name and source in a file of each. No new type: it is derived
  from `Export` as it is.
- **Contract-glue names are unique per target** (`duplicateGlue target name`), not request-wide.
  Invalid duplicates within one target are still rejected.
- **Roles per (export, target).** A role is stated per file, so per target; an enforcer name binds
  within the export's own target first (`boundGlue`), so the role of the glue it binds to is the
  role in that target.
- **Cross-target links.** When the export's target has no contract glue of that name, the name
  binds to the glue of that name in the other targets: a host-side buffer builder enforcing the
  precondition of a shader item is such a link, and it is accepted. A link is *wrong across
  targets* when two emissions of one logical export in different targets both bind enforcers and
  the contracts of those enforcers differ (`enforcerMismatch`): the precondition of a logical
  export is its source's, which does not depend on the target, so glue that enforces another
  contract in one target is not enforcing that export's precondition. Emissions in files of one
  target are not compared.

## Pre-registration

| file | sha256 | recorded at (UTC) |
| --- | --- | --- |
| `PREDICTION.md` | `204736245195999dafb6b68b0c0a4e7194c529aeaccef42674e1cfe8744a3083` | 2026-12-21T01:41:44Z |

`PREDICTION.md` was written and recorded before the module was changed and before any file of
this directory was compiled. It was not changed afterwards. Two runs of downstream requests,
outside this repository, were pre-registered at the same time in a record that is not published.

Changes after the record, none to a case or an expected list:

- `PerTarget.lean`: the first build stopped at a parse error in the helper `withExport` (an `if`
  continued on a line of its own), so the cases that use it did not run; it was rewritten with a
  local definition. The cases that ran in that build already gave their expected lists.
- `Compat.lean`: one `simp` call needed `and_assoc`; the statements did not change.
- `mutants.sh`: the expectation for M2 was changed after its first run refuted the prediction
  (below).

## Results

Run on x86_64 Linux with Lean v4.36.0, at the base commit with this branch's changes in the
working tree.

| Prediction | Outcome | Status |
| --- | --- | --- |
| module | `lake build Evidentc.GenerationRequest`: success; the `#guard`s hold, among them the earlier ones with `duplicateGlue "rs" "seed"`, and new ones: one logical export in two targets with the same glue names accepted, a role per target, a shader item bound to Rust glue accepted, the own target's test-only glue rejected for an `api` item though the other target's is `api`, and `enforcerMismatch` | as predicted |
| `PerTarget.lean` | `lake build` here: success; good, P1, L1, L2 give `[]`; N1 to N10 give exactly the lists of `PREDICTION.md` | as predicted; tested on these 14 cases only |
| `Earlier.lean` | the 19 cases of the earlier trial give the lists they gave at `b54f31d`, N16 with the target added | as predicted |
| `Compat.lean` | `valid_iff_old` and `check_eq_nil_iff_old` proven; `#print axioms`: `[propext, Classical.choice, Quot.sound]` each | as predicted |
| mutants M0, M1, M3 | M0: the copy elaborates and both trial files pass. M1: first error in `duplicateGlues_eq_nil_iff`; the trial fails at all 14 cases of `PerTarget.lean` and at N16 of `Earlier.lean`. M3: first error in `check_eq_nil_iff`; the trial fails at exactly N5, N6, N9 | as predicted |
| mutant M2 | first error in `boundGlue_sameTarget`; the trial fails at exactly N4, N6, N9 | **refuted in part**: `PREDICTION.md` predicted that the proof would not kill M2; `boundGlue_sameTarget` states the same-target preference that M2 removes, so it does. The trial cases were as predicted. `mutants.sh` now expects this |
| library suite | `bash tests/library/check.sh --update`: exit 0, 2277 theorems (the base's shards list 2272); only the shard `Evidentc.GenerationRequest.txt` changed: 5 lines added (`duplicateGlues_eq_nil_iff`, `enforcerMismatches_eq_nil_iff`, `boundGlue_spec`, `boundGlue_sameTarget`, `Valid.enforcersAgree`), every axiom standard. Then `bash tests/library/check.sh`: exit 0 | **refuted in part**: three existing lines also changed, the projections `Valid.glueNodup`, `Valid.enforced` and `Valid.apiEnforcedByApi`, from no axiom to `[propext, Classical.choice, Quot.sound]` (their statements now mention `boundGlue` and `glueNamesIn`); the prediction said the shard only gains 5 lines |
| lint | `python3 -I scripts/lint-experiments.py --strict .`: exit 0 | as predicted |

The module imports `Lean` only.

## What the trial does not show

That the extension of a path is the right notion of an output target for every consumer (two
crates or modules of one language share a target here: see the pull request); that an
`enforcedBy` link, within a target or across targets, is right (it is stated, not derived); that
glue of another target really stands between an export and its callers; that a generator consumes
a request (none does).
