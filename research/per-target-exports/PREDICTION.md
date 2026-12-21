# Prediction: per-target exports in `Evidentc.GenerationRequest`

Written before the module is changed and before any file of this directory is compiled. The
base is `6e531c70cece6e6f861e179bffc7575d46e41d98` (the module as on the branch that places it).

## The change (decided before the run)

1. **A file's output target is the suffix of its path**: `File.target f` is the extension of
   `f.path` (`System.FilePath.extension`, Lean core), or `""` when it has none. No field is
   added, so the target is stated once (by the path the generator writes). It names the language
   of the file, not where its code runs.
2. **Contract-glue names are unique per target**, not request-wide: two contract-glue exports
   with one name in files of one target are rejected (`duplicateGlue target name`, reported once
   per occurrence); the same name in files of two targets is accepted.
3. **An enforcer link binds within the export's target first**: the name `g` in `enforcedBy` of
   an export of a file of target `t` binds to the contract glue named `g` in files of `t` when
   there is any, and only otherwise to the contract glue named `g` in the other targets (a host
   buffer builder for a shader item, for example). `missingEnforcer` when it binds to nothing;
   `testOnlyEnforcer` when the export is `api` and every bound glue is test-only. Roles are
   therefore read per (export, target).
4. **A wrong contract link across targets is rejected**: a logical export is identified by its
   emitted name and its source (one logical export emitted to several targets is the same
   name and source in several files). When two emissions of one logical export in files of two
   different targets both bind enforcers, the contracts of their bound enforcers must be the
   same set; otherwise each such emission is reported once (`enforcerMismatch file name`).
   Emissions in files of one target are not compared, so a request whose files all have one
   target is judged as before.
5. `check` keeps its clauses in order, with the duplicate-glue clause per target in place of the
   request-wide one, and the new clause last. `Valid` changes in `glueNodup`, `enforced` and
   `apiEnforcedByApi`, and gains `enforcersAgree`. Names fixed now: `File.target`, `targets`,
   `glueIn`, `glueNamesIn`, `boundGlue`, `contractsOf`, `duplicateGlues`,
   `enforcerMismatches`; new theorems `duplicateGlues_eq_nil_iff`,
   `enforcerMismatches_eq_nil_iff`, `boundGlue_spec` (every bound export is contract glue of
   that name), `boundGlue_sameTarget` (when the target has glue of that name, every bound export
   is glue of that target). `glueNames` and `apiGlueNames` stay.

## Fixture of `PerTarget.lean`

Declarations `Demo.Rng.next`, `Demo.Rng.seedContract`, `Demo.Mix.steps`, `Demo.Mix.contract`,
`Demo.Range.contract` (all `def`). Files, in order:

| # | path | exports (name, source, role, enforcedBy) |
| --- | --- | --- |
| 0 | `src/lib.rs` | `rng_next` decl `Rng.next` api [`seed_lo`]; `seed_lo` glue `Rng.seedContract` api; `seed_hi` glue `Rng.seedContract` api; `step` decl `Mix.steps` api [`step_seed`]; `step_seed` glue `Mix.contract` api |
| 1 | `src/host.rs` | `gpu_seed` glue `Mix.contract` api |
| 2 | `src/rng.wesl` | `rng_next` decl `Rng.next` api [`seed_lo`]; `seed_lo` glue `Rng.seedContract` api; `seed_hi` glue `Rng.seedContract` testOnly; `step` decl `Mix.steps` testOnly [`gpu_seed`] |
| 3 | `src/vectors.txt` | none |

Hand-written: `Cargo.toml`, `src/tests.rs`. The tree of every case is the case's generated paths
followed by the hand-written list.

## Predictions (exact lists of `checkInEnv`)

| Case | Change from the fixture | Expected |
| --- | --- | --- |
| good | none (same glue names in both targets; `seed_hi` api in Rust, test-only in WESL; WESL `step` bound to Rust host glue) | `[]` |
| P1 | WESL `seed_lo` removed (WESL `rng_next` binds the Rust `seed_lo`) | `[]` |
| L1 | two more files `src/a.rs` [`only` decl `Rng.next` api [`seed_lo`]] and `src/b.rs` [`only` decl `Rng.next` api [`step_seed`]] (one target: not compared) | `[]` |
| L2 | Rust `seed_lo` removed (Rust `rng_next` binds the WESL `seed_lo`) | `[]` |
| N1 | `seed_lo` (glue `Rng.seedContract`, api) also in `src/host.rs` | `[duplicateGlue "rs" "seed_lo", duplicateGlue "rs" "seed_lo"]` |
| N2 | a second `seed_hi` (glue, testOnly) in `src/rng.wesl` | `[duplicateName "src/rng.wesl" "seed_hi", duplicateName "src/rng.wesl" "seed_hi", duplicateGlue "wesl" "seed_hi", duplicateGlue "wesl" "seed_hi"]` |
| N3 | WESL `step` names `gpu_sed` | `[missingEnforcer "src/rng.wesl" "step" "gpu_sed"]` |
| N4 | WESL `seed_lo` test-only (the Rust one stays api) | `[testOnlyEnforcer "src/rng.wesl" "rng_next" "seed_lo"]` |
| N5 | `gpu_seed`'s contract is `Range.contract` | `[enforcerMismatch "src/lib.rs" "step", enforcerMismatch "src/rng.wesl" "step"]` |
| N6 | WESL `seed_lo`'s contract is `Range.contract` | `[enforcerMismatch "src/lib.rs" "rng_next", enforcerMismatch "src/rng.wesl" "rng_next"]` |
| N7 | WESL `step` api and `gpu_seed` test-only | `[testOnlyEnforcer "src/rng.wesl" "step" "gpu_seed"]` |
| N8 | WESL `seed_hi` names itself | `[selfEnforcer "src/rng.wesl" "seed_hi"]` |
| N9 | WESL `seed_lo`'s contract is `Demo.Rng.seedContrakt` (not in the environment) | `[notExportable Demo.Rng.seedContrakt, enforcerMismatch "src/lib.rs" "rng_next", enforcerMismatch "src/rng.wesl" "rng_next"]` |
| N10 | `src/rng.wesl` renamed `src/rng.rs` (one target) | `[duplicateGlue "rs" "seed_lo", duplicateGlue "rs" "seed_hi", duplicateGlue "rs" "seed_lo", duplicateGlue "rs" "seed_hi"]` |

N1 to N10 are the negative controls (10). The module at the base would reject `good` (request-wide
glue names); that is not run here, it follows from the base's `duplicateGlue` clause [code].

## The earlier trial (`Earlier.lean`)

`Earlier.lean` is the trial of draft pull request #841 (`research/generation-request/Trial.lean`
at `b54f31d`) with one mechanical change: N16's expected list becomes
`[duplicateGlue "rs" "mix_next", duplicateGlue "rs" "mix_next"]` (both files are `.rs`). Every
other case (good, N1 to N15, N17, N18) gives the list it gave at `b54f31d`, unchanged. That
fixture has two targets; its shader `mix_step` binds the Rust host glue `seed_buffer` across
targets, with the same contract as the Rust `mix_step`'s enforcer.

## Compatibility theorem (`Compat.lean`)

`ValidOld` is the base's `Valid`, copied. Prediction: proven, with standard axioms only, that for a
request whose generated files all have one target, `Valid has tree r ↔ ValidOld has tree r`, and
hence `check has tree r = [] ↔ ValidOld has tree r`.

## Mutants (`mutants.sh`)

| Mutant | Change | Proof | Trial fails at exactly |
| --- | --- | --- | --- |
| M0 | none (control) | elaborates | nothing |
| M1 | in `duplicateGlues`, `dups (r.glueNamesIn t)` becomes `dups r.glueNames` (request-wide names, reported per target) | first error in `duplicateGlues_eq_nil_iff` | all 14 cases of `PerTarget.lean`; `Earlier.lean` N16 |
| M2 | `boundGlue` always binds across all targets (no same-target preference) | elaborates (the proofs are about `boundGlue` as defined): not killed by the proof | `PerTarget.lean` N4, N6, N9; nothing in `Earlier.lean` |
| M3 | the clause `enforcerMismatches r` removed from `check` | first error in `check_eq_nil_iff` | `PerTarget.lean` N5, N6, N9; nothing in `Earlier.lean` |

M1 and M3 must be killed by the proof and by the trial; M2 by the trial only.

## Library suite and lint

- `lake build` at the root: success; the module's `#guard`s and `#eval` hold.
- `bash tests/library/check.sh --update`: exit 0; only `tests/library/axioms/Evidentc.GenerationRequest.txt`
  changes, gaining exactly 5 lines (`duplicateGlues_eq_nil_iff`, `enforcerMismatches_eq_nil_iff`,
  `boundGlue_spec`, `boundGlue_sameTarget`, `Valid.enforcersAgree`), every theorem with a subset of
  `[propext, Classical.choice, Quot.sound]`; the theorem count is the base's plus 5. Then
  `bash tests/library/check.sh`: exit 0.
- `python3 -I scripts/lint-experiments.py --strict .`: exit 0.
- The module still imports `Lean` only.

## Refutation

Any case giving another list; a mutant not failing as stated (a survivor, another first error, or
another set of failing cases); a failing control M0; `Compat.lean` not proven; a `sorry` or an axiom
outside the three; another shard changed or a count other than base + 5; a failing build, library
check or lint. A refuted prediction is reported as refuted, and this file is not edited after it is
recorded.
