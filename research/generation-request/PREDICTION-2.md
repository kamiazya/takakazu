# Prediction 2 for the trial of `Evidentc.GenerationRequest` (written before the second run)

Written after the first run (`PREDICTION.md`, its results in `README.md`) and an independent
review of it, and before the changed module or trial below was compiled or run. Its sha256 and
the UTC time it was recorded are in `README.md`. `PREDICTION.md` is not changed.

## Changes since the first run

- Existence becomes exportability: `checkEnv env` (and `checkInEnv`) pass `exportable env` as
  `has`, which accepts a definition (`ConstantInfo.defnInfo`) only, and rejects internal and
  private names, matchers, auxiliary recursors, `noConfusion` and `noConfusionType`. The error
  `unknownDecl` is renamed `notExportable`. `checkEnv_eq_nil_iff` states the main theorem over
  `exportable env`.
- New checks, each a new error and a new field of `Valid`: `duplicateHand` (`handNodup`),
  `duplicateGlue` (`glueNodup`: a contract-glue name is unique in the whole request),
  `testOnlyEnforcer` (`apiEnforcedByApi`: an `api` export is not enforced by test-only glue),
  `selfEnforcer` (`notSelfEnforced`).
- `check_derived` is restated as: with the derived hand-written list, no error is one of
  ownership (`Error.isOwnership`).

## Q1 module

`lake build Evidentc.GenerationRequest` succeeds; every `#guard` holds, and the `#eval` of
`exportable` accepts `check` and rejects a theorem, a recursor, a public matcher, `casesOn`,
`noConfusion`, `noConfusionType`, a constructor, an inductive type and a private definition.
Every theorem of the module depends on `propext`, `Classical.choice`, `Quot.sound` at most.
Refuted by a build error, a failing guard, a `sorry` or another axiom.

## Q2 trial

The accepted fixture gives `[]`; N1, N3 to N7 and N9 give the lists of `PREDICTION.md`; N2 and
N8 give the same lists with `notExportable` in place of `unknownDecl`; and:

| case | expected result |
| --- | --- |
| N10 `word_a` lowered from a theorem | `[notExportable Demo.thm]` |
| N11 from a matcher | `[notExportable Demo.f.match_1]` |
| N12 from a recursor | `[notExportable Nat.rec]` |
| N13 from a private definition | `[notExportable <the private name of Demo.priv>]` |
| N14 from an `opaque` constant | `[notExportable Demo.op]` |
| N15 `seed_buffer` made test-only | `[testOnlyEnforcer "src/random/mix.rs" "mix_step" "seed_buffer", testOnlyEnforcer "src/shaders/random/mix.wesl" "mix_step" "seed_buffer"]` |
| N16 `mix_next` also exported by `src/random/word.rs` | `[duplicateGlue "mix_next", duplicateGlue "mix_next"]` |
| N17 `seed_buffer` names itself as its enforcer | `[selfEnforcer "src/random/mix/host.rs" "seed_buffer"]` |
| N18 `build.rs` listed twice as hand-written | `[duplicateHand "build.rs", duplicateHand "build.rs"]` |

Refuted if a case gives another list (order included).

## Q3 mutation

M0 (control): the unmutated copy elaborates and the trial passes. M1 (the `unowned` clause
deleted): the first error lies in `check_eq_nil_iff`; the trial fails at exactly N5 and N6.
M2 (`missingEnforcers r` replaced by `[]`): the first error lies in `check_eq_nil_iff`; the trial
fails at exactly N7. Refuted if the control fails, a mutant elaborates, or the trial fails at
another set of cases.

## Q4 library suite and lint

The theorem set of the module changes (new lemmas and fields of `Valid`), so
`bash tests/library/check.sh --update` changes only the shard
`tests/library/axioms/Evidentc.GenerationRequest.txt` and passes, and a following
`bash tests/library/check.sh` passes. The shard lists the theorems `dups_eq_nil_iff`,
`missingEnforcers_eq_nil_iff`, `testOnlyEnforcers_eq_nil_iff`, `selfEnforcers_eq_nil_iff`,
`check_eq_nil_iff`, `checkEnv_eq_nil_iff`, `handWrittenOf_partition`, `handWrittenOf_disjoint`,
`check_derived` and the twelve field projections of `Valid`, 21 in all, with standard axioms
only. `python3 -I scripts/lint-experiments.py --strict .` exits 0. Refuted if any differs.
