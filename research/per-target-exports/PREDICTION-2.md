# Prediction, addendum 2: ambiguous cross-target binding

Written after an independent review of the first run (trial commit `9a09140`) and before the
module is changed again. `PREDICTION.md` is not changed.

## The change (decided before the run)

- New error `ambiguousEnforcer (file name enforcer : String)`: the export `name` of `file` names
  `enforcer`, no contract-glue export of that name is in a file of the export's own target, and
  contract-glue exports of that name are in files of two or more other targets (they differ in
  their target). Reported once per such enforcer name of each export.
- New clause `ambiguousEnforcers r`, last in `check`; new field `Valid.enforcerUnambiguous`;
  new theorem `ambiguousEnforcers_eq_nil_iff`; `check_eq_nil_iff` re-proved with it.
- Not changed: the binding (`boundGlue`), the other clauses.
- Documentation only (no rule): a same-target glue of a name shadows glue of that name in other
  targets; the direction of a cross-target binding and data flow are not checked and are the
  author's judgement (case L2 is recorded as accepted); a mistyped or unknown extension (`.RS`,
  `.wgls`, none, `.txt`) is a target of its own; an export whose enforcers are stated in one
  target and not in another is not compared ("missing, not mismatched").

## New cases of `PerTarget.lean` (appended after N10)

Request: hand-written list empty, tree = generated paths. Files `src/a.rs` [`g` glue
`Demo.Rng.seedContract` testOnly], `src/b.wesl` [`g` glue `Demo.Range.contract` api], and

| Case | third file / change | Expected |
| --- | --- | --- |
| P2 | `X` (decl `Demo.Rng.next`, api, enforcedBy [`g`]) added to `src/b.wesl` instead of a third file (own-target glue shadows) | `[]` |
| N11 | `src/c.wgsl` [`X` decl `Demo.Rng.next` api enforcedBy [`g`]] | `[ambiguousEnforcer "src/c.wgsl" "X" "g"]` |

Every earlier case (14 of `PerTarget.lean`, 19 of `Earlier.lean`) gives the same list as before.

## Compat

`Compat.valid_iff_old` and `Compat.check_eq_nil_iff_old` are proven again with the new field
(vacuous for one target): standard axioms only.

## Mutants

| Mutant | Proof | Trial fails at exactly |
| --- | --- | --- |
| M0 | elaborates | nothing |
| M1 | first error in `duplicateGlues_eq_nil_iff` | all 16 cases of `PerTarget.lean` (the 14 earlier, P2, N11); `Earlier.lean` N16 |
| M2 | first error in `boundGlue_sameTarget` | `PerTarget.lean` N4, N6, N9 |
| M3 | first error in `check_eq_nil_iff` | `PerTarget.lean` N5, N6, N9 |
| M4: the clause `ambiguousEnforcers r` removed from `check` | first error in `check_eq_nil_iff` | `PerTarget.lean` N11 |

## Suite, lint and downstream

- Root `lake build` succeeds; `tests/library/check.sh --update` then `check.sh`: exit 0, 2279
  theorems (2277 + `ambiguousEnforcers_eq_nil_iff` + `Valid.enforcerUnambiguous`), only the
  module's shard changes, all axioms within `[propext, Classical.choice, Quot.sound]`;
  `lint-experiments.py --strict .` exit 0.
- The two downstream requests run before give the same results as in the first run (one: 13 cases
  as before, the case with the same glue names in two targets `[]`; the other: its check passes and
  its 17 controls give the lists of the first run). Neither has an enforcer name bound in two other
  targets.

## Refutation

Any other list, mutant outcome or count; a failing proof, build, check or lint.
