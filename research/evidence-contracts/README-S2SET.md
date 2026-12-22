# S2Set: S2's error evidence when the target's meaning is a set of results

Research only. Registration: `PREREG-S2SET.md` as amended by `PREREG-S2SET-AMEND.md`, including
its re-review response. The registration was written against this study at 42f82929 and the
product at fee578ce; the amendment's final state is 698a3a9f. The code is in `s2set/`, a Lake
package that requires this study by path. It reuses S2 (`Valued2`, `ForAsk`, `selectFor`,
`metricOf`, `valueFor`, the fixtures of `ValuedS2.lean`) and changes no file of the study or of
the product.

Labels: [proof] Lean theorem, [exh] exhaustive over a stated finite set by the kernel, [eval]
kernel evaluation (`decide +kernel`) on a stated instance, [code] code reading, [hyp] design
hypothesis. Here "compiled" means the Lean files were elaborated and their proofs checked by the
kernel, and "executed" means `s2set/check.sh` ran in this environment. Nothing was measured
against a GPU or a CPU run.

## Results in short

- **Q1, yes.** A proven value over a relation bounds the error of every allowed result, through
  S2's tie chain, on every input of the need [proof]. A positive control shows the bound used on
  an input with two allowed results [proof].
- **Q2, no for today's `valueFor`; yes for the fix registered in advance, as a lower bound.** Two
  true runs on one environment that pick floor and ceiling give an observed 0 under S2's minimum
  [eval]. The maximum per environment gives 1 [eval]. That value is the largest error over the
  recorded runs. It is a lower bound on what the environment can return, never a bound on it. A
  value from one environment never reaches a deployment on another [proof].
- **Q3, yes, carried over.** An estimate is never a proven or an observed value [proof], because
  `metricOf` is unchanged.
- **Q4, yes.** For a function target the new form equals S2 for every `Valued2`, `Use`, `SelAsk`,
  `ForAsk` and every deployment environment [proof]. The study's own three checks still pass
  unchanged, the parent check with its count of 197 [meas].
- **Q5, yes on the toy format.** A ULP-defined contract has no `Holds` and is not served to the
  model's use [proof]. On the toy format, the least absolute bound implied by k ULP on a range R is
  `k · maxSpacing(R)`, and the bound is attained [exh]. That the bound grows without limit on
  binary32 stays [hyp].
- **One registered selection-level prediction is refuted in its wording.** §6 said that M3 would
  admit N1 at 0. The mutant passes the hard step. The product's KENV-S2 assurance exclusion still
  excludes the record, so the selection is not `[]`. The mutant is killed anyway, because the exact
  exclusion list changes. Its harm at selection stays masked by KENV-S2, and would show if KENV-S2 were
  lifted. Details are under M3 below.

## Hypotheses: prediction and outcome

| id | prediction | outcome |
|---|---|---|
| H1 | `RForAsk.proven_sound` proved; the ∃ mutant admits an unsound 0 | **Holds.** `RForAsk.proven_sound`, `RValued.proven_sound`, `RForAsk.tie`, `RForAsk.nonempty` [proof]. M1 killed by N4 (`M1_unsound`). P1's three parts hold (`P1_values`, `P1_selected`, `P1_ceil_at_1`), so P1 counts. |
| H1v | the empty relation makes `exact` hold; the row refuses it | **Holds.** Under M2, exact evidence over `emptyRel` gives a proven 0 and is selected, while input 0 of the need has no allowed result (`M2_vacuous`). Under the real form it cannot be built (`N3_unbuildable` [proof]). |
| H2 | a run is a fact about its pick only | **Holds.** `runFact_not_holds` [proof]: the floor record is true of its pick, and its contract is false of the relation. `REvidG.sound` requires `Holds ∧ Nonempty` for proof kind. `run_metric_ne_proven` [proof, carried over] says that only proof kind maps to `maxErrorProven'`. The guarantee rests on the `REvidG.sound` field, which every proof-kind record must supply (amendment, Re-review response). |
| Q2 (amendment §1) | today's minimum gives `(maxErrorObserved, 0)` on N8 | **As registered: Q2 = no for today's `valueFor`.** `N8_today_min` [eval]: S2's own `valueFor` applied to the two records (through `REvidG.atPick`). |
| fix (a) | N8's observed value is 1 | **Holds.** `N8_max` [eval]: values `[(maxErrorObserved, 1)]`; the selection under `bound maxErrorObserved 0` is `[.violates ⟨maxErrorObserved, 0⟩ 1]`. M9 killed (`M9_min`). |
| H2e | relabelled as a design argument [code] | **As argued.** `N2s_today` [eval]: under today's `usable`, the env:a record (projected by `atPick`, `contract.env = ["env:a"]`) is served to a use allowing `["env:a", "env:b"]`. The refutation condition did not fire. |
| H3 | an estimate is neither; M6 killed | **Holds.** `estimate_neither` [proof, carried over]. M6 killed by N5 (`M6_estimate`). |
| H4 (gate) | every lift equation holds; no existing file changes; parent count 197 | **Holds.** Every universal `ofFun_*` theorem [proof], including `ofFun_values_deploy`, `ofFun_candidate_deploy`, `ofFun_profile_deploy`, `ofFun_selectFor_deploy` and `ofFun_proven_sound`. The fixtures agree: `ofFun_E6`, `ofFun_K8_ask`, `ofFun_KENV` [eval]. The parent `check.sh` reports 197 accepted, `p1a-check.sh` 147, `p2/check.sh` 107. No weakening was needed, so the form is not rejected. |
| H5 | ULP evidence unbuildable as proof and unserved; the transfer depends on the range | **Holds.** `ulpDef_not_holds`, `ulpDef_no_proof`, `ulpDef_not_served` [proof]; `N7_not_served` [eval]. `ulp_to_abs_on_range` [exh]: the spacings are 1, 2, 4, 2, 4, 4; for k ∈ {1, 2} the bound `k · maxSp R` holds and is attained, and `k · maxSp R − 1` fails. `ulp_to_abs_full` [exh]: on the full format every t < 4k fails, and 4k holds and is attained. M8 refuted (`M8_refuted`). |

### Controls

| id | statement (exact) | theorem |
|---|---|---|
| N1 | env:a record, deployment env:a: values `[(maxErrorObserved, 0)]`; `envSub` row passes; `selectForR … (bound maxErrorProven' 0) = [.missing maxErrorProven']` | `N1_proven` [eval] |
| N2 | the same record, deployment env:b: values `[]`; `envSub` row passes; `selectForR … (bound maxErrorObserved 0) = [.missing maxErrorObserved]` | `N2_crossEnv` [eval] |
| N2s | today's `usable` serves the record to `["env:a", "env:b"]` | `N2s_today` [eval] |
| N3 | `¬ (cEmpty .exact).Nonempty`; no proof-kind `REvid` has that contract | `N3_unbuildable` [proof] |
| N4 | `¬ (cBoth .exact).Holds`; no proof-kind `REvid` has that contract; `bothProof1` (within 1) is built | `N4_unbuildable` [proof] |
| N5 | estimate of tolerance 0: `[.missing maxErrorObserved]` and `[.missing maxErrorProven']` | `N5_estimate` [eval] |
| N6 | the lifted `fixedV2`, `directV2`, `envV2` give S2's results | `ofFun_E6`, `ofFun_K8_ask`, `ofFun_KENV` [eval] |
| N7 | ULP-defined exhaustive run of `fixedImpl`: not served under `usable` or `usableR`; values `[]` | `N7_not_served` [eval], `ulpDef_not_served` [proof] |
| N8 | two env:a runs: today's minimum gives 0, and the maximum gives 1 with `[.violates … 1]` | `N8_today_min`, `N8_max` [eval] |
| N9 | on the fixtures, each relational run value whose hard bound passes is excluded as `[.unmetAssurance [tested requirement of its claim]]` | `N9_kenv` [eval] |
| P1 | `(maxErrorProven', 1) ∈ values`; selection under `bound maxErrorProven' 1` is `[]`; at x = 1 the ceiling result 1 is within 1 of `scale 1 = 0` and not exact | `P1_values`, `P1_selected` [eval], `P1_ceil_at_1` [proof] |

### Mutants

Each mutant theorem states the mutant's result next to the real definition's result.

| mutant | registered kill | result |
|---|---|---|
| M1 `HoldsSome` | N4 admitted at `maxErrorProven' 0` | killed: values `[(maxErrorProven', 0)]`, selection `[]`, the ceiling result at x = 1 has error 1; the real form is unbuildable |
| M2 `noNonempty` | N3 admitted at 0, harm stated | killed: values `[(maxErrorProven', 0)]`, selection `[]`, input 0 of the need has no allowed result |
| M3 `runAsProof` | N1 admitted at 0 | killed, **wording refuted**: values `[(maxErrorProven', 0)]` and the hard step passes. The selection is `[.unmetAssurance …]` (KENV-S2) and not `[]`. The real form gives `[.missing maxErrorProven']`. |
| M4 `envSubRow` | env:a value served to env:b (on values) | killed: values `[(maxErrorObserved, 0)]` against `[]`; the lists differ too (`[.unmetAssurance …]` against `[.missing maxErrorObserved]`) |
| M5 `envAlways` | `ofFun_values` fails on `envV2` | killed: the lifted values are `[]` against S2's `[(maxErrorObserved, 1)]` |
| M6 `estAsObserved` | N5 admitted under `maxErrorObserved 0` | killed: selection `[]` against `[.missing maxErrorObserved]` |
| M7 `edAny` | N7 served | killed: served, values `[(maxErrorObserved, 1)]` against `[]` |
| M8 (amendment §2) | refuted at the smallest R with spacing below 4 | refuted on all three such ranges; on `[1, 8)` the bound k already holds |
| M9 `minKept` | N8 gives 0 (on values, and the exact list) | killed: values `[(maxErrorObserved, 0)]` against `[(maxErrorObserved, 1)]`; lists `[.unmetAssurance …]` against `[.violates … 1]` |

No mutant survived.

## What the observed value means now

For a function target, `maxErrorObserved` is the maximum error of an exhaustive record, as in S2.
For a relational target, it is the largest error over the run records recorded on the
deployment's environment. The product reads one metric name for both meanings, and a consumer
cannot tell them apart. This is a limit stated here; an environment-indexed metric was not
introduced (registration §10). The maximum applies to `maxErrorObserved` of a relational target
only. Proven values keep the minimum, which is sound because every proven bound holds for every
allowed result. Sampled runs and estimates keep today's rule and are not covered.

No relational run value is selected at all (`N9_kenv`). The cause is the product's KENV-S2 limit:
a claim that names an environment fails the assurance step even when the use allows it. That is
reported as the product's limit, not as a result of this design.

## Vacuity

- The ∀ over the relation is guarded by `Nonempty` (M2 shows the harm without it).
- P1 is a proven value with no environment, on a need with inputs, on an input with two allowed
  results, so it is not vacuous and KENV-S2 does not touch it.
- No fixture counted for H1–H3 has an empty need or a requirement without a hard bound. Every
  selection-level statement is an exact list, so a KENV-S2 exclusion alone cannot satisfy one.
- `pick_allowed` is a field. Each fixture's `RunFact` is proved symbolically: floor is `scale`,
  and the ceiling is within 1 of it. Only the link between a record and an actual run stays
  [hyp], as for S2's K8f.
- H4 rests on the universal `ofFun_*` theorems. The fixtures (N6) are a second, concrete check.

## Checks

`s2set/check.sh`, executed in this environment, exits 0. In order:

- **Bans.** None of `native_decide`, `bv_decide`, a line-leading `axiom` or the word for an
  unfinished proof occurs in the 7 Lean files of `s2set/`.
- **Pins.** Everything outside `research/` is unchanged against fee578ce. The study is unchanged
  outside `s2set/`, this README and the two registration files against 42f82929, and outside
  `s2set/` and this README against 698a3a9f. There are no other untracked files in the study.
- **Build.** S2Set builds. No product module is compiled, and the product olean hashes are
  unchanged.
- **Axioms.** `check-axioms.py check --count 169` accepts 78 theorems and 91 definitions. Each
  depends only on `propext`, `Classical.choice` and `Quot.sound`. Each section of `Axioms.lean`
  equals the declarations of `S2Set/*.lean`.
- **Negative control.** A temporary file outside the tree (`mktemp`, removed by a `trap`) proves
  `(cBoth .exact).Holds` by the forbidden tactic. The exact line
  `'forged_exact' depends on axioms: [... sorryAx ...]` is required, and `check-axioms` rejects
  it.
- **Parent checks.** The parent checks run once each, unchanged. `check.sh` gives
  `197 reports accepted; all checks passed`, `p1a-check.sh` gives 147, and `p2/check.sh` gives 107.

`scripts/placement-collect.py deps .` from the repository root reports `problems: []` at the commit
that adds the package (`2c200f3e`); the package `evidence-contracts-s2set` is complete and requires
`evidence-contracts` by path [meas]. Before that commit, the same command reported one problem for each
untracked file, of the kind "the facts would not describe the commit", as expected.

Later maintenance (`f6af8196`): C2 compared the whole study directory with `42f82929`, so documents
added later by other studies broke it. It now compares what this study's result depends on: the parent
package's Lean inputs against `42f82929`, and the two registration files against `698a3a9f`. The base
commits are unchanged, and the check passed after the change (169 reports). The check's current
version is the one in `f6af8196`; the results above were obtained with the earlier version.

## Deviations from the registration

1. `valueFor` is restated as `rvalueForG` over `REvidG`, because its type fixes S2's `Evid`.
   `metricOf` is reused unchanged. `ofFun_rvalueFor` proves the two equal on lifted evidence.
   `N8_today_min` applies S2's own `valueFor`.
2. The evidence, candidate and ask types are parametric in the soundness of proof kind
   (`REvidG S`). Values and selection are parametric in the row, the metric map and the
   aggregation (`valuesWith`, `selectWith`). The registered design is one instance (`REvid`,
   `RValued`, `RForAsk`, `values`, `selectForR`). The mutants are other instances, so that M1 and
   M2 run through the real pipeline.
3. `pick_allowed` is required for run kinds only (neither proof nor estimate). A proof record or an
   estimate carries an unused placeholder pick, so M2 can be built. `REvidG.atPick` takes a proof
   that the kind is not proof, so it also accepts an estimate, whose pick is a placeholder. No
   theorem reads an estimate's pick: an estimate has no run environment and never meets an
   observed or proven bound.
4. The deployment row ignores estimates as it ignores proofs. The registration says only that
   proofs ignore it and that the row is about run values.
5. The fixtures are in `Sound.lean`; there is no fixtures file in the registered list. N7 and M8
   are in `ErrorDef.lean`, and the other controls and mutants are in `Controls.lean`.
6. These theorems were added beyond the registered names: `RValued.nonempty`, `ulpDef_no_proof`,
   `N7_not_served` (with `ulpDef_not_served` stated for all records), `runFact_up`,
   `runFact_downA`, `ofFun_usable_deploy`, `ofFun_served_deploy`, `ofFun_candidate_deploy`,
   `ofFun_profile_deploy`, `ofFun_rvalueFor`, `ceil_err_one`, and list and arithmetic lemmas.
7. The lifts are functions in `EvidenceContracts.S2Set` (`Valued2.toR v`), not dot notation on
   S2's types, which would need names in the parent namespace.
8. N1 also uses the `["env:a", "env:b"]` use with deployment env:a (R1 named only N2 and N8).
9. `check.sh` checks the parent against both 42f82929 (the registration) and 698a3a9f. It also
   checks the product olean hashes (from `p2/check.sh`) and the definitions list.

## What stays an author decision

- Whether the observed metric of a relational target should be a separate metric name, so that a
  consumer can tell an exact maximum from a lower bound.
- Whether to lift KENV-S2, the product's exclusion of every environment-carrying claim. Until it
  is lifted, no relational run value can be selected.
- Option (b) of the review, one value per run. It was not taken, because the product's
  `exclusions` treatment of several entries under one metric was not read [code: not read].

## Out of scope

- Whether `bothRel` matches the product's WGSL meaning [hyp]. Per-call choice within one
  environment is the reason for the maximum, but reassociation and fusion are not modelled.
- Binary32 itself, the 2.5 ULP division bound and its transfer under the divisor and quotient
  ranges, and the unbounded growth of the bound [hyp].
- NaN, infinities, flushing and signed zero.
- Sampled runs, the truth of run records, and runs over all 65536 inputs.
- P2 routes (`SPlan`) over `RForAsk`, and G1–G4 for a relational target.
- Changes to the product's `Selection.Candidate` or `Quality.Metric`.
