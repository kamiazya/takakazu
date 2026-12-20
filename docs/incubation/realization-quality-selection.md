# Incubation record: realization and quality selection

This is the incubation record of one feature, under [Incubation](../placement-policy.md#incubation)
of placement policy version 7. It was added by the pull request that places the first unit of
the feature, unit 1 `computation-realization/relation`. It is kept afterwards. A later change
is made by a pull request with an independent review, as the policy says.

The feature has two parts:

- **The realization relation and its checked plan.** A realization's fit to a need, and a plan
  that binds the claim to the generated code and its input range. Draft pull request #786,
  branch `claude/realization-plan-1797652050`.
- **Quality requirements and a recorded selection among candidates.** Draft pull request #787,
  branch `claude/quality-selection-1797652050`.

Both parts were developed at their destination paths, on branches of this repository with draft
pull requests. That is route 3. Their trials are experiments on further branches with draft
pull requests (#830 and #831), also route 3.

## Units, in placement order

Each unit has one responsibility (`common.responsibility`) and one owner that holds all of its
modules. The `Evident` units come first, then the `Evidentc` units that use them (principle 7).
Each unit is placed by its own pull request.

| # | Unit | Destination | Owner | Modules | Responsibility (one sentence) | Depends on | Placed by |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | `computation-realization/relation` | `evident-std-core` | `Evident.Computation.Realization` | `Evident.Computation.Realization` | The relation between a model and an implementation on representations, the accuracy a use requires, needs, and the fit of a realization to a need, with no evidence, no choice and no code generation. | Lean core | #836 |
| 2 | `computation-quality/requirement` (proposed name) | `evident-std-core` | `Evident.Computation.Quality` | `Evident.Computation.Quality` | The target-independent statement of a quality requirement over candidates (metrics with a direction, hard bounds, objectives in priority order, a tie rule), as data with no evaluation. | Lean core | not yet placed |
| 3 | `realization-plan/check` | `evidentc-core` | `Evidentc.Realization` | `Evidentc.Realization.Plan`, `Evidentc.Realization.Examples`, `Evidentc.Realization.Negative` | The compiler's side of a realization: a plan for a need at the compiler's sites, its lowering through the u32 frontend, and `Plan.check`, which binds the claim it checks to the printed generated code and its input range. | unit 1; `Evident.Verification.Assurance`; `Evidentc.Frontend` | not yet placed |
| 4 | `realization-selection/select` (proposed name) | `evidentc-core` | `Evidentc.Realization` | `Evidentc.Realization.Select`, `Evidentc.Realization.SelectControls` | `selectWith`: selecting one candidate by a quality requirement, with each candidate's evidence judged only by `Assurance.check` under one profile, and the record of the selection. | unit 2; `Evident.Verification.Assurance` | not yet placed |

Units 2 to 4 are listed for the order only. This record does not yet hold their mapping, and
it does not say that their incubation holds. The pull request that places each of them adds its
mapping and states which trial backs it. Whether trial 2, whose verdict is "refuted as
registered" because of a clause about a plan of unit 3, can back unit 3 is not decided here.

## Trial 1: `evidence-basis`

### Location

| | |
| --- | --- |
| Route | 3: a branch of this repository with a draft pull request |
| Repository | `kamiazya/takakazu` |
| Commit | `daaefe5d9049d3e946fbae2a340349b908c7159b` |
| Kept reachable by | draft pull request #830 (branch `claude/evidence-selection-1797696923`, base `claude/quality-selection-1797652050`), whose head is this commit. There is no tag. |
| Path | `experiments/evidence-basis/` |
| Result at that commit | `std/Evident/Computation/Realization.lean`, blob `75afe0243bebc36a91a8edd491233e15c32e95c3`, the same blob that unit 1 places |

### Results

**Question** (preregistered in `experiments/evidence-basis/PREREGISTRATION.md`). Keep a
realization method (the Rust function that `Plan.code?` generates) apart from its evidence, as a
value indexed by the generated function, and connect it to `selectWith` through a research
adapter only. How does the selection of one fixed method change when only its evidence changes?

**Verdict: refuted as registered.** The preregistered rule makes a falsified P1, P3, P5 or P6
refute the connection. P3 is falsified as worded by the empty profile, which admits any
evidence. The independent review found that P6 is falsified as worded by the same case. For
non-empty profiles, the adapter connects without changing `selectWith`; that reading was made
after the result. The predictions of this trial are its own and are numbered apart from those of
trial 2.

| Prediction of trial 1 | Status | Evidence at `daaefe5` |
| --- | --- | --- |
| P1 a measurement never becomes a proof | supported (proven, pinned controls) | `EvidenceBasis.measured_tested`, `measured_not_chosen`, `proof_proven`; `Controls` |
| P2 allowing an assumption does not strengthen | refuted as registered (empty profile); supported for non-empty profiles | `Cases.e3_not_unconditional`, `assuming_not_chosen`, `Cases.e3_not_chosen` |
| P3 a non-allowed assumption is not selected | refuted as registered (empty profile); supported for non-empty profiles | `assuming_not_chosen`, `Assumed.name_injective`, `allowing_names`; NC3 |
| P4 several pieces of evidence on one method | supported; the strong form is false, as predicted | `candidate_claims_subject`, `candidate_claims_status`; pinned exclusion of E2 + E4 under `Pp` |
| P5 not movable to another implementation | supported | `exhaustive_foreign`, `sampled_foreign`, `claims_subject`; pinned type error; NC5 |
| P6 not reused after a change | refuted as registered by the empty profile (review finding); otherwise supported | pinned type error; `#guard` on `M2`; NC6 |
| P7 the requirement decides the selection | supported (`#guard`, compiled evaluation) | `Cases.table`, `Cases.table2`; NC7 |
| P8 `Realizes`, `Fit.meets`, `Fit.serves` keep their statements | supported | pinned `#check` and `#print`; E4 is proved through `Lowering.meets`; NC8 |
| Measured: the emitted `direct` agrees with `7 * x // 10` | tested: `rustc` 1.97.0, Linux x86-64, all 65536 inputs of `[0, 65535]` and 5 points | `check.sh`, `main.rs`, `oracle.py`; NC-oracle |

**Negative results.**

1. The empty profile admits any evidence.
2. A weaker record beside a proof over the same range excludes a candidate that the proof alone
   admits (E2 + E4 under `Pp`).
3. The assurance model matches assumptions by name only.
4. `Selection.Candidate.claims` accepts any hand-written claim (NC5).
5. `tested` does not say whether a test was exhaustive or sampled.
6. The registered assumption `inputsBelow65536` is false, so E3 is vacuous.

None of these is about unit 1. Findings 1, 2 and 4 concern unit 4, findings 3 and 5 concern
`Evident.Verification.Assurance`, which is outside this feature, and finding 6 concerns the
adapter.

**What it tried of unit 1.** Only `Fit.meets` at exact accuracy, through `Plan.meets` and
`Lowering.meets`, on the result's own fixture. `Realizes` and `Fit.serves` were pinned as text,
not used, and the trial built no `Need`, `Realization` or `Fit` of its own. The independent
review judged this coverage of unit 1 thin and called for a further trial that builds its own
needs and fits and uses `Accuracy.within` and `Fit.serves`. Trial 2 is that trial.

### Reproduction

From a clean checkout of `daaefe5d9049d3e946fbae2a340349b908c7159b`:

```sh
bash tests/library/check.sh
LEAN_NUM_THREADS=1 bash experiments/evidence-basis/check.sh
```

- **Lean:** `leanprover/lean4:v4.36.0`, in `lean-toolchain`, `std/lean-toolchain` and
  `experiments/evidence-basis/lean-toolchain`.
- **Lake packages:** `lake-manifest.json`, `std/lake-manifest.json` and
  `experiments/evidence-basis/lake-manifest.json`; path packages only, no mathlib and no git
  dependency.
- **Rust:** `rustc` is called directly, with no Cargo and no `Cargo.lock`. No file pins its
  version. The author recorded rustc 1.97.0.
- **Python:** Python 3.

The author recorded exit code 0. The review found that this run is not bound to `daaefe5` and
kept no log. CI on #830 failed on the merge of this commit into its base, for reasons outside the
trial: two proofs of the older `Plan.lean` carried by the trial no longer close on the newer
base, and the experiment has no unit file. The trial is therefore reproduced from its own commit,
not from that merge.

### Independent review

[Review comment on #830](https://github.com/kamiazya/takakazu/pull/830#issuecomment-7883041351),
by a reviewer that did not write the trial. It names `daaefe5d9049d3e946fbae2a340349b908c7159b`.
Finding: a reachable route 3 trial whose outside code uses the result; its verdict "refuted as
registered" follows its own rule, and P6 should be marked as P3 is; it tries a narrow slice of
the feature, and for unit 1 only `Fit.meets` at exact accuracy. The reviewer read the commit and
did not run the Lean build.

### Mapping

See [Mapping of unit 1](#mapping-of-unit-1). The module file of unit 1 at `daaefe5` is
byte-identical to the file placed.

### Licence and provenance

See [Licence and provenance of unit 1](#licence-and-provenance-of-unit-1). The trial's files
`EvidenceBasis/Basis.lean`, `Cases.lean`, `Controls.lean`, `Emit.lean`, `main.rs` and
`oracle.py` carry `MIT OR Apache-2.0`; its other files carry no SPDX line and are under the
repository licence. None of them is placed.

## Trial 2: `realization-product-path`

### Location

| | |
| --- | --- |
| Route | 3: a branch of this repository with a draft pull request |
| Repository | `kamiazya/takakazu` |
| Commit | `13ee2394d474d14096c2ba056fd78b6868150672`. It records the run of the trial commit `f685c4dfd1c8f6b3f4845afc0b0216919d9ac07a` (`results/f685c4d.log`) and changes the README and replaces the log by the run at `f685c4d` (a clean working tree); the earlier log, of `a033987` with the files uncommitted, differs from it only in its two header lines (`commit:` and `working tree:`). The preregistration was committed alone before any trial code, at `a03398717361c228f5c35c94d65b9fc7099c2172`, whose parent is the result under trial `17710181a6e677fce05ec6b1340d617db38817f1`. |
| Kept reachable by | draft pull request #831 (branch `claude/realization-trial-product-path`, base `claude/quality-selection-1797652050`). The commit is an ancestor of its head `b29f55da636639159ef92b088112693568776365`, which applies the review's fixes to the README and the unit's scope text. There is no tag. |
| Path | `experiments/realization-product-path/` |
| Result at that commit | `std/Evident/Computation/Realization.lean`, blob `75afe0243bebc36a91a8edd491233e15c32e95c3`, the same blob at `17710181`, `f685c4d`, `13ee239` and `b29f55d`, and the blob that unit 1 places |

### Results

**Question** (preregistered in `experiments/realization-product-path/PREREGISTRATION.md`). Can
a use go from a need and the realizations of one model to code using only the product (`Need`,
`Fit`, `Plan`, `selectWith` with a `Quality.Requirement`, `Plan.check` with a `Request`,
`Plan.toRust?` and `Plan.toWgsl?`), with the generated code checked by a pinned compiler and an
independent oracle? The preregistration maps each prediction to the unit it backs.

**Verdict: refuted as registered.** One clause of the critical prediction P14, about the plan
unit (unit 3), fails as worded. P14 claimed exactness from `Plan.toRust?_meets` for the plan
`pD`, whose need asks only for `.within 2`. The theorem gives the need's accuracy, so exactness
cannot be derived from it. None of the falsifiers that P14 states occurred: every right claim
passed, and every returned text was byte-equal to its claim's literal. A plan `pDexact` with an
exact need gives exactness; it was added after the result, is labelled post hoc and does not
change the verdict. The P0 clause of P12 (not critical) is also falsified as worded. Every other
critical prediction, and every control serving one, holds as reported.

The trial's verdict rule is for the whole trial; only "incomplete" is defined per unit. The
mapping of predictions to units is preregistered (`PREREGISTRATION.md` at `a033987`, which
maps P1 to unit 1), and the per-unit table below is in the trial's README at `b29f55d`, added
after the result in answer to the review. Reading the verdict per unit is therefore a reading
made after the result, not a preregistered verdict per unit.

| Unit | Predictions | Result |
| --- | --- | --- |
| 1 `computation-realization/relation` | P1 | **holds** |
| 2 `computation-quality/requirement` | P2-P7, P11 | hold |
| 4 `realization-selection/select` | P2-P12 | hold, except the non-critical P0 clause of P12 |
| 3 `realization-plan/check` | P13-P20 | P14 refuted as registered; P19 holds in outcome, its condition on how the oracle was written not met; P20 validated by naga, not executed |

**P1, the prediction that backs unit 1** (critical). The trial states its own needs
(`needTrial` within 2 at Rust or WGSL, `needExact`, `needRustOnly`) and builds the fits
`fitD`, `fitS`, `fitF` for three realizations. Proven (Lean kernel, theorems of
`ProductPath/Plans.lean` and `ProductPath/Fixture.lean`):

- `exact_implies_within2`, `within2_implies_within2`: the provided accuracies imply the required
  one;
- `fixed_not_fit_exact`, `fixed_not_fit_rustOnly` (control NC6): no `Fit` exists for a need whose
  accuracy, or whose sites, the realization does not meet;
- `pF_serves`, from `Fit.serves`: every input below 65536 has a representation, and the result
  of `fixed` on it is within 2 of the model;
- `pD_meets`, `pS_meets`, from `Fit.meets`: on every word below 65536, the result is within 2 of
  the model.

The realizations themselves (`direct`, `split`, `fixed`) and the interface `wordInterface` come
from `Evidentc.Realization.Examples` and `Evidentc.Realization.Plan` at `17710181`, modules of
unit 3 that #836 does not place; they were written with the result, not by the trial. No trial
code built an `Interface` or a `Realization`: those values come from that fixture. What is
placed is the module that defines them, whose `Need`, `Fit`, `Accuracy` and theorems the trial
used with values it built.

**Negative results.** The trial records that the function name is passed twice, to
`Plan.code?` and to `Plan.check`, and nothing ties them together (unit 3); that an empty profile
admits candidates without claims (unit 4); that `notLowerable` was not exercised (unit 3); and
that the oracle's author had read the Lean development, so the registered method condition of
P19 is not met. None of these is about unit 1.

**Not incubated by this trial.** Features that the trial did not try are not incubated by it:
`notLowerable`, the theorems and modules that its correspondence table does not list, and the
features of newer drafts (`Offer`, a use's own requirements, allowed assumptions, `StaticCost`,
`f32` realizations, `Environment`, capability preselection). None of them is placed by this
pull request.

### Reproduction

From a clean checkout of `13ee2394d474d14096c2ba056fd78b6868150672`:

```sh
cd experiments/realization-product-path
RUSTUP_TOOLCHAIN=1.97.1 LEAN_NUM_THREADS=1 ./check.sh
```

- **Lean:** `leanprover/lean4:v4.36.0`, in `lean-toolchain`, `std/lean-toolchain` and
  `experiments/realization-product-path/lean-toolchain`.
- **Lake packages:** `experiments/realization-product-path/lake-manifest.json` (path packages
  `evidentc` and `evident` of the same commit), with `lake-manifest.json` and
  `std/lake-manifest.json`; no mathlib and no git dependency.
- **Rust:** `rustc` 1.97.1, selected by `RUSTUP_TOOLCHAIN=1.97.1`; no Cargo and no `Cargo.lock`.
- **Other tools:** naga-cli 30.0.2; Python 3 (`python3 -I`; the recorded run used 3.13.18).

The run of the trial commit is `experiments/realization-product-path/results/f685c4d.log`. CI on
#831 at its head `b29f55d` passed the job that runs this experiment
([check (realization-product-path, semiring-graph)](https://github.com/kamiazya/takakazu/actions/runs/50605177762/job/156150992187));
that run checked the merge of `b29f55d` into its base, not `13ee239` itself.

### Independent review

[Review comment on #831](https://github.com/kamiazya/takakazu/pull/831#issuecomment-7883870510),
by a separate agent that did not write the trial. It names `13ee239` and the run commit
`f685c4d`, and confirms that the seven blobs of the result match at `17710181` and `13ee239`.
Finding: accept with fixes; the verdict "refuted as registered" (P14) is the correct application
of the preregistered rule; eight findings, none of which changes the verdict; P1 is among the
predictions confirmed to instantiate the product's theorems with real hypotheses. The fixes were
to the README and the unit's scope text only and were applied in `b29f55d`. The reviewer ran no
Lean build.

### Mapping

See [Mapping of unit 1](#mapping-of-unit-1). The module file of unit 1 at `13ee239` is
byte-identical to the file placed.

### Licence and provenance

See [Licence and provenance of unit 1](#licence-and-provenance-of-unit-1). The files of
`experiments/realization-product-path/` carry no SPDX line and are under the repository licence.
None of them is placed.

## Mapping of unit 1

Unit 1 is the module `Evident.Computation.Realization`, the file
`std/Evident/Computation/Realization.lean`. The file placed is byte-identical to the file at
both trial commits (blob `75afe0243bebc36a91a8edd491233e15c32e95c3`), so every declaration has
the same full name and the same statement. Its theorems, as the library suite reports them
(`tests/library/axioms/Evident.Computation.Realization.txt`), are seven; four of them are the
proof fields of the structures `Fit` and `Realization`.

| Theorem placed | Trial declaration | Statement | Used by trial 1 (`daaefe5`) | Used by trial 2 (`13ee239`) |
| --- | --- | --- | --- | --- |
| `Evident.Computation.Accuracy.implies_sound` | the same name | same | only inside the proof of `Fit.meets` | inside the proofs of `Fit.meets` and `Fit.serves` (P1); `Accuracy.implies` evaluated by `exact_implies_within2`, `within2_implies_within2` |
| `Evident.Computation.Fit.accuracy` | the same name | same | no | given in `fitD`, `fitS`, `fitF`; refuted for `fixed` by `fixed_not_fit_exact` |
| `Evident.Computation.Fit.covers` | the same name | same | no | given in `fitD`, `fitS`, `fitF` |
| `Evident.Computation.Fit.site` | the same name | same | no | given in `fitD`, `fitS`, `fitF`; refuted for `fixed` by `fixed_not_fit_rustOnly` |
| `Evident.Computation.Fit.meets` | the same name | same | pinned by `#check`; used through `Lowering.meets` at exact accuracy | `pD_meets`, `pS_meets` at `.within 2` |
| `Evident.Computation.Fit.serves` | the same name | same | pinned by `#check` only | `pF_serves` |
| `Evident.Computation.Realization.realizes` | the same name | same | inside the proof of `Fit.meets` only | inside the proofs of `Fit.meets` and `Fit.serves`; the realizations come from `Evidentc.Realization.Examples` |

The definitions of the module (`Accuracy`, `Accuracy.Holds`, `Accuracy.implies`, `Realizes`,
`Interface`, `Realization`, `Need`, `Fit`) are the same. Trial 2 builds `Need` and `Fit` values
and uses `Accuracy.within`; neither trial constructs an `Interface` or a `Realization` of its own.

No theorem is changed or new, so the check of [When incubation
holds](../placement-policy.md#incubation) that a changed or new theorem stays within a tried
responsibility does not arise for unit 1.

**What the trials tried that is not placed by #836, and why.**

| Tried | Not placed because |
| --- | --- |
| `Evident.Computation.Quality`, `Evidentc.Realization.{Plan,Examples,Negative,Select,SelectControls}` | Other units (2 to 4), each placed by its own pull request, if at all. |
| All files under `experiments/evidence-basis/` and `experiments/realization-product-path/` | Code that uses the result in a trial; the policy does not place it. |
| The adapter proposals of trial 1 (an allowing entry to the selection, candidates built from evidence values, assumptions keyed by a registry, the measurement kind in requirements) | Not part of this feature; they would need a unit and a trial of their own. |

## Licence and provenance of unit 1

| | |
| --- | --- |
| Licence of the placed file | `MIT OR Apache-2.0` (its SPDX line), the licence of `std/` |
| Licence of the destination | `MIT OR Apache-2.0` (`std/`) |
| Copied, adapted or written anew | Copied unchanged: the file is the result itself, written at its destination path on #786 and carried unchanged by both trial commits. No code of either trial is copied or adapted. |
| Authors | The commits that wrote the file (`dca9f78` to `95aabb4` on #786) have the author `Claude`, an AI coding agent, and were pushed under the repository owner's account. |
| Third-party code | None. |
| Relicensing | None needed: the file was written under the destination's licence and keeps it. |

Earlier research on the same question is the experiment `realization-relations` on `main`
(another formulation: a relation between a representation and a domain) and the draft pull
requests #779, #794 and #805. No file of them is copied into unit 1.

## Placements

| Unit | Pull request | Record at its placing commit |
| --- | --- | --- |
| 1 `computation-realization/relation` | #836 | this file, at the commit that merges #836 |
| 2 `computation-quality/requirement` | not yet placed | |
| 3 `realization-plan/check` | not yet placed | |
| 4 `realization-selection/select` | not yet placed | |
