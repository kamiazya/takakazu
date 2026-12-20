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
pull requests (#830, #831 and #835), also route 3.

## Units, in placement order

Each unit has one responsibility (`common.responsibility`) and one owner that holds all of its
modules. The `Evident` units come first, then the `Evidentc` units that use them (principle 7).
Each unit is placed by its own pull request.

| # | Unit | Destination | Owner | Modules | Responsibility (one sentence) | Depends on | Placed by |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | `computation-realization/relation` | `evident-std-core` | `Evident.Computation.Realization` | `Evident.Computation.Realization` | The relation between a model and an implementation on representations, the accuracy a use requires, needs, and the fit of a realization to a need, with no evidence, no choice and no code generation. | Lean core | #836 |
| 2 | `computation-quality/requirement` (proposed name) | `evident-std-core` | `Evident.Computation.Quality` | `Evident.Computation.Quality` | The target-independent statement of a quality requirement over candidates (metrics with a direction, hard bounds, objectives in priority order, a tie rule), as data with the order a metric's direction gives on values and the meaning of a bound, and no evaluation of candidates. | Lean core | #837 |
| 3 | `realization-plan/check` | `evidentc-core` | `Evidentc.Realization` | `Evidentc.Realization.Plan`, `Evidentc.Realization.Examples`, `Evidentc.Realization.Negative` | The compiler's side of a realization: a plan for a need at the compiler's sites, its lowering through the u32 frontend, and `Plan.check`, which binds the claim it checks to the printed generated code and its input range. | unit 1; `Evident.Verification.Assurance`; `Evidentc.Frontend` | #838 |
| 4 | `realization-selection/select` (proposed name) | `evidentc-core` | `Evidentc.Realization` | `Evidentc.Realization.Select`, `Evidentc.Realization.SelectControls` | `selectWith`: selecting one candidate by a quality requirement, with each candidate's evidence judged only by `Assurance.check` under one profile, and the record of the selection. | unit 2; `Evident.Verification.Assurance` | #839 |

Each unit's mapping was added by the pull request that places it: unit 2's by that pull
request ([Mapping of unit 2](#mapping-of-unit-2)), unit 3's by #838
([Mapping of unit 3](#mapping-of-unit-3)) and unit 4's by #839
([Mapping of unit 4](#mapping-of-unit-4)). Unit 3 rests on trial 3, not on trial 2, whose
verdict is "refuted as registered" because of a clause about unit 3
([Trial 2 and unit 3](#trial-2-and-unit-3)). Unit 4 rests on trial 2 read per unit, with
trial 1 as support; that verdict is not changed
([Trials 1 and 2 and unit 4](#trials-1-and-2-and-unit-4)).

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

None of these is about unit 1 or unit 2. Findings 1, 2 and 4 concern unit 4, findings 3 and 5
concern `Evident.Verification.Assurance`, which is outside this feature, and finding 6
concerns the adapter.

**What it tried of unit 1.** Only `Fit.meets` at exact accuracy, through `Plan.meets` and
`Lowering.meets`, on the result's own fixture. `Realizes` and `Fit.serves` were pinned as text,
not used, and the trial built no `Need`, `Realization` or `Fit` of its own. The independent
review judged this coverage of unit 1 thin and called for a further trial that builds its own
needs and fits and uses `Accuracy.within` and `Fit.serves`. Trial 2 is that trial.

**What it tried of unit 2.** One `Quality.Requirement`, `q` (`EvidenceBasis/Cases.lean:149`
at `daaefe5`): no hard bound, the one objective `Example.divisions`, and the default tie rule.
The metric `Example.divisions` is not the trial's: it is defined in the examples of
`Evidentc.Realization.Select` (unit 4, `Select.lean:1855` at `daaefe5` and `1771018`). The
trial wrote the values `[(Example.divisions, 1)]` and `[(Example.divisions, 3)]` of its two
methods (`Cases.lean:102`, `:105`). It held `q` fixed and varied the evidence; no prediction of
trial 1 is about the quality requirement. Its independent review called this coverage of unit 2
"barely": `Bound`, `Bound.admits`, `TieRule.leastName`, `lowerIsBetter = false` and several
objectives were not exercised, and the default tie rule was never reached. Trial 1 does not
back unit 2.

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

See [Mapping of unit 1](#mapping-of-unit-1) and [Mapping of unit 2](#mapping-of-unit-2). The
module file of unit 1 at `daaefe5` is byte-identical to the file placed, and the file of unit 2
placed is adapted from the one at `daaefe5`; trial 1 does not back unit 2.

### Licence and provenance

See [Licence and provenance of unit 1](#licence-and-provenance-of-unit-1) and of
[unit 2](#licence-and-provenance-of-unit-2). The trial's files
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
maps P1 to unit 1, and P2 to P7 and P11 to unit 2 and to unit 4), and the per-unit table
below is in the trial's README at `b29f55d`, added after the result in answer to the review.
Reading the verdict per unit is therefore a reading made after the result, not a
preregistered verdict per unit.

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

**P2 to P7 and P11, the predictions that back unit 2** (P4 and P6 critical). The
preregistration marks each of them `[quality, select]`: each backs unit 2 and unit 4 together,
and none is about unit 2 alone. The trial wrote its own metrics, values and requirements
(`ProductPath/Fixture.lean` at `13ee239`): the metrics `maxError` and `divisions`, lower is
better, and `inputBits`, higher is better (`:67-69`); the values of each candidate, written by
hand and marked as glue G1 (`vD`, `vS`, `vF`, `:72-76`); and six requirements (`:153-161`):

| Requirement | Hard bounds | Objectives, in order | Tie rule |
| --- | --- | --- | --- |
| `Q1` | none | `maxError`, `divisions` | default (`refuse`) |
| `Q2` | `maxError` at most 2 | `divisions`, `maxError` | default |
| `Q3` | `maxError` at most 0 | `divisions`, `maxError` | default |
| `Q4` | `inputBits` at least 30 | `divisions` | default |
| `Q5` | none | `maxError` | default |
| `Q6` | none | `maxError` | `leastName` |

It also wrote `{ Q1 with tie := .leastName }` (`ProductPath/Selection.lean:107`) and the
`Bound` values of its expected records (`Selection.lean:55`, `:73-74`, `:82-83`).

No trial code evaluates a requirement or calls `Bound.admits`. Every requirement is passed to
`selectWith` of `Evidentc.Realization.Select` (unit 4; the same blob at `1771018`, `daaefe5` and
`13ee239`), which reads `hard` and calls `Bound.admits` in `hardExclusions` (`Select.lean:509-513`),
reads `objectives` and `Metric.lowerIsBetter` in `best` (`:539`) and `compareByObjectives`
(`:547`), applies `tie` in `applyTie` (`:574`, called at `:593`), and finds a metric's value by the
metric's derived equality (`Facts.value?`, `:392-393`). Each outcome below is therefore the
outcome of unit 4's code on data of unit 2. Evaluated by compiled code (`#guard` with
`pinned`, `ProductPath/Selection.lean`) or proven (Lean kernel, where a theorem is named):

- P2 (`:42`): `Q1` keeps `direct` and `split` on `maxError`, then `direct` on `divisions`;
  `chosen "direct" (some divisions)`.
- P3 (`:46`): under `Q2`, `fixed`, whose `maxError` equals the limit 2, is admitted and chosen
  on `divisions`.
- P4 (`:53`): under `Q3`, `fixed` is excluded with `violates ⟨maxError, 0⟩ 2` and `direct` is
  chosen. Theorems `cF_excluded_Q3` (`:60`) and `fixed_never_chosen_Q3` (`:64`, an instance of
  `selectWith_excluded_not_chosen`): `fixed` is neither chosen nor named by a tie rule under
  `Q3`, in any list that contains it.
- P5 (`:71`, `:80`): under `Q4`, `direct` and `fixed` are excluded with `violates` 29 and 16
  and `split` is chosen; `split` without an `inputBits` value gives `missing inputBits` and
  `refused`.
- P6 (`:89`): under `Q5`, the default rule gives `tie ["direct", "split"]`. Theorem
  `Q5_never_tieBroken` (`:96`, from `selectWith_tie_not_broken`): no profile and no list gives
  `tieBroken` under `Q5`.
- P7 (`:102`, `:107`): `Q6` gives `tieBroken "direct" ["direct", "split"]`; `Q1` with
  `leastName`, where the objectives separate, gives the record of P2.
- P11 (`:162`, `:171`): a candidate listing `maxError` twice is excluded with
  `ambiguousValue maxError` under `Q1` (a property of the candidate, unit 4); under `Q2`, a
  candidate without a `divisions` value makes the comparison `undetermined` on `divisions`.

The trial's README at `13ee239` reports each as holding (`README.md:90-95`, `:99`). The log of
the run (`results/f685c4d.log` at `13ee239`) shows the build of the trial completed (`:3251`),
the three theorems above on `propext`, `Classical.choice` and `Quot.sound` only (`:3268-3270`,
accepted at `:3298-3300`), the control that a guard with a changed record fails the build
(`:3315-3316`), and the final line that every check passed. The log does not say whether the
guards were evaluated afresh or replayed from the build cache; the trial's review did not
verify it either. The theorems of unit 2 are new (see [Mapping of unit 2](#mapping-of-unit-2)),
so the trial proves none of them: what it shows is that its requirements can be written with
unit 2's types, and what unit 4's code does with them. Reading this as backing unit 2 is a reading made after the result, as
for unit 1.

**Negative results.** The trial records that the function name is passed twice, to
`Plan.code?` and to `Plan.check`, and nothing ties them together (unit 3); that an empty profile
admits candidates without claims (unit 4); that `notLowerable` was not exercised (unit 3); and
that the oracle's author had read the Lean development, so the registered method condition of
P19 is not met. None of these is about unit 1 or unit 2.

**Not incubated by this trial.** Features that the trial did not try are not incubated by it:
`notLowerable`, the theorems and modules that its correspondence table does not list, and the
features of newer drafts (`Offer`, a use's own requirements, allowed assumptions, `StaticCost`,
`f32` realizations, `Environment`, capability preselection). None of them is placed by #836 or
by #837. Of unit 2, the trial did not try: a requirement with
more than one hard bound; a value equal to the limit of a bound on a higher-is-better metric
(the values against `inputBits` at least 30 are 29, 16 and 32; that such a value is admitted is
now proven, by `Bound.admits_iff` with `Metric.NoWorse.refl`, but still not tried); an objective on a
higher-is-better metric (every objective of `Q1` to `Q6` is lower-is-better); a requirement
with no objective; two metrics with one name and opposite directions; any call of
`Bound.admits`, or any reading of a requirement, by code outside unit 4; and the `Repr`
instances. These parts are not incubated by the trial.

The module documentation, as at the trial commits, names
`Evidentc.Realization.Selection` (unit 4), which is not on `main` until unit 4 is placed. If
unit 4 is never placed, item 5 of [A feature with several units](../placement-policy.md)
applies: the maintainer decides whether this unit stays as assessed, and this record says which.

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

See [Mapping of unit 1](#mapping-of-unit-1) and [Mapping of unit 2](#mapping-of-unit-2). The
module file of unit 1 at `13ee239` is byte-identical to the file placed, and the file of unit 2
placed is adapted from the one at `13ee239`.

### Licence and provenance

See [Licence and provenance of unit 1](#licence-and-provenance-of-unit-1) and of
[unit 2](#licence-and-provenance-of-unit-2). The files of
`experiments/realization-product-path/` carry no SPDX line and are under the repository licence.
None of them is placed.

## Trial 2 and unit 3

This section was added by #838, the pull request that places unit 3. It changes nothing above.

Trial 2 is **refuted as registered**, and the refuting clause is about unit 3: its critical
prediction P14 claimed exactness from `Plan.toRust?_meets` for the plan `pD`, whose need asks
only for `.within 2` ([Trial 2](#trial-2-realization-product-path), "Verdict"). That verdict is
not changed, by this record or by trial 3, and no prediction of trial 2 is re-judged. Trial 2's
predictions about unit 3 (P13 to P20) are not counted for unit 3: unit 3 rests on trial 3.
Nine of trial 2's kernel theorems are used by trial 3 as reused results, under the conditions
that trial 3 preregistered (R1 to R4, under [Trial 3](#trial-3-realization-plan-check)).

Trial 1 (`daaefe5`) carried an older `Evidentc/Realization/Plan.lean` (blob
`ae6065c8222f`), which differs from the file placed in two lines of the proofs of
`Plan.toRust?_name` and `Plan.toWgsl?_name` (statements the same). It is not counted for
unit 3 either.

## Trial 3: `realization-plan-check`

This trial was added to the record by #838, the pull request that places unit 3. It backs
unit 3 only.

### Location

| | |
| --- | --- |
| Route | 3: a branch of this repository with a draft pull request |
| Repository | `kamiazya/takakazu` |
| Commit | `6ac5be0e01de2f668e592d000d6604d402938c31`, the trial and its recorded run. The preregistration and the oracle were committed alone, before any trial code, at `e66623c76177878f29c148bf459751e50cbcddad` (four files: `PREREGISTRATION.md` and the three files of `oracle/`), whose parent is `b29f55d`, the head of #831. The run log was committed at `7c14a58311ce1d387aef1e7e5ec001d485ff9f33` (`results/6ac5be0.log`, renamed from the log of an earlier run with the files uncommitted, and the README), and the fixes of the review to the README only at `a1ab60d621bd0a19bcb9ca096c1e79ba4629d089`. |
| Kept reachable by | draft pull request #835 (branch `claude/realization-trial-plan-check`, base `claude/realization-trial-product-path`, the branch of #831), whose head is `a1ab60d`; `e66623c`, `6ac5be0` and `7c14a58` are its ancestors. There is no tag. |
| Path | `experiments/realization-plan-check/` |
| Result at that commit | the result under trial is `17710181a6e677fce05ec6b1340d617db38817f1`, as for trial 2. `Evidentc/Realization/Plan.lean` blob `a418474b667c211e554bf97b7c16f12bb5308e78`, `Examples.lean` blob `35389fd742cc6b152d367540c6a463de3a8aa6fa`, `Negative.lean` blob `a9c1915737939c0c68511c000ca4ffdf8b9901f4`: the same at `1771018`, `13ee239`, `b29f55d`, `e66623c`, `6ac5be0`, `7c14a58` and `a1ab60d`, and the blobs that unit 3 places. The run checks the seven blobs of the result at the run commit and at `1771018` (`results/6ac5be0.log:9-16`). |

### Results

**Question** (preregistered in `experiments/realization-plan-check/PREREGISTRATION.md` at
`e66623c`, for the unit `realization-plan/check` only). For a plan whose need asks accuracy `a`,
does the checked path (`Plan.check`, `Plan.toRust?`, `Plan.toWgsl?`) return code exactly when
the right claim is present, refuse with the stated refusal otherwise, and give code that, by the
kernel, meets accuracy `a` (and, for the Rust, agrees at accuracy `a` with an oracle written
blind on every input of the need)? The preregistration corrects P14 of trial 2: the accuracy
the theorem gives follows from each plan's need, with an exact need for two new plans.

**Verdict: holds** (README at `a1ab60d`, `README.md:16-20`). Every critical prediction (H1 to
H6, H8 to H11 and the critical clause of H13) holds as worded, every control that serves them
is caught, R1 to R4 hold, and the non-critical H7, H12 and the rest of H13 hold too. The public
review found the verdict supported (below).

What the trial's own code (`PlanCheck/Fixture.lean`, `PlanCheck/Plans.lean`, at `a1ab60d`)
builds: the needs `needTrial` (within 2), `needExact`, `needRustOnly` (`Fixture.lean:44-54`);
the fits and plans `pD`, `pS`, `pF`, and the new `pDexact`, `pSexact` over the exact need
(`:58-83`); the bounds `bT`, `bExact` (`:86-93`); the claims as an issuer writes them, with
literal texts `L_direct`, `L_split`, `L_fixed` as an anchor independent of the product
(`:33-38`, `:111-124`); the requests `Rp`, `Rt`, `Rf` with the further requirement `nowrap`
(`:185-195`); the sites `A` (`:197`). Evaluated by compiled code (`#guard`; 58 guards for
the predictions of this unit, each with a control that changes its expected value and must fail,
N4, `results/6ac5be0.log:3409-3418`) or proven (Lean kernel; 21 theorems on `propext`,
`Classical.choice` and `Quot.sound` only, `log:3354-3396`; 20 of them back this unit, and the
other, `p0_profile`, is H12's, about `selectWith` of unit 4, and backs no unit):

| H | What, of unit 3 | Kind | Evidence at `a1ab60d` |
| --- | --- | --- | --- |
| H1 | `Plan.claimRequirement` gives, field by field, the literal requirement about `"rust: " ++ L_direct`, `L_split`, `"wgsl: " ++ L_fixed`, and the subject that `Plan.code?` and `subject` give | evaluated, 15 guards | `Plans.lean:63-96`; literal SHA-256 `log:3420-3422` |
| H2 | `Plan.check` is `.ok` for the five plans, with texts equal to the literals and to `Examples.directRust`, `splitRust`, `fixedWgsl`; a `tested` claim passes under `Rt` | evaluated, 20 guards; measured | `Plans.lean:98-143`; `log:3423-3427` |
| H3 | `pD_rust_meets`, `pS_rust_meets`, `pF_wgsl_meets`: each the single term `Plan.toRust?_meets h x hx` or `Plan.toWgsl?_meets h x hx`, at within 2; control N5: the same term at the exact statement fails with one type mismatch | proved | `Plans.lean:149-168`; `log:3398-3408` |
| H4 | `pDexact_rust_meets`, `pSexact_rust_meets`: the same term gives exactness for the exact need; no exact plan of `fixed` (reused `fixed_not_fit_exact`) | proved, reused premise | `Fixture.lean:70-77`, `Plans.lean:174-187` |
| H5 | the oracle and the preregistration unchanged since `e66623c`, their SHA-256 as pinned; the oracle's self-test (12 cases) | measured | `log:17-50` |
| H6 | the four Rust texts compiled by rustc 1.97.1 and run on every input `0..=65535`, judged by the oracle at the need's accuracy (`within:2` for `pD`, `pS`; `exact` for `pDexact`, `pSexact`): 65,536 of 65,536 each; controls N1, N2 | measured | `log:3428-3582` |
| H7 (non-critical) | the WGSL text of `pF` accepted by naga-cli 30.0.2; control N6. Validated, not executed | measured | `log:3584` |
| H8 | a claim about other code, another id, a trailing space, the other site's prefix, the text under another name: `[unmetAssurance ...]` | evaluated, 5 guards | `Plans.lean:189-205` |
| H9 | no claim, a `tested` claim, a narrower range: refused for every list of sites and every name (`pS_no_claim`, `pS_tested`, `pS_narrow`, `pF_no_claim`, `pF_tested`, `pF_narrow`, from `Plan.check_refused`); reused for `pD` | proved, evaluated (9 guards), reused | `Plans.lean:216-259` |
| H10 | a further requirement unmet, met, too narrow | evaluated (4 guards), reused | `Plans.lean:261-277` |
| H11 | `siteUnavailable` for each site, `siteMismatch` both ways, `invalidName` | evaluated (5 guards), reused | `Plans.lean:279-295` |
| H13 | the files edited since `e66623c` are only the trial's and its unit's; 29 lines of glue | git, judged | `log:102-103`; README "Glue" |

H12 backs no unit. The run's build completed (`log:3347`), and its final line is
`All realization-plan-check checks passed.` (`log:3595`).

**Reuse of nine theorems of trial 2.** `fixed_not_fit_exact`, `fixed_not_fit_rustOnly`,
`pD_no_claim`, `pD_tested`, `pD_narrow`, `pD_further_missing`, `pD_further_narrow`,
`pD_site_unavailable` and `pD_invalidName` (`ProductPath/Plans.lean:23-26`, `:172-178`,
`:200-204`, `:220-223` at `13ee239`) are reused, kept apart from the trial's own 21 theorems,
under the preregistered conditions: R1, the seven blobs of the result are the same at the run
commit and at `1771018` (`log:9-16`); R2, trial 2's Lean sources and build files are unchanged
since `f685c4d` (`log:51-52`); R3, trial 2's committed log reports its build and axiom check
as passed (`log:53-68`); R4, trial 2's `check.sh` is re-run unchanged in place, passes, and
reports the nine theorems on the three standard axioms only, with `git status` the same before
and after (`log:69-101`; the nine at `log:90-98`). Of that re-run only the build and the axiom
check are evidence here. A reused theorem is about trial 2's constants (`ProductPath.pD`, ...),
which trial 3 re-declares with the same values; it says nothing about `pS`, `pF`, `pDexact` or
`pSexact`. Through them, `Plan.check_refused_further`, `Plan.check_refused_site` and
`Plan.check_invalidName` are reached only by the reused theorems.

**What came from `Examples`, and what that means.** The model `scale`, the realizations
`direct`, `split` and `fixed`, their lowerings `directLowering`, `splitLowering`,
`fixedLowering`, the theorem `within_word` and the texts `directRust`, `splitRust`, `fixedWgsl`
come from `Evidentc.Realization.Examples` (`Fixture.lean:25-26`, `Plans.lean:17-18`);
`wordInterface` and `wordConvention` come from `Plan` itself. `Examples` is a module of unit 3:
a fixture written with the result, at its destination path on #786, and not by the trial. Under
[Incubation](../placement-policy.md#incubation), fixtures inside the result's own modules are
part of the result and do not make a trial on their own, and the preregistration says that this
use "does not count as a trial of `Examples` itself" (`PREREGISTRATION.md:42-44` at `e66623c`).
So what code outside the result tried is `Plan`'s API (`Plan`, `Bounds`, `Request`, `Further`,
`Plan.code?`, `Plan.claimRequirement`, `Plan.check`, `Plan.admits`, `Plan.toRust?`,
`Plan.toWgsl?`, `subject`, `Refusal` and the theorems above) on plans, bounds, requests and
claims that the trial built, over realizations and lowerings of the result's own fixture. No
trial code built a `Realization`, a `Lowering` or a `Convention`: building them outside the unit
was not tried. The trial also passes its candidates to `selectWith` of
`Evidentc.Realization.Select` (unit 4) to reach a plan in H2 and H12; that is not part of
unit 3.

**Negative results.** No prediction or control of the trial failed. Its README lists what it does not
establish (`README.md:228-247`): the execution of WGSL; that the printed text, compiled,
computes what the syntax tree computes (measured only for four texts on 65,537 inputs, with
rustc 1.97.1 on x86-64); guards evaluated by compiled code, not by the kernel; the oracle's
independence, which rests on the preregistration's account; `notLowerable`; the value at 65536,
recorded and never judged. Trial 2's finding that the function name is passed twice, to
`Plan.code?` and to `Plan.check`, with nothing tying them together, stands; trial 3 did not
address it.

**Not incubated by this trial.** `notLowerable` (not exercised); a `Realization`, `Lowering` or
`Convention` built outside the unit; the execution of WGSL; the theorems that no trial code
uses (listed under [Mapping of unit 3](#mapping-of-unit-3)); the module `Negative`, which no
trial imports; runtime cost or speed; targets other than Rust and WGSL.

### Reproduction

From a clean checkout of `6ac5be0e01de2f668e592d000d6604d402938c31` (or of `a1ab60d`, which
changes only the README and the log's name):

```sh
cd experiments/realization-plan-check
RUSTUP_TOOLCHAIN=1.97.1 LEAN_NUM_THREADS=1 ./check.sh
```

- **Lean:** `leanprover/lean4:v4.36.0`, in `lean-toolchain`, `std/lean-toolchain` and
  `experiments/realization-plan-check/lean-toolchain`.
- **Lake packages:** `experiments/realization-plan-check/lake-manifest.json` (path packages
  `evidentc` and `evident` of the same commit), with `lake-manifest.json` and
  `std/lake-manifest.json`; no mathlib and no git dependency.
- **Rust:** `rustc` 1.97.1, selected by `RUSTUP_TOOLCHAIN=1.97.1`; no Cargo and no `Cargo.lock`.
- **Other tools:** naga-cli 30.0.2; Python 3 (`python3 -I`; the recorded run used 3.13.18).
- The run needs the full history: `check.sh` reads blobs at `1771018` (R1), compares with
  `e66623c` (H5) and `f685c4d` (R2), and runs trial 2's `check.sh` (R4), so it needs everything
  that one needs.

The run of the trial commit is `results/6ac5be0.log` (committed at `7c14a58`, the same blob at
`a1ab60d`). **CI did not reproduce it.** On #835 at `a1ab60d`, the job
[check (realization-plan-check)](https://github.com/kamiazya/takakazu/actions/runs/50610705467/job/156167486120)
failed at R1, before any build, with `fatal: path 'std/Evident/Computation/Realization.lean'
exists on disk, but not in '17710181...'`; that job checks out the merge commit with fetch
depth 1. The run is therefore the author's, at a clean working tree, and the review read its log
and did not rerun it.

### Independent review

[Review comment on #835](https://github.com/kamiazya/takakazu/pull/835#issuecomment-7884627938),
by a separate agent that did not write the trial. It names `7c14a58`, the trial `6ac5be0`, the
preregistration and oracle `e66623c` and the result `1771018`. Finding: verdict supported,
accept with fixes; it recomputed the hashes, ran the oracle's self-test itself, and confirmed
the corrected P14 (H3, H4, N5), H1, H9, the 58 controls, the reuse of exactly the nine
registered theorems under R1 to R4, and the scope. Its five findings were on the README only
and were applied in `a1ab60d`; none changes the verdict. The reviewer ran no Lean build or rerun
and could not check the oracle's blind authorship.

### Mapping

See [Mapping of unit 3](#mapping-of-unit-3). The module files of unit 3 at `6ac5be0` and
`a1ab60d` are byte-identical to the files placed.

### Licence and provenance

See [Licence and provenance of unit 3](#licence-and-provenance-of-unit-3). The files of
`experiments/realization-plan-check/` carry no SPDX line and are under the repository licence.
None of them is placed.

## Trials 1 and 2 and unit 4

This section was added by #839, the pull request that places unit 4. Apart from the row of
unit 4 and the paragraph under [Units, in placement order](#units-in-placement-order), it
changes nothing above.

**Which trial backs unit 4.** Trial 2 (#831), read per unit, with trial 1 (#830) as support
for the assurance side. Trial 3 does not back unit 4.

- **Trial 2.** Its verdict stays **refuted as registered**: the refuting clause, of the critical
  prediction P14, is about unit 3 ([Trial 2 and unit 3](#trial-2-and-unit-3)), and no
  prediction of trial 2 is re-judged here. The predictions mapped to unit 4 in the
  preregistration are P2 to P12 (`[quality, select]` or `[select]`, `PREREGISTRATION.md:96-131`
  at `a033987`); the critical ones among them are P4, P6, P8, P9 and the missing-evidence
  clause of P12. In the per-unit table of the trial's README at `b29f55d`, unit 4 "holds,
  except the non-critical P0 clause of P12" ([Trial 2](#trial-2-realization-product-path)).
  That table was added after the result, in answer to the review, and the trial's verdict rule
  is for the whole trial: reading it per unit is a reading made after the result, as for units
  1 and 2, not a preregistered verdict per unit. Whether that reading is enough to back unit 4
  is for the independent reviewer of #839 to confirm.
- **Trial 1.** Its verdict is **refuted as registered** as well, by P3 and P6 under the empty
  profile (finding 1, which concerns unit 4 and is stated in `Select`'s documentation: "An
  empty profile requires nothing"). It tried the assurance side of unit 4 only, and its review
  lists the quality and refusal side as not exercised. It is support, not the trial that backs
  the unit.
- **Trial 3.** It calls `selectWith` to reach a plan (H2, `PlanCheck/Plans.lean:130-134` at
  `a1ab60d`), and its theorem `p0_profile` (H12, `PlanCheck/Selection.lean:38-40`, from
  `selectWith_profile`) backs no unit ([Trial 3](#trial-3-realization-plan-check)). It was
  preregistered for unit 3 only and is not counted for unit 4.

**What trial 2 tried of unit 4** (`ProductPath/Selection.lean` at `b29f55d`, the same blob as
at `13ee239`). Its candidates `cD`, `cS`, `cF` carry a subject computed from the printed
generated code (glue G3, `ProductPath/Fixture.lean`), and the profiles `Pcommon` and
`Pown "scale.direct.realizes"` ask the claim about each candidate's own subject
(`Fixture.lean:114-119`). Evaluated by compiled code (25 guards with `pinned`,
`README.md:80`) or proven (Lean kernel, on `propext`, `Classical.choice` and `Quot.sound` only,
`results/f685c4d.log:3268-3273` at `13ee239`, accepted at `:3298-3303`):

- P2 to P7 and P11, the records of `selectWith` under `Q1` to `Q6` (listed under
  [Trial 2](#trial-2-realization-product-path)); for unit 4 these are the exclusions
  `violates`, `missing` and `ambiguousValue`, the comparison by several objectives, the
  decisions `chosen`, `refused`, `tie`, `tieBroken` and `undetermined`, and the theorems
  `fixed_never_chosen_Q3` (`:64-67`, from `selectWith_excluded_not_chosen`) and
  `Q5_never_tieBroken` (`:96-98`, from `selectWith_tie_not_broken`);
- P8 (`:111-123`): four candidates with a repeated name give `duplicateNames ["direct"]` under
  each of `Q1` to `Q6`; theorem `list8_duplicateNames`, from `selectWith_duplicateNames_iff`;
- P9 (`:127-144`): a repeated subject gives `duplicateSubjects`; theorem
  `list9_duplicateSubjects`, from `selectWith_duplicateSubjects_iff`;
- P10 (`:146-155`): the names of `bestCandidates` and of `admitted`, and none of either when a
  name or a subject repeats;
- P12 (`:175-211`): a candidate without a claim excluded with `unmetAssurance` about its own
  subject, every candidate unclaimed refused, one profile that asks one realization's own id
  excluding the others, and the empty profile `P0` with no claims giving the record of P2
  except in the field `profile` (the P0 clause, falsified as worded; `selectWith_profile` is
  the theorem).

The log does not say whether the guards were evaluated afresh or replayed from the build cache
([Trial 2](#trial-2-realization-product-path)).

**What trial 1 tried of unit 4** (`experiments/evidence-basis/` at `daaefe5`). The theorems
`not_chosen_of_unsatisfied`, `measured_not_chosen`, `assuming_not_chosen`
(`EvidenceBasis/Basis.lean:273-311`) and `Cases.e3_not_chosen` (`Cases.lean:221-229`) are built
on `selectWith_excluded_not_chosen`, `Candidate.excluded_of_unmet` (`Basis.lean:281`) and
`Selection.retarget_same` (`:293`). The tables `Cases.table` and `Cases.table2`
(`Cases.lean:163-190`) evaluate `selectWith` on one and two candidates under the profiles
`Pp`, `Pt` and `Px`, which state no subject (`:135-144`); `Cases.lean:201-202` pins finding 2.
Its review lists as not exercised: `ambiguousValue`, `violates`, `missing`, `tie`,
`tieBroken`, `undetermined`, `duplicateNames`, `duplicateSubjects`, `bestCandidates`,
`Admitted`, and requirements that state a subject. Trial 2 exercised all of these except
`Admitted` as a strategy's input and requirements that state a subject.

**Findings that concern unit 4, and where they stand.**

1. The empty profile admits any evidence (trial 1, finding 1; trial 2, P12). Stated in
   `Select`'s documentation, unchanged.
2. A weaker record beside a proof over the same range excludes a candidate that the proof alone
   admits (trial 1, finding 2, E2 + E4 under `Pp`). The review of #830 found that it was not in
   `Select`'s stated boundary, only in an example's comment. #839 states it there (below,
   [The documentation of `Select`](#the-documentation-of-select)).
3. `Selection.Candidate.claims` accepts any hand-written claim (trial 1, finding 4). Stated in
   `Select`'s documentation, unchanged: what the subject of a candidate is, and who issued a
   claim, are the caller's.

**Not part of unit 4.** The draft pull requests #829 (`selectWithAllowing`, a selection with an
explicit set of allowed assumptions) and #834 (`SelectChecks`, a record of every check of a
selection's candidates) are on branches based on #787. Neither is placed by #839, and no trial
of this record tries them.

### The documentation of `Select`

The file placed differs from the file at `1771018` and at the commits of trials 1 to 3 (blob
`c6171476d985`) in its module documentation (`/-! ... -/`), in three places, and in two
declarations restated through unit 2's order, with definitionally equal statements (below,
[The comparison restated through `Metric.NoWorse`](#the-comparison-restated-through-metricnoworse)):
no other declaration, statement, proof, docstring of a declaration or example changed. #839 also
edits, outside unit 4's sections, one item of [Mapping of unit 2](#mapping-of-unit-2), to point to
this restatement. The places of the module documentation:

- a paragraph added among the boundaries, after "What this does not establish":

  > **A weaker record over the same range excludes.** The assurance model compares the records of
  > one range: a claim serves a requirement only when every claim that the requirement reads over
  > the same range also meets its level without an assumption (`Assurance.Requirement.Serves`,
  > `Assurance.Requirement.not_serves_of_not_good`). So a correct but weaker claim of a candidate,
  > at a lower level or with an assumption, with the id and the subject that the requirement reads
  > and over the same range as a claim that meets the requirement, makes the requirement unmet,
  > unless a claim over another range serves it, and the candidate is then excluded with
  > `unmetAssurance`, although that claim alone meets the requirement. The example `twoClaims .proven .tested` below pins this, in either order
  > of the claims. A record over another range is not compared
  > (`Assurance.Requirement.Serves.cons_of_other_range`): a weaker claim over a range that no
  > supporting claim states leaves a met requirement met, when it is not a refutation that applies
  > and its range is well-formed (`Assurance.Requirement.SatisfiedWith.cons_of_other_range`). The
  > selection does not decide which records a caller meant to count, so a caller should not attach
  > to a candidate a weaker record over the same range that it does not mean to count.

- item 6 of "Changed in meaning, relative to the third version", which said that such a claim
  makes the requirement unmet "also beside a claim that meets it" whenever "its range supports
  the requirement", without "over the same range". Before:

  > 6. a claim about the candidate's subject that carries an assumption, or is below the level
  >    asked, had no effect before and now counts: when its range supports the requirement, the
  >    requirement is unmet, also beside a claim that meets it, as for such a claim that states
  >    no subject before.

  After:

  > 6. a claim about the candidate's subject that carries an assumption, or is below the level
  >    asked, had no effect before and now counts, as such a claim that states no subject counted
  >    before: over the same range as a claim that meets the requirement, it makes the requirement
  >    unmet, unless a claim over another range serves it; over a range that no supporting claim
  >    states, it leaves a met requirement met, when its range is well-formed and it is not a
  >    refutation that applies (item 5).

- a paragraph added after the decisions, stating that the comparison on an objective is
  stated with Quality's order `Metric.NoWorse` lifted to candidates, which part is Quality's and which the
  selection's:

  > The comparison on an objective is stated with Quality's order `Metric.NoWorse`, lifted to two
  > candidates that both have a value (`AtLeastAsGood`), and `best_spec` states that the best value is no
  > worse than every value: Quality owns the order and the meaning of a bound, and this module
  > owns evaluating the candidates, choosing, breaking ties and the record.

The earlier item 6 overstated the effect. Evaluated with `selectWith` on the branch of #839 (a
scratch file, not kept): under the profile `realizes` proven over `x` in `[0, 65535]`, stating
no subject, the candidate `direct` with a proven claim about its subject over `[0, 100000]` and
a tested one over `[0, 70000]`, both covering the asked range, is chosen; with the tested claim
over `[0, 100000]`, the same range, it is excluded with `unmetAssurance`, and `split` is chosen.
The cited names are declared in `Evident.Verification.Assurance` on this base.

### The comparison restated through `Metric.NoWorse`

At the maintainer's request, the comparison of the selection is stated with unit 2's order
where the two mean the same. Two declarations of `Select.lean` are restated, with the same
names:

- the definition `AtLeastAsGood m c c'`, before
  `∃ v v', c.value? m = some v ∧ c'.value? m = some v' ∧ if m.lowerIsBetter then v ≤ v' else v' ≤ v`,
  after `∃ v v', c.value? m = some v ∧ c'.value? m = some v' ∧ m.NoWorse v v'`;
- the theorem `best_spec`, before
  `if m.lowerIsBetter then best m vs ≤ v else v ≤ best m vs`, after
  `m.NoWorse (best m vs) v`; its proof gains `unfold Metric.NoWorse` before the same steps.

`Metric.NoWorse v w` is defined as `if m.lowerIsBetter then v ≤ w else w ≤ v`, so each new
statement is the old one with that definition unfolded. Checked by the Lean kernel in a scratch
file on the branch of #839 (not kept), stating the old forms against the new declarations:
`AtLeastAsGood m c c' ↔ ∃ v v', c.value? m = some v ∧ c'.value? m = some v' ∧ if m.lowerIsBetter
then v ≤ v' else v' ≤ v` holds by `Iff.rfl`, and `best_spec m hv` has the type
`if m.lowerIsBetter then best m vs ≤ v else v ≤ best m vs` as it stands. The function `best`, which chooses a value
(`if m.lowerIsBetter then vs.min? else vs.max?`), is unchanged, as is every other declaration;
the axiom shards of unit 4 are unchanged.

The responsibilities correspond as follows. `Metric.NoWorse` (unit 2) is the order a metric's
direction gives on values; `AtLeastAsGood` (unit 4) is that order lifted to two candidates that
both have a value; `best_spec` states that `best` gives a value no worse than every value.
Unit 2 owns the order and the meaning of a bound; unit 4 owns evaluating candidates, choosing,
tie-breaking and the record. The trials tried the comparison through `selectWith` (trial 2, on
lower-is-better objectives only, P2 to P7 and P11), and its meaning is unchanged by the
restatement.

So one theorem, `best_spec`, is changed in statement and none is new. Its new statement is
definitionally equal to the old one, so the check of [When incubation
holds](../placement-policy.md#incubation) that a changed theorem stays within a tried
responsibility is met by the old statement's: the comparison on objectives, tried by trial 2
through `selectWith` as above. Neither trial names `best_spec` or `AtLeastAsGood` in its code.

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

## Mapping of unit 2

Unit 2 is the module `Evident.Computation.Quality`, the file
`std/Evident/Computation/Quality.lean`. The file placed (blob
`5923a7e798ec90831469b64a2dc4971b4c344df0`) is adapted from the file at both trial commits (blob
`c73e54cf33dffb48ef882cab4ab0c1a0df611fee`, the same at `daaefe5`, `17710181`, `a033987`,
`f685c4d`, `13ee239` and `b29f55d`). The trial file declares no theorem; the maintainer decided
that unit 2 is placed with theorems rather than without, so that `common.semantic-assurance`
can be assessed for it. The definition `Metric.NoWorse`, its `Decidable` instance, five theorems
and lines of the module documentation were added; every declaration of the trial file is kept
with the same full name and the same statement. It imports nothing. Its theorems, as the
library suite reports them (`tests/library/axioms/Evident.Computation.Quality.txt`), are the five
new ones, on `propext` and `Quot.sound` at most.

| Declaration placed (in `Evident.Computation.Quality`) | Trial declaration | Statement | Used by trial 1 (`daaefe5`) | Used by trial 2 (`13ee239`) |
| --- | --- | --- | --- | --- |
| `Metric` (`name`, `lowerIsBetter`) | the same name | same | `Example.divisions` of unit 4, in `q` and the method values | `maxError`, `divisions` (lower is better) and `inputBits` (higher is better), written by the trial |
| `Bound` (`metric`, `limit`) | the same name | same | no | in `Q2`, `Q3`, `Q4` and in expected records, written by the trial |
| `Bound.admits` | the same name | same | no | only inside `selectWith` (`hardExclusions`, unit 4), on `Q2`, `Q3`, `Q4` (P3, P4, P5) |
| `TieRule.refuse` | the same name | same | the default of `q`; never reached | the default of `Q1` to `Q5`; reached by `Q5` (P6) |
| `TieRule.leastName` | the same name | same | no | `Q6` and `{ Q1 with tie := .leastName }` (P7) |
| `Requirement` (`hard`, `objectives`, `tie := .refuse`) | the same name | same | `q`: no bound, one objective | `Q1` to `Q6`, passed to `selectWith` (P2 to P7, P11) |
| derived `DecidableEq` of `Metric`, `Bound`, `TieRule`, `Requirement` | the same | same | inside `selectWith` | inside `selectWith` (`Facts.value?`) and the derived equality of `Selection.Record`, which `pinned` compares |
| derived `Repr` of the same | the same | same | no | no |
| `Metric.NoWorse` and its `Decidable` instance (new) | none | new | no | no |
| theorem `Metric.NoWorse.refl` (new) | none | new | no | no |
| theorem `Metric.NoWorse.trans` (new) | none | new | no | no |
| theorem `Metric.noWorse_total` (new) | none | new | no | no |
| theorem `Bound.admits_iff` (new) | none | new | no | no |
| theorem `Bound.admits_of_noWorse` (new) | none | new | no | no |

**New declarations and the responsibilities tried.** No trial ran `Metric.NoWorse`, its
instance or any of the five theorems: they are new, added for the placement. This record reads
each as falling under a responsibility that trial 2 tried:

- `Metric.NoWorse`, its instance, `Metric.NoWorse.refl`, `Metric.NoWorse.trans` and
  `Metric.noWorse_total`: the order a metric's direction gives on values. It is the order that
  `selectWith` uses for objectives: `best` (`Select.lean:539-540` at `13ee239`, unit 4) takes the
  least value when lower is better and the greatest otherwise, and `best_spec` (`:698-699`) and
  `AtLeastAsGood` (`:655-657`) state it with the same condition as `Metric.NoWorse`. Trial 2
  exercised it through `selectWith`, on lower-is-better objectives only (P2 to P7, P11). Unit 4
  keeps its own statement of the condition and is not changed by #837; #839, which places
  unit 4, restates `AtLeastAsGood` and `best_spec` through `Metric.NoWorse` (see
  [Mapping of unit 4](#mapping-of-unit-4)).
- `Bound.admits_iff` and `Bound.admits_of_noWorse`: the meaning of `Bound.admits`, which
  trial 2 tried with bounds in both directions through `selectWith` (`hardExclusions`): `Q2`
  and `Q3` lower is better, `Q4` higher is better (P3 to P5), with a value equal to the limit on
  a lower-is-better metric (P3).

Under [When incubation holds](../placement-policy.md#incubation), each theorem marked changed
or new stays within a responsibility that a trial tried, and a further trial is due only where
it does not. This record reads the five new theorems as within the responsibilities above, so
that no further trial is due; that is the record's reading, and the independent reviewer of
#837 confirms or refutes it. The theorems state nothing about candidates: evaluating them,
choosing the best, executing the tie rule and the correctness of a selection stay unit 4's.
What the trials did with each declaration of the trial file, and what they did not try, is
under trial 1 ("What it tried of unit 2") and trial 2 ("P2 to P7 and P11" and "Not incubated
by this trial").

**What the trials tried that is not placed by #837, and why.**

| Tried | Not placed because |
| --- | --- |
| `Evidentc.Realization.Select` (`selectWith`, which evaluates the requirements, and its examples, among them `Example.divisions`), `Evidentc.Realization.{Plan,Examples,Negative,SelectControls}` | Units 3 and 4, each placed by its own pull request, if at all. |
| All files under `experiments/evidence-basis/` and `experiments/realization-product-path/` | Code that uses the result in a trial; the policy does not place it. |

## Licence and provenance of unit 2

| | |
| --- | --- |
| Licence of the placed file | `MIT OR Apache-2.0` (its SPDX line), the licence of `std/` |
| Licence of the destination | `MIT OR Apache-2.0` (`std/`) |
| Copied, adapted or written anew | Adapted (theorems and documentation added): the file at both trial commits (blob `c73e54cf33dffb48ef882cab4ab0c1a0df611fee`) is the result itself, written at its destination path on #787 and carried unchanged by both trial commits; #837 adds `Metric.NoWorse`, its `Decidable` instance, five theorems and lines of the module documentation (blob `5923a7e798ec90831469b64a2dc4971b4c344df0`). No code of either trial is copied or adapted. |
| Authors | The commits that wrote the trial file (`8da1497` to `eb6bf32` on #787) have the author `Claude`, an AI coding agent, and were pushed under the repository owner's account. |
| Third-party code | None. |
| Relicensing | None needed: the file was written and adapted under the destination's licence and keeps it. |

## Mapping of unit 3

Unit 3 is the modules `Evidentc.Realization.Plan`, `Evidentc.Realization.Examples` and
`Evidentc.Realization.Negative`, the files `Evidentc/Realization/Plan.lean`, `Examples.lean`
and `Negative.lean`. The files placed are byte-identical to the files at the result under
trial `1771018` and at every commit of trial 3 (blobs `a418474b667c`, `35389fd742cc`,
`a9c191573793`; see [Trial 3](#trial-3-realization-plan-check), Location), so every declaration
has the same full name and the same statement. They are built by the globs of the library
`Evidentc` and are not imported by the root module `Evidentc`, as at `1771018`, where
`Evidentc.lean` is the same blob as on the base of #838. One module that `Plan` reaches by import
differs between `1771018` and the base of #838: `Evidentc/Claim.lean`, with 720 lines added and none
removed; the other modules it reaches are the same, and so are the three axiom shards. Their theorems, as the library suite
reports them (`tests/library/axioms/Evidentc.Realization.Plan.txt`, `...Examples.txt`,
`...Negative.txt`, the same blobs as at `1771018` and `a1ab60d`), are 81: 31, 13 and 37. Nine of
them are proof fields of structures or theorems that the frontend's `model_frontend` generates,
not declared with `theorem`; the other 72 are declared with `theorem`. "Used" below means used
by the trial's own code, at `a1ab60d`; "reused" means through the nine theorems of trial 2
reused under R1 to R4.

| Theorems placed (in `Evidentc.Realization`) | Trial declaration | Statement | Used by trial 3 |
| --- | --- | --- | --- |
| `Plan.toRust?_meets`, `Plan.toWgsl?_meets` | the same names | same | yes: H3 (`pD_rust_meets`, `pS_rust_meets`, `pF_wgsl_meets`) and H4 (`pDexact_rust_meets`, `pSexact_rust_meets`), each the single term |
| `Plan.check_refused` | the same name | same | yes: H9 (`pS_*`, `pF_*`); reused (`pD_no_claim`, `pD_tested`, `pD_narrow`) |
| `Plan.check_refused_further`, `Plan.check_refused_site`, `Plan.check_invalidName` | the same names | same | reused only (`pD_further_missing`, `pD_further_narrow`, `pD_site_unavailable`, `pD_invalidName`); the outcomes are also evaluated by guards (H10, H11) |
| `Plan.toRust?_checked`, `Plan.toWgsl?_checked`, `Lowering.meets`, `Plan.meets` | the same names | same | only inside the proofs of `Plan.toRust?_meets` and `Plan.toWgsl?_meets` (`Plan.meets` through `Lowering.meets`), not in the trial's statements |
| `Plan.check_ok_iff`, `Plan.code?_checked` | the same names | same | only inside proofs, not in the trial's statements: of `Plan.check_evidence` (`Plan.lean:510`, `:514`), which `Plan.check_admits` and so `Plan.check_refused` use, and H9 uses `Plan.check_refused` directly; `Plan.check_ok_iff` also in `Plan.check_further` and `Plan.check_refused_site` (`:582`, `:601`); both in `Plan.toRust?_meets`, `Plan.toWgsl?_meets`, `Plan.toRust?_name` and `Plan.toWgsl?_name` (`:668-704`) |
| `Plan.check_admits`, `Plan.check_evidence`, `checked_params_nodup`, `assignment_holds`, `aboutSite_subject` | the same names | same | only inside the proof of `Plan.check_refused` |
| `Plan.check_further` | the same name | same | only inside the proof of `Plan.check_refused_further`, which only the reused theorems use |
| `Plan.fit`, `Bounds.inside` (proof fields) | the same names | same | given in the trial's plans and bounds (`pD` to `pSexact`, `bT`, `bExact`) |
| `Lowering.arity`, `Lowering.agrees` (proof fields) | the same names | same | only through the lowerings of `Examples` |
| `Further.asks` (proof field) | the same name | same | given by its default in `nowrap` (H10) |
| `Further.asks_guarantee`, `Further.satisfied_witness`, `Plan.serves`, `Plan.code?_valid`, `Plan.toRust?_name`, `Plan.toWgsl?_name`, `Plan.toRust?_wgsl`, `Plan.toWgsl?_rust` | the same names | same | no (H11's `siteMismatch` outcomes are evaluated by guards, not through `Plan.toRust?_wgsl` or `Plan.toWgsl?_rust`) |
| `Examples.within_word` | the same name | same | yes, in `bT` and `bExact` |
| `Examples.direct_realizes`, `split_realizes`, `fixed_realizes`, `representable`, and the generated `directModel.denote_eq`, `splitModel.denote_eq`, `fixedModel.denote_eq` | the same names | same | only inside the values `direct`, `split`, `fixed` and their lowerings, which the trial took from `Examples` |
| `Examples.planFull_rust_meets`, `planSmall_rust_meets`, `planApprox_wgsl_meets`, `check_ownClaim`, `scale_plan_nonvacuous` | the same names | same | no |
| `Negative.half_realizes`, `direct_not_fit_full`, `fixed_not_fit_exact`, `small_no_claim`, `small_tested`, `small_assumption`, `unmetAssurance_kind`, `small_other_id`, `small_bare`, `small_no_subject`, `small_no_range`, `small_other_site`, `small_narrow`, `small_other_variable`, `small_two_ranges`, `planSmall_evidence`, `bitExact_other_subject`, `bitExact_narrow`, `bitExact_two_ranges`, `direct_not_fit_wgsl`, `small_site_unavailable`, `siteUnavailable_kind`, `siteMismatch_kind`, `impostor_named_split`, `impostor_not_fit_full`, `planImpostor_evidence`, `identity_not_lowering_of_split`, `small_no_code`, `injecting_invalid`, `invalidName_kind`, `injecting_name_refused_rust`, `injecting_name_refused_wgsl`, `no_rust_code_under_injecting_name`, `no_wgsl_code_under_injecting_name`, `small_weak_claims`, `small_weak_claims_tested`, and the generated `idModel.denote_eq` | the same names | same | no: no trial imports `Negative`. Trial 2's own `fixed_not_fit_exact` (`ProductPath`) has the name of `Negative.fixed_not_fit_exact` and is a different theorem |

The definitions used by the trial's code are `Site`, `subject`, `Refusal` (four of its five
constructors; not `notLowerable`), `Further`, `Request`, `Plan`, `Bounds`, `Lowering` (as a
type), `Code`, `Code.print` (through `print`), `Plan.code?`, `Plan.claimRequirement`,
`Plan.check`, `Plan.admits`, `Plan.toRust?`, `Plan.toWgsl?`, `wordInterface`, `wordConvention`,
and, from `Examples`, `scale`, `direct`, `split`, `fixed`, `directLowering`, `splitLowering`,
`fixedLowering`, `directRust`, `splitRust`, `fixedWgsl`. The other definitions of the three
modules (among them `Convention` as a value, `Within`, `assignment`, `aboutSite`,
`Plan.requirements`, `Lowering.range`, `Refusal.kind`, the needs, plans, bounds and claims of
`Examples`, and every definition of `Negative`) are the same and were not used by the trial's
code, except inside the functions above.

No theorem is changed or new, so the check of [When incubation
holds](../placement-policy.md#incubation) that a changed or new theorem stays within a tried
responsibility does not arise for unit 3. The theorems marked "no", and those used only inside proofs, are placed with their modules;
no trial code states anything with them, and the ones marked "no" are not incubated by a trial.

**What the trials tried that is not placed by #838, and why.**

| Tried | Not placed because |
| --- | --- |
| `Evidentc.Realization.Select` (`selectWith`, which trials 2 and 3 use to reach a plan) and `Evidentc.Realization.SelectControls` | Unit 4, placed by its own pull request, if at all. |
| `Evident.Computation.Realization`, `Evident.Computation.Quality` | Units 1 and 2, placed by #836 and #837. |
| All files under `experiments/realization-plan-check/` and `experiments/realization-product-path/`, and the oracle | Code that uses the result in a trial; the policy does not place it. |

## Licence and provenance of unit 3

| | |
| --- | --- |
| Licence of the placed files | none of the three carries an SPDX line; they are under the repository licence, `AGPL-3.0-only` with the takakazu Output Exception, as the other files of `Evidentc/` |
| Licence of the destination | the same (`Evidentc/`, the repository licence) |
| Copied, adapted or written anew | Copied unchanged: the files are the result itself, written at their destination paths on #786 and carried unchanged by the commits of trials 2 and 3. No code of a trial is copied or adapted. |
| Authors | The commits that wrote the files (`dca9f78` to `4b42ed1` on #786, and in `Plan.lean` the merge `eafa0d3` on #786, which added one line to each of the proofs of `Plan.toRust?_name` and `Plan.toWgsl?_name` when the branch was updated from `main`) have the author `Claude`, an AI coding agent, and were pushed under the repository owner's account. |
| Third-party code | None. |
| Relicensing | None needed: the files were written under the destination's licence and keep it. |

## Mapping of unit 4

Unit 4 is the modules `Evidentc.Realization.Select` and `Evidentc.Realization.SelectControls`,
the files `Evidentc/Realization/Select.lean` and `SelectControls.lean`.
`SelectControls.lean` is byte-identical to the file at the result under trial `1771018` and at
every commit of trials 1 to 3 (blob `a698571d16d7`). `Select.lean` is the file at those commits
(blob `c6171476d985`) with its module documentation changed and two declarations,
`AtLeastAsGood` and `best_spec`, restated through `Metric.NoWorse` with definitionally equal
statements, and nothing else
([The documentation of `Select`](#the-documentation-of-select)); the file placed is blob
`ec2f2b94debb`. Every declaration therefore has the same full name, and the same statement up to
unfolding `Metric.NoWorse`. They
are built by the globs of the library `Evidentc` and are not imported by the root module
`Evidentc`, as at `1771018`, where `Evidentc.lean` is the same blob as on the base of #839.
`Select` imports `Evident.Computation.Quality` (unit 2) and `Evident.Verification.Assurance`,
and `SelectControls` imports `Lean.Elab.Command` and `Select`. Every file under `std/` is the
same at `1771018` and on the base of #839 except `std/Evident/Computation/Quality.lean`, which
unit 2 adapts by adding `Metric.NoWorse`, its instance and five theorems, with every
declaration of the trial file unchanged (see [Mapping of unit 2](#mapping-of-unit-2)); of the
added declarations `Select` names `Metric.NoWorse` only, in the two restated declarations, and
its axiom shards are unchanged. Their theorems, as the library suite reports them
(`tests/library/axioms/Evidentc.Realization.Select.txt`, `...SelectControls.txt`, the same blobs
as at `1771018`, `daaefe5` and `b29f55d`), are 136: 99 and 37. One of them,
`Selection.Admitted.admitted`, is the proof field of a structure; the other 135 are declared
with `theorem`, 43 of them `private` (reported under the prefix
`_private.Evidentc.Realization.Select.0.`). "Used" below means named by the trial's own code;
"inside proofs" means reached only through the proofs of the theorems that the trial names,
transitively, as the environment on this branch records the constants each proof uses (the
module file's proofs are those of the trial commits, except that the proof of `best_spec` gains
`unfold Metric.NoWorse`).

| Theorems placed (in `Evidentc.Realization`) | Trial declaration | Statement | Module file | Used by trial 1 (`daaefe5`) | Used by trial 2 (`b29f55d`) |
| --- | --- | --- | --- | --- | --- |
| `selectWith_excluded_not_chosen` | the same name | same | docstring changed | yes: `not_chosen_of_unsatisfied` (`Basis.lean:281`), and through it `measured_not_chosen`, `assuming_not_chosen`, `Cases.e3_not_chosen` | yes: `fixed_never_chosen_Q3` (`Selection.lean:67`, P4) |
| `Candidate.excluded_of_unmet` | the same name | same | docstring changed | yes: `not_chosen_of_unsatisfied` (`Basis.lean:281`) | no |
| `Selection.retarget_same` | the same name | same | docstring changed | yes: `measured_not_chosen` (`Basis.lean:293`) | no |
| `selectWith_tie_not_broken` | the same name | same | docstring changed | no | yes: `Q5_never_tieBroken` (`Selection.lean:98`, P6) |
| `selectWith_duplicateNames_iff` | the same name | same | docstring changed | no | yes: `list8_duplicateNames` (`Selection.lean:123`, P8) |
| `selectWith_duplicateSubjects_iff` | the same name | same | docstring changed | no | yes: `list9_duplicateSubjects` (`Selection.lean:144`, P9) |
| `selectWith_chosen_mem`, `applyTie_chosen`, `applyTie_duplicateNames`, `applyTie_tieBroken`, `mem_sortByName`, `eq_of_map_nodup`; private: `compareByObjectives_chosen_mem`, `compareByObjectives_ne_duplicateNames`, `compareByObjectives_ne_tieBroken`, `compareByObjectives_tie_mem`, `decideSurvivors_chosen_mem`, `decideSurvivors_ne_duplicateNames`, `decideSurvivors_ne_tieBroken`, `decideSurvivors_tie_mem`, `mem_survivors_sortByName`, `select_decision_of_nodup`, `select_decision_of_not_nodup`, `select_chosen_mem`, `select_tieBroken`, `select_duplicateNames_iff`, `facts_names`, `selectWith_select`, `selectWith_decision_select`, `selectWith_nodup` | the same names | same | docstring changed | inside proofs only | inside proofs only |
| `assuranceExclusions_eq_nil_iff`, `meets_of_exclusions_nil`, `Candidate.meets_of_exclusions_nil` | the same names | same | docstring changed | inside proofs only (of `Candidate.excluded_of_unmet`) | no |
| `applyTie_duplicateSubjects`; private: `compareByObjectives_ne_duplicateSubjects`, `decideSurvivors_ne_duplicateSubjects`, `select_tie_not_broken`, `select_ne_duplicateSubjects` | the same names | same | docstring changed | no | inside proofs only |
| `Selection.Admitted.admitted` (proof field) | the same name | same | docstring changed | no | given only inside `admitted`, which P10 evaluates (`Selection.lean:153-155`) |
| `best_spec` | the same name | changed (restated): `m.NoWorse (best m vs) v` for `if m.lowerIsBetter then best m vs ≤ v else v ≤ best m vs`, definitionally equal (checked by the kernel: the old form follows from the new one directly) | docstring changed; statement restated | no | no |
| `assuranceExclusions_check_perm`, `keptBy_nil`, `mem_of_mem_keptBy`, `keptBy_equal`, `applyTie_refuse`, `applyTie_of_chosen`, `applyTie_refused_iff`, `sortByName_perm`, `sortNames_perm`, `selectWith_profile`, `Selection.retarget_of_none`, `Selection.retarget_of_some`, `selectWith_chosen_meets`, `selectWith_tieBroken`, `selectWith_perm`, `Candidate.facts_claims_perm`, `selectWith_claims_perm`, `selectWith_chosen_best_first`, `selectWith_chosen_unique`, `bestCandidates_eq_nil_of_duplicateNames`, `bestCandidates_eq_nil_of_duplicateSubjects`, `mem_bestCandidates`, `bestCandidates_equal`, `selectWith_tie`, `selectWith_chosen_of_only`, `selectWith_refused_iff`, `selectWith_considered`, `selectWith_excluded`, `Candidate.excluded_of_no_claim_about`, `selectWith_other_subject_not_chosen`, `selectWith_chosen_supported`, `Selection.Admitted.meets`, `admitted_eq_nil_of_duplicateNames`, `admitted_eq_nil_of_duplicateSubjects`, `mem_admitted`, `exists_mem_admitted_iff`, `selectWith_chosen_admitted`, `selectWith_tieBroken_admitted` | the same names | same | docstring changed | no | no (`selectWith_profile` is named in the README's P12 row only; trial 3's `p0_profile` uses it and backs no unit) |
| private: `compareByObjectives_ne_refused`, `compareByObjectives_chosen_best_first`, `compareByObjectives_tie_of_kept`, `compareByObjectives_chosen_unique`, `decideSurvivors_refused_iff`, `best_singleton`, `keptBy_singleton`, `eq_singleton_of_nodup`, `select_perm`, `select_chosen_meets`, `select_chosen_best_first`, `select_chosen_unique`, `select_tie`, `select_chosen_of_only`, `select_refused_iff`, `select_considered`, `select_excluded`, `select_profile`, `mem_survivors_facts`, `bestCandidates_of_nodup`, `selectWith_subjects_nodup` | the same names | same | docstring changed | no | no |
| `SelectControls.never_chosen`, `chosen_of_pair`, `unclaimed_never_chosen`, `tested_never_chosen`, `realizesAbout_as_written`, `scale_admitted`, `scale_other_subject`, `scale_own_subject`, `scale_no_subject`, `scale_narrow`, `scale_no_range`, `scale_two_ranges`, `other_subject_never_chosen`, `narrow_range_never_chosen`, `split_chosen_direct_other_subject`, `realizesOver_about_own`, `own_admitted`, `own_no_subject`, `own_narrow`, `own_no_range`, `own_two_ranges`, `own_borrowed`, `direct_chosen_split_unclaimed`, `split_chosen_direct_unclaimed`, `direct_chosen_split_borrowing`, `split_chosen_direct_borrowing`, `borrowing_never_chosen`, `tie_refused_by_default`, `tie_is_the_decision`, `tied_best`, `tied_decision`, `shared_claim_admits_both`, `shared_subject_refused`, `shared_subject_never_chosen`, `unclaimed_not_admitted`, `shared_subject_not_admitted`, `shared_subject_no_best` | the same names | same | same | no: no trial imports `SelectControls` | no: no trial imports `SelectControls` |

The definitions used by the trials' code are `selectWith`, `Selection.Candidate`,
`Selection.Record`, `Selection.Decision`, `Selection.Exclusion`, `Selection.Step`,
`Selection.Facts` (its names), `Selection.retarget` (trial 1), `exclusions`, `Candidate.facts`,
`bestCandidates`, `admitted` with the field `candidate` of `Selection.Admitted`, `sortNames` and
`repeated` (trial 2), and, from the module's examples, `Example.divisions` (trial 1). The other
definitions (among them `select` and the private functions, `Candidate.profile`, `keptBy`,
`applyTie`, `Selection.Admitted` as a type a function takes, and every definition of
`SelectControls`) are the same and were not used by the trials' code, except inside the
functions above. One of them is restated: `AtLeastAsGood`, through `Metric.NoWorse`, with a
definitionally equal body
([The comparison restated through `Metric.NoWorse`](#the-comparison-restated-through-metricnoworse)).

**Not incubated by a trial.** Checked by search at `daaefe5`, `b29f55d` and `a1ab60d`:

- a requirement of a profile that states a subject: every profile that trial code passes to
  `selectWith` states none (`Pp`, `Pt`, `Px` at `daaefe5`, `Cases.lean:135-144`; `Pown`,
  `Pcommon`, `P0` at `b29f55d`, `Fixture.lean:114-119`), so the case of
  `Selection.retarget_of_some`, and the second case of `selectWith_chosen_supported`, were not
  tried; no trial names `retarget_of_some`;
- `Selection.Admitted` as the input of a strategy: no trial code writes a function from
  `List (Selection.Admitted p q)`; trial 2 evaluates the names that `admitted` gives (P10);
- a weaker claim over a range other than that of a claim that meets the requirement: no trial
  builds one beside a proof; the corrected item 6 rests on `Assurance` and on the evaluation
  above, not on a trial;
- a refuted claim among a candidate's claims (item 5 of "Changed in meaning"): no trial code
  builds a claim with the status `refuted`;
- a profile with more than one requirement: every profile that trial code passes to
  `selectWith` has at most one (`Cases.lean:135-144` at `daaefe5`, `Fixture.lean:114-119` at
  `b29f55d`);
- the theorems marked "no" above, and the module `SelectControls`, which no trial imports (no
  Lean file of a trial names it; trial 2's preregistration names it as part of the unit, at
  `PREREGISTRATION.md:18`, and the preregistrations and READMEs of trials 2 and 3 and trial 3's
  `check.sh` name its blob, but no trial code runs it).

The theorems marked "no", and those used only inside proofs, are placed with their modules; no
trial code states anything with them, and the ones marked "no" are not incubated by a trial.

**What the trials tried that is not placed by #839, and why.**

| Tried | Not placed because |
| --- | --- |
| `Evident.Computation.Realization`, `Evident.Computation.Quality`, `Evidentc.Realization.{Plan,Examples,Negative}` | Units 1 to 3, placed by #836, #837 and #838. |
| All files under `experiments/evidence-basis/`, `experiments/realization-product-path/` and `experiments/realization-plan-check/`, and the oracle | Code that uses the result in a trial; the policy does not place it. |
| The adapter proposals of trial 1 (an allowing entry to the selection, candidates built from evidence values, assumptions keyed by a registry, the measurement kind in requirements) | Not part of this feature, as under [Mapping of unit 1](#mapping-of-unit-1); #829, a separate draft of an allowing entry, is not placed by #839. |

## Licence and provenance of unit 4

| | |
| --- | --- |
| Licence of the placed files | neither carries an SPDX line; they are under the repository licence, `AGPL-3.0-only` with the takakazu Output Exception, as the other files of `Evidentc/` |
| Licence of the destination | the same (`Evidentc/`, the repository licence) |
| Copied, adapted or written anew | Adapted (documentation and two restated declarations). `SelectControls.lean` is copied unchanged. `Select.lean` is the result written at its destination path on #787, carried unchanged by the commits of trials 1 to 3 (blob `c6171476d985`), with its module documentation changed by #839 in three places (two paragraphs added, item 6 corrected) and, at the maintainer's request, `AtLeastAsGood` and `best_spec` restated through `Metric.NoWorse` with definitionally equal statements and the same names (the proof of `best_spec` gains `unfold Metric.NoWorse`); no other declaration, statement or proof is changed (blob `ec2f2b94debbdddc24a6ac34267933f340740e35`). No code of a trial is copied or adapted. |
| Authors | The commits that wrote the files (`8da1497` to `37f3d92` on #787) have the author `Claude`, an AI coding agent, and were pushed under the repository owner's account. The change of the module documentation and the restatement of the two declarations are made by #839. |
| Third-party code | None. |
| Relicensing | None needed: the files were written under the destination's licence and keep it. |

## Placements

| Unit | Pull request | Record at its placing commit |
| --- | --- | --- |
| 1 `computation-realization/relation` | #836 | this file, at the commit that merges #836 |
| 2 `computation-quality/requirement` | #837 | this file, at the commit that merges that pull request |
| 3 `realization-plan/check` | #838 | this file, at the commit that merges that pull request |
| 4 `realization-selection/select` | #839 | this file, at the commit that merges that pull request |
