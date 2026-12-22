# Amendment to PREREG-S2SET, registered before any build

Status: registered after the independent review of PREREG-S2SET (committed at 0a053624, which
this amendment does not edit) and before anything is built or run. Each finding of the review gets
a response below: B1, S1–S8 and nits N1–N6. Where this amendment and PREREG-S2SET differ, this
amendment wins. Labels as in PREREG-S2SET.

## 0. Corrections to §0 (basis)

- **Choice is per call, not per environment.** §0 says "a run of one environment realises one member
  of it". The cited semantics does not support that. `Evidentc/Target/Wgsl.lean:284-285` says
  different instances of one conversion may choose differently, and `Evidentc/Assumed/Target.lean:13`
  says each call is independent. So an environment does not fix which allowed result a run returns.
  "An environment determines the pick" is not assumed anywhere in this study. Where it would be
  needed, it is stated as [hyp] and not used.
- **N1.** The product has no notion of a result set: `Realizes` is about a total function `impl`
  (`std/Evident/Computation/Realization.lean:100-103`). So it does not "omit" non-emptiness; there
  is no result set for non-emptiness to be about. The non-empty-results row is new to this study.
- **N2.** Line references: the WGSL list of allowed results is `Evidentc/Target/Wgsl.lean:278-306`
  (stated for every `Binary32Ops` instance at `:205`, called an idealization at `:278`); the
  relations are `Evidentc/Assumed/Target.lean:66` (Rust) and `:142` (WGSL).

## 1. B1: two runs on one environment

**Gap.** `valueFor` keeps the least tolerance over the served evidence of a metric
(`ValuedS2.lean:55-58`). For a relational target, take two true runs on env:a, one picking floor
(recorded exact) and one picking ceil (recorded `within 1`). Both are served to a deployment on
env:a, and the candidate shows `(maxErrorObserved, 0)`, although env:a can return the ceil result.

**New control N8.** `downRunA` (env:a, pick floor, exact) and `upRunA` (env:a, pick ceil, `within 1`),
in one `RValued` over `bothRel`, asked with `deployEnv := some "env:a"`.

**Registered outcome for today's aggregation.** Under `valueFor` as it is (the minimum), N8's values
contain `(maxErrorObserved, 0)` (`N8_today_min` [proof]). The finding to report is: **Q2 = no for
today's `valueFor`** on a relational target. This outcome is registered now and is reported whatever
the fix below gives.

**Fix chosen in advance: the maximum per environment.** The review offered three fixes. This study
takes (a). For `det = none`, the observed value is the maximum tolerance over the served run records.
All of them share one environment, because the env-equality row already holds. For `det = some _`,
the minimum is kept, as today, so H4 is not touched.
- Prediction: N8's observed value is 1 (`N8_max` [proof]).
- Mutant **M9 `minKept`**: the minimum is kept for `det = none`. N8 then gives 0 (`M9_min`), which
  kills it.
- **What the maximum still is not.** With choice per call, the maximum over the recorded runs is a
  lower bound on what env:a can return; it is not a bound on it. So the observed value on a
  relational target is reported as "the maximum over the runs recorded on that environment". It is
  never reported as the environment's maximum error. That is the review's option (c), kept as an
  interpretation beside fix (a).
- `served_run_env` is offered only as evidence that a value from one environment does not reach
  another environment. It is not evidence that the value bounds the environment it came from.

Option (b), one value per run, was not taken. It needs a reading of how the product's `exclusions`
treats several entries under one metric, and that code was not read [code: not read].

## 2. S1: H5 restated

H5 (Q5), toy-format part, now reads:
- **Claim [exh].** On every sub-range R of the toy format (`RealizationEvidence/Accuracy.lean`), the
  least absolute bound that "within k ULP of the true value" implies is `k · maxSpacing(R)`, and that
  bound is attained on R.
- **Fixed set.** k ∈ {1, 2}. The sub-ranges are those with endpoints at the toy format's spacing
  boundaries, plus the full format. On the full format, every t from 0 to 4k−1 fails and t = 4k holds
  and is attained (`ulp_to_abs_full`).
- **Refuted if** a smaller t than `k · maxSpacing(R)` works on some R in the set.
- **Scope.** The toy format's spacing is bounded (at most 4), so the toy shows how the bound depends
  on the range. It cannot show that the bound grows without limit. That growth is binary32's (spacing
  up to 2^104), and it stays [hyp].
- `ulp_to_abs_needs_range` and M8 are replaced by this: **M8** is the claim stated with the full
  format's bound for every R. It is refuted at the smallest R whose spacing is below 4.

## 3. S2: N7 and M7 on a buildable record

- **N7.** The record is an exhaustive run of `fixedImpl` with `ed := { ErrorDef.model with distance :=
  .ulp .ofTrueValue }`, built with `runE` (`Fixtures.lean:38-41`, `63-67`). `ulpDef_not_served`
  [proof]: it is not served to a `.model` use.
- **M7.** Under `edAny`, N7 is served to that use (`M7_ulp_served`).
- **Separate theorem.** `ulpDef_not_holds` [proof]: there is no `Holds` for a ULP-defined contract,
  so no proof-kind evidence for it. It is not a control and has no mutant.

## 4. S3: H2e, the environment row and the claim

- **H2e is relabelled as a design argument [code].** The use's environment list is a conjunctive
  list of allowed assumptions (`envSub_iff`, `Core.lean:117`). It cannot express "exactly one of
  these deployments". Today's `usable` serves an env:a run to a use that allows `[env:a, env:b]`, by
  definition. So the empirical refutation in PREREG-S2SET could not fire and is withdrawn.
- **What remains a check.** N2s is kept as an [eval] instance that the argument applies as stated.
  - It goes through a named projection: `REvid.atPick e : Evid m I`, whose handle is
    `⟨subject, e.pick⟩`.
  - `downRun.contract.env = ["env:a"]`.
  - Refuted if `usable (useOf … ["env:a", "env:b"]) (downRun.atPick) = false`.
- **`runEnv` is tied to the claim.** `REvid` gets `runEnv : Option String` and `runEnv_mem : ∀ r,
  runEnv = some r → r ∈ contract.env`, so `env_eq` (`Core.lean:199`) carries the run's environment
  into `claim.assumptions`. A relational run must name it: `rel_run_env : handle.det = none → kind ≠
  .proof → kind ≠ .estimate → runEnv.isSome`.
- **Predicted consequence.** KENV-S2 is a product limit: an observed value whose claim names an
  environment is excluded by the product's selection, even when the use allows that environment
  (`ValuedS2.lean:413-417`). So every relational run value is predicted to be excluded by
  `selectForR` under a bound on `maxErrorObserved` (`N9_kenv` [proof]).
  - N2 and N8 are therefore stated on `values`, and also on `selectForR`.
  - No positive selection of a relational run value is predicted. This is reported as the product's
    limit, not as a result of this design.
- **Relation to B1.** The env-equality row separates environments. Fix (a) handles the runs within
  one environment. Neither does the other's job: N2 and N8 test them separately.

## 5. S4 and S7: a positive control for H1, and M2's harm

- **P1.** `bothProof1`, proof-kind `within 1` over `bothRel` on `[0, 65535]`, under an ask on the
  same bounds. Three predictions:
  - `(maxErrorProven', 1) ∈ values` (`P1_values` [proof]);
  - `selectForR … (bound maxErrorProven' 1) = []` (`P1_selected` [proof]);
  - `P1_ceil_at_1`: `RForAsk.proven_sound` at x = 1 for the ceil result 1, against `scale 1 = 0`. The
    error there is exactly 1, so the ∀ is used on an input with two allowed results.
  - P1 counts as evidence for H1 only if all three hold.
- **S7.** `M2_vacuous` states the harm. Under `noNonempty`, `(maxErrorProven', 0)` is in the values
  of the `emptyRel` candidate, and some input of the need has no allowed result: the conclusion of
  `RForAsk.nonempty` fails there.

## 6. S5 and S6: RunFact and the lift

- **S5.** For each fixture, `RunFact` is proved symbolically [proof]: floor is `scale x = 7*x/10`
  (`Evidentc/Realization/Examples.lean:50`), and ceil is within 1 of it. Only the general link
  between a record and an actual run stays [hyp], as for K8f.
- **S6, the lift choices.** `Valued2.toR` gives every run-kind record `pick := h.run` and
  `runEnv := none`. `Use.toR` gives `deployEnv := none`. The row for `det = none` is "`runEnv = some
  r` and `deployEnv = some r`", never `runEnv = deployEnv` as options. So:
  - under M5, a lifted run (`runEnv = none`) is never served, `ofFun_values` fails on `envV2.toR`,
    and M5 is killed;
  - **`ofFun_values_deploy`** [proof]: for every `d : Option String`, the values under
    `{u.toR with deployEnv := d}` equal today's `v.values u`. The same holds for the candidate,
    profile and `selectFor` (`ofFun_selectFor_deploy`).

## 7. S8 and N5, N6: the check plan

- **No trigger words in s2set's Lean.** No `s2set/*.lean` contains the word `sorry` or a line-leading
  `axiom`, in code, comments or docstrings. `s2set/check.sh` greps for both, with the parent's
  patterns. The forged negative control exists only as text inside `check.sh`, which the parent's
  `--include='*.lean'` greps do not read.
- **Negative control.** It follows `p2/check.sh:96-101`:
  - the file is created with `mktemp` and deleted in a `trap`;
  - the check matches the exact line `'<name>' depends on axioms: [… sorryAx …]`, so a temp file
    that failed to import cannot pass;
  - `check-axioms.py check --count 1` must reject it.
- **Unchanged-parent diff.** The pathspec excludes `PREREG-S2SET.md`, `PREREG-S2SET-AMEND.md`, the
  results README of this study and `s2set/`. Every other path of `research/evidence-contracts/` must
  equal 42f82929. The product must equal fee578ce, as before.
- **Parent checks.** `check.sh` (count 197), `p1a-check.sh` and `p2/check.sh` are each run once,
  unchanged, as evidence for H4 [eval].

## 8. Nits N3 and N4

- **N3.** H2's refutation "some function builds proof-kind evidence from a run record" is reduced to
  two decidable checks:
  - `REvid.sound` requires `Holds ∧ Nonempty` for proof kind;
  - a grep of `s2set/` for any construction with `kind := .proof` outside `proofE`-style builders
    that take a `Holds` proof.
- **N4.** H3, `run_metric_ne_proven` and `estimate_neither` follow from `kind_of_metric`
  (`ValuedS2.lean:136-139`), because `metricOf` is unchanged. They are reported as carried over, not
  as new evidence. The new part of H3 is M6 being killed.

## 9. Updated control and mutant lists

The controls are N1–N9 and P1; in PREREG-S2SET §5 there are N1–N7.
- N2 and N8 are stated on `values` and also on `selectForR`, as in §4.
- N2s is now an [eval] of a design argument.
- N7 is a run record.

The mutants are M1–M9.
- M8 is restated in §2.
- M9 is new, in §1.

The decision rule is unchanged: H4 gates. A needed weakening of a deterministic case rejects the
form as stated, and is recorded.

## Re-review response (registered before any build)

- **R1.** N2 and N8 use a deployment whose use allows `env:a`, and each states a conjunct that the existing
  `envSub` row passes for the record. N2 therefore tests the new deployment row, not the old one.
- **R2.** The maximum per environment applies to `maxErrorObserved` only when `det = none`. Proven values keep
  the minimum. Sampled runs and estimates keep today's rule and are reported as not covered. The same metric
  name then means an exact maximum for a function target and a lower bound (the largest over recorded runs) for
  a relation target; the results report states this.
- **R3.** Every selection-level prediction is stated as an exact exclusion list, never as `≠ []`, so that a
  KENV-S2 exclusion alone cannot satisfy it. Kills of M4 and M9 are stated on `values` as well.
- **Nits.** N9 is stated about the fixtures, not as a universal theorem. N3 relies on the `REvid.sound` field,
  not on a grep for `kind := .proof`.
