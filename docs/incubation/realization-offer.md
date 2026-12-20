# Incubation record: realization offers

Status: **DRAFT** of `docs/incubation/realization-offer.md`. Rows marked `«PENDING: …»` are
filled from the trial and its review. Nothing here is a result yet.

This is the incubation record of one feature, under [Incubation](../placement-policy.md#incubation)
of placement policy version 7. It is added by the pull request that places the first unit of
the feature, and kept afterwards. A later change is made by a pull request with an independent
review, as the policy says.

The feature has two parts:

- **The own requirement of a candidate.** `Selection.Candidate.own` and the new
  `Candidate.profile`, a change to the placed unit `realization-selection/select`. Draft pull
  request #828, branch `claude/realization-offers`.
- **Offers.** Candidates derived from realizations, the selection of an offer, the check of its
  plan, and the selection among offers that can pass the check. Draft pull requests #828 and
  #844 (branch `claude/selection-to-plan`), and the feasible path, draft pull request #847
  (branch `claude/feasible-selection`).

The combination with two other drafts that edit or read `Select`, #829 (`selectWithAllowing`)
and #834 (`SelectChecks`), is on the integration branch, draft pull request #848 (branch
`claude/integration-828-829-834`, based on `claude/feasible-selection`). Its findings are
recorded below and back neither unit. The maintainer decided that the fixes go back into #829
and #834 themselves (each re-stacked on #828 by a merge, using the shared `Candidate.asked`), and
that #848 stays a research record and the earlier integration reference.

Both parts were developed at their destination paths, on branches of this repository with draft
pull requests. That is route 3. Their trial is a research directory on a further branch with a
draft pull request, also route 3. No directory under `experiments/` was added for it.

## Relation to `realization-quality-selection.md`

The record [`realization-quality-selection.md`](realization-quality-selection.md) is the record
of the feature that placed `realization-selection/select` (its unit 4, by #839), with trials 1
to 3. It is kept unchanged. This record does not re-judge any of its trials, and refers to it
for everything about unit 4 that the change leaves as it was.

| | From the earlier record, reused | Newly evaluated here (trial 4) |
| --- | --- | --- |
| `realization-selection/select` | The quality side of `selectWith`, its refusals, duplicates, `bestCandidates`, `admitted` (trial 2, P2 to P12, read per unit); findings 1 to 3 of unit 4 (empty profile; weaker record over the same range; hand-written claims). They hold for candidates whose `own` is empty, by `Candidate.profile_of_own_nil` and trial 4's P2. | The change only: `Candidate.own`, `Candidate.profile`, the three new theorems, the three restated statements, and the four theorems whose "profile" now includes own requirements (trial 4, P1 to P10). |
| `realization-plan/check` | `Plan.check` and its refusals, the texts and their accuracy (trial 3). Used as an independent reference. | Nothing; not a unit of this feature. |
| `realization-offer/select` | Nothing. The earlier record lists `Offer` and a use's own requirements among the features not incubated by its trials. | All of it: without the feasible path at C2, and with it at C6a (trial 4, P11 to P24, tags O and F). P25 is a context row about unit 3 and backs neither unit. |

The numbering of trials continues from the earlier record: the trial of this record is trial 4.

## Units, in placement order

Each unit has one responsibility (`common.responsibility`) and one owner that holds all of its
modules. Both are units of `Evidentc`. The changed unit is placed first, since `Offer` uses
`Candidate.own`. Each is placed by its own pull request.

| # | Unit | Destination | Owner | Modules | Responsibility (one sentence) | Depends on | Placed by |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 4 (changed) | `realization-selection/select` | `evidentc-core` | `Evidentc.Realization` | `Evidentc.Realization.Select`, `Evidentc.Realization.SelectControls` | «PENDING: the maintainer's decision whether the responsibility and scope of unit 4 are restated for `own`. The placed sentence says each candidate's evidence is judged "under one profile"; this record does not restate it.» | unit 2; `Evident.Verification.Assurance` | «PENDING: #» |
| 5 | `realization-offer/select` (proposed name) | `evidentc-core` | `Evidentc.Realization` | `Evidentc.Realization.Offer`, `OfferExamples`, `Feasible`, `FeasibleExamples` «PENDING: whether `Feasible` and `FeasibleExamples` are in the unit» | Building selection candidates from realizations (name, subject, values and own requirement computed by `Offer.toCandidate`; trial 4's P11 and P23 test that the trial's use path writes none of them), selecting among them with `selectWith`, optionally only among offers whose plan can pass `Plan.check`, and handing the chosen offer to `Plan.check`; it defines no selection rule, plan check, quality order or target. | unit 4 (changed); unit 3; `Evidentc.Backend.Count` | «PENDING: #» |

## Trial 4: `realization-offer-trial`

### Location

| | |
| --- | --- |
| Route | 3: a branch of this repository with a draft pull request |
| Repository | `kamiazya/takakazu` |
| Commit | «PENDING: full SHA of the trial and its recorded run». The preregistration and the oracles were committed alone, before any trial code, at `5511130e6a4169244aadc24919516f8c227b21dd`; Amendment 1 (before any run) names the ported heads and the moved heads of the stack. The run log was committed at «PENDING». |
| Kept reachable by | draft pull request #850 (branch `claude/realization-trial-offer`), whose head is «PENDING». C1, C2, C6a and C6b-fix are heads of draft pull requests #828, #844, #847 and #848, and C3-fix and C4-fix are heads of #829 and #834 after the port; all six are also tagged as they were at the run. The commits the trial created carry tags `trial/realization-offer/<combination>`: «PENDING: C3-raw, C3-min, C4-raw, C4-min, C5-raw, C5-fix, C6b-raw, C6c, each with its full SHA» |
| Path | `research/realization-offer-trial/` |
| Result at that commit | Under trial, by combination (preregistration, Combinations): C1 `140d63b9212e8b6d8ec798c681d7fd10f7749b9a` (#828), C2 `5033e8012ef3e1d66ef24fbc33b1fa04e2b94c2f` (#844), C6a `c97b816dae44866d933214413355db09cd3775d0` (#847), C6b-fix `04d801f334831c7663f617e4ee985643ba126793` (#848, the earlier integration reference, I rows only); C3-fix `ff60cbd27b3f0cfc63a8ab00f7f423b4d1f7b7ba` (head of #829 after the port), C4-fix `41917da6a5acc49d2d92be35bc8259d4600de179` (head of #834 after the port), both re-stacked by merge on `eb2b02f`, the head of #828 after the preregistration (Amendment 1). `Evidentc/Realization/Select.lean` blob `901c1f1973cc2792de2551173937caea0b6a23bd` and `SelectControls.lean` blob `1feca24f7ec2e26beabf265ed1c664eec2dbad0e` at C1, C2 and C6a; at C2 and C6a `Offer.lean` `5a78d7ea0ad0d8c8049a6ed57e39864464a708d2`, `OfferExamples.lean` `c0c26935cdf1efbe3c3e64c2d7bf2fd6fa3b5eac`; at C6a `Feasible.lean` `cafd815948eb936e26efbc5e24858cf168252e55`, `FeasibleExamples.lean` `7b5a70162ad952f7df7394792e5945ba25fc8860`. «PENDING: confirmed by `check.sh` at the run; compared with the files placed by each placing pull request» |

### Results

**Question** (preregistered in `research/realization-offer-trial/PREREGISTRATION.md` at
«PENDING»). (S) Does the own requirement act as `Select`'s documentation says, changing nothing
for a candidate without one? (O) From offers, does a use reach generated code with the
candidate's fields computed by the product, a use path that writes none of them, and a claim
about another realization's code never counted? (F) Does the selection among feasible offers
agree with an independent brute force on a finite grid, and does every offer it returns pass
`Plan.check`? (I) In which form do the known defects of the combinations with #829 and #834
appear, and do the fixes, as ported into #829 and #834, remove them without changing anything
else?

**Verdicts, per unit, by the preregistered rule.** The rule is fixed per unit in the
preregistration, so these are not readings after the result.

| Unit | Critical predictions | Verdict |
| --- | --- | --- |
| 4 (changed) `realization-selection/select` (S) | P1, P2, P3, P4, P5, P7, P8, P10 at C1 | «PENDING» |
| 5 `realization-offer/select` (O), at C2, without the feasible path | P11, P12, P13, P15, P16, P18-O, P23-O, P24-O; P14 as the control of P13 | «PENDING» |
| 5 `realization-offer/select` (O), at C6a | the same, at C6a | «PENDING» |
| 5, the feasible path (F), at C6a | P18-F, P19, P20, P21, P22, P23-F, P24-F, with O holding at C6a | «PENDING» |
| none (integration with #829 and #834) | P26 to P32, none critical; P26, P27, P29, P30 confirm defects already observed | «PENDING: confirmed or not, each» |
| none (context: unit 3) | P25 | «PENDING» |

S, O and F are judged at C1, C2 and C6a, which contain neither #829, #834 nor the fixes of #848.
What those fixes change in the modules of S and O is listed under
[Integration findings](#integration-findings-with-829-and-834) and backs neither unit.

| Prediction | Tag | Kind of evidence | Status | Evidence at «PENDING» |
| --- | --- | --- | --- | --- |
| P1 the changed declarations are exactly the listed ones | S | statement diff (tool E) | «PENDING» | «PENDING» |
| P2 conservativity for `own = []` | S | proof; single cases; exhaustive check | «PENDING» | «PENDING» |
| P3 an own requirement is asked as written | S | single cases; proof | «PENDING» | «PENDING» |
| P4 own requirements beside a profile of two | S | single cases | «PENDING» | «PENDING» |
| P5 the first excluding step alone is recorded | S | single cases | «PENDING» | «PENDING» |
| P6 the record states `p`, not the own requirements | S | single case; proof | «PENDING» | «PENDING» |
| P7 reordering claims needs `own` kept | S | proof; single case | «PENDING» | «PENDING» |
| P8 "the profile" includes own requirements | S | proof | «PENDING» | «PENDING» |
| P9 `realizesAbout_as_written` needs its hypothesis | S | single case | «PENDING» | «PENDING» |
| P10 build, theorems, axioms at C1 | S | build; shards | «PENDING» | «PENDING» |
| P11 every field of a derived candidate is computed | O | single cases; proof | «PENDING» | «PENDING» |
| P12 an unfit offer gives nothing | O | proof or single cases | «PENDING» | «PENDING» |
| P13 another realization's claim is never counted | O | single cases; proof | «PENDING» | «PENDING» |
| P14 the id is a convention (control) | O | single case | «PENDING» | «PENDING» |
| P15 the protection comes from derivation (ablation) | O | single case | «PENDING» | «PENDING» |
| P16 `Offer.select` then `Offer.check`, against the brute force | O | exhaustive check (102,400 lines, 51,200 per mode); single cases | «PENDING» | «PENDING» |
| P17 decisions other than `chosen` | O | proof; exhaustive check | «PENDING» | «PENDING» |
| P18-O a chosen impostor has its own evidence | O | exhaustive check; proof | «PENDING» | «PENDING» |
| P23-O the use path writes nothing by hand | O | mechanical scan | «PENDING» | «PENDING» |
| P24-O build, theorems, axioms, imports | O | build; shards; import walk | «PENDING» | «PENDING» |
| P18-F a returned impostor has its own evidence | F | exhaustive check | «PENDING» | «PENDING» |
| P19 `selectFeasible` equals the brute force | F | exhaustive check | «PENDING» | «PENDING» |
| P20 a returned offer passes `Plan.check` | F | (a) proof for all inputs (library theorem, instantiated); (b) exhaustive check | «PENDING» | «PENDING» |
| P21 metamorphic relations | F | exhaustive check | «PENDING» | «PENDING» |
| P22 named cases (ties, GPU only, unavailable site, further requirement, own guarantee, mixed evidence, mix-up, repeated name, none applicable, empty list) | F | single cases | «PENDING» | «PENDING» |
| P23-F the feasible use path writes nothing by hand | F | mechanical scan | «PENDING» | «PENDING» |
| P24-F build, theorems, axioms, imports | F | build; shards; import walk | «PENDING» | «PENDING» |
| P25 generated code | none (context: unit 3) | Rust run; validation only (WGSL) | «PENDING» | «PENDING» |
| P26 to P32 integration | I (none) | build; single cases; exhaustive check; tool E | «PENDING» | «PENDING» |

**Combinations.** For each: build, existing theorems, axiom records, selection result, refusal
reasons, generated code.

| # | Commit | Build | Existing theorems | Axiom records | Selection and refusals | Generated code |
| --- | --- | --- | --- | --- | --- | --- |
| C1 #828 | `140d63b` | «PENDING» | «PENDING» | «PENDING» | «PENDING» | «PENDING» |
| C2 #828 + #844 | `5033e80` | «PENDING» | «PENDING» | «PENDING» | «PENDING» | «PENDING» |
| C3-raw, C3-min #828 + #829; C3-fix #829 after the port | «PENDING: tags and SHAs» | «PENDING» | «PENDING» | «PENDING» | «PENDING» | «PENDING» |
| C4-raw, C4-min #828 + #834; C4-fix #834 after the port | «PENDING: tags and SHAs» | «PENDING» | «PENDING» | «PENDING» | «PENDING» | «PENDING» |
| C5-raw #828 + #829 + #834 + #844; C5-fix C2 + the ported heads (plain lines only) | «PENDING: tags» | «PENDING» | «PENDING» | «PENDING» | «PENDING» | «PENDING» |
| C6a feasible path (#847) | `c97b816` | «PENDING» | «PENDING» | «PENDING» | «PENDING» | «PENDING» |
| C6b-raw (C6a + #829 + #834, merged in the trial) and C6b-fix (#848, the earlier integration reference) | «PENDING: tag of C6b-raw»; `04d801f` |
| C6c (C6a + the ported #829 and #834, merged in the trial; compared with C6b-fix) | «PENDING: tag» | «PENDING» | «PENDING» | «PENDING» | «PENDING» | «PENDING» |

For a combination that does not build, "build" is the set of declarations that report an
error, and the other columns read "not built".

**Negative results.** «PENDING: numbered, each with the unit it concerns or "none". Known
before the trial, observed and fixed on #848, and preregistered as confirmations, not blind
predictions: #829's allowing path ignores `own` (P26, P27); #834's call of
`Candidate.facts_claims_perm` with the hypotheses before #828 (P29), and its assurance item
`notApplicable` under the empty profile (P30). Already stated in the result's documentation:
an unmet own requirement is recorded only when no earlier step excludes the candidate; the
record's `profile` states `p`, not the own requirements; a hand-written candidate with an
empty `own` can still be chosen on another realization's claim.»

### Reproduction

From a full clone of this repository at «PENDING: trial commit»:

```sh
cd research/realization-offer-trial
RUSTUP_TOOLCHAIN=1.97.1 LEAN_NUM_THREADS=1 ./check.sh
```

- **Lean:** `leanprover/lean4:v4.36.0`, in `lean-toolchain` at every combination and in the
  research directory.
- **Lake packages:** `lake-manifest.json` of the root, of `std/` and of the research directory;
  path packages only, no mathlib and no git dependency.
- **Rust:** `rustc` 1.97.1, called directly, with no Cargo and no `Cargo.lock`.
- **Other tools:** naga-cli 30.0.2; Python 3 run as `python3 -I`.

`check.sh` checks out each combination in a worktree, so it needs the full history; CI does not
run a research directory, and a checkout of depth 1 cannot run it. «PENDING: exit code, log
path, whether the log was taken from a clean working tree.»

### Independent review

«PENDING: link to a public review comment on the trial's draft pull request, by a reviewer that
did not write the trial, naming the trial commit, with its finding per unit.»

### Mapping

See [Mapping of the change to unit 4](#mapping-of-the-change-to-unit-4) and
[Mapping of unit 5](#mapping-of-unit-5). The trial does not import `OfferExamples` or
`FeasibleExamples`; it re-declares the cases it needs.

### Licence and provenance

«PENDING: the SPDX lines of the trial's files.» None of the trial's files is placed.

## Trial 4 and the change to unit 4

> **Policy** (`docs/placement-policy.md:86`): "each theorem marked changed or new stays within
> the responsibility that a trial tried; where it does not, a further trial is due before the
> unit is placed."

The earlier record lists as not tried for unit 4 "a requirement of a profile that states a
subject" and "a profile with more than one requirement", and `Candidate.profile` as not used by
the trials' code. An own requirement always states a subject and always stands beside the
profile, so the change is outside what trials 1 to 3 tried, and trial 4 is the further trial
for it. Trial 4 was preregistered with each prediction mapped to one unit, so its verdict for
unit 4 is the preregistered one.

| Theorem of unit 4 | Mark | Tried before (earlier record) | Tried by trial 4 |
| --- | --- | --- | --- |
| `Candidate.profile_of_own_nil` | new | — | «PENDING: P2(a)» |
| `Candidate.facts_of_own_nil` | new | — | «PENDING: P2(a)» |
| `Candidate.excluded_of_no_own_claim_about` | new | — | «PENDING: P3(b)» |
| `Candidate.facts_claims_perm` | changed: added `ho : c.own = c'.own` | no | «PENDING: inside P7» |
| `selectWith_claims_perm` | changed: `(f c).own = c.own` added to the hypothesis | no | «PENDING: P7» |
| `SelectControls.realizesAbout_as_written` | changed: added `h : c.own = []` | no (no trial imports `SelectControls`) | «PENDING: P9, an instance of the hypothesis' need only» |
| `Candidate.excluded_of_unmet`, `Candidate.meets_of_exclusions_nil`, `selectWith_chosen_meets`, `Selection.Admitted.meets` | same statement; the profile they state includes own requirements | the first by trial 1; the others no or inside proofs | «PENDING: P8» |
| `Candidate.excluded_of_no_claim_about`, `selectWith_chosen_supported` | same statement, proof changed; the second covers the requirements of `p` only | inside proofs; no | «PENDING: P8» |
| every other theorem of unit 4 | same (trial 4, P1) | as in the earlier record | not a target |

## Mapping of the change to unit 4

«PENDING: added by the pull request that places the change.» It lists, for the files placed
against blobs `901c1f1973cc` and `1feca24f7ec2`: every declaration that differs from the placed
unit (`ec2f2b94debb`, `a698571d16d7`), as trial 4's P1 reports it, with its trial declaration
and whether it is the same, changed (and how) or new; the update to
`governance/units/realization-selection/select.json` (three theorems added; whether the scope is
rewritten is the maintainer's decision recorded under Units); and, if the change is placed with
the fixes of #848, the declarations those fixes change (Integration findings), each mapped as
changed or new, with the `:86` check applied to them; and what
the trial tried that is not placed, and why. Every other declaration keeps the mapping of the
earlier record.

## Licence and provenance of the change to unit 4

| | |
| --- | --- |
| Licence of the placed files | «PENDING» |
| Licence of the destination | `AGPL-3.0-only` with the takakazu Output Exception, as the other files of `Evidentc/` «PENDING: confirm» |
| Copied, adapted or written anew | «PENDING» |
| Authors | «PENDING» |
| Third-party code | «PENDING» |
| Relicensing | «PENDING» |

## Mapping of unit 5

«PENDING: added by the pull request that places unit 5.» The theorems of the unit, as the
library suite's shards list them at C6a (preregistration, Trial targets of O and F): 13 in
`Offer`, 2 in `OfferExamples`, 19 in `Feasible` (one private), 34 in all. At C6b-fix the shards
list 14 in `Offer` and 3 in `OfferExamples` (`Offer.chosen_supported_allowing`,
`impostor_evidence_allowing`); those two are not targets of S, O or F. To be regenerated from
the shards at the placing head.

| Theorems placed | Trial declaration | Statement | Used by trial 4 |
| --- | --- | --- | --- |
| `errorBound_holds`, `Offer.ownRequirement_eq`, `toCandidate_spec`, `toCandidate_own`, `toCandidate_subject`, `values_of_program`, `toCandidate_values` | «PENDING» | «PENDING» | «PENDING: P11» |
| `Offer.excluded_of_no_claim_about_code`, `foreign_claim_unused`, `chosen_supported` | «PENDING» | «PENDING» | «PENDING: P13, P18-O» |
| `Offer.select_ok`, `select_of_chosen`, `select_error` | «PENDING» | «PENDING» | «PENDING: P16, P17» |
| `OfferExamples.directFull_no_candidate`, `impostor_evidence` | «PENDING» | «PENDING» | «PENDING: re-declared counterparts in P12, P18-O» |
| `Offer.feasibleCandidate_spec`, `feasibleCandidate_of_code`, `check_of_feasible`, `feasible_iff_check`, `check_of_admitted` | «PENDING» | «PENDING» | «PENDING: P20» |
| `Offer.eq_of_feasible_name`, `findFeasible_spec`, `findFeasible_isSome`, `findFeasible_perm`, `feasible_names_nodup`, private `found_admitted` | «PENDING» | «PENDING» | «PENDING: inside proofs, or P21(a)» |
| `Offer.selectFeasible_ok`, `selectFeasible_code`, `selectFeasible_refuse`, `selectFeasible_tieBroken`, `selectFeasible_further`, `selectFeasible_perm`, `selectFeasible_of_chosen`, `selectFeasible_of_tieBroken` | «PENDING» | «PENDING» | «PENDING: P19 to P22» |

**Not incubated by a trial.** «PENDING: checked by search at the trial commit.»

**What the trial tried that is not placed, and why.**

| Tried | Not placed because |
| --- | --- |
| All files under `research/realization-offer-trial/`, the oracles and the run harness | Code that uses the result in a trial; the policy does not place it. |
| The combinations with #829 and #834, and their fixes | Not part of this feature; each draft is placed, if at all, by its own pull request with its own trial. |

## Licence and provenance of unit 5

| | |
| --- | --- |
| Licence of the placed files | «PENDING» |
| Licence of the destination | «PENDING» |
| Copied, adapted or written anew | «PENDING» |
| Authors | «PENDING» |
| Third-party code | «PENDING» |
| Relicensing | «PENDING» |

## Integration findings with #829 and #834

Not part of either unit. Recorded because they decide whether the change can be combined with
those drafts without losing the own requirement. The defects were observed before the trial and
fixed first on the integration branch (#848, head `04d801f334831c7663f617e4ee985643ba126793`),
then ported into #829 and #834 themselves; trial 4 confirms their form and checks the ported
heads, with #848 as the reference (tag I).

| Finding | Draft | Combination | Prediction | Status | Fix on #848 (ported into the draft) |
| --- | --- | --- | --- | --- | --- |
| Merged as is, `Candidate.factsAllowing_nil` and `Candidate.check_met_of_adopted_nil` do not elaborate | #829 | C3-raw | P26 | «PENDING» | `f78a004` |
| `Candidate.allowingProfile` is `p.map …` without `c.own`, so the allowing path does not check a derived candidate's own requirement | #829 | C3-min | P27 | «PENDING» | `f78a004`, `5e8fae0` (P28) |
| Merged as is, `checks_claims_perm`, `assuranceStatus_flagged`, `exclusion_matched` and `checks_length` do not elaborate (`facts_claims_perm` called with the hypotheses before #828) | #834 | C4-raw | P29 | «PENDING» | `c76bf91` |
| `assuranceStatus` is `notApplicable` when `p` is empty, whatever the own requirements | #834 | C4-min | P30 | «PENDING» | `c76bf91` (P31) |
| The fixed integrations change nothing else in the grid, and the ported heads agree with #848 | #829, #834 | C5-fix, C6b-fix, C6c | P32 | «PENDING» | — |

**What the fixes change in the modules of S and O** (from `git diff c97b816 04d801f`; these
back neither unit, and the placing pull request maps them if they are placed):

- `Select` (S): new `Candidate.asked`, the one construction of what a candidate is asked;
  `Candidate.profile` defined as `c.asked id retarget p`, with the new theorem
  `Candidate.profile_eq` stating it equal to `c.own ++ p.map (retarget c.subject)`; new
  theorems `own_prefix_profile`, `profile_domains`, `profile_required`; proofs of
  `profile_of_own_nil`, `facts_claims_perm`, `excluded_of_no_own_claim_about` changed, with
  `profile_of_own_nil` now on `propext` and `Quot.sound`.
- `SelectControls` (S): proof of `realizesAbout_as_written` changed, now on `propext` and
  `Quot.sound`.
- `Offer` (O): new `Offer.chosen_supported_allowing`; proofs of `chosen_supported` and
  `select_ok` changed.
- `OfferExamples` (O): new theorem `impostor_evidence_allowing` and its fixtures.
- `Feasible` (F): proof of `check_of_admitted` changed.

## Placements

| Unit | Pull request | Record at its placing commit |
| --- | --- | --- |
| 4 (changed) `realization-selection/select` | «PENDING» | this file, at the commit that merges that pull request; the earlier record is unchanged |
| 5 `realization-offer/select` | «PENDING» | this file, at the commit that merges that pull request |
