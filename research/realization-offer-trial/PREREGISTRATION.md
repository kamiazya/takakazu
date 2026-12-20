# Preregistration: derived candidates and the own requirement, one trial of `realization-offer/select` and of the change to `realization-selection/select`

Status: **committed before any trial code or run.** Date: 2026-12-20.

This file is committed together with exactly the files of `oracle/` of this directory (the
independent oracles and the statement-diff tool, see
[The independent oracles](#the-independent-oracles-fixed-first)), and with nothing else, before
any other file of the trial exists and before any outcome is evaluated. The README of the trial
names that commit, so a reviewer can check from history that no other file of the trial
directory precedes it. Later edits are only appended under [Amendments](#amendments).

Placeholders are written `«PENDING: …»`. Two kinds exist:

- **Filled in the preregistration commit itself:** the SHA-256 values of the files of `oracle/`,
  which are committed in the same commit. They are known then, and are not left to an
  amendment.
- **Filled during the trial:** the commits that the trial creates (the merges and fixes listed
  under [Combinations](#combinations), their tags, the trial branch and its draft pull request).
  Each is created by the rule fixed here and named by an amendment marked "before results"
  before the run whose results it concerns. A row whose placeholder is still open at the run is
  **incomplete**.

## Purpose

One trial, by route 3 of [Incubation](../../docs/placement-policy.md#incubation) (placement
policy version 7), evaluates two units. Their placement stays separate, one pull request per
unit:

- **S, the change to the placed unit `realization-selection/select`** (unit 4 of
  `docs/incubation/realization-quality-selection.md`, placed by #839): the field
  `Selection.Candidate.own` and the new `Candidate.profile`, with the theorems that the change
  adds or restates (draft pull request #828). Only the changed part is a target of this trial.
  The behaviour that earlier trials tried is reused, under the condition stated in
  [Reuse](#what-earlier-trials-established-and-what-is-reused).
- **O, the new unit `realization-offer/select`** (proposed name): `Offer`, the candidates
  derived from realizations, `Offer.select` and `Offer.check` (draft pull requests #828 and
  #844). **F**, a tag within O: the selection among offers that can pass the check,
  `Offer.selectFeasible` (draft pull request #847). O is reported twice: at C2 without F, and
  at C6a with F.

It also records how the change behaves when combined with two other drafts that edit or read
`Select`: #829 (`selectWithAllowing`) and #834 (`SelectChecks`). These predictions (tag I) bear
on no unit. Four of them (P26, P27, P29, P30) are **confirmations of defects already
observed**, not blind predictions: the integration branch (draft pull request #848) fixes
exactly these defects, in its commits `f78a004` (the allowing path) and `c76bf91` (the
diagnostics). What is predicted for them is only the exact form in which they appear.

**Questions.**

1. **S.** Does the own requirement of a candidate act as `Select`'s documentation says: asked
   as written, before the profile, excluding a candidate whose claims do not meet it, and
   changing nothing for a candidate without one?
2. **O.** Starting from offers, does a use reach generated code with the name, subject, values
   and own requirement of each candidate computed by the product, a use path that writes none
   of them and no lookup from a name to an offer, and a claim about another realization's code
   never counted?
3. **F.** Does the selection among feasible offers agree with an independent brute force on a
   finite grid, and does every offer it returns pass `Plan.check`?
4. **I.** In which form do the known defects of the combinations with #829 and #834 appear,
   and do the fixes of the integration branch remove them without changing anything else?

## Where the trial lives

> **Policy** (`docs/placement-policy.md:64`, route 3): "A branch of this repository with a
> draft pull request. The result may be developed at its destination path (a module of
> `Evident` or `Evidentc`). The code that uses it is an experiment or a research directory, on
> that branch or on another branch with a draft pull request. The commit of the trial must stay
> reachable: it carries a tag of this repository, or it is an ancestor of the final head of a
> draft pull request."

> **Policy** (`:58`): "In a trial, code outside the result's own modules uses the result and
> checks what it states, and the outcome is recorded and reviewed. Fixtures and negative
> controls inside the result's own modules are part of the result: they do not make a trial on
> their own. The code that uses the result in a trial is not placed by the pull request that
> places the result."

> **Policy** (`:92`): "A result incubated by route 2 or 3 is not also re-created as an
> experiment of this repository in order to be placed. Its record is its incubation, and the
> pull request that places it brings its code to its destination directly."

So:

- The result stays at its destination paths (`Evidentc/Realization/Select.lean`,
  `SelectControls.lean`, `Offer.lean`, `OfferExamples.lean`, `Feasible.lean`,
  `FeasibleExamples.lean`).
- The code that uses it is a **research directory**, `research/realization-offer-trial/`, on
  the trial branch `claude/realization-trial-offer` with its own draft pull
  request `«PENDING: #»`, based on C6a. It is a Lake package that requires `evidentc` by the
  path `../..`. **No directory under `experiments/` is added**, no unit file is added, and
  nothing of the trial is merged. The results live on that branch and in the record
  `docs/incubation/realization-offer.md`.
- The experiment acceptance policy does not apply: it decides "which changes to
  `experiments/` may be accepted on `main`" (`docs/experiment-acceptance-policy.md:5`), and
  this trial adds nothing under `experiments/` and is never merged.
- Reachability: C1, C2, C6a and C6b-fix are heads of draft pull requests (#828, #844, #847,
  #848), and C3-fix and C4-fix are heads of #829 and #834 after the port (see
  [Combinations](#combinations)). Every commit that the trial creates (C3-raw, C3-min, C4-raw,
  C4-min, C5-raw, C5-fix, C6b-raw, C6c) is not an ancestor of a draft head and carries a tag
  `trial/realization-offer/<combination>` (for example `trial/realization-offer/C3-raw`). The
  trial also tags C1, C2, C3-fix, C4-fix, C6a and C6b-fix as they are at the run, so that a later force-push of
  those branches does not remove them.
- CI does not run a research directory. The trial is reproduced by the command under
  [Reproduction plan](#reproduction-plan) from a full clone; `check.sh` checks out each
  combination in a separate worktree, so a CI checkout of depth 1 cannot run it, as for trial 3
  (record, Trial 3, Reproduction).

## Units and the mapping of predictions (fixed now)

Each prediction bears on exactly one tag, and is judged only for it. **A result for one unit
does not establish the incubation of another.** A critical prediction of O that holds is no
evidence for S, and the reverse; an I or context prediction backs nothing.

| Tag | Unit | Destination | Owner | Modules | Judged at |
| --- | --- | --- | --- | --- | --- |
| S | `realization-selection/select` (placed; the change only) | `evidentc-core` | `Evidentc.Realization` | `Evidentc.Realization.Select`, `Evidentc.Realization.SelectControls` | C1, under the blob condition below |
| O | `realization-offer/select` (proposed, new) | `evidentc-core` | `Evidentc.Realization` | `Evidentc.Realization.Offer`, `OfferExamples` | C2 and C6a (some theorem instances also at C1) |
| F (within O) | the same unit, the feasible path | `evidentc-core` | `Evidentc.Realization` | `Evidentc.Realization.Feasible`, `FeasibleExamples` | C6a |
| I | none | — | — | #829 and #834 in combination | C3 to C6c |
| none (context) | none; a regression of unit 3 | — | — | `Evidentc.Realization.Plan` through O and F | C2 and C6a |

**Blob condition for S.** `Evidentc/Realization/Select.lean` is blob
`901c1f1973cc2792de2551173937caea0b6a23bd` and `SelectControls.lean` is blob
`1feca24f7ec2e26beabf265ed1c664eec2dbad0e` at C1, C2 and C6a (checked at preregistration;
`check.sh` checks again at the run). So S is one object at every commit where O and F are
judged.

**S, O and F are judged without the integration fixes.** Their verdicts rest on C1, C2 and C6a,
which contain neither #829, #834 nor their fixes. What C6b-fix changes in S and O is
listed under [What the integration fix changes in S and O](#what-the-integration-fix-changes-in-s-and-o),
is checked by P32 (tag I), and backs neither S nor O.

## What earlier trials established and what is reused

The earlier record is `docs/incubation/realization-quality-selection.md` at `origin/main`
`7a527f6e564fc6972e9227ed6d2736a50815bbd5`. It is kept, and this trial changes none of its
verdicts. Trials 1 and 2 are "refuted as registered" and stay so; trial 3 "holds" and stays so.

**Reused, not re-incubated** (results about behaviour that the change leaves as it was for a
candidate without own requirements):

| Earlier result | Trial | Reused for | Condition |
| --- | --- | --- | --- |
| The quality side of `selectWith`: exclusions `violates`, `missing`, `ambiguousValue`; comparison by objectives; decisions `chosen`, `refused`, `tie`, `tieBroken`, `undetermined` (P2 to P7, P11) | 2 | S, behaviour for `own = []` | R1, R2, P2 |
| `duplicateNames`, `duplicateSubjects`, `bestCandidates`, `admitted` (P8 to P10) | 2 | S, as above | R1, R2, P2 |
| Missing evidence excludes; one profile cannot ask each realization's own id (P12) | 2 | S, motivation of `own` only | R1, R2, P2 |
| The empty profile admits any evidence; a weaker record over the same range excludes (findings 1 and 2) | 1 | S, O, F: documented behaviour, used by the oracle specification | R1 |
| `Plan.check`, its five refusals, the texts and the accuracy of generated code (H1 to H11) | 3 | O, F: `Plan.check` is an independent reference in P16 and P20 | R1 |
| The blind oracle of Rust runs, `oracle.py`, `SPEC.md`, `selftest.sh` | 3 | context row P25 | its SHA-256 values below |
| The literal texts `L_direct`, `L_split`, `L_fixed` and their SHA-256 values | 3 | the anchor of every subject | their SHA-256 values below |

**Reuse conditions.**

- **R1.** These blobs are equal at `7a527f6` (main), C1, C2 and C6a, as checked at
  preregistration: `Evidentc/Realization/Plan.lean` `a418474b667c211e554bf97b7c16f12bb5308e78`,
  `Examples.lean` `35389fd742cc6b152d367540c6a463de3a8aa6fa`, `Negative.lean`
  `a9c1915737939c0c68511c000ca4ffdf8b9901f4`, `Evidentc/Backend/Count.lean`
  `f73e04f72bd93a7a01d73f569119eb788ae84d92`, `std/Evident/Computation/Quality.lean`
  `5923a7e798ec90831469b64a2dc4971b4c344df0`, `std/Evident/Computation/Realization.lean`
  `75afe0243bebc36a91a8edd491233e15c32e95c3`, `std/Evident/Verification/Assurance.lean`
  `00c1a8a98b829dda9ba9c230fd14dde07297fef8`. `check.sh` checks them at the run.
- **R2.** The earlier results about `Select` were obtained at blob `c6171476d985` (trials 1 to
  3), and the placed file is `ec2f2b94debbdddc24a6ac34267933f340740e35` (record, Mapping of
  unit 4). They carry over to `901c1f1973cc` only for candidates whose `own` is empty, and only
  if the conservativity prediction **P2** holds. If P2 fails, every reused row for S is
  incomplete.

**Newly evaluated.** Everything listed under the target tables below, which no earlier trial
tried. The earlier record says that the features of newer drafts (`Offer`, a use's own
requirements, allowed assumptions) were not incubated. It lists as not tried for unit 4 "a
requirement of a profile that states a subject" and "a profile with more than one requirement"
(record, Mapping of unit 4, "Not incubated by a trial"). An own requirement always states a
subject and always stands beside the profile.

## Trial targets of S: the changed part of `realization-selection/select`

Compared with the placed unit (`7a527f6`, blob `ec2f2b94debb`) and the record's Mapping of unit
4. Facts from `git diff 7a527f6 140d63b`. The library suite's shards at `7a527f6` list 136
theorems for unit 4 (99 in `Select`, 37 in `SelectControls`). The unit file
`governance/units/realization-selection/select.json` lists 135: it omits the proof field
`Selection.Admitted.admitted`. Counts in this file are the shards'.

> **Policy** (`:86`): "each theorem marked changed or new stays within the responsibility that
> a trial tried; where it does not, a further trial is due before the unit is placed."

| Declaration | Kind of change | Tried before (record) | Target here | Predictions |
| --- | --- | --- | --- | --- |
| `Selection.Candidate` | new field `own : Assurance.Profile := []` | the structure, without the field | yes | P1, P2, P3 |
| `Candidate.profile` | definition changed: `c.own ++ p.map (retarget c.subject)` | not used by the trials' code | yes | P1, P3, P4 |
| `Candidate.profile_of_own_nil`, `Candidate.facts_of_own_nil` | new theorems | — | yes (conservativity) | P2 |
| `Candidate.excluded_of_no_own_claim_about` | new theorem | — | yes | P3 |
| `Candidate.facts_claims_perm`, `selectWith_claims_perm` | statement changed (added `own` equality) | "no" in the record | yes | P7 |
| `SelectControls.realizesAbout_as_written` | statement changed (added `c.own = []`) | `SelectControls` imported by no trial | an instance only | P9 |
| `Candidate.excluded_of_unmet`, `Candidate.meets_of_exclusions_nil`, `selectWith_chosen_meets`, `Selection.Admitted.meets` | same text; "the profile" now includes `own` | the first used by trial 1, the others "no" or inside proofs | yes | P8 |
| `Candidate.excluded_of_no_claim_about`, `selectWith_chosen_supported` | proof changed; the second now covers the requirements of `p` only | the first inside proofs; the second "no" | yes (meaning only) | P8 |
| module documentation, "Relative to the fourth version" | new section | — | its claims | P3 to P6 |

**Affected properties**, each a target: (a) conservativity for `own = []`; (b) an own
requirement is asked as written, not retargeted; (c) own requirements come before the profile,
also in the failing list of `unmetAssurance`; (d) the first excluding step alone is recorded
(ambiguity, then hard constraints, then assurance), so an unmet own requirement is hidden by an
earlier step; (e) the record's field `profile` states `p`, not the own requirements; (f)
invariance under reordering claims needs the own requirements kept.

Not targets (unchanged, reused or out of scope): every other declaration of `Select` and
`SelectControls`, whose statements P1 shows unchanged.

## Trial targets of O and F: the new unit `realization-offer/select`

| Tag | Module | At | Declarations | Theorems (axiom shard) |
| --- | --- | --- | --- | --- |
| O | `Evidentc.Realization.Offer` | C1 (10 theorems), C2 and C6a (13) | `FitReason`, `FitDecision`, `Offer`, `Metrics.*`, `errorBound`, `costValues`, `Offer.plan?`, `program?`, `code?`, `values`, `ownRequirement`, `toCandidate`; from C2 `Offer.check`, `Offer.select` | `errorBound_holds`, `Offer.ownRequirement_eq`, `toCandidate_spec`, `toCandidate_own`, `toCandidate_subject`, `values_of_program`, `toCandidate_values`, `excluded_of_no_claim_about_code`, `foreign_claim_unused`, `chosen_supported`; from C2 `select_ok`, `select_of_chosen`, `select_error` |
| O | `Evidentc.Realization.OfferExamples` | C1, C2, C6a | fixtures and guards | `directFull_no_candidate`, `impostor_evidence` |
| F | `Evidentc.Realization.Feasible` | C6a | `Offer.feasibleCandidate`, `feasibleCandidates`, `Offer.Selected`, `findFeasible`, `selectFeasible` | 19: 18 public (`feasibleCandidate_spec`, `feasibleCandidate_of_code`, `check_of_feasible`, `feasible_iff_check`, `check_of_admitted`, `eq_of_feasible_name`, `findFeasible_spec`, `findFeasible_isSome`, `findFeasible_perm`, `feasible_names_nodup`, `selectFeasible_ok`, `selectFeasible_code`, `selectFeasible_refuse`, `selectFeasible_tieBroken`, `selectFeasible_further`, `selectFeasible_perm`, `selectFeasible_of_chosen`, `selectFeasible_of_tieBroken`) and 1 private (`found_admitted`) |
| F | `Evidentc.Realization.FeasibleExamples` | C6a | case table and guards | none |

So the unit has 34 theorems at C6a (13 + 2 + 19), as the shards list them.

The trial does not import `OfferExamples` or `FeasibleExamples`: they are fixtures of the
result (`:58`). It re-declares the cases it needs, with expected values written from this file.

## Combinations

For every combination the trial records six observations: **build** (the library `Evidentc`
and the research package), **existing theorems** (tool E against main, for the modules of S, O
and F present), **axiom records** (the library suite's shards regenerated and compared with the
committed ones; each theorem on a subset of `propext`, `Classical.choice`, `Quot.sound`),
**selection result** and **refusal reasons** (the case table and the grid), and **generated
code** (texts compared with the pinned literals). Each combination is run with its normal
cases and its refusal cases. For a combination that does not build, the observation "build" is
the set of declarations that report an error, and the other five are recorded as "not built",
not left empty.

| # | Combination | Commit | Role |
| --- | --- | --- | --- |
| C1 | #828 alone | `140d63b9212e8b6d8ec798c681d7fd10f7749b9a` (head of #828) | S judged here; theorem instances of O |
| C2 | #828 + #844 | `5033e8012ef3e1d66ef24fbc33b1fa04e2b94c2f` (head of #844; descends from C1) | O judged here, without F |
| C3-raw | #828 + #829, unfixed | «PENDING: created by the merge rule: `ab66ac6a7a964ec382862a44979ee072e71333f0` merged into C1; tag `trial/realization-offer/C3-raw`» | I: P26 |
| C3-min | C3-raw with the least change | «PENDING: created by the least-change rule; tagged» | I: P27 |
| C3-fix | #829 after the port | «PENDING: head of #829 (branch `claude/selection-allowed-assumptions`) after the port, full SHA recorded in the record by an amendment before results; tagged» | I: P28 |
| C4-raw | #828 + #834, unfixed | «PENDING: `b240494aefbc8615726b1a6b446c70a1950cacc4` merged into C1; tagged» | I: P29 |
| C4-min | C4-raw with the least change | «PENDING: tagged» | I: P30 |
| C4-fix | #834 after the port | «PENDING: head of #834 (branch `claude/selection-exclusion-checks`) after the port, full SHA recorded as for C3-fix; tagged» | I: P31 |
| C5-raw | #828 + #829 + #834 + #844, unfixed | «PENDING: `ab66ac6`, then `b240494`, merged into C2; tagged» | I: P32 |
| C5-fix | #844 + the ported #829 + the ported #834 | «PENDING: C3-fix, then C4-fix, merged into C2 by the merge rule; tagged» | I: P32 |
| C6a | the feasible path on #828 + #844 | `c97b816dae44866d933214413355db09cd3775d0` (head of #847, branch `claude/feasible-selection`) | O with F judged here |
| C6b-raw | C6a + #829 + #834, unfixed | «PENDING: a new commit made in the trial: `ab66ac6`, then `b240494`, merged into C6a by the merge rule; tag `trial/realization-offer/C6b-raw`» | I: P32 |
| C6b-fix | the integration branch, the earlier integration reference | `04d801f334831c7663f617e4ee985643ba126793` (head of #848, branch `claude/integration-828-829-834`, base `claude/feasible-selection`; #848 stays a research record) | I: P32 |
| C6c | C6a + the ported #829 + the ported #834 | «PENDING: C3-fix, then C4-fix, merged into C6a by the merge rule; tag `trial/realization-offer/C6c`» | I: P32 |

The earlier merge commit `806d0b9` of the integration branch is history only. Its first parent
is not C6a, so it is not used as a combination.

**The port** (C3-fix, C4-fix), decided by the maintainer. The fixes go back into #829 and #834
themselves: each is re-stacked on #828 by a merge (no rebase), uses the shared construction
`Candidate.asked` of #828's line, and carries its own regression checks. #848 stays a research
record. The trial makes no cherry-pick: it takes the two heads as they are, and their full SHAs
are recorded in the record, by an amendment before results, before any run. If either head does
not exist at the run, its rows and every row built from it are incomplete.

**Merge rule** (C3-raw, C4-raw, C5-raw, C5-fix, C6b-raw, C6c), fixed now. Merge with `git merge --no-ff`
and no edit beyond the conflict rule. A textual conflict in a file under
`tests/library/axioms/` is resolved by keeping both sides' lines; the shard is then
regenerated with `tests/library/check.sh --update`, and if the build fails, the union of lines
is kept and the log records that the shard was not regenerated. Any other textual conflict
stops the merge: the combination is recorded as "not merged", with the conflicting files, and
its rows are incomplete.

**Least-change rule** (C3-min, C4-min), fixed now. For each declaration in the error set of
P26 (resp. P29): add the hypothesis `c.own = []` (resp. `c.own = c'.own` passed through as
`ho` where a call lacks it), and close the proof with `Candidate.profile_of_own_nil` (resp. by
passing `ho`). The hypothesis is then passed on to every transitive caller that no longer
elaborates (for example `selectRecordAllowing_nil` and the callers of
`check_met_of_adopted_nil` in C3; `entryChecks_length` and the callers of
`assuranceStatus_flagged` in C4), as `c.own = []`, or as `∀ c ∈ ks, c.own = []` where the
statement ranges over a list of candidates. The log lists each declaration touched and the
hypothesis added. No definition is changed. If that does not close a proof, the combination is
recorded as "not repaired" and its rows are incomplete.

## What the integration fix changes in S and O

From `git diff c97b816 04d801f`, restricted to the modules of S, O and F. This is the earlier
integration reference; the ported heads C3-fix and C4-fix are expected to make the same changes
by the same construction, and C6c is compared with it by P32. These changes back neither S nor O nor F: S, O and F are judged at
C1, C2 and C6a, which do not contain them. If S or O is placed with these changes, the placing
pull request maps them as changed declarations against this trial (record, Mapping), and the
`:86` check applies to them there.

| Module | Declaration | Change at C6b-fix |
| --- | --- | --- |
| `Select` (S) | `Candidate.asked` | new definition: `c.own.map ofOwn ++ p.map (onSubject c.subject)`, the one construction of what a candidate is asked |
| `Select` (S) | `Candidate.profile` | value changed to `c.asked id retarget p`; propositionally the same as at C1 by the new theorem `Candidate.profile_eq` (`c.profile p = c.own ++ p.map (retarget c.subject)`) |
| `Select` (S) | `Candidate.profile_eq`, `own_prefix_profile`, `profile_domains`, `profile_required` | new theorems about `Candidate.profile` |
| `Select` (S) | `Candidate.profile_of_own_nil`, `Candidate.facts_claims_perm`, `Candidate.excluded_of_no_own_claim_about` | proofs changed to go through `Candidate.profile_eq`; statements unchanged. The axioms of `profile_of_own_nil` change from none to `[propext, Quot.sound]` |
| `SelectControls` (S) | `realizesAbout_as_written` | proof only; axioms from none to `[propext, Quot.sound]` |
| `Select` (#829's part) | `Selection.retargetAllowing` (new), `Candidate.allowingProfile` (value changed to `c.asked … retargetAllowing p`, own requirements first, each allowing nothing), and the new theorems `allowingProfile_requirements`, `mem_allowingProfile_own`, `mem_allowingProfile_of_mem_profile`, `allowingProfile_domains`, `allowingProfile_required`, `allowingProfile_nil`, `satisfiedLevel_of_factsAllowing_met`, `own_satisfied_of_factsAllowing_met`, `excludedAllowing_of_own_unsatisfied`, `excludedAllowing_of_no_own_claim_about`; proofs of `factsAllowing_nil`, `check_met_of_adopted_nil` changed | not S: these are #829's declarations |
| `Offer` (O) | `Offer.chosen_supported_allowing` | new theorem (14 theorems in all) |
| `Offer` (O) | `Offer.chosen_supported`, `Offer.select_ok` | proofs changed (`rw [Candidate.profile_eq]` for `unfold Candidate.profile`); statements unchanged |
| `OfferExamples` (O) | `impostor_evidence_allowing` (new theorem), `furtherAllowing`, `reviewedAbout`, `askReviewedAbout`, `reviewAssumed`, `allowingOf` (new definitions), new guards | 3 theorems in all |
| `Feasible` (F) | `Offer.check_of_admitted` | proof changed; statement unchanged (19 theorems, as at C6a) |
| `SelectChecks` (#834's part) | `assuranceStatus` (value: `(c.profile p).isEmpty` for `p.isEmpty`); statements of `assuranceStatus_conforms`, `assuranceStatus_nonconforming` (`c.profile p ≠ []` for `p ≠ []`), `Selection.Candidate.checks_claims_perm` (added `ho`), `Selection.Candidate.checks_length`, `entryChecks_length` (`+ c.own.length`), `diagnose_count` (adds the sum of own lengths); new `Selection.Candidate.own_flagged`, `diagnose_count_of_own_nil` | not S: #834's declarations |

Blobs at C6b-fix: `Select.lean` `f083be5bbd859ea758c08a8d7099e4c7e4ce0ef0`, `SelectControls.lean`
`c308eecba0c0d71d87449b273067ef819945864e`, `Offer.lean` `43fb58bf910faad6af0d3f1665c4a586effb7f84`,
`OfferExamples.lean` `f6d1e41c13ddbf2f96dac77b84dd98c454cd2bd8`, `Feasible.lean`
`8c993189609038abbc97092b16b540efae257080`, `FeasibleExamples.lean` unchanged
(`7b5a70162ad952f7df7394792e5945ba25fc8860`), `SelectChecks.lean`
`94ccf508a0af67b1359575fefd796ef891db6ed1`. Shard counts there: `Select` 149, `SelectControls`
41, `Offer` 14, `OfferExamples` 3, `Feasible` 19, `SelectChecks` 50.

## Fixed commits and versions

- Base: `origin/main` `7a527f6e564fc6972e9227ed6d2736a50815bbd5` (unit 4 placed, #839).
- Commits under trial: the table above. Blobs of S under the blob condition. Blobs of O and F:
  at C1 `Offer.lean` `e79ed8f1ea6df254a74f2f5b86a93f239f230a6e`, `OfferExamples.lean`
  `2d35b4cbeb8ea844f5ceb83a30c9d8ce417d03c7`; at C2 and C6a `Offer.lean`
  `5a78d7ea0ad0d8c8049a6ed57e39864464a708d2`, `OfferExamples.lean`
  `c0c26935cdf1efbe3c3e64c2d7bf2fd6fa3b5eac`; at C6a `Feasible.lean`
  `cafd815948eb936e26efbc5e24858cf168252e55`, `FeasibleExamples.lean`
  `7b5a70162ad952f7df7394792e5945ba25fc8860`. None is edited by the trial; `check.sh` prints
  them at each combination and fails if one differs.
- Trial commits: preregistration «PENDING», trial code and run «PENDING», run log «PENDING».
- Versions: Lean `leanprover/lean4:v4.36.0` (`lean-toolchain` at every commit above); no
  mathlib, no git dependency, `lake-manifest.json` committed; `rustc` 1.97.1
  (`RUSTUP_TOOLCHAIN=1.97.1`, `-O`, `--edition=2021`, `-Dwarnings`); naga-cli 30.0.2;
  `python3 -I` (version printed in the log).

## The independent oracles (fixed first)

Committed with this file, before any trial code. `check.sh` checks their SHA-256 values and
`git diff --quiet <C> HEAD -- oracle/` (with `<C>` the commit that added this file) before
anything is judged. A difference stops the run.

**Who writes what.** Oracle A and tool E are written by a separate agent that sees only the
two specification texts quoted below, verbatim, and opens no file of the repository. Neither
the trial's author nor that agent changes them after this commit. The trial's author writes
`compare.py` and its self-test, which read the two outputs and decide nothing else.

### A. The selection oracle

Files `oracle/select_oracle.py`, `oracle/SELECT_SPEC.md`, `oracle/select_selftest.sh`; SHA-256 (as in `oracle/SHA256SUMS`):

```
421655827a22e1d89bfb290233b59b193a96ecd96c38ee3fd541883fb5d6452f  select_oracle.py
ad07994c9df691ee1d2c0246c91429959b0736d48e3c12d724f662ef64e2d09d  SELECT_SPEC.md
d89ddf2019052ef673e189b47f80c7ff533fcf1e53671bbf9dc35384bb81a35a  select_selftest.sh
8630aae43133ec713f55223113280d532f8d2307f75cccbb3ae7146ae48684d9  README.md
```

The text given to its author:

> Write a Python 3 program with no dependencies that enumerates a finite grid and prints one
> JSON line per cell, then a self-test of at least 12 cases with their expected outputs worked
> by hand, and a SPEC.md that states the interface.
>
> **Offers** (name, site, text label, claim id, maxError, divisions): direct, rust, TD,
> "scale.direct.realizes", 0, 1; split, rust, TS, "scale.split.realizes", 0, 3; fixed, wgsl,
> TF, "scale.fixed.realizes", 2, 0; impostor, rust, TD, "scale.split.realizes", 0, 1. The
> subject of an offer is the pair (site, text label).
>
> **Claims** (id, level, subject, range, assumptions): K1 "scale.direct.realizes", proven,
> (rust, TD), [0, 65535], none. K2 "scale.split.realizes", proven, (rust, TS), [0, 65535],
> none. K3 "scale.fixed.realizes", proven, (wgsl, TF), [0, 65535], none. K4
> "scale.direct.realizes", tested, (rust, TD), [0, 65535], none. K5 "scale.split.realizes",
> proven, (rust, TD), [0, 65535], none. K6 "scale.direct.realizes", proven, (rust, TS),
> [0, 65535], none. K7 "scale.reviewed", proven, no subject, no range, none. K8
> "scale.fixed.realizes", proven, (wgsl, TF), [0, 65534], none. Levels: tested < proven.
>
> **Requirements.** A requirement has an id, a level, and optionally a subject and a range. A
> claim reads a requirement when it has the requirement's id and the same subject: both state
> none, or both state the same one. A claim covers a requirement when both state no range, or
> the requirement states a range and the claim states a range that contains it (a claim with no
> range does not cover a requirement with one, and a claim with a range does not cover a
> requirement with none). A claim supports a requirement when it reads it, covers it, its level
> is at least the requirement's, and it carries no assumption. A requirement is met by a set of
> claims when some claim C supports it and every claim that reads it over exactly the same range
> as C has at least the requirement's level and carries no assumption.
>
> The own requirement of an offer: its claim id, level proven, its subject, range [0, 65535].
> A request is R0 (no further requirement) or R1 (one further requirement: "scale.reviewed",
> proven, no subject, no range). In mode "feasible", an offer's requirements are its own
> requirement, then the further requirements of the request. In mode "plain", they are its own
> requirement alone.
>
> **Quality requirements** (hard bound, objectives in order, tie rule; lower is better on every
> metric): QA none, [maxError, divisions], refuse. QC2 maxError at most 2, [divisions],
> refuse. QC0 maxError at most 0, [divisions], refuse. QT none, [maxError], refuse. QL none,
> [maxError], leastName.
>
> **Offer lists**, in order: L1 [split, fixed, direct]; L2 [direct, fixed, split]; L3
> [impostor, split]; L4 [direct, impostor, split, fixed]; L5 [direct, split, direct].
> **Available sites**: [], [rust], [wgsl], [rust, wgsl].
>
> **The grid** is, in this order of nesting from outer to inner: mode ("plain", then
> "feasible"); list L1 to L5; sites in the order above; request R0, R1; quality requirement QA,
> QC2, QC0, QT, QL; claim subset, as the integer m from 0 to 255 where Kj is in the subset when
> bit j-1 of m is set. One line per cell, 2 × 5 × 4 × 2 × 5 × 256 = 102,400 lines (51,200 per mode).
>
> **One cell.** (1) In mode "feasible", keep the offers of the list whose site is available, in
> order; in mode "plain", keep every offer. If none is kept, the decision is "refused". (2) If
> two kept offers have one name, the decision is "duplicateNames"; else if two have one
> subject, "duplicateSubjects". (3) Each kept offer is excluded if its maxError violates the
> hard bound; otherwise it is excluded if one of its requirements is not met by the claims of
> the subset. (4) If none is left, "refused". (5) For each objective in order, keep the offers
> with the least value. (6) If one is left, "chosen"; if several, under leastName "tieBroken"
> with the least name, under refuse "tie".
>
> **The line** is `json.dumps(obj, sort_keys=True, separators=(",", ":"))` of an object with
> exactly these keys:
> - "mode": "plain" or "feasible";
> - "list": "L1" … "L5";
> - "sites": the available sites as a list of "rust", "wgsl" in that order;
> - "request": "R0" or "R1";
> - "quality": "QA", "QC2", "QC0", "QT" or "QL";
> - "claims": the subset as a list of "K1" … "K8", in increasing number;
> - "decision": one of "chosen", "tieBroken", "tie", "refused", "duplicateNames",
>   "duplicateSubjects";
> - "names": for "chosen" the one name; for "tieBroken" and "tie" the tied names, sorted; for
>   "duplicateNames" the repeated names, each once, sorted; otherwise [];
> - "subjects": for "duplicateSubjects" the repeated subjects as "site:label" (for example
>   "rust:TD"), each once, sorted; otherwise [];
> - "offer": in mode "feasible", the name of the offer returned for "chosen" and for
>   "tieBroken" (the least tied name), otherwise null; in mode "plain", the name for "chosen"
>   only, otherwise null;
> - "label": the text label of the offer in "offer", otherwise null;
> - "tieRule": in mode "feasible", "leastName" for "tieBroken", otherwise null; in mode
>   "plain", always null;
> - "check": in mode "plain" with decision "chosen", "passes" when the offer's site is
>   available and every further requirement of the request is met, and otherwise the list of
>   reasons in this order: "siteUnavailable:<site>" when the site is not available, then
>   "unmet:<id>" for each unmet requirement among its own requirement and the further
>   requirements, own first; in every other case null.

**Notes for the reader of this preregistration (not given to the oracle's author).** The "met"
rule is that of `Assurance.Requirement.Serves`: one supporting claim whose same-range readers
all meet the level without an assumption. In this grid every claim that supports a requirement
is over `[0, 65535]` or states no range (K8's `[0, 65534]` covers nothing asked), so no two
supporting claims have different ranges, and a weaker reading of the rule would give the same
answers. In mode "plain" a decision `tieBroken` returns no offer, because `Offer.select`
returns `.error (tieBroken …)`. List L5 repeats `direct`, so `duplicateNames` is exercised.

### B. The Rust run oracle of trial 3

Copied unchanged from `experiments/realization-plan-check/oracle/` at
`e66623c76177878f29c148bf459751e50cbcddad` (branch of #835), SHA-256: `oracle.py`
`4266ad42039f5e671dbf194e1c4406b1625fa05bb801b2943728bcd867158cad`, `SPEC.md`
`c7580600e9630ddf5884758feb1198363bcffad059f5e9e69722b72e319412ac`, `selftest.sh`
`9d1ffff1b923ea5006eb7de29a4aa97f4f5ca61f5832291334460e02d71398b9`. Reused as an instrument
for the context row P25; its 12-case self-test runs first.

### C. The literal texts

As in trial 3, SHA-256 of each followed by one newline: `L_direct`
`f1a53c952cd3e61fcfea6bb5c5edaa633ea2eb2d958b130d587151f63b35e43b`, `L_split`
`a993ce48a65d77467576ff549671d0beb91a0817357d1d9c60cbd7242c7da20b`, `L_fixed`
`35a9de966286c41573b35d379906ebd29defff63415cdea5a3bf31f05e167475`. The harness maps a printed
text to `TD`, `TS`, `TF` only by equality with these literals, and to `T?` otherwise.

### D. Expected values, written now

Not computed by the product: `maxError` direct 0, split 0, fixed 2, impostor 0; `divisions`
(division and remainder operations in the expression of `Examples`) direct 1, split 3, fixed 0,
impostor 1; `selections` 0 and `loops` 0 for all four. `operations` is not predicted; it is
recorded and checked only against `divisions + selections + loops ≤ operations`.

### E. The statement diff

Files `oracle/stmtdiff/` (a Lean script, its self-test, a README); SHA-256 (as in `oracle/SHA256SUMS`):

```
02a5566a13e5cebae516243d55024b81dddf4322fcf9a10081c36b48b412777f  stmtdiff/StmtDiff.lean
b490eb93c89f1e71b5be4ed79729d8b80939b77ee2c27ce59130198bd4128383  stmtdiff/selftest.sh
671797c49eadee23afa7bee2927c473b051b3271883ae6b0fd5c4ec03d1b7ab9  stmtdiff/README.md
```

Before this commit the trial author ran the script once and made two mechanical API fixes, recorded in `oracle/stmtdiff/README.md` ("First run"); the hashes are of the fixed files. The text given to its author:

> Write a Lean 4 (v4.36.0) script, run with `lake env lean --run`, that takes module names and
> prints, for every constant declared in those modules, one line: its full name, a tab, and its
> type pretty-printed with `pp.fullNames true`, `pp.all false`, width 1000, on one line. For
> each constant in the list below, print a second line: its name, a tab, `value`, a tab, and its
> value pretty-printed the same way. If a constant of the list is not found in the environment,
> stop with an error that names it, and print nothing. Sort the lines. Also write a self-test that runs the
> script twice on one environment and expects identical output, and once on two given
> environments and expects exactly the given differing lines.
>
> Constants whose value is printed (namespace `Evidentc.Realization`; `private` ones are
> reached by their private names, `_private.Evidentc.Realization.Select.0.Evidentc.Realization.<name>`):
> `Selection.Facts.value?`, `Selection.retarget`, `Selection.Candidate.profile`,
> `Selection.Candidate.facts`,
> `repeated`, `ambiguities`, `hardExclusions`, `assuranceExclusions`, `exclusions`, `survivors`
> (private), `best`, `compareByObjectives` (private), `decideSurvivors` (private), `keptBy`,
> `applyTie`, `sortByName`, `sortNames`, `selectSorted` (private), `select` (private),
> `selectWith`, `bestCandidates`, `AtLeastAsGood`, `admitted`.

The self-test with the two given environments is run by the trial on main and on a scratch
commit that changes the statement of one theorem; its expected output is written into the
self-test when the tool is committed. A failing self-test makes P1 incomplete.

### `compare.py` and its controls

`compare.py` reads oracle A's output and the trial's grid output, both in the format above, and
reports each cell whose lines differ, by its keys. Its self-test, committed with the trial code
and run first: identical inputs give no difference; oracle A's output with one field of one
line changed gives exactly that cell; a line removed gives exactly that cell as missing. A
failing self-test makes every grid row incomplete.

**Disagreement with an oracle.** When the product and oracle A disagree on a cell, the
prediction that the cell serves is falsified, unless oracle A does not do what its SPEC states
on that cell (shown by a self-test case written after the disagreement, labelled post hoc); the
rows it serves are then incomplete. The oracles are never amended within the trial.

## Fixture

Written by the trial in `research/realization-offer-trial/`, namespace `OfferTrial`, importing
`Evident` and `Evidentc.Realization.{Select, SelectControls, Plan, Examples, Negative, Offer,
Feasible}` (each only where the combination has it), never `OfferExamples` or
`FeasibleExamples`. The fixture reuses the 7x/10 model and its counterexamples.

- **From `Examples` (unit 3, placed):** `scale`, `direct`, `split`, `fixed`, their lowerings,
  `wordInterface`, `wordConvention`, `needFull`. **From `Negative`:** `direct_not_fit_full`,
  `needExactWgsl`, `fixed_not_fit_exact`, `halfRealization` (another model, `x / 2`).
- **Needs and bounds (own):** `needTrial` (inputs below 65536, within 2, Rust and WGSL),
  `needExact` (the same, exact), `needRustOnly` (within 2, Rust only); bounds `bT`, one interval
  `[0, 65535]`. `needHalf` for `halfRealization`.
- **Offers (own; each fit or unfit proved by the trial):** `oD`, `oS`, `oF`, `oI` over
  `needTrial` (`oI`: the realization `{ direct with name := "impostor", claim := split.claim }`
  with `direct`'s lowering, re-declared); `L5` is `[oD, oS, oD]`. Unfit: `oDfull` (`direct` over
  `needFull`, reason `domain`), `oFexact` (`fixed` over `needExact`, reason `accuracy`), `oFrust`
  (`fixed` over `needRustOnly`, reason `site`). None applicable by fit, over one need:
  `oDw`, `oSw` (`direct`, `split` over `needExactWgsl`, reason `site`) and `oFw` (`fixed` over
  `needExactWgsl`, reason `accuracy`, from `fixed_not_fit_exact`). `oH`: `halfRealization`
  with the claim id of `split`, over `needHalf`.
- **Claims:** `K1` to `K8` as in oracle A, written as `Assurance.Claim` literals with subjects
  built from the literals of C; `Kh`: the id of `split` about the text generated for `oH`.
- **Requests:** `R0` (proven, no further), `R1` (`R0` with the further requirement
  `scale.reviewed`, proven).
- **Quality requirements:** `QA`, `QC2`, `QC0`, `QT`, `QL` as in oracle A, with the metrics of
  `Offer.Metrics`.
- **Profiles:** every grid cell uses `p0 = []`. For P4, `pA` (`scale.nowrap`, proven, no
  subject, range `[0, 65535]`, so it is asked about each candidate's subject) and `pB`
  (`scale.reviewed`, proven, subject `"scale"`, no range, so retargeting leaves it as written).
  `Assurance.Requirement.reads` compares subjects exactly, and `covers` asks a claim with no
  range for a requirement with none (`std/Evident/Verification/Assurance.lean` at the blob of
  R1); the claims for P3 and P4 are written to that rule.
- **Hand-written twins** (S only): `hD`, `hS`, `hF` with the names, literal subjects and values
  of D, `own` omitted; trial 2's candidates `cD`, `cS`, `cF`, profiles `Pcommon`, `Pown`, `P0`,
  and `Q1` to `Q6`, re-declared with trial 2's values.
- **The use path** (P23): `OfferTrial/Path.lean` holds the functions that go from offers to
  code (`Offer.select` or `Offer.selectFeasible`, then `Offer.check`). The fixture is in other
  files.

## Predictions

Kinds of evidence, used below and in [Evidence kinds](#evidence-kinds): **proof** (a Lean
theorem checked by the kernel, including an instance of a library theorem); **exhaustive
check** (every point of a finite domain evaluated: the grid of 102,400 lines, 51,200 per mode, compared with
oracle A); **single case** (a `#guard` on one input, evaluated by compiled code); **build** (the
set of declarations that report an error); **Rust run** (compiled and run on `x = 0..=65536`,
judged by oracle B); **validation only** (naga on WGSL, never executed). (C) marks a critical
prediction. The tag after the number is what it bears on.

### S: the change to `realization-selection/select` (judged at C1)

- **P1 (C) [S] The changed declarations are exactly the listed ones.** Tool E, run at `7a527f6`
  and at C1 on `Select` and `SelectControls`, reports differences in exactly:
  `Selection.Candidate` and the declarations Lean generates for the structure (constructor,
  recursors, `noConfusion`, projections, `injEq`, `sizeOf` lemmas, the `Repr` instance; listed
  by the tool by name); `Candidate.own` and its default; the value of `Candidate.profile`; the
  types of `Candidate.facts_claims_perm`, `selectWith_claims_perm` and
  `SelectControls.realizesAbout_as_written`; and the new `Candidate.profile_of_own_nil`,
  `Candidate.facts_of_own_nil`, `Candidate.excluded_of_no_own_claim_about`. Falsified if any
  other type, or the value of any other constant of tool E's list, differs, or a listed one does
  not.
- **P2 (C) [S] Conservativity for `own = []`.** (a) Proof: `Candidate.profile_of_own_nil` and
  `Candidate.facts_of_own_nil` instantiated for `cD`, `cS`, `cF`, `hD`, `hS`, `hF`. (b) Single
  cases: the records of trial 2's P2 to P12, evaluated at C1 on the re-declared candidates,
  equal field by field the records written in trial 2's preregistration, guards and log,
  copied as literals, not computed. The sources are `experiments/realization-product-path/` at
  `13ee2394d474d14096c2ba056fd78b6868150672`, with SHA-256: `PREREGISTRATION.md`
  `81f81cf937c1300413f47a3e982afa535a9009337cc1369cb67422da9506e150`, `README.md`
  `97de388335ba0d4149b80e2b4da33ba20075a86bb00db60e7da53c2366eff229`, `results/f685c4d.log`
  `866339f2ee3dfd7f4717c0e4f47fd42b0267df4863bbb037e134c4c8aba45436`,
  `ProductPath/Fixture.lean` `3d7ec10fa566feb70041a3a09e4b967ccfa9c2586b4fb7a9fc24e6424433bf4f`,
  `ProductPath/Selection.lean`
  `f4f63115e6f9215352353ec92eeb72274373a84987fbe82b52618323e962ac6a`; `check.sh` recomputes
  them with `git show 13ee239:<path> | sha256sum`. (c) Exhaustive check: on the grid in mode
  "plain", with the hand-written twins `hD`, `hS`, `hF` in place of `oD`, `oS`, `oF` (lists L1,
  L2 and L5 only), the records at `7a527f6` and at C1 are byte-equal (the executable built at
  both commits). Falsified if a theorem does not elaborate as stated or any record differs.
- **P3 (C) [S] An own requirement is asked as written.** For a hand-written candidate `x` with
  subject `rust: L_direct` and `own = [r]`: (a) `r` stating the subject `rust: L_split`, with
  only a claim of `r`'s id about `rust: L_split`: admitted; (b) the same `r` with only a claim of
  `r`'s id about `x`'s own subject: excluded with `unmetAssurance [r]` (single case), and
  `Candidate.excluded_of_no_own_claim_about` instantiated for it (proof); (c) `r` stating no
  subject: a claim of `r`'s id about `x`'s own subject does not meet it, and a claim of `r`'s id
  that states no subject does (single cases; a requirement of `p` stating no subject would be
  retargeted to `x`'s subject, an own requirement is not). Falsified if (a) is excluded, (b)
  admitted, or (c) acts as retargeted.
- **P4 (C) [S] Own requirements beside a profile of two requirements.** With `p = pA ++ pB`,
  for each of the 8 combinations of met or unmet for `r` (own), `pA`, `pB`: the candidate is
  excluded exactly when one is unmet, and the reason is `unmetAssurance` with the unmet ones in
  the order own, `pA`, `pB` (single cases, all 8). Falsified if any case differs.
- **P5 (C) [S] The first excluding step alone is recorded.** A candidate with an unmet own
  requirement and a value outside a hard bound is recorded with `violates` only; one with an
  unmet own requirement and a metric listed twice, with `ambiguousValue` only (single cases),
  as the module documentation states. Falsified if `unmetAssurance` appears in either record.
- **P6 [S] The record states `p`, not the own requirements.** For candidates with `own ≠ []`,
  `(selectWith p q ks).profile = some p` (single case, and `selectWith_profile` instantiated),
  and the own requirements of an admitted candidate appear nowhere in the record. Descriptive;
  a falsification is a finding.
- **P7 (C) [S] Reordering claims needs the own requirements kept.** Proof:
  `selectWith_claims_perm` instantiated for a list with `own ≠ []` and an `f` that reverses the
  claims and keeps `own`. Necessity (non-critical clause, single case): an `f` that reverses the
  claims and clears `own` changes the record of the P3(b) case.
- **P8 (C) [S] "The profile" includes own requirements, `selectWith_chosen_supported` does
  not.** Proof, for every list of claims: when a candidate with `own = [r]` is chosen,
  `r.Satisfied` holds for its claims, derived from `selectWith_chosen_meets` and
  `Assurance.check_met_iff`; the same from `Selection.Admitted.meets` for each admitted
  candidate. `selectWith_chosen_supported` instantiated on the same case gives support for the
  requirements of `p` only, as its statement stands. Falsified if either derivation does not
  elaborate.
- **P9 [S] `realizesAbout_as_written` needs its hypothesis.** For a candidate with `own ≠ []`,
  `c.profile realizesAbout ≠ realizesAbout` (single case). A falsification is a finding.
- **P10 (C) [S] Build, theorems and axioms at C1.** The library builds;
  `tests/library/check.sh` passes; the shard of `Select` lists the 99 theorems of main and the
  three new ones (102), and that of `SelectControls` its 37, each depending on a subset of
  `propext`, `Classical.choice`, `Quot.sound`; `Select` and `SelectControls` import neither
  `Plan`, `Offer` nor `Feasible`, transitively (import walk). Falsified by any failure, a missing
  or extra name, or another axiom.

### O: `realization-offer/select` without F (judged at C2 and at C6a; proofs also at C1 where the theorem exists)

- **P11 (C) [O] Every field of a derived candidate is computed.** For `oD`, `oS`, `oF`, `oI`
  under `R0`, `bT`, name `"scale"`: the name is the realization's; the subject is the site
  prefix and the literal of C (`oI`: `rust: L_direct`); `own` equals, field by field, the
  requirement written in the trial from the literal (id, `proven`, subject, `[0, 65535]`); the
  values equal D (single cases); `toCandidate_spec` and `toCandidate_values` instantiated
  (proof). Falsified if any field differs.
- **P12 (C) [O] An unfit offer gives nothing.** `toCandidate` and `Offer.check` are `none` for
  `oDfull`, `oFexact`, `oFrust`, one per `FitReason` (proof by `rfl` or single case). Falsified if
  any is `some`.
- **P13 (C) [O] Another realization's claim is never counted.** Under `QA`, `p0`, `R0`, both
  sites: (a) `[oI]` with only `K2`: `oI` excluded with `unmetAssurance` of its own requirement,
  decision `refused`; `[oI, oS]` with only `K2`: `split` chosen (single cases, full records).
  (b) `K6` (the id of `direct` about `split`'s text) admits neither `oD` nor `oS` (single case).
  (c) `foreign_claim_unused` instantiated with `o' = oH`, another model, and `Kh` (proof); with
  only `Kh`, `oI` is excluded (single case). Falsified if a candidate is admitted, chosen or
  tie-picked on a claim about another text.
- **P14 [O] Control of P13: the id is a convention.** With only `K5` (the id of `split` about
  `oI`'s own text), `oI` is admitted and chosen alone (single case). If P14 fails, P13 shows
  nothing and is incomplete (see the verdict rule).
- **P15 (C) [O] Ablation: the protection comes from derivation.** A hand-written twin of `oI`
  with the subject `rust: L_split` written by hand and `own` omitted, under the profile `Pown
  "scale.split.realizes"`, with only `K2`: chosen (single case). Falsified if it is not chosen
  (then P13 does not show what derivation adds).
- **P16 (C) [O] `Offer.select`, then `Offer.check`.** Exhaustive check on the grid in mode
  "plain": every key of every line equals oracle A's; for a chosen offer, the `check` key is
  "passes" exactly when `Offer.check` gives code, the code's text maps to the chosen offer's
  label, and the refusals equal oracle A's reasons; `Plan.check` (unit 3) on the chosen offer's
  plan, with the same inputs, gives the same result. Single cases, named, each with `p0`:
  GPU only (L1, `QA`, `R0`, `[wgsl]`, `{K1, K2, K3}`): `Offer.select` chooses `direct` and
  `Offer.check` refuses `[siteUnavailable rust]`; unavailable site (L1, `QC2`, `R0`, `[rust]`,
  `{K1, K2, K3}`): chooses `fixed`, refused `[siteUnavailable wgsl]`; unmet further requirement
  (L1, `QA`, `R1`, `[rust, wgsl]`, `{K1, K2, K3}`): chooses `direct`, refused
  `[unmetAssurance reviewed]`; none applicable by fit (`[oDw, oSw, oFw]`, `QA`, `R0`,
  `[rust, wgsl]`, `{K1, K2, K3}`): `refused`, nothing considered; the empty list (`QA`, `R0`,
  `[rust, wgsl]`, `{K1, K2, K3}`): `refused`, nothing considered. Falsified by
  any cell or case that differs.
- **P17 [O] Decisions other than `chosen`.** Proof: `Offer.select_of_chosen` and
  `Offer.select_error` instantiated for `[oS, oF, oD]`. Exhaustive check: in mode "plain",
  every decision other than `chosen`, `tieBroken` included, is returned unchanged and gives no
  offer.
- **P18-O (C) [O] A chosen impostor has its own evidence.** Exhaustive check: on every plain
  cell where `oI` is chosen, the claim subset contains `K5`. Proof: `Offer.chosen_supported`
  instantiated for `[oI, oS]` (at C1, C2 and C6a). Falsified by any such cell without `K5`.
- **P23-O (C) [O] The use path writes nothing by hand.** A mechanical scan of
  `OfferTrial/Path.lean` at the trial commit finds no string literal other than the function
  name `"scale"`, no comparison or lookup on a name (`.name`, `find?`, `lookup`), and no
  construction of `Selection.Candidate`; the README lists every glue declaration with its line
  count. Falsified if the scan finds one. (Together with P11, this is the basis of Question 2.)
- **P24-O (C) [O] Build, theorems, axioms, imports.** The library builds and
  `tests/library/check.sh` passes; the shards list `Offer` 10 at C1 and 13 at C2 and C6a, and
  `OfferExamples` 2, each theorem depending on a subset of `propext`, `Classical.choice`,
  `Quot.sound`; `Evidentc.lean` imports no module of O or F; `Offer` imports `Plan` and
  `Select`, and `Plan` imports neither `Select` nor any module of O or F (import walk).
  Falsified by any failure, count or edge that differs.

### F: the feasible path (judged at C6a)

- **P18-F (C) [F] A returned impostor has its own evidence.** Exhaustive check: on every
  feasible cell where `oI` is the offer returned (chosen or tie-broken), the claim subset
  contains `K5`. Falsified by any such cell without `K5`.
- **P19 (C) [F] `selectFeasible` equals the brute force.** Exhaustive check: on the grid in
  mode "feasible", every key of every line equals oracle A's (decision, names, subjects, offer,
  label, tie rule). In particular an offer is returned on every cell whose decision is `chosen`
  or `tieBroken`, which `Offer.selectFeasible_of_chosen` and `selectFeasible_of_tieBroken`
  state for all inputs. Falsified by any cell.
- **P20 (C) [F] A returned offer passes the check, with no premise.** Three statements, each
  from its own evidence: (a) proof, for all inputs, from the library: `selectFeasible_ok`; the
  trial instantiates it, with `selectFeasible_code`, `selectFeasible_further`,
  `selectFeasible_of_chosen` and `selectFeasible_of_tieBroken`, for `L1` (proof of the
  instances only); (b) exhaustive check: on every feasible cell where an offer is returned,
  `Offer.check` gives `some (.ok code)`, `Plan.check` on its plan with the same claims and
  sites gives `.ok code`, and the text maps to the offer's label; (c) nothing else: the trial
  does not claim more than (a) states for inputs outside the grid. Falsified if an instance does
  not elaborate or a cell fails.
- **P21 (C) [F] Metamorphic relations.** Exhaustive check on every cell: (a) for `L1` and `L2`,
  the keys decision, names, subjects, offer, label and tie rule are equal; (b) with O as a
  premise: when `Offer.select` returns `o` and `Offer.check` gives code, `selectFeasible`
  returns `o` with tie rule `none`; (c) under `R1` without `K7`, no offer is returned.
  Falsified by any cell.
- **P22 (C) [F] Named cases, with full expected values (single cases).** Normal: `QA` on `L1`,
  both sites, `{K1, K2, K3}`: `direct`, `L_direct`; `QC2`: `fixed`, `L_fixed`; `QC0`: `direct`.
  GPU only: `QA`, `[wgsl]`: `fixed`, `L_fixed`. Ties: `QT`: `tie ["direct", "split"]` for `L1`
  and `L2`; `QL`: `direct`, `some leastName`, for `L1` and `L2`; `QL` without `K1`: `split`,
  `none`; `QL` on `L3` with `{K2, K5}`: `impostor`, `some leastName`. Unavailable site: `QC2`,
  `[rust]`: `direct`; `[]`: `refused`. Unmet further requirement: `R1` without `K7`: `refused`,
  each of the three excluded with `[unmetAssurance [reviewed]]`; with `K7`: `direct`. Missing
  own guarantee: `{K2, K3}`: `split`, `direct` excluded with its own requirement as the reason.
  Mixed evidence: `{K1, K4, K2, K3}` (a weaker record over the same range): `direct` excluded,
  `split` chosen. Mix-up: `L4`, both sites: `duplicateSubjects ["rust: L_direct"]` whatever the
  claims. Repeated name: `L5`, `[rust]`: `duplicateNames ["direct"]`. None applicable by fit:
  `[oDw, oSw, oFw]`: `refused`, nothing considered; the empty list: `refused`, nothing
  considered. Falsified if any value differs.
- **P23-F (C) [F] The feasible use path writes nothing by hand.** As P23-O, for the feasible
  functions of `OfferTrial/Path.lean`.
- **P24-F (C) [F] Build, theorems, axioms, imports.** At C6a the shard of `Feasible` lists the
  19 theorems above, each depending on a subset of `propext`, `Classical.choice`, `Quot.sound`;
  `Feasible` imports `Offer` and nothing of `Plan` or `Select` that `Offer` does not import;
  `FeasibleExamples` builds. Falsified by any failure, count or edge that differs.

### Context row, backs no unit

- **P25 [none; a regression of unit 3] Generated code.** Rust run: the Rust texts returned for
  `direct` and `split` are compiled with `rustc` 1.97.1 and run for `x = 0..=65536`; oracle B
  accepts each at `within:2`. Validation only: the WGSL text for `fixed` is validated by
  naga-cli 30.0.2, not executed. A falsification is a finding about unit 3, and changes no
  verdict of this trial.

### I: the combinations with #829 and #834 (no unit)

P26, P27, P29 and P30 confirm defects already observed and fixed on the integration branch; the
form stated for each is what is predicted. In Lean 4 a theorem whose proof fails is still added
(with `sorryAx`), so declarations that use it elaborate without error; the error sets below are
therefore the declarations whose own elaboration fails.

- **P26 [I] #829 on #828 as merged (C3-raw).** The set of declarations that report an error is
  exactly {`Candidate.factsAllowing_nil`, `Candidate.check_met_of_adopted_nil`}: their proofs
  rest on `Candidate.profile` being `p.map (retarget c.subject)`, which #828 changes. Falsified
  if C3-raw builds, or the set differs.
- **P27 [I] #829's allowing path ignores `own` (C3-min).** `Candidate.allowingProfile` is
  `p.map …` without `c.own`. With nothing allowed: `selectWithAllowing` on the derived `[oI]`
  with only `K2` chooses `impostor`, where `selectWith` refuses (single case); on the grid in
  mode "plain", it admits every candidate whose own requirement is unmet (exhaustive check).
  Falsified if the impostor is excluded on the allowing path.
- **P28 [I] The ported #829 restores it (C3-fix).** `Candidate.factsAllowing_nil` holds without an
  added hypothesis (build); on the grid in mode "plain", `selectWithAllowing` with nothing
  allowed gives the record of `selectWith` on every cell (exhaustive check); `[oI]` with only
  `K2` is refused (single case). Falsified by any cell.
- **P29 [I] #834 on #828 as merged (C4-raw).** The set of declarations that report an error is
  exactly {`Selection.Candidate.checks_claims_perm` (it calls
  `Candidate.facts_claims_perm hn hs hv hc` without `ho`, and its `hprof` unfolds
  `Candidate.profile` with the subject alone), `assuranceStatus_flagged` (its empty-profile case
  uses `check_nil` on `c.profile []`, which is `c.own`), `Selection.Candidate.exclusion_matched`
  (the same case), `Selection.Candidate.checks_length` (it counts `p.length` requirement items,
  and the items run over `c.profile p`)}. `entryChecks_length` and `diagnose_count` use
  `checks_length` and are expected to elaborate. Falsified if C4-raw builds, or the set differs.
- **P30 [I] #834 calls the assurance item not applicable (C4-min).** `assuranceStatus` is
  `notApplicable` when `p` is empty. Under `p0`, the profile of every case of `OfferExamples`,
  a derived candidate whose own requirement is unmet is excluded by `selectWith` with
  `unmetAssurance`, while its diagnostics give `assurance` `notApplicable` (single case and
  exhaustive check). Falsified if the diagnostics flag it.
- **P31 [I] The ported #834 restores it (C4-fix).** On the grid, `assurance` is flagged
  exactly when `Assurance.check c.claims (c.profile p) ≠ .met`, and the requirement items
  include the own requirement (exhaustive check); the head builds with its own regression
  checks. Falsified by any cell.
- **P32 [I] The fixed integrations change nothing else.** (a) Exhaustive check: every line of
  mode "plain" at C5-fix equals that at C2 (C5 has no `Feasible`, so it has no "feasible"
  lines); every line at C6b-fix and at C6c equals that at C6a, both modes. (b) Tool E between
  C6a and each of C6b-fix and C6c, on `Select`, `SelectControls`, `Offer`, `OfferExamples`,
  `Feasible`, **restricted to the constants present at C6a** (the declarations that #829 and
  #834 add are left out of this comparison, which keeps it simple): the differences are exactly
  the S and O rows of
  [What the integration fix changes in S and O](#what-the-integration-fix-changes-in-s-and-o)
  that concern constants present at C6a (types and listed values; proof-only changes are not
  visible to tool E), and `Candidate.profile_eq` builds at both, so the value of
  `Selection.Candidate.profile` is propositionally that of C6a. (c) Every shard at C6b-fix has
  the counts listed there, each theorem on a subset of the three axioms; at C6c every theorem
  is on that subset (its counts are recorded, not predicted). (d) At C5-raw and C6b-raw the
  error set is the union of those of P26 and P29. (e) C6c against C6b-fix: the same decision,
  offer and reasons on every grid line; tool E on the constants present at both may differ only
  in declarations listed in the table of what the integration fix changes. Falsified by any
  differing cell, difference, count or error.

## Controls

A control that is not caught falsifies the prediction it serves, except where stated.

- **Positive controls.** P14 (the id is a convention); the normal cases of P16 and P22; P2(c)
  at main against main.
- **Negative controls.** The refusal cases of P3, P4, P5, P13, P16, P22.
- **Ablation.** P15 (a hand-written subject), and P2 (the change with `own` empty).
- **Guard twins** (as trial 3's N4). For each single case of a critical prediction, a separate
  control with one expected field changed must fail to elaborate on its own. `check.sh` prints
  the number of guards and twins per prediction and fails unless they are equal.
- **Extra axiom** (P10, P24-O, P24-F, P32(c)). In a scratch worktree of each of C1, C2 and C6a,
  a scratch theorem proved by `sorry` is added to a module of S, O and F in turn; the shard
  comparison of `tests/library/check.sh` must flag it (it depends on `sorryAx`). A second
  scratch file declares an `axiom` and uses it; it must be flagged too.
- **Mutations of the result**, each applied in a scratch worktree of the combination, never
  committed to a result branch, each with the predictions it must make fail (the trial
  records which failed):

  | # | Mutation | Commit | Must fail |
  | --- | --- | --- | --- |
  | M1 | `Offer.toCandidate` sets `own := []` | C2 | P13(a), P16, P18-O |
  | M2 | the subject of a derived candidate computed from the realization's name, not the text | C2 | P11, P13 |
  | M3 | `Offer.feasibleCandidate` drops the site filter | C6a | P19, P20(b), P22 (GPU only, unavailable site) |
  | M4 | `Offer.feasibleCandidate` drops the further requirements from `own` | C6a | P19, P21(c), P22 (further) |
  | M5 | `selectFeasible`'s `tieBroken` branch returns the first tied offer of the list | C6a | P19, P21(a) |
  | M6 | `Candidate.profile` reverted to `p.map (retarget c.subject)` | C1 | P3, P4, P8, P13 |
  | M7 | `Candidate.profile` with the profile first, then `own` | C1 | P4 |
  | M8 | `Candidate.profile` retargets the own requirements: `c.own.map (retarget c.subject) ++ p.map (retarget c.subject)` | C1 | P3(c) |

  A mutation that does not build is recorded as "not built", and does not count as caught.
- **Oracle and tool controls.** Oracle A's and oracle B's self-tests pass first; a copy of an
  oracle with one byte changed fails the hash check; tool E's self-test passes; `compare.py`'s
  self-test passes.

## Verdict, fixed in advance, per unit

Each unit has its own verdict, and O is reported twice. No verdict of one unit is read as
evidence for another.

- **S holds** if P1, P2, P3, P4, P5, P7, P8 and P10 hold at C1, the blob condition holds, R1
  and R2 hold, tool E's self-test passes, and every control serving them is caught (their guard
  twins, M6, M7, M8, the extra-axiom control at C1). **S is refuted as registered** if any of
  them is falsified as worded for any case it names, or a control serving one is not caught.
  **S is incomplete** for the rows whose method is not met (a pinned tool unavailable, tool E
  unfit, R1 or R2 failing); the overall S verdict is then incomplete unless another critical S
  prediction is refuted.
- **O (at C2, without F) holds** if P11, P12, P13, P15, P16, P18-O, P23-O and P24-O hold at C2
  (and the proofs of P11, P12, P13 and P18-O also at C1), oracle A and `compare.py` pass their
  checks, P14 holds, and every control serving them is caught (their guard twins, M1, M2, the
  extra-axiom control at C2). **O at C6a** is the same rule at C6a. **Refuted as registered**:
  any of them falsified as worded, or a control serving one not caught. **Incomplete**: rows
  whose method is not met (an oracle or `compare.py` unfit, a hash differs, a pinned tool
  unavailable). If P14 fails, P13 is incomplete, and O is then incomplete unless another
  critical O prediction is refuted.
- **F (at C6a) holds** if P18-F, P19, P20, P21, P22, P23-F and P24-F hold at C6a, O holds at
  C6a, and every control serving them is caught (their guard twins, M3, M4, M5, the extra-axiom
  control at C6a). Refuted and incomplete as for O. F is reported with O at C6a; if the unit is
  placed without `Feasible` and `FeasibleExamples`, F backs nothing for that placement and O's
  verdict at C2 stands alone.
- **I** backs no unit. Each of P26 to P32 is reported as confirmed or not, as a finding. A
  result of I changes no verdict of S, O or F. If a fix needs a change to S or O beyond the rows
  of [What the integration fix changes in S and O](#what-the-integration-fix-changes-in-s-and-o),
  that is recorded as a finding, and the placing pull request maps it.
- **The context row P25** changes no verdict.
- A falsified non-critical prediction (P6, P9, P17, the necessity clause of P7) is a finding
  with its observation.
- A narrower reading formed after the result is labelled post hoc and does not replace the
  verdict. The verdicts of trials 1 to 3 are unchanged in every case.

## What would refute

- **S:** any change of statement outside the list of P1; any record that differs for a
  candidate without own requirements (P2); an own requirement retargeted, ignored, or ordered
  after the profile (P3, P4); an unmet own requirement recorded beside an earlier step's reason
  (P5); a chosen or admitted candidate whose own requirement is not derivable as satisfied
  (P8).
- **O:** any field of a derived candidate that differs from the independent value (P11); a
  candidate for an unfit offer (P12); a candidate admitted on a claim about another text (P13);
  any plain grid cell where the product and the brute force disagree (P16); a string literal or
  name lookup in the use path (P23-O).
- **F:** any feasible grid cell where the product and the brute force disagree (P19); any
  returned offer that `Plan.check` refuses on the grid (P20(b)); order dependence (P21(a)).

## Evidence kinds

| Kind | Where | What it establishes | Reported as |
| --- | --- | --- | --- |
| Proof (kernel) | P2(a), P3(b), P7, P8, P11, P12, P13(c), P17, P18-O, P20(a) | the statement, for all inputs it quantifies over; an instance of a library theorem establishes the instance and that the theorem applies | names, with `#print axioms`; registered and post hoc counted apart |
| Exhaustive check on a finite domain | the grid: P2(c), P16, P17, P18-O, P18-F, P19, P20(b), P21, P27, P28, P30, P31, P32(a) | the property on every one of the 102,400 lines (51,200 per mode), and nothing outside them | counts of cells, and every differing cell, in the log |
| Single case (`#guard`) | P2(b), P3 to P9, P11, P13 to P16, P22 | that one input | file and line; a failing guard fails the build; a twin per guard |
| Build | P10, P24-O, P24-F, P26, P29, P32(d) | that the declarations elaborate, or the set that does not | the build log of each combination, errors quoted |
| Rust run | P25 | agreement on `x = 0..=65536` with oracle B, for two texts | the committed run log |
| Validation only | P25 (WGSL) | that naga accepts the module; nothing about its values | the committed run log |
| Integrity checks | hashes of the oracles, the literals and trial 2's sources; self-tests of oracles A and B, tool E and `compare.py`; the blob checks | that the instruments are the registered ones and work on their own cases | the committed run log |
| Reused (earlier trials) | the rows of the reuse table | as in the earlier record, under R1 and R2 | never counted as results of this trial |

Nothing in this trial is a measurement, except the tool versions printed.

## Reproduction plan

From a full clone, at the trial commit:

```sh
cd research/realization-offer-trial
RUSTUP_TOOLCHAIN=1.97.1 LEAN_NUM_THREADS=1 ./check.sh
```

`check.sh` prints `git rev-parse HEAD`, the tool versions and the blobs; checks the hashes of
the oracles, the literals and trial 2's sources, and runs the self-tests; checks R1, R2 and the
blob condition; then for each combination: creates a worktree at its commit (`.work/<combination>`,
ignored), builds the library and runs `tests/library/check.sh`, copies the trial's sources for
that combination and builds them, runs tool E, runs the grid executable, oracle A and
`compare.py`, runs the guard twins, the extra-axiom controls and the mutations, emits and hashes
the texts, compiles and judges the Rust with oracle B and validates the WGSL with naga. The log
of the reported run is committed under `results/`, named with the commit it ran on, from a clean
working tree.

## Review after the run

After the run, the trial goes to a public independent review on its draft pull request: a
reviewer who did not write the trial records a comment that names the trial commit and its
findings, per unit. The README states the findings and any change made after the review, each
dated, without changing a verdict.

## Amendment rule

Amendments are only appended below, each dated and marked "before results" or "after
results", with its reason. Nothing above is rewritten, and no prediction, falsifier, control,
condition or verdict rule is relaxed after a result. The commits that the trial creates are
named only by amendments before results. The files of `oracle/` are never amended; a defect in
them makes the affected rows incomplete.

## Out of scope

- The verdicts of trials 1 to 3, and the units `computation-realization/relation`,
  `computation-quality/requirement` and `realization-plan/check` (unit 3 is used as a reference
  in P16 and P20; P25 is a context row).
- The incubation of #829 (`selectWithAllowing`) and #834 (`SelectChecks`): the I predictions
  check the defects of combining them with the change and the fixes; they are no trial of those
  drafts.
- Whether `own` changes what unit 4's responsibility and scope say ("judged … under one
  profile"). The trial records the question; the maintainer decides it, and the record keeps a
  placeholder for the answer.
- Whether the record should list the reasons of every step; target capabilities other than the
  site; runtime cost; targets other than Rust and WGSL; executing WGSL.
- Changing the result's modules: findings that call for a change are proposals in the README.

## Amendments

### Amendment 1 (2026-12-20, before any trial code or run)

Reason: to name the trial's draft pull request and the ported heads, and to record that the
heads of the stack moved after the preregistration commit. Nothing above is changed; no
prediction, falsifier, control or verdict rule is relaxed. Each fact below was checked with
`git fetch origin` and `git log` / `git show` / `git diff` on 2026-12-20.

1. **The trial's draft pull request** is #850, branch `claude/realization-trial-offer`. The
   preregistration commit is `5511130e6a4169244aadc24919516f8c227b21dd` (first parent C6a
   `c97b816`).

2. **The ported heads.**
   - **C3-fix** = `ff60cbd27b3f0cfc63a8ab00f7f423b4d1f7b7ba`, head of #829
     (`claude/selection-allowed-assumptions`) after the port. It is a merge whose second parent
     is `eb2b02f` (the new head of #828, item 3); the fix commits on that branch are `b4e79b0`
     (own requirements on the allowing path, from `Candidate.asked`), `1d366fd` (regressions:
     the impostor offer with allowed assumptions), `bdb44f3` (documentation) and `f720ee5`
     (shards). Blobs: `Select.lean` `f083be5bbd859ea758c08a8d7099e4c7e4ce0ef0`,
     `SelectControls.lean` `c308eecba0c0d71d87449b273067ef819945864e`, `Offer.lean`
     `778f42cfdb731ed901b5a232cfb10e861237c581`, `OfferExamples.lean`
     `ca643b2c41683c15dbbe7a945e67999043a31489`. Shard counts: `Select` 149, `SelectControls`
     41, `Offer` 11, `OfferExamples` 3.
   - **C4-fix** = `41917da6a5acc49d2d92be35bc8259d4600de179`, head of #834
     (`claude/selection-exclusion-checks`) after the port, a merge whose second parent is
     `eb2b02f`; the fix commits are `661f37d` (`Candidate.profile` from `Candidate.asked`),
     `f095b8c` (the diagnostics read the own requirements) and `62d1104` (shards). Blobs:
     `Select.lean` `48532fb65840642af7e6f803a599404e14478360`, `SelectChecks.lean`
     `94ccf508a0af67b1359575fefd796ef891db6ed1`, `SelectControls.lean`
     `1feca24f7ec2e26beabf265ed1c664eec2dbad0e`, `Offer.lean`
     `65cb679ae7a50417bb09fdf3ca8debe1acc4fb53`, `OfferExamples.lean`
     `2d35b4cbeb8ea844f5ceb83a30c9d8ce417d03c7`. Shard counts: `Select` 103, `SelectControls`
     37, `SelectChecks` 50, `Offer` 10, `OfferExamples` 2.
   - In both, `Candidate.profile` is defined as `c.asked id retarget p` and
     `Candidate.profile_eq` is proved by `unfold Candidate.profile Candidate.asked` and
     `rw [List.map_id]`.

3. **The heads of the stack moved after the preregistration commit**, so that the drafts
   compose without proof edits. Each old head is an ancestor of its new head
   (`git merge-base --is-ancestor`):
   - **#828** `140d63b` → `eb2b02f8156515ef665b7b2bde70d38dd0d526eb`: commits `f6c21f5` and
     `eb2b02f`. `git diff 140d63b eb2b02f` touches three files. In `Select.lean`: the new
     theorem `Candidate.profile_eq (p) (c) : c.profile p = c.own ++ p.map (Selection.retarget
     c.subject) := rfl` (full name `Evidentc.Realization.Candidate.profile_eq`); the proofs of
     `Candidate.profile_of_own_nil` and `Candidate.facts_claims_perm` use
     `rw [Candidate.profile_eq …]` for `unfold Candidate.profile`. In `Offer.lean`: the same
     replacement in the proof of `Offer.chosen_supported`. The shard of `Select` gains one line,
     `Candidate.profile_eq` "does not depend on any axioms" (103 theorems). No definition and no
     other statement changes; `Candidate.profile` is still `c.own ++ p.map (retarget
     c.subject)`. Blobs: `Select.lean` `eef01c020130270207bcb00c6cea703484f4af9f`, `Offer.lean`
     `65cb679ae7a50417bb09fdf3ca8debe1acc4fb53`; `SelectControls.lean` and `OfferExamples.lean`
     unchanged.
   - **#844** `5033e80` → `2ae12ed8f98ef34e114afcee6dc6f12dff10e013`: the merge `e1d7145` of
     `eb2b02f`, then `2ae12ed`, which makes the same replacement in the proof of
     `Offer.select_ok`. `git diff 5033e80 2ae12ed` is the change of #828 above plus that one
     line. Blobs: `Select.lean` `eef01c0…`, `Offer.lean`
     `56a8a2a1aadd9872db3d9b9ec7499d0d05554132`, `OfferExamples.lean` `c0c2693…` (unchanged).
     Shard counts: `Select` 103, `SelectControls` 37, `Offer` 13, `OfferExamples` 2.
   - **#847** `c97b816` → `3cfcbcb5f058f7cc3421fc404466fe61053a1e3d`: the merge `0395925` of
     `2ae12ed`, then `3cfcbcb`, which makes the same replacement in the proof of
     `Offer.check_of_admitted` (`Feasible.lean`). `git diff c97b816 3cfcbcb` is the change of
     #844 above plus that one line. Blobs: `Feasible.lean`
     `8c993189609038abbc97092b16b540efae257080` (the same blob as at C6b-fix),
     `FeasibleExamples.lean` `7b5a701…` (unchanged), `Offer.lean` `56a8a2a…`, `Select.lean`
     `eef01c0…`. Shard counts: `Select` 103, `SelectControls` 37, `Offer` 13, `OfferExamples`
     2, `Feasible` 19.

4. **Decision, fixed now, before any run.**
   - S, O and F stay judged at the preregistered C1 = `140d63b`, C2 = `5033e80` and C6a =
     `c97b816`, with the blobs and counts above the amendments. They are ancestors of the new
     heads; the trial tags them as registered. The new heads `eb2b02f`, `2ae12ed` and
     `3cfcbcb` back no verdict of S, O or F.
   - C3-raw, C3-min, C4-raw, C4-min, C5-raw and C6b-raw are built as registered, on C1, C2 and
     C6a.
   - The fix rows use the ported heads C3-fix and C4-fix of item 2, which sit on `eb2b02f`.
   - **C5-fix** is built by the merge rule on the new head of #844: C3-fix, then C4-fix, merged
     into `2ae12ed`. **C6c** is built by the merge rule on the new head of #847: C3-fix, then
     C4-fix, merged into `3cfcbcb`. P32's comparisons with C2 and C6a stand as registered.
   - **Expected tool E differences from `Candidate.profile_eq`.** Between C2 and C5-fix, and
     between C6a and C6c (and C6b-fix, which also declares it), tool E reports the new
     constant `Evidentc.Realization.Candidate.profile_eq` (one added theorem). The replaced
     proofs (`Candidate.profile_of_own_nil`, `Candidate.facts_claims_perm`,
     `Offer.chosen_supported`, `Offer.select_ok`, `Offer.check_of_admitted`) are proof-only and
     not visible to tool E. These differences are expected now, in addition to those listed
     under "What the integration fix changes in S and O"; P32(b) is read with them. The
     restriction of P32(b) to constants present at C6a leaves `profile_eq` out of its
     comparison; it is reported as an addition.
   - **Pins for C5-fix and C6c.** Their inputs are pinned by the SHAs above. The blobs and
     shard counts of C5-fix and C6c themselves exist only after the merges; they are recorded
     at the run, not predicted, except as P32(c) states.

5. **A merge conflict observed before the run** (with `git merge-tree --write-tree`, which
   changes no branch). Merging C3-fix into `2ae12ed` or into `3cfcbcb` gives textual conflicts
   in `Evidentc/Realization/Offer.lean` and `Evidentc/Realization/OfferExamples.lean`. Both
   sides append declarations at the same place: #844's `Offer.check` and `Offer.select`, and
   #829's allowing-path theorem and fixtures. Merging C4-fix into those heads gives no conflict.
   Merging C3-fix and C4-fix with each other conflicts only in the axiom shard of `Select`. As
   registered, a conflict outside `tests/library/axioms/` stops the merge. Unless a further
   amendment before results names other inputs, C5-fix and C6c are therefore recorded as "not
   merged", with these files, and their rows (P32(a), (b), (c) and (e) for C5-fix and C6c) are
   incomplete. This amendment adds no rule to resolve the conflict.

**Amendment 1, added rule for merges (fixed before any run).** Besides the axiom shards, the merge rule now resolves one more kind of conflict: both sides add declarations or examples in the same region of the same file (in practice `Offer.lean` and `OfferExamples.lean`), and neither side changes or removes a line the other has. Such a conflict is resolved by keeping both sides, the side being merged into first, then the merged side, and then building. Any other conflict still stops the merge, and the combination is recorded as not merged. Each file resolved this way is listed in the run log, with the conflict as git printed it. With this rule, C5-fix and C6c are built as Amendment 1 states. If the build fails after such a resolution, the combination is recorded as not built, with the first errors, and is not edited further.

### Amendment 2 (2026-12-20, before results; the trial code is written but not built or run)

Reason: while the trial code was being written, three gaps in the wording were found. Each is
settled here before any build of the trial package, any run of the harness, and any comparison
with oracle A.

1. **Mutations that stop the library from building.** M1 to M8 change definitions that
   theorems of the library itself (for example `Candidate.profile_eq` and
   `Candidate.profile_of_own_nil`) are proved about. Such a mutation stops the library from
   building, so the trial package and its guards are never reached. Under the rule above
   ("a mutation that does not build ... does not count as caught") every such mutation would
   count as not caught, and S, O and F would be refuted by the control design rather than by
   the code. This is a relaxation of a control, made before any result, so it is stated in full:
   - For each mutation, the run records the set of declarations that report an error, as for a
     combination that does not build.
   - A mutation counts as **caught by proof** when that set contains a theorem that the text of
     a prediction in its "Must fail" column names, or a theorem of the library whose statement
     is about the mutated definition and which the run log quotes with its statement. The run
     log lists, per mutation, each such theorem and its first error.
   - A mutation whose error set contains only other declarations (for example a theorem proved
     by `rfl` whose statement repeats the old definition, such as `Candidate.profile_eq`, with no
     statement about the property the prediction names) is recorded as "not built", and does
     not count as caught, as above.
   - A mutation that builds is judged as registered: caught if a prediction in its "Must fail"
     column fails.
   - The review after the run checks each "caught by proof" judgement against the quoted
     statement.
2. **Least-change commits.** C3-min and C4-min edit the statements and proofs of product files,
   as the least-change rule says; no definition is changed. The edits are made in a scratch
   worktree of C3-raw and C4-raw, and committed by the person running the trial as the commit
   that the tag `trial/realization-offer/C3-min` (resp. `C4-min`) names. These commits are never
   pushed to a product branch.
3. **Readings fixed now.** (a) P1: the declarations Lean generates for `Selection.Candidate` are
   read through the names tool E lists for the structure, as P1 says. (b) P31: the flag is read
   on the `checks` of each entry, without the gate that some callers apply. (c) P2(b): trial 2's
   candidates are re-declared at C1 with the subject written as the same text literal as in
   trial 2, as P2(b) says "re-declared candidates".

Nothing else above is changed.
