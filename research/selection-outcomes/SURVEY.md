# Survey: which selection outcomes are told apart today

For [Distinguish exhausted search from infeasibility and replay only authorized plan alternatives (#862)](https://github.com/kamiazya/takakazu/issues/862).
Read-only survey, 2026-12-21. Nothing was built or run; statements about results are read from the code and its `#guard` examples.

## Commits read

| Name | Commit | What it adds for this question |
| --- | --- | --- |
| main | `e810e5f` | `selectWith` (`Evidentc/Realization/Select.lean`), `Plan.check` (`Evidentc/Realization/Plan.lean`), `Quality.Requirement` (`std/Evident/Computation/Quality.lean`), `Assurance.check` (`std/Evident/Verification/Assurance.lean`) |
| #828 | `eb2b02f` | [Derive selection candidates from realizations](https://github.com/kamiazya/takakazu/pull/828): `Candidate.own`, `Offer`, `Offer.toCandidate` |
| #844 | `2ae12ed` | [Return the chosen offer from a selection and connect it to Plan.check](https://github.com/kamiazya/takakazu/pull/844): `Offer.select`, `Offer.select_ok` (on top of #828) |
| #847 | `3cfcbcb` | [Select only among offers whose plan passes Plan.check](https://github.com/kamiazya/takakazu/pull/847): `Offer.selectFeasible`, `Offer.Selected` (on top of #844) |
| #834 | `41917da` | [Record every check of a selection's candidates with one of five statuses](https://github.com/kamiazya/takakazu/pull/834): `SelectChecks` diagnostics (based on main) |
| #856 | `59c8a22` | [Design an assurance policy shared by selection, plan and generation](https://github.com/kamiazya/takakazu/pull/856): `docs/assurance-policy.md`, the running trial in `research/assurance-policy/` |
| #861 | `2c9a902` | [Document how requirements, checked plans and generated libraries fit together](https://github.com/kamiazya/takakazu/issues/861): `docs/architecture.md`, design intent only |

`Offer.lean` is identical at `2ae12ed` and `3cfcbcb`, and `Select.lean` is identical at `eb2b02f`, `2ae12ed` and `3cfcbcb`. Line numbers below are those of the named commit.

## What each interface returns

- **`selectWith p q cs`** (main `Select.lean:638-647`) returns a `Record` (`:504-515`): the profile, the names considered, each excluded candidate with its reasons, the comparison steps and a `Decision` (`:444-463`: `chosen`, `tieBroken`, `tie`, `undetermined`, `duplicateNames`, `duplicateSubjects`, `refused`). An `Exclusion` (`:422-432`) is `ambiguousValue`, `violates`, `missing` or `unmetAssurance`. It evaluates every candidate of the list it is given. It has no budget, stopping reason, candidate revision or comparison domain other than `considered`.
- **`Plan.check`** (main `Plan.lean:386-399`) checks one given plan. It returns code or every `Refusal` (`:168-182`): `siteUnavailable`, `unmetAssurance`, `notLowerable`, `siteMismatch`, `invalidName`, each with a `Refusal.kind` (`:184-190`: capability, evidence, precondition). It does no search.
- **`Offer.toCandidate`** (#828 `Offer.lean:187`; #847 `Offer.lean:200-208`) returns `none` for an offer that is `unfit` or whose code is not generated. `Offer.select` (#844 `Offer.lean:372-380`) runs `selectWith` on `offers.filterMap Offer.toCandidate` and returns `Except Decision Offer`. On failure it returns only the decision, so the record is dropped.
- **`Offer.selectFeasible`** (#847 `Feasible.lean:106-124`) also drops offers whose site is unavailable (`Feasible.lean:74-80`, documented at `:15-19`: "neither the candidates considered nor the excluded ones of the record, and no reason is recorded"). It adds the further requirements to each candidate's own requirements. On success it returns `Offer.Selected` (`:90-94`), which holds the offer, the full record and the tie rule. On failure it returns only the `Decision` (`:124`).

## The six states

### (a) Found a plan that satisfies the request

- **Distinguished.** main `selectWith` gives `chosen`/`tieBroken` (`Select.lean:447-451`). A chosen candidate has no exclusion and its claims support every profile requirement (`selectWith_chosen_supported`, `:1747`). `Plan.check` gives `.ok code` exactly when the site is available, the code is generated and the assurance is met (`Plan.check_ok_iff`, `Plan.lean:403`).
- **Conflated.** On main and in #844, "selected" is not "plan passes". `Offer.select_ok` (#844 `Offer.lean:389-403`) reduces `Plan.check` of the chosen offer to the site and the further requirements but does not show that they hold. the guard at `FeasibleExamples.lean:136` (#847) pins a case where `Offer.select` chooses `direct` and `Plan.check` refuses it.
- **#847 separates it.** `Offer.selectFeasible_ok` (`Feasible.lean:342`) shows that the returned offer passes `Plan.check` with the same claims.
- **Still missing.** A found plan does not say that it was found by an exhaustive or by a partial search, because neither exists (see (c) and (f)). `Offer.select` returns no record (`Offer.lean:380`).
- **Minimum addition.** Return the record with the offer on every path, as `Offer.Selected` already does. Add a stopping reason beside it (exhausted, or the budget), so that "found" is qualified by how much of the domain was examined.

### (b) Every explored candidate fails the request

- **Distinguished on main.** `refused` occurs exactly when names and subjects are distinct and every candidate has a reason (`selectWith_refused_iff`, `Select.lean:1602`). The reasons are in `Record.excluded` (`selectWith_excluded`, `:1667`).
- **Conflated in two ways.**
  1. *With (d) and (e) on the offer paths.* Unfit, unlowerable (#828/#844 `Offer.lean:198-206`) and site-unavailable offers (#847 `Feasible.lean:74-80`) are removed before `selectWith`. When all of them are removed, the decision is `refused` over an empty `considered`, the same value as when every candidate fails. `FeasibleExamples.lean:191-197` (#847) pins this: with no site available (`[]`) and with no claim (`[]` claims), the result is the same `.error .refused`. Because `selectFeasible` drops the record on failure (`Feasible.lean:124`), the caller cannot tell the two apart.
  2. *Reasons are not preserved when more than one applies.* `exclusions` (`Select.lean:547-553`) keeps only the reasons of the first step that has any, in the order ambiguity, hard constraint, assurance. A candidate that violates a bound and also lacks evidence is recorded with the bound only. #828 states this as open (`Select.lean:415-418` at `eb2b02f`), and so does #844 (`Offer.lean:78-82`).
- **"Explored" is "given".** Nothing distinguishes "every candidate of the named domain fails" from "every candidate the caller happened to pass fails". `considered` (`selectWith_considered`, `:1654`) is the given list. It does not name the domain it is drawn from.
- **Minimum addition.** (i) On the offer paths, record every offered candidate in the record, with a pre-selection reason for those not passed to `selectWith`: unfit with its `FitReason` (#828 `Offer.lean:81`), `notLowerable`, or `siteUnavailable`, reusing `Plan.Refusal` and its kind. (ii) Return the record on failure. (iii) Keep the reasons of every step. #834's `CheckStatus` (`SelectChecks.lean:216-226`: `conforms`, `nonconforming`, `undecidable`, `blocked`, `notApplicable`) already does this for the steps inside `selectWith`, without changing the decision. (iv) Name the domain: the identities of the candidates that the run was asked to cover.

### (c) The search budget ran out

- **Not represented anywhere.** No interface at any of the commits has a budget, fuel or stopping reason (`git grep -i 'budget\|exhaust\|fuel'` over `Evidentc/Realization` and `std/Evident/Computation` finds only an unrelated "not exhaustive" in a doc comment, `Select.lean:389`). The search is the caller's list, examined in full.
- **Conflated with (b), and with (a)/(f).** A caller that stops early can only pass a prefix. On that prefix `selectWith` returns `refused` exactly as for a full refusal (b), or `chosen` exactly as for a full search (a). The record does not say that candidates were left unexamined.
- **Design intent only.** `docs/architecture.md:33` (#861) says: "Record budget exhaustion separately from exhaustive failure."
- **Minimum addition.** A wrapper outside `selectWith` that takes a budget (a number of candidates of an enumerated domain), runs the existing selection on the prefix it examined, and returns that record with a stopping reason (`exhausted` or `budget`) and the identities left unexamined. Under a budget stop the outcome is never `refused`-as-infeasible. `selectWith` itself need not change.

### (d) A needed capability or lowering does not exist

- **Distinguished at plan time only.** `Plan.check` refuses with `siteUnavailable` (kind `capability`) or `notLowerable` (kind `precondition`) (`Plan.lean:168-190`, `:386-399`). It keeps the site refusal beside a lowering refusal but reports no assurance refusal when there is no code (`:393`). That is justified, because there is then no text for a claim to be about.
- **Not distinguished at selection.** `Exclusion` (`Select.lean:422-432`) has no capability or lowering case. A `Candidate` is already lowered data. On the offer paths the cases vanish before selection (see (b) 1): #828/#844 `Offer.toCandidate` returns `none` (`Offer.lean:206`), and #847 drops unavailable sites (`Feasible.lean:78-80`). The tests pin the conflation with evidence (`FeasibleExamples.lean:191-197`).
- **A realization with no lowering cannot be represented.** `Offer` requires a `Lowering` (`Offer.lean:115`). "No lowering exists" is therefore not an offer at all, and nothing records that the domain had a member without one.
- **Out of scope in the policy design.** Capabilities other than the site are excluded (`docs/assurance-policy.md:655-667`, #856; `Feasible.lean:17-19`). Runtime capability checks are the subject of [Investigate runtime resource capability validation and guarded realization selection (#552)](https://github.com/kamiazya/takakazu/issues/552).
- **Minimum addition.** The pre-selection reasons of (b)(i), with kinds taken from `Refusal.kind`. A domain entry may name a realization without an offer, and that entry is recorded as "no lowering".

### (e) Assurance evidence is insufficient

- **Distinguished per candidate.** `unmetAssurance failing` (`Select.lean:431`, computed from `Assurance.check`, `Assurance.lean:2681`) at selection, and `unmetAssurance r` with kind `evidence` at plan time (`Plan.lean:173`, `:185`). #828 adds the candidate's own requirement about its own printed code (`Select.lean:509`, `:523`; `Offer.excluded_of_no_claim_about_code`, `Offer.lean:299`). #847 adds the further requirements (`Feasible.lean:79`). Because the further requirements are the same for every offer, one unmet further requirement refuses every offer (`Offer.selectFeasible_further`, `:475`).
- **Conflated.**
  1. With (b) and (d) when it is the only reason left, as above.
  2. With a hard-constraint failure, because only the first step's reasons are kept (`Select.lean:547-553`).
  3. *Absent, weaker and stale evidence look the same.* A `Claim` (`Assurance.lean:954-963`) has no revision, issuer time or validity period. A record that is no longer valid can only be removed or replaced by a `refuted` one. A claim tied to old code stops counting because the subject is the printed text (`Plan.lean:165`, `:367-371`). A claim tied to unchanged text but withdrawn evidence is indistinguishable from one never issued.
  4. A weaker record over the same range makes a requirement unmet even when another record would meet it (`Select.lean:95-109`, the `twoClaims` example). That is a stated rule, not a defect.
- **#856 refines this, for a different question.** It refines (e) into "met unconditionally" and "met under allowed assumptions". The record states the policy and the adopted assumptions (`docs/assurance-policy.md:433-470`). It does not cover stale records, budgets or alternatives.
- **Minimum addition.** For this issue, no new evidence model. Keep `unmetAssurance` as the evidence kind and keep it beside other reasons (#834). Treat staleness at replay: a replayed plan is re-run through `Plan.check` with the *current* claims and sites, which already rejects a removed or refuted record. A revision field on claims is the subject of [Evidence invalidation: which changes leave an old assurance usable (#810)](https://github.com/kamiazya/takakazu/issues/810). It is not needed for the trial.

### (f) A conforming plan exists but optimality cannot be guaranteed

- **Distinguished only relative to the given list.** `selectWith_chosen_best_first` (`Select.lean:1474`) says the chosen candidate is no worse on the *first* objective than every admitted candidate *of the list*. Strictness and later objectives are not stated. `tieBroken` records that a tie rule, not the objectives, decided (`:450`, `Offer.Selected.tieRule`, `Feasible.lean:94`).
- **Conflated.**
  1. *With a full search.* Without a budget, a chosen candidate from a prefix (c) looks like a global optimum.
  2. *After the domain grows.* Adding a candidate (for example, a cheaper implementation) does not invalidate a recorded choice. No record ties the choice to a domain revision, so a replayed `chosen` keeps reading as best.
  3. *After filtering.* On #847, candidates dropped before selection (unavailable sites) are absent from `considered` (`Feasible.lean:15-17`). The comparison domain of a `chosen` is therefore narrower than the offers given, and the record does not say so.
- **Design intent only.** `docs/architecture.md:34` (#861): "Finding the best candidate visited does not establish global optimality", and an optimality claim needs "an explicit comparison domain".
- **Minimum addition.** Attach to every outcome the comparison domain: the identities and revisions of the candidates enumerated, the ones examined, and the ones excluded before selection. Allow "best over D" only when the stop is `exhausted` and D is the current domain. Otherwise report "conforming, optimality not established" and name the unexamined or new identities. A replay compares the recorded domain with the current one. A new identity voids the optimality statement but not the feasibility, which is rechecked separately by `Plan.check`.

## Alternatives and replay (the second half of #862)

- **No request has alternatives.** `Request` (`Plan.lean:229-235`) has one evidence level and one list of further requirements. #856's `Policy` (`docs/assurance-policy.md:105-145`) has one policy. Nothing orders alternatives, names a retry trigger or records which alternative was in effect.
- **Replay is not separate from discovery.** The only way to obtain a plan from offers is to re-run the selection. `Offer.check` (`Offer.lean:358-363`) can recheck one offer's plan, and that is enough to build "replay = recheck the recorded offer" without new library code.
- **Minimum addition (trial only).** A list of explicitly ordered alternatives, each a full `Request` plus `Quality.Requirement`, with an allowed trigger. The trigger is an exhausted search whose reasons all have the listed kinds. A budget stop is never a trigger. Record the index of the effective alternative and keep the failed outcomes of the earlier ones. A suggestion is reported beside the outcome and never replaces the request.

## Summary

| State | Distinguished today by | Conflated with | Minimum addition |
| --- | --- | --- | --- |
| (a) found | `chosen`/`tieBroken` (main `Select.lean:447-451`). Passes `Plan.check` only on #847 (`Feasible.lean:342`) | On main/#844, "selected" vs "plan passes" (`Offer.lean:389-403`). Everywhere, "found by full search" vs "found in a prefix" | Return the record on every path, plus a stopping reason |
| (b) all explored fail | `refused` + `Record.excluded` (main `Select.lean:1602`, `:1667`) | On #828/#844/#847, (d) and (e) when offers are dropped before selection (`Feasible.lean:74-80`, `FeasibleExamples.lean:191-197`). Reasons kept for the first step only (`Select.lean:547-553`) | Record dropped offers with a reason. Return the record on failure. All-step reasons (#834 `SelectChecks.lean:216-226`). Name the domain |
| (c) budget ran out | Nothing | (b) when the prefix all fails. (a)/(f) when the prefix has a winner | A wrapper with a budget and a stopping reason `exhausted`/`budget` plus the unexamined identities |
| (d) capability or lowering missing | `Plan.check` only: `siteUnavailable`/`notLowerable` with kinds (main `Plan.lean:168-190`) | At selection, with (b) and (e): filtered out silently (`Offer.lean:206`, `Feasible.lean:78-80`). "No lowering" is not representable (`Offer.lean:115`) | Pre-selection reasons with `Refusal.kind`. A domain entry without an offer |
| (e) evidence insufficient | `unmetAssurance` (main `Select.lean:431`, `Plan.lean:173`). Own and further requirements (#828 `Select.lean:523`, #847 `Feasible.lean:79`) | Masked by a hard-constraint reason (`Select.lean:547-553`). Absent, withdrawn and stale records are alike (`Assurance.lean:954-963`) | Keep the evidence reason beside others. Replay rechecks with current claims (`Offer.check`, `Offer.lean:358`). No revision field for this trial |
| (f) conforming, optimality unknown | Best on the first objective among the given list (main `Select.lean:1474`) | Full search. A grown domain (no revision in the record). Narrowed `considered` on #847 (`Feasible.lean:15-17`) | A comparison domain with identities and revisions in the outcome. "Best over D" only when exhausted and D is current |
