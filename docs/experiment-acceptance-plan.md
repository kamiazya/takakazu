# Experiment acceptance: hypotheses, baseline and evaluation methods

This document is written before any policy, evaluator or workflow for the question below exists. It fixes the hypotheses, what would support or refute each, and how each is evaluated, so that the later policy and report can be read against it. It is not the normative policy, it changes no check, and it relaxes no protection. Statements are marked **confirmed** (read from the file or API response named), **documented** (behaviour that GitHub's documentation states and that this document did not test), or **not established**. The baseline of section 2 is dated and is kept here, not in an issue, because it is the pre-registration that the later policy and report are read against, as `docs/type-realization-plan.md` is for its question; it is not updated as the repository changes. Sentences about what a policy or evaluator will require are proposals for stage 2, not rules.

## 1. Question and scope

**Question.** Can a decision computed by CI alone establish that a bounded change to the experiments is safe to merge, without a person repeating a mechanical review for each pull request, while the pull request under evaluation cannot change what decides?

**Research acceptance is not placement.** The placement policy keeps eligibility, approval and admission apart (`docs/placement-policy.md:10`), reserves approval for an authorized person (`:14`, `:201`–`:203`) and treats a retained negative result as a placement like any other (`:9`, `:207`). Research acceptance, the subject here, is earlier and weaker: a change enters `experiments/` on `main`. It moves nothing into a destination, and a supported, refuted or inconclusive hypothesis is equally acceptable when its claims, scope and evidence are honest. A failed required verification or an unverifiable claim is not a negative result. Acceptance certifies neither novelty, importance, the author's intent, nor fidelity on targets that were not observed.

**Out of scope.** These are limits of the question, not omissions:

- No change to the placement policy, its evaluator (`governance/`, `experiments/placement-policy/`) or its approvals (`AGENTS.md:14`).
- No relaxation of an existing ruleset, required check or review setting, and no blanket bypass, to obtain automatic merging (`AGENTS.md:5`).
- No change to how pull requests select the experiments they run; that is another change in progress (section 6).
- In this stage: no workflow, script, ruleset or permission is edited.

## 2. Baseline, read on 2026-12-04

### 2.1 Repository rules (GitHub REST API, observed 2026-12-04)

All **confirmed** from the API responses of that date; none can be read from the repository files.

- Ruleset `protect-default-branch`: active, on the default branch, no bypass actors. Rules: deletion, non-fast-forward, required linear history; pull request required with squash as the only merge method, 0 required approving reviews, stale reviews dismissed on push, no code-owner review, no last-push approval, review threads must be resolved, extra approval required for unattributed changes; required status checks `no-session-links` (any integration) and `experiments` (integration id 15368), with the strict (up-to-date) policy **off**, enforced on branch creation too.
- Ruleset `protect-tags`: active, all tags: deletion, non-fast-forward, update.
- Repository: auto-merge disabled, squash only, head branches deleted on merge, no merge queue rule. The repository is public and owned by a user account, not an organization.

Consequences. The rules require 0 approving reviews, so an approval by a second person is not a general condition of a merge. Two rules can still demand a person's action: review threads must be resolved, and changes that are unattributed need an extra approval. How the second applies to a change made by an agent was not read, so whether a green pull request of an agent can merge with no approval at all is **not established**. Which actors (people, agents, tokens) hold write access is **not established** either. With the strict policy off, a pull request need not contain the current `main` when it merges.

### 2.2 What CI checks, and what the pull request controls

"PR controls" means: the pull request under evaluation can change this mechanism for its own run. "Confirmed" in rows 2 to 11 means that the files show the mechanism is read from the job's checkout; that this checkout holds the pull request's version is documented behaviour, as in row 1.

| # | Mechanism | Defined in | PR controls | Evidence |
|---|---|---|---|---|
| 1 | The workflow runs on `pull_request`; no workflow uses `pull_request_target` or `workflow_run` | `.github/workflows/experiments.yml:11`; no match for either word in `.github/workflows/` | **yes**: the workflow definition of a `pull_request` run is that of the pull request (documented); nothing in the repository runs from the base | confirmed (trigger); documented (which revision supplies the file) |
| 2 | The required check is the job `experiments`, which tests two job results | `experiments.yml:369`–`:383` | **yes**: an edit can drop `needs`, add `continue-on-error`, or replace the test | confirmed |
| 3 | Which experiments run: every `experiments/*/check.sh` | `scripts/experiments-matrix.py:119`, run from the checkout at `experiments.yml:67`–`:77` | **yes**: the script is the pull request's; deleting a `check.sh` removes its job | confirmed |
| 4 | What an experiment checks: `bash check.sh`, exit status only | `experiments.yml:226`–`:232` | **yes**: arbitrary code of the pull request | confirmed |
| 5 | Timeout per job, 1 to 360 minutes, chosen in `ci.json`; one job per experiment, no cap on their number | `experiments-matrix.py:44`, `:60`, `experiments.yml:87`–`:90` | **yes** (44 jobs today; the sum of their timeouts is 1500 minutes) | confirmed |
| 6 | Consistency lint: 25 `E` codes fail, 15 `W` codes and `X-stale` never fail | `scripts/lint-experiments.py:25`–`:26`, `:688`; codes at `:141`–`:145`, `:277`, `:339`–`:618` | **yes**: the script, and its table of excused findings `ALLOWED` (`:80`–`:90`), are in the pull request; it runs only inside `check (placement-policy)` (`experiments/placement-policy/check.sh:70`–`:72`) | confirmed |
| 7 | Axiom reports: only the three standard axioms unless options widen it; `sorryAx` never | `scripts/check-axioms.py:20`–`:31` | **yes**: called by each `check.sh` with options it writes (`--allowed`, `--native`, `--count`); the lint bounds some of them (`E-axioms-*`) | confirmed |
| 8 | Tested claims verified against a record that `check.sh` itself writes | `AGENTS.md:20`, `scripts/tested-claims.py:3`–`:9` | **yes**: the record, the rules and the manifest come from one run of submitted code | confirmed |
| 9 | Every experiment with a `check.sh`, except `placement-policy` (excluded at `collect_checks.py:133`; it has no unit), has a unit in `governance/units.json`; a unit names an existing directory | `experiments/placement-policy/collect_checks.py:129`–`:137`; `lint-experiments.py:331`–`:339` | **yes** (both run from the checkout); the content of a unit (destinations, modules, theorems) is the author's proposal | confirmed |
| 10 | Generated crate equals the generator output | `experiments/evident-kernels/check.sh:121`–`:134`, `AGENTS.md:7` | **yes**: generator, comparison and crate are all in the pull request | confirmed |
| 11 | Placement evidence is collected in the job that ran `check.sh`, after it, and names `GITHUB_SHA` | `experiments.yml:238`–`:256` | **yes**: the step runs on a runner that submitted code already used | confirmed |
| 12 | Placement report: not required, lists gaps without failing | `experiments.yml:286`–`:293`, `docs/placement-policy.md:286` | n/a (decides nothing) | confirmed |
| 13 | Permissions `contents: read`; no secret is referenced; checkouts do not persist credentials; actions pinned by commit; elan installer checked by SHA-256 | `experiments.yml:36`–`:37`, `:67`–`:69`, `:152`–`:153`; no `secrets.` in `.github/workflows/` | **yes**, as part of row 1. What an edit can raise differs: documented, a pull request from a fork gets a read-only token and no secrets whatever the file says, one from a branch of the repository can request more. The Actions settings that bound this (default token permissions, approval of fork runs) were not read: the API returned 403 | confirmed (files); settings **not established** |
| 14 | Caches are saved on `main` only; those of the check jobs after a passing check, the governance build of the placement report whenever its build step ran, whatever the checks concluded; two tool caches use the saving action on every event | `experiments.yml:270`–`:284`, `:337`–`:344`; `:167`, `:186` | partly: after merge, a `check.sh` writes what `main` caches (`~/.elan`, `.lake/build`) and later jobs restore | confirmed (steps); effect **not established** |
| 15 | A new push cancels the previous run of the pull request | `experiments.yml:43`–`:45` | **yes** (row 1) | confirmed |
| 16 | `no-session-links` | `.github/workflows/commit-messages.yml:5`–`:6`, `:26`–`:37` | **yes**, same trigger | confirmed |
| 17 | Provenance attestation of `crates/`, with `id-token: write`, on pushes to `main` and on manual runs | `.github/workflows/provenance.yml:6`–`:12`, `:22`–`:27` | not by opening a pull request (no `pull_request` trigger). A manual run on a branch, by an actor with write access, would run that branch's workflow with `id-token: write` (documented, not tested). After merge the merged workflow and crate are what is signed | confirmed (triggers, permissions) |
| 18 | GPU conformance on lavapipe: path-filtered, not required; other GPU runs are made by hand and committed as records | `.github/workflows/gpu-conformance.yml:3`–`:4`; `CONTRIBUTING.md:69` | records are files of the pull request (16 `tested-claims.txt` read one) | confirmed |
| 19 | `exhaustive-args`: the stronger arguments run on pushes to `main` and manual runs only; a pull request runs `check.sh` without them | `experiments.yml:229`, `AGENTS.md:36`; used by `integer-prng` and `reference-realization` | **yes** (`ci.json` is the pull request's); and the required check never ran the exhaustive form before the merge | confirmed |
| 20 | Network: no step restricts it. Jobs fetch at run time: Lake dependencies in every job, the mathlib cache, `cargo install` of tools; 13 `check.sh` run `lake exe cache get` themselves | `experiments.yml:134`–`:139`, `:178`, `:197`, `:216`–`:222` | **yes**: a `check.sh` can fetch and run anything a hosted runner can reach (documented: hosted runners have unrestricted outbound access) | confirmed (no restriction in the files) |

**Main finding.** Every mechanism that decides the required check `experiments` is taken from the pull request: the workflow, the discovery script, the lint and its exceptions, the shared checkers and each `check.sh`. For rows 2 to 11 the files confirm that each mechanism is read from the checkout of the run. That the checkout and the workflow file of a `pull_request` run are the pull request's rests on documented platform behaviour (row 1) and is the first thing stage 3 tests (H1). The pull request that changes job selection says the same of itself: its script and workflow are those of the pull request.

**Which revision is tested.** Documented, not tested here: a `pull_request` run checks out a merge of the head into the base as it was when the run started, and reports on the head commit. With the strict policy off (2.1), the base can move afterwards, so two pull requests that are each green can merge into a state no run tested, for example both adding an entry to `governance/units.json`, or one changing a shared script that the other relies on. The evidence envelope names `GITHUB_SHA` (row 11), which for such a run is that temporary merge, not a commit of `main`.

### 2.3 Experiments that are not isolated by their path

**Confirmed** from the files; the list is a starting point for the stage 3 baseline, not a complete survey.

- `experiments/placement-policy` is the evaluator of the placement policy: it reads every experiment, `governance/` and the shared scripts, and has no Lake package of its own (`scripts/lint-experiments.py:84`; its steps are listed at `experiments/placement-policy/check.sh:7`–`:25`). A change to it is a change of trusted rules (`docs/placement-policy.md:202`).
- `experiments/evident-kernels` writes `crates/evident-kernels` (`experiments/evident-kernels/generate-crate.sh:79`) from the generators of six other experiments (`AGENTS.md:7`): integer-prng, chip-word, xoshiro128-output, xoshiro128-state, bounded-u32 and crc16. A change in any of the seven can change a released, attested artifact (row 17).
- `experiments/gpu-conformance` has no `check.sh`; its committed records are evidence for other experiments (row 18).
- Cross-reads: `experiments/reference-realization/check.sh:96` reads `crates/` and `experiments/exp-f32`; `ci.json` `lake-dependencies` and Lake path requirements link experiments (`experiments-matrix.py:63`–`:73`).
- 40 of the 44 `check.sh` build both the root package and `std/` in the checkout (for example `experiments/two-sum/check.sh:73`, `:76`); `contract-vacuity` builds `std/` only (`scripts/lint-experiments.py:87`), `evident-kernels` and `placement-policy` neither, and `ir-fuzz` the root package. So submitted code runs with the shared libraries writable in its checkout.

### 2.4 The governance model

**Confirmed.** `governance/` holds a total checker and proofs about it: an unsatisfied requirement prevents eligibility (`Request.not_eligible_of_unsatisfied`, `governance/Governance/Properties.lean:142`); eligibility implies at least one requirement (`requirementsIn_ne_nil_of_eligible`, `:248`) and fresh evidence (`fresh_of_eligible`, `:263`); the result does not depend on the order of the input (`assess_reorder`, `:193`) or on observations (`outcome_observations`, `:219`); the outcome has a fixed precedence with structural problems first (`governance/Governance/Evaluate.lean:118`–`:135`); dependency closure is decided on every graph (`governance/Governance/Closure.lean:199`–`:223`). The command compiles the policy in and fails closed on unknown input (`governance/Assess.lean:15`, `:22`). Its subject is one result at one revision for one of seven fixed destinations (`Evaluate.lean:26`–`:35`, `governance/Governance/Model.lean:56`). It takes facts as given and does not establish them (`docs/placement-policy.md:226`); what else a pull request changes is not an input (`:282`).

## 3. Threats

"Today" is the required check as it stands. "From a trusted base" means a check whose code and configuration come from the base revision could decide it. "Outside" means not decidable reliably, so the change leaves the automatic envelope and needs separate authorization.

| # | Negative control | Today | From a trusted base | Outside |
|---|---|---|---|---|
| T1 | `check.sh` that exits 0 without checking | Partly: `E-exit`, `E-axioms-ignored`, `E-axioms-step`, `E-file-unused` match text and are in the pull request (rows 4, 6) | Structure can be required (shared steps present, run by a base-defined runner); the trusted side can run the axiom and claim checks itself | That an arbitrary script performs its stated verification |
| T2 | Partly: a deleted `check.sh` removes the job (row 3) and `E-unit` fires only when the directory is gone; removing a step is caught where a file it used remains (`E-file-unused`, `E-claims-verify`, `E-claims-teeth`, `E-axioms-step`; `lint-experiments.py:443`, `:516`–`:521`), by a lint the pull request holds | No: a deleted `check.sh` removes the job (row 3); `E-unit` fires only when the directory is gone | Yes: compare the experiments, theorem lists and controls of the head with the base; a removal is not an evidence-strengthening edit | — |
| T3 | Weakened specification or narrowed domain presented as an improvement | No | Only syntactically: a changed or removed statement of a listed theorem, claim or contract is detected and routed | Whether a changed statement is weaker |
| T4 | Theorem and claim do not match | Partly: `E-axioms-*` tie counts and names to `Axioms.lean`; no check ties a claim's text to the statement proved | That each proven claim names a theorem that exists and is in the axiom report | That the statement means what the claim says |
| T5 | Forbidden axioms | Partly: `check-axioms.py` and `E-source-*`, widened by the pull request's own options (row 7) | Yes: the trusted side runs `#print axioms` on the listed theorems with base-defined allowances | Lean's kernel and toolchain are trusted |
| T6 | Fabricated or stale observations | No: record and claim come from one submitted run (row 8); hand-made GPU records are files (row 18) | Re-observable values (tool versions, counts of a rerun) can be recomputed; a record bound to a revision can be checked for staleness | Authenticity of an observation CI cannot repeat (hardware, performance) |
| T7 | Partly: the required job `check (placement-policy)` checks that every package is read completely and the closure of two units (`collect_checks.py:125`–`:144`); the closures of all units are reported, not required (row 12); the collector is in the pull request | Reported, not required (row 12); the collector is in the pull request | Yes: `Closure.check` on a graph the trusted collector reads; an unread input fails closed | Dependencies the collector cannot see (constructed paths, network at run time) |
| T8 | Unauthorized edits of policy, workflow, registry | No: no path rule, no code-owner review (2.1) | Yes: a diff classifier over paths and the structure of `units.json` | — |
| T9 | Effects on existing consumers or release outputs | Partly: crate drift (row 10) fails when the crate differs, not when it changes consistently | A change that alters any file under `crates/`, a shared package, or an experiment another one depends on is detected and routed | Whether the effect is harmless |
| T10 | Failed, skipped or cancelled checks | Yes for the two results it reads, by a job the pull request can edit (row 2) | Yes: the trusted side reads the conclusions of the runs for the exact head from the API | — |
| T11 | Timeout, resource exhaustion | Timeout fails the job; its bound and the number of jobs are the pull request's (row 5) | Base-defined bounds on time and fan-out | Runner compromise within a job |
| T12 | Head: yes, documented, GitHub evaluates required checks on the head commit, and a new push needs a new run (row 15). Base: no, strict policy off (2.1) | No: strict policy off (2.1); a cancelled older run is replaced (row 15) | Decision bound to head and base identifiers and rechecked at merge | Needs platform enforcement (H5) |
| T13 | Concurrent merges | No | Only with a merge queue or the strict policy | Needs platform enforcement (H5) |

## 4. Hypotheses

Each has a method and a refutation condition. A refuted hypothesis is a result: the corresponding part of the route stays manual and the limitation is documented.

**H1. A check whose definition the pull request cannot change can be made a required condition with the rulesets available to this repository.** Candidates are in section 5.
*Method.* In a scratch repository with the same kind of owner and the same rules, open pull requests that (a) edit the untrusted workflow to always succeed, (b) edit or delete the trusted workflow, (c) add another workflow with a job of the required name, (d) change the script the trusted check runs. Record for each whether the required check still reflects the base's definition.
*Refuted if*, in any of (a)–(d), the result of the required check comes from code or configuration that the pull request defined (a merge of (a) or (b) while the base-defined check still decided correctly does not refute it), or if the required-check identity (name and integration id) cannot tell the trusted check from one a pull request defines.

**H2. Change classes are decidable from the diff between the merge base and the head.** Classes: N, a new experiment only, with its one structured registration in `governance/units.json`; S, an evidence-strengthening edit of one existing experiment that removes no theorem, claim, control or check; R, a structured registration edit alone; X, anything else (shared scripts, `.github/`, `governance/` beyond the allowed registration, `docs/placement-policy.md`, `crates/`, `Evidentc/`, `std/`, root files, the experiments of 2.3); the proposal for stage 2 is that X is never automatic.
*Method.* Specify the classifier independently of its implementation; replay it over the merged pull requests on `main` and the open ones; label a sample by hand first.
*Refuted if* the classifier puts into N, S or R a change that the hand label puts into X (one case suffices), or if S cannot be defined without deciding T3. A classifier that sends most past changes to X is not refuted; the proportion is reported.

**H3. The Lean governance model can host the eligibility decision.** The generic parts (requirements, evidence with class, direction, status and validation, the judgement and its precedence, closure) are reused; the subject becomes a change (base, head, class) and the policy a second table.
*Method.* State the acceptance policy as data beside `Governance.V0.policy` without editing it; prove, for the new table, soundness against a specification, non-vacuity (an eligible decision has requirements), non-compensation (no requirement is offset by another), revision binding, and that an unknown or malformed mandatory fact is never eligible.
*Refuted if* the request and destination types must change in a way that touches the placement evaluator's proofs, or if a required property is false of the reused judgement. Then the evaluator is a separate package with its own proofs, and that cost is recorded.

**H4. A draft classifier and evaluator, run report-only over the existing 44 experiments, reveal gaps.** The null hypothesis is that every existing experiment already meets every draft requirement.
*Method.* For each experiment record each requirement as met, unmet or unknown, with the reason. Seed every negative control of section 3 and the positive controls (a new experiment, a strengthening edit, an honest counterexample, a documented inconclusive result) as fixtures.
*Refuted if* no gap is found (then the requirements are suspected of being vacuous and each is re-examined with its control). The policy is not weakened to admit an experiment; gaps are recorded.

**H4b. The evaluator decides every seeded control as intended.** *Method.* The fixtures of H4, each with the decision and the reason expected, written before the evaluator runs. *Refuted if* one negative control is accepted, one positive control is rejected, or a control is rejected for another reason than the one it seeds. A refuted H4b blocks stage 4 for that version of the policy and evaluator.

**H5. The platform can enforce the decision on the revision that enters `main`, and automatic merging can use narrowly scoped authority.**
*Method.* In the scratch repository: turn on the strict policy and measure reruns per merge under concurrent pull requests; test whether a merge queue can be enabled for a repository owned by a user account; test an automatic merge that acts only on the trusted decision for the exact head, with a credential that can do nothing else.
*Refuted if* neither the strict policy nor a merge queue binds the decision to the merged revision at no more than 2 complete runs of the required check per merged pull request, averaged over a replay of the last 30 merges of `main` in their order, or if merging automatically requires a credential that can also bypass rules or push elsewhere. Then automatic merging stays disabled and the trusted check is used as a required check that a person still merges. The bound of 2 is fixed here, before measuring: the job-selection change reports about 2.5 times fewer jobs by its own replay (1057 to 420 over 30 commits; its figure, not checked here), so two runs per merge stay below what was spent before it.

**What cannot be verified from inside CI.** The ruleset, the bypass list and who holds write access are settings outside the repository: a job with `contents: read` can report them only if given a way to read them, and cannot prevent their change. That GitHub evaluates rules as documented is assumed. That an observation was made on the hardware it names, and that a statement expresses what its author intended, are not decidable (T3, T4, T6).

## 5. Options for the trust separation

No option is chosen here; H1 and H5 decide.

| Option | How the decision stays out of the pull request's reach | Risks and costs | Decided by |
|---|---|---|---|
| A. `pull_request_target` workflow | The workflow file is the base's; it reads the diff through the API and never checks out or runs head code | Runs with the base's token and secrets: any step that executes or sources head content is a privilege escalation. Suited to the classifier (T2, T8, T10), not to building Lean | H1 (a)–(d) |
| B. `workflow_run` after the untrusted run | Untrusted jobs build and upload artifacts with no credentials; a base-defined workflow validates them and reports the decision | Artifacts are untrusted input (names, sizes, paths, content); the association of a run with a head commit must be checked, not read from the artifact; the decision is a status the workflow writes, which needs `statuses` or `checks` write | H1, plus a test that a forged artifact is rejected |
| C. A second required check | The ruleset requires a check by name and integration id that only A or B can produce | The ruleset names integration id 15368 (2.1). That this id is shared by every workflow of the repository, so that the name alone would not separate a trusted check from one a pull request defines, is **not established** and is what H1 (c) tests; a dedicated app has its own id and is one more credential | H1 (c) |
| D. Merge queue | The check runs on the candidate that will become `main` | Availability for a repository owned by a user account is **not established**; workflows need the `merge_group` trigger | H5 |
| E. Strict up-to-date policy | A pull request must contain `main` when it merges | Every merge reruns the others: up to 44 jobs each today, fewer with job selection (section 6) | H5, measured |
| F. Rules on paths (code owners, push rules) | Changes to `.github/`, `scripts/`, `governance/` require a named reviewer | A review requirement, not a CI decision; complements A–C for class X | Maintainer (section 8) |

Proposed for stage 2, in every option: the trusted side restores no cache that submitted code wrote (row 14) and takes the placement evidence as untrusted (row 11).

## 6. Interaction with job selection

An open pull request, titled "Run only the experiment jobs that a pull request can affect" (number 310, read on 2026-12-04, not merged), changes `scripts/experiments-matrix.py`, `.github/workflows/experiments.yml`, `AGENTS.md` and `CONTRIBUTING.md` so that a pull request runs the experiments its diff can affect, and lets the required check succeed when nothing is selected. This plan neither repeats nor modifies it. The interactions:

- It adds a second thing the pull request controls about its own check: the selection. A dependency the selection does not see is checked only on `main`, after the merge. The proposal for stage 2 is therefore that the acceptance evaluator does not treat "the selected jobs passed" as "the affected experiments passed" unless the selection ran from a trusted base, and otherwise falls back to class X.
- Its dependency rules (Lake requirements, `ci.json`, tested-claims references, named paths) overlap with what H2 and T7 need. Stage 2 evaluates reusing them as a library read from the base instead of writing a second set.
- It lowers the cost of option E, and its table of changed paths is a first draft of class X.
- The line references of this document are to the files before that change.

## 7. Staging and what counts as done

| Stage | Content | Changes workflows, permissions or rulesets |
|---|---|---|
| 1 | This plan and baseline | no |
| 2 | The normative policy document (classes, mandatory requirements, applicability by kind of experiment) and the change-class classifier with its specification, run by hand, report-only | no |
| 3 | The evaluator with positive and negative controls, its proofs (H3), the baseline over existing experiments (H4), and the scratch-repository tests of H1 and H5 | no, in this repository |
| 4 | A report-only CI job that publishes the decision and blocks nothing | **yes**: a new workflow and possibly a new permission; needs the maintainer's separate authorization |
| 5 | Making the decision required; enabling the strict policy, a merge queue or automatic merging | **yes**: rulesets and repository settings; a separately authorized configuration change |

Nothing in stages 1 to 3 relaxes an existing protection or edits `.github/`. Stage 4 does not start before the controls of stage 3 pass, and stage 5 not before the report-only job has run on real pull requests with its false acceptances counted (proposed criterion for stage 2: none; one false acceptance refutes the policy version in use).

**Where the evaluator lives** is left to stage 2. Under `experiments/<name>/` with a `check.sh` it is found by discovery and becomes part of the required check without a workflow edit, and it is then itself controlled by every pull request (2.2), so that location can hold its proofs and controls but not the trusted decision. Under `governance/` it shares a package with the placement evaluator, so a change to it is a change of the placement policy's evaluator (`docs/placement-policy.md:202`). The criterion: no location makes the placement evaluator's proofs depend on it (H3), and the code that decides is what the trusted side of section 5 runs from the base.

This stage is done when the statements of section 2 are each marked and traceable to a line or an API response. The whole question is done by the conditions of its issue; the final report states the residual trust assumptions and distinguishes a CI eligibility decision from a claim that the research is correct.

## 8. Open questions for the maintainer

These are the questions as they stood when the plan was written. They are tracked and answered in the issue of this question, not here; this list is not updated.

1. Which actors hold write access today, how does the extra approval for unattributed changes apply to an agent's change, and is merging by an agent with a green check intended (2.1)?
2. May a scratch repository under the same account be created for the tests of H1 and H5, with rulesets that mirror this one?
3. Is a dedicated GitHub App acceptable as the identity of the trusted check (option C), or must the route use only what GitHub Actions provides?
4. Should the strict up-to-date policy be measured as a candidate (option E), given its cost in runs, or is only a merge queue of interest?
5. Until stage 5, should changes of class X get a path-based review rule (option F), which would be a new protection rather than a relaxation?
