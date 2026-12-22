## 15. Amendment S2 (2026-12-22, before S, before any run): decisions, run ceiling, unrunnable shards, disk per file system, preflight

Status: **draft, written before S, before any run of this supplement and before the preflight
of 15.9.** It was revised after an independent review (15.15). It is to be reviewed again before
S (15.14) and listed in sections 12 and 13 with the outcome. Like Amendment S1 (section 14), it
is part of this preregistration, so its text is in S and hashed in `supplement/MANIFEST.sha256`.

**Changed by Amendment S3 (section 16, `AMENDMENT-S3.md`), approved by the maintainer on
2026-12-22 at 12:03 UTC.** It stages the preflight's disk gate by measured sizes, makes every
space-suspect shard an `error`, and sets the invocation budget `BUD` to 22,200 s for invocations
started only by a detached launcher. The texts below already carry its replacements. The run
ceiling `CEIL` and every evaluation criterion are unchanged.

**The seven questions that had to be answered before S are settled.** The draft put them to the
maintainer (15.3a, 15.3b, 15.6a, and four rules of 15.7 and 15.10). The maintainer answered all
seven on 2026-12-22. The answers are listed in 15.1a and applied in the sections they name. Each
place that applies one is marked "maintainer's decision, 2026-12-22". **The record channel is
(P2), a dedicated issue, and no test push is made**, because no ruleset is added (15.3a). Five
questions stay open and may stay as written if the reviewer agrees: the thresholds of 15.7,
15.8 and 15.9, `ENOSPC` during a shard, the comments on the pull request, a calendar limit, and
repeating the preflight after a machine move (questions 8–12 of the notes).

**Reason.**

- Section 14 left three choices to the maintainer (14.10, 14.4a, 14.11). The maintainer has made
  them (15.1).
- An independent review of section 14's estimate found two gaps before any time budget is
  widened:
  - **Disk.** The bound of 14.8 is one number for one file system. Its fixed terms alone (`G` and
    the 1 GB reserve) need about 1.6 GB with 4 KB lines, and about 2.3 GB with 8 KB lines, before
    builds, executables, control copies and results. A free space reported for one place does not
    show that the run can start.
  - **A shard that never fits.** 14.7 has no rule for a shard that cannot fit even a fresh
    invocation. Such a shard is paused for ever, and every resume ends without progress.
- The same review asked that the costs that can be known **without any result** be measured
  first, and that the first decision on the run's length be made from them. Under section 14,
  that decision would wait for the first single-path shard, about 5 h in.

**What it does not change.**

- No prediction, falsifier, control, check, must-fail column, stop rule of section 5, count,
  first cell, row, or definition of "caught" or "incomplete" in sections 0–14 changes.
- The order of section 7 and the shard list of 14.2 are kept. A cell is checked by the same code
  whether the run is split or not.
- No rule of sections 8 or 14 is loosened, with four exceptions listed for review in 15.13:
  - the resume correction of 14.8 (15.8);
  - the no-op rebuild time for a build of T longer than the window, only after a content-hash
    check (15.7). The maintainer decided it on 2026-12-22;
  - the driver's own deadline, an interruption rather than an `error` (15.7). The maintainer
    approved this change explicitly on 2026-12-22, with the limits of 15.7;
  - the invocation budget `BUD` of 22,200 s in place of 14.7's 100 min, with S1's start test,
    estimate and factor, for invocations started only by the detached launcher of 15.2 (15.7).
    The maintainer decided it on 2026-12-22, after the reduction study.

  The preflight's staged disk gate (15.10, item D3) changes S2's own gate, not a rule of
  sections 8 or 14. It is listed for review (15.14) because it can be read as loosening.
  One rule of section 14 is **tightened**: a space-suspect shard (15.8) never gets the
  exceptions of 14.4 and is always an `error`.

  Where this amendment and an earlier section differ on run discipline, the stricter applies,
  except for the decisions of 15.1.
- The registered trial's verdict (**incomplete**) and every registered row stay. Decision (R)
  applies to this supplement's run only. It does not reach back to the registered trial's
  runs 1–3: their stops stay stops, and run 3 stays supplementary.
- No file outside `supplement/` changes, beyond Amendment 4 of section 9. No result of this or of
  any other study is deleted (15.12). No existing protection or security feature is changed or
  disabled (15.4).

**Symbols.** To avoid a clash with 8.3 (`W` workers) and 14.8 (`F` the disk bound), this
amendment uses:

| Symbol | Meaning |
| --- | --- |
| `BUD` | the invocation budget (15.7): 22,200 s, in place of 14.7's 100 min |
| `UP` | the start allowance |
| `FRESH` | the fresh window |
| `CEIL` | the run ceiling |

### 15.1 The maintainer's decisions, fixed now

| Item | Decision | Section 14 options |
| --- | --- | --- |
| D1 | A run that meets the conditions of 14.9 is the **registered run of this supplement**, however many invocations it takes | 14.10: (R) chosen, (K) struck |
| D2 | The external tool `age` is **not used**. No result is sealed | 14.11: the seal is struck |
| D3 | Records go to a **protected, dedicated branch**, (P1) preferred | 14.4a: (P1) preferred. **Overridden on 2026-12-22 by answer 1 (15.1a):** no ruleset is added, so the channel is (P2), a dedicated issue (15.3a) |
| D4 | The run has a **ceiling of about 60 h**, fixed here as `CEIL` = 216,000 s of used time | new (15.6) |

These decisions are not open to the operator, and they do not change during a run.

#### 15.1a The maintainer's answers of 2026-12-22

The maintainer answered the seven open questions of the draft on 2026-12-22. The answers are
binding, and nothing below goes beyond them. Like 15.1, they are not open to the operator and do
not change during a run.

| # | Question | Maintainer's decision, 2026-12-22 | Applied in |
| --- | --- | --- | --- |
| Q1 | The record channel | A push to a record branch must start no CodeQL or other run, or the channel is a **dedicated issue** (comments), (P2). No protection change was approved, so no ruleset is added and no test push is made: the channel is **(P2)**. Answer 1 overrides D3. CodeQL and every protection stay as they are | 15.3a, 15.4, 15.9, 15.10 C |
| Q2 | A nonce | Option N: a fresh nonce in every result, so in every published `done` line's hash | 15.3b |
| Q3 | A build of T longer than the window | The no-op rebuild time may be used only after the build products' **content hashes** are confirmed equal to the preflight's record | 15.7, 15.10 B1 |
| Q4 | `B_S` | Building the registered mutants for the `B_S` estimate is approved. It is kept apart from any preview of results, and what it may observe is fixed here, before S | 15.9, 15.10 B3 |
| Q5 | Time for the repeats | Option H: the repeats' time is reserved from the start | 15.6a, 15.7 |
| Q6 | One slow shard | The strict rule stays: one measurement of a slow shard makes the remaining shards of its kind unrunnable | 15.7 |
| Q7 | The driver's deadline | Approved explicitly, as a change of S1's B3: a stop by the driver's deadline, fixed before the run, is an interruption. A failure of the checked object, a check's timeout, a mismatch and an abnormal exit are never relabelled as interruptions. Every interruption records its cause, time, progress and resume count. The limits on resuming stay. It applies to this supplement and to supplementary trials registered after 2026-12-22 only | 15.7, 15.11, 15.13 |
| R1 | Disk gate and window, after the reduction study (approved 2026-12-22, 12:03 UTC; Amendment S3) | The preflight's disk gate is staged by measured sizes, each step's own items at the planned upper values; `DM` is binding, with `B_S` at least 10 GiB; a space-suspect shard is always `error`. `BUD` = 22,200 s and `DEAD` = `BUD` + 600 s, for invocations started only by the operator through a detached launcher, tested by T6. The evaluation criteria are unchanged; the formal run is held until the environment exists; no billing, no external environment, no destructive deletion | 15.2, 15.7, 15.8, 15.9, 15.10 D, E6, T6 |

Also fixed by the maintainer on the same date: the ceiling of about 60 h (`CEIL`) stays, the run
uses the existing compute resources only, no new billing, no change to any existing protection,
and no deletion of other research (15.12).

### 15.2 14.10 resolved: (R)

- 14.10 is replaced by its option (R), unchanged in its text, and option (K) is struck.
- The registered run is the first run (14.9) whose manifest hash was posted as 14.3 says, over
  all its invocations, up to its end (15.11).
- An invocation that ends by pause, signal, crash, driver deadline (15.7) or operator stop,
  followed by further invocations under the same manifest, is not a restart. Interrupted shards
  are recomputed (14.5).
- **Section 8.1 for this supplement.** One item is replaced, "a restart is a supplementary
  run", and one is narrowed: in "Detached from the start", only "started once" is replaced.
  Both are replaced by 14.5, 14.9 and this section. "Detached from the experimenter's tool and
  terminal" and "never started as a background task of the tool" **stay**, and apply to every
  invocation and to the preflight. Every other item of 8.1 stays, in full:
  - the run begins when step 1 starts. A refusal at step 0, or a retryable refusal of 14.5, is not
    a run;
  - the first run is registered, and any later run is supplementary;
  - everything is committed and hashed before the run. The script prints `git rev-parse HEAD`,
    the manifest's SHA-256 and every file's hash, and no file is edited between S and the last
    shard (14.10);
  - the log is the script's own, now one per invocation (14.7);
  - a stop needs a recorded reason, in `RUN_DIR/stops.md`, and the `trap` writes the signal and
    the shard into the log;
  - strict counting, as registered and nothing looser.
- **The launcher**, fixed now. Every invocation is started only by `check-supp.sh --detach`,
  and the preflight only by `tools/shards.py preflight --detach`. The launcher starts the
  driver in a new session (`setsid`), with standard input, output and error away from any
  terminal (`< /dev/null > /dev/null 2>&1`), writes its PID to `RUN_DIR/run.pid` (for the
  preflight, `PREFLIGHT_DIR/run.pid`), and returns.
- **Who starts it, and from where.** The operator (the maintainer, or a person the maintainer
  names in section 12) types the launcher's command in a plain terminal of the machine, or
  starts it from a service manager unit of that machine. It is **never** started from a shell,
  command or background task of the experimenter's tool, **even with `setsid`**: whether such
  a tool stops the whole process tree or control group of its commands is not known here, and
  `setsid` does not leave a control group. It is never started under a supervisor that has a
  time limit at or before `DEAD` + 120 s, or that stops it when a terminal or login session
  ends. The launcher prints, and the ledger's `start` line records, its parent's command name
  and its control group path, redacted to their last component (15.9). Before the preflight,
  the operator records in `MEASURED.md` the process names of the experimenter's tool; a
  launcher whose chain of parent processes contains one of them is a refusal with **status 5**
  (status 3 is the held lock, status 4 a disk refusal). Item T6
  (15.10) shows the way of starting before S, on the machine that will run S, and the run's
  invocations are started the same way.
- The budget `BUD` and the driver's deadline `DEAD` (15.7) apply to every invocation.
- An invocation that is lost nevertheless is an interruption with `cause=lost` (15.7). It feeds
  only `S`, so it can delay a start but never shorten one; a shard blocked by it alone is
  labelled `signal` and reported as a stop after a result was seen.
- A run that is void (14.9) ends there. A new run is supplementary.

### 15.3 The record channel under (P1)

**Not used** unless the maintainer separately approves, before S, adding the ruleset below, and
the test push of 15.3a then starts no run. The stated channel is (P2) (15.3a). The rules of
this section, the ruleset id in the manifest (14.3) and the refusal for missing branch rules
(14.5) apply under (P1) only. The disclosures at the end of this section hold under both.

**The branch.** `run-ledger/<run id>` in the repository that carries S. Its rules, fixed now:

- **History.** It is an **orphan** branch. Its first commit has no parent, and no commit of the
  branch shares history with `main` or with the branch of S.
- **Contents.** Every commit of the branch holds exactly two files at its root, and nothing else:
  - `ledger`: a byte copy of `RUN_DIR/ledger` up to the head being published;
  - `MANIFEST-SHA256`: one line, the manifest's SHA-256 (the same in every commit).

  No shard result, no log, no manifest body, no file under `.github/`, no source or manifest file
  of any language, and no other path is ever committed to it. The driver checks the tree of each
  commit before it pushes. A tree with any other path is not pushed, and the invocation ends with
  `paused`.
- **Commits.** One commit per published head, made in `RUN_DIR/ledger-git/`, never in the run's
  checkout. The commit message is `<run id> <n> <h>`.
- **Push.** Only with an explicit refspec: `git push origin HEAD:refs/heads/run-ledger/<run id>`.
  Never `--all`, `--mirror`, `--tags` or `--force`. A failed push pauses the run (step 6 of 14.4).

**Protection**, under (P1) only. Before S, the maintainer would add **one new ruleset** targeting
`refs/heads/run-ledger/**`. It is active, has no bypass actor, and has exactly the rules
`deletion` and `non_fast_forward`.

- It adds protection. It does not change, narrow or replace either existing ruleset (the default
  branch's and the tags'). It is added only with the maintainer's separate approval, which has
  not been given. Without it there is no (P1): the channel is (P2), and no test push is made
  (15.3a).
- It must **not** contain `pull_request` or `required_status_checks`. The first would refuse
  direct pushes. The second would make each push wait for a check.
- **The check.** Before step 1 and at the start of every invocation, the driver reads the rules
  that apply to the branch name (`GET /repos/{owner}/{repo}/rules/branches/{branch}`), and checks
  that both rules apply. If they do not, or the read fails, that is a **retryable refusal**
  (14.5). No shard runs, and nothing is pushed.
- The ruleset's id and the hash of the read's response are recorded in the manifest.

**Pull request comments.** 14.4a's rule stays. The operator posts the start and the end head of
each invocation on the pull request that carries S, together with the manifest hash and the run
ID of 14.3.

**What a third party checks at the end.** The branch's commits against the ledger, and the push
times in the repository's activity record against the ledger's times. Commit dates are written
by the client, so they are not used as evidence.

**What the published ledger discloses**, before `complete`, without a seal (15.5). It discloses
no outcome member of a result, but it discloses these:

1. **Where a stop-rule path stopped.** The sequence of shard IDs shows it: after the stopping
   grid shard, the path's next grid shard is absent and the subset follows.
2. **Where a path ended.** There is no `error` event in the ledger: the `status` of a result is
   only in its file. But a path that ended on an `error` or `infeasible` result shows the same
   gap in the shard IDs. An `infeasible` line (15.11) names the shard.
3. **About where in its block a stop fell.** The `start` and `done` times of a grid shard give
   its duration. A shard that recorded a stop at cell `c` of its block is shorter than a full
   block, roughly in proportion to `c`.
4. **A test of a guessed body.** The `done` line carries the result's `sha256`, the hash of a
   canonical body. When a body is predictable (for example a `pz` block whose S3 counts and
   tallies were calibrated from run 3, section 3), anyone can serialize the guessed body and
   compare its hash with the published one. A match confirms the guess before `complete`.

Items 1–3 are disclosed in the report. Item 4 is closed by the nonce of 15.3b, which the
maintainer adopted. Under (P2) only the heads `<run id> <n> <h>` are posted, not the ledger, so
items 1, 2 and 4 are not public before the final copy (14.1). The comments' server times still
show about how long each shard took, so item 3 is disclosed under (P2) as well.

#### 15.3a CodeQL and the record channel (maintainer's decision, 2026-12-22)

**The finding.** The repository has CodeQL **default setup** configured: the dynamic workflow
`dynamic/github-code-scanning/codeql`, languages `actions`, `python` and `rust`, on a weekly
schedule. Default setup scans on push to the default branch **and to protected branches**, and on
pull requests. Whether a branch covered only by a ruleset counts as protected is not stated in
the workflow files, so it cannot be settled statically. If it does, **every record push would
start a CodeQL run**: about 330 runs for one run, none of which the study needs.

**What was found statically**, on 2026-12-22, from the workflow files of `main` and a read of the
repository's workflow runs (read only):

- No workflow file can run on a push to `run-ledger/**` (15.4): every `push` trigger is
  `branches: [main]`, and no file has `branches-ignore`, `tags`, `create`, `issues`,
  `issue_comment` or `workflow_run`.
- The recorded CodeQL runs carry the event `dynamic`, and their head branches are `main` (push
  and schedule) and pull request refs only. None ran on any other pushed branch. The only
  protected branch at that time was `main`, and no rules applied to
  `run-ledger/preflight-check`.
- So a push to an **unprotected** record branch runs nothing, and a push to one under a new
  ruleset is a case that only a test can decide.

**The channel: (P2), a dedicated issue** (maintainer's decision, 2026-12-22). The maintainer did
not approve a protection change, so no ruleset is added. A record branch without one would lack
the protection that D3 asks for, and (P0) is struck. Under (P2), answer 1 overrides D3: the
records go to a dedicated issue, not to a protected dedicated branch. No test push is made.

**Fixed now:**

- CodeQL is not disabled, paused or reconfigured, and its languages are not changed. No existing
  ruleset or protection is changed, narrowed or removed.
- No workflow file and no dynamic workflow is edited.
- There is **no exemption**. If a workflow run of any kind starts on a record branch during the
  run, the driver ends the invocation with `paused` and appends `record-ci <workflow> <run id>`.
  It cancels nothing. The maintainer is told before the next invocation.
- (P1-batch) and (P0) are struck.

**Only if a ruleset is separately approved before S**, the maintainer makes one test push before
the preflight's item C, and the channel follows the rule below. Without that approval, nothing
in this paragraph or the next applies.

1. The ruleset of 15.3 exists, and a read of
   `GET /repos/{owner}/{repo}/rules/branches/run-ledger/preflight-check` shows `deletion` and
   `non_fast_forward`, and neither `pull_request` nor `required_status_checks`. If the ruleset is
   not added, no push is made, and the channel is (P2).
2. In a new empty directory outside any checkout, one **orphan** commit is made whose tree holds
   exactly the two files of 15.3:
   - `ledger`: one line, `preflight-check test push; not a run`;
   - `MANIFEST-SHA256`: one line of 64 zeros, since no manifest exists yet.
3. It is pushed once, with an explicit refspec:
   `git push <remote> HEAD:refs/heads/run-ledger/preflight-check`. No other branch, tag or pull
   request is created.
4. After 30 min, the maintainer reads, and records with the commit's SHA-1:
   - `GET /repos/{owner}/{repo}/actions/runs?branch=run-ledger/preflight-check`;
   - `GET /repos/{owner}/{repo}/actions/runs?event=dynamic`, filtered on that head branch;
   - `GET /repos/{owner}/{repo}/commits/<sha>/check-runs`;
   - `GET /repos/{owner}/{repo}/code-scanning/analyses?ref=refs/heads/run-ledger/preflight-check`.

**The rule**, fixed now:

- No run, no check run and no analysis on that branch or commit: the channel is **(P1)**, as in
  15.3.
- Any of them: the channel is **(P2)**, a dedicated issue, below.
- Either way, the result is listed in section 12 before S, with the four reads' response hashes.
  The branch would stay, since the ruleset forbids its deletion. Nothing on it is used by a run.

**(P2), a dedicated issue**, the stated channel:

- The maintainer opens one issue for this run before step 1. It is linked from the pull request
  of S. Its number is recorded in the manifest.
- After each shard, the driver posts the head `<run id> <n> <h>` as one comment, through
  `gh api` (REST). A failed post pauses the run (step 6 of 14.4).
- **The check** at every invocation start, instead of the ruleset read of 15.3: the issue exists
  and is open, and its comments, read through the API, include every head the operator passes
  as `--posted-head`. A failed read is a retryable refusal (14.5).
- No workflow has an `issues` or `issue_comment` trigger (15.4), so the comments start no run.
  The preflight's item C rechecks this before S.
- At `complete`, the third party compares the comments, their server times and their edit
  history with the ledger. A deleted or edited comment is reported.

The channel is written into section 12 before S, and it never changes during a run. A run whose
channel differs from the one in S is void.

#### 15.3b A nonce in each result (maintainer's decision, 2026-12-22: option N)

- Each result's `body` gains a member `nonce`: 32 bytes from `os.urandom`, in hex, drawn afresh
  when the shard starts. Every result has its own, so every published `done` line hashes a body
  with its own nonce. That holds for `infeasible` results and for the repeats as well. A
  recomputed interrupted shard draws a new nonce.
- The nonce is kept only in the result file, which is never published before `complete`. A
  guessed body then cannot be tested against the published `sha256` (15.3, item 4).
- No external tool is needed.
- `complete` and the repeats compare bodies **without** `nonce`, as they already do without
  `warm` (14.6).
- Option 0 is struck.

### 15.4 No CI from the record branch

No workflow file is edited. The rules below rest on the workflow files of `main` at `fee578c`,
read on 2026-12-22. The preflight (15.10, item C) reads them again before S. Line numbers are
those of `.github/workflows/` at that commit.

**What triggers each workflow:**

| Workflow | `push` | `pull_request` | Other |
| --- | --- | --- | --- |
| `acceptance.yml` | `branches: [main]`, with paths (lines 22–23) | with paths (line 10) | — |
| `experiments.yml` | `branches: [main]`, with paths (lines 17–18) | every pull request (line 16) | `schedule` (42), `workflow_dispatch` (44) |
| `gpu-conformance.yml` | `branches: [main]`, with paths (lines 26–27) | with paths (line 8) | `workflow_dispatch` (45) |
| `commit-messages.yml` | none | every pull request, opened, synchronize, reopened, edited (lines 6–7) | — |
| `lean-upstream.yml` | none | with paths (line 13) | `schedule` (8), `workflow_dispatch` (12) |
| CodeQL (dynamic, default setup) | the default branch **and protected branches**; runs seen only on `main` | pull requests | weekly schedule |
| Dependabot Updates, Dependency Graph (dynamic) | the default branch only (dependency manifests) | — | Dependabot's schedule |

**Why a push to the record branch runs none of the five files:**

1. A `push` event runs the workflow files found in the pushed commit's own tree. The record
   branch is an orphan whose trees hold only `ledger` and `MANIFEST-SHA256`, so it has no
   workflow file.
2. Even with `main`'s files, every `push` trigger is limited to `branches: [main]`, which
   `run-ledger/<run id>` does not match. `schedule` runs only on the default branch, and
   `workflow_dispatch` runs only when started by hand.

**The dynamic workflows** do not come from the tree, so reason 1 does not apply to them:

- Dependabot and the dependency graph act only on the default branch.
- CodeQL is the open case for a protected record branch. Under the stated channel (P2) no record
  branch exists, so it does not arise. It would be settled by the test push of 15.3a only if a
  ruleset were separately approved.

**Rules, fixed now:**

- No pull request is ever opened from or to a record branch. `experiments.yml`,
  `commit-messages.yml` and CodeQL run on every pull request.
- No tag is created on a record commit. No workflow is started by hand for a record branch.
- Comments on the pull request of S, or on an issue under (P2), are not triggers: no workflow has
  an `issue_comment`, `issues` or `pull_request_review` trigger.
- **The check under (P2)**, the stated channel. At the start of every invocation, before its
  first shard; after the first comment of each invocation; and at `complete`, the driver lists
  the workflow runs with the event `issues` or `issue_comment`
  (`GET /repos/{owner}/{repo}/actions/runs?event=issue_comment`, and the same for `issues`).
  There must be none. A run found pauses the run, as 15.3a says, and `complete` prints the count.
- **The check under (P1)**, only if a ruleset is separately approved: after the first push of
  each invocation, and at `complete`, the driver lists the workflow runs of the branch
  (`GET /repos/{owner}/{repo}/actions/runs?branch=run-ledger/<run id>`), with the same effect.
- If the preflight finds any trigger changed, or a trigger that can match `run-ledger/**`, S is
  not made until this section and 15.3a are revised.

The final copy of `RUN_DIR` into `supplement/results/run-<run id>/` (14.1) is one later commit
on the branch of S. That branch's pull request runs its usual checks once for it. It is not a
record push.

### 15.5 14.11 resolved: no seal

- **Struck.** 14.11's guard is struck: there is no `age`, no public key, no ciphertext and no
  `ct_sha256`. Struck with it:
  - the `ct_sha256` member and field of 14.4 (the `done` line is `done <shard id> <sha256>`);
  - the sealed case in "Verification" (14.4) and in 14.6;
  - "the optional sealing of 14.11" in 14.13;
  - the `age` items of 14.3 and 14.5.
- **What remains**, fixed now:
  - The driver and its logs print only what 14.5 allows.
  - No tool of the run reads an outcome member of a result. The one exception is `shards.py`,
    which reads `observed`, the stop flag and `prev`, because the next shard needs them.
  - Result files are written with mode `0400`, in a directory of mode `0700`.
  - The operator records in `RUN_DIR/stops.md`, and in the report, that no result body was opened
    before `complete`.
- **Disclosure.** That outcomes were not read before completion rests on the operator's record
  only. The report says so, in these words, together with the disclosures of 15.3.

### 15.6 The run ceiling

**Clocks**, fixed now:

- A shard's time is recorded on both clocks. `CLOCK_MONOTONIC` does not advance while the machine
  is suspended; `CLOCK_BOOTTIME` does.
- **For the start decision and `est_max`**, a shard's wall time is the **larger** of its two
  measurements. A suspend therefore never makes a wall time smaller than S1's wall time.
- **For the labels** of an unrunnable shard (`need_2`, `need_1`) and for the watch on induced ends
  (15.7), the `CLOCK_MONOTONIC` time alone is used, so that a suspend cannot make a shard look
  long.
- An invocation's **elapsed time** `e` and the run's **used time** `A` are measured on
  `CLOCK_BOOTTIME`, which does advance during a suspend. A suspend therefore counts against the
  budget and the ceiling.
- The driver records both clocks in the fields of its `start`, `done`, `interrupted`, `overrun`,
  `paused` and `invocation-end` lines. The UTC time of each line is for reading only.
- Every duration is rounded **up** to whole seconds.

**Used time** `A` is the sum over the run's invocations of each one's elapsed time:

- An invocation with an `invocation-end` line counts up to that line.
- An invocation without one (killed, or the machine lost) counts up to the later of two times:
  its last ledger line, and its last heartbeat. The driver writes the heartbeat to
  `RUN_DIR/heartbeat` every 60 s, with both clocks and the UTC time. To that it adds 60 s. The
  heartbeat file is not in the ledger and is used for this sum only.
- A refused invocation counts like any other.
- Time between invocations does not count.

**The ceiling** `CEIL` = 216,000 s (60 h), fixed now and recorded in the manifest. It is tested
before each shard (15.7, test 2).

**What reaching it means:**

- The run ends with `ended-ceiling` (15.11). Every unrun shard is not run, and every row that
  rests on one is incomplete, with the reason "run ceiling".
- The order of section 7 decides which rows are cut first: the last paths of step 7 (M2c, M4c,
  M10c, M11c). The repeats of step 8 are not cut by the ceiling, because their time is
  reserved from the start (15.6a).
- This is a stop fixed before the run. It is reported as "ceiling reached", subject to 15.7's
  rule on induced ends.

#### 15.6a Time reserved for the repeats (maintainer's decision, 2026-12-22: option H)

- **The reserve.** Before every shard of steps 1–7, from the first shard of the run, test 2 of
  15.7 uses `A + need_max + RES > CEIL`, where `RES` is the sum of `need` (15.7) for each repeat
  of `8.repeat.pz` and `8.repeat.SV` that is still expected and has no final result, with the
  estimates of the `repeat` kind. A repeat that is no longer expected (its control "not met",
  14.6) leaves `RES`.
- `RES` is computed with the same `max` estimates as `need_max`, so it never falls below the
  repeats' own start test. Steps 6 and 7 are cut earlier, but the reproducibility control of
  14.6 is kept.
- Before step 8, `RES` is 0, and test 2 is as written in 15.7.
- The preflight prints `RES` at the planned estimates, and the projection of item P includes it.
- Option 0 is struck.

**The time report of 14.7** is kept, as information only. No decision is asked for at that
point. A stop by the maintainer is still possible only as a stop of section 8.1. It is recorded in
`stops.md` and by a `stopped` ledger line (15.11), and it is reported as a stop after a result was
seen (14.7, unchanged).

**Against section 14's estimate.** 14.7 estimates about 16 h (A), about 40 h (B planned) and about
57 h (B worst). That is without the cold-cache cost of each resume and without an unmeasured
build of T. The preflight projection (15.10, item P) compares `CEIL` with the measured parts
before S.

### 15.7 Before each shard: start, pause, unrunnable, or ceiling

**Constants**, recorded in the manifest:

| Name | Value |
| --- | --- |
| `BUD` | the invocation budget: 22,200 s (370 min). It replaces 14.7's 100 min, a change of S1 listed for review in 15.13. The start test, the estimate and the factor 1.5 are S1's |
| `DEAD` | the driver's deadline: `BUD` + 600 s = 22,800 s. It is the driver's own timer and rests on no external stop. The launcher of 15.2 has no stop of its own at or before `DEAD` + 120 s, as item T6 (15.10) shows |
| `UP` | the start allowance: the largest startup time measured by the preflight (15.10, item T5), times 2, rounded up to a whole minute, and at least 300 s. Written into `MEASURED.md` before S |
| `FRESH` | the fresh window: `BUD − UP` |
| `CEIL` | 216,000 s (15.6) |

**Kinds**, fixed now. Each kind has a planned estimate, used until verified shards replace it:

| Kind | Shards | Planned estimate |
| --- | --- | --- |
| each shard of steps 1–5 | one kind per shard ID | 10 min (14.7) |
| `build` | `2.build.*`, `6.build.pz`, `7.p.build` | the largest of B1 (T from nothing), B2 and B3 (15.10, item B). For `2.build.T` alone, the reuse estimate below may replace it |
| `oracle-range` | `6.oracle.range`: the oracle lines of block `b00`, cells `0 ≤ i < 19,926`, against the first 19,926 lines of `policy_oracle.py grid` | 10 min |
| `pz-grid` | `6.pz.grid.b00` … `b31`: cells `NN · 19,926 ≤ i < (NN + 1) · 19,926` | 7.4 min (14.7) |
| `path-grid` | `7.p.grid.bNN` for every path `p`, same ranges | 12 min (14.7) |
| `subset` | `*.subset`: the 1,000 subset cells | 1 min (14.7) |
| `repeat` | `8.repeat.pz` and `8.repeat.SV`: the one block chosen by 14.6, its range as above, in fresh processes | the estimate of `pz-grid` (for `pz`) or `path-grid` (for SV), plus 10 min for cold starts |

**A build of T longer than the window** (maintainer's decision, 2026-12-22). `P_T` is T's build
time from nothing (15.10, item B1). If `⌈3 · P_T / 2⌉ ≤ FRESH`, nothing below applies. Otherwise
`2.build.T`, and no other shard, may replace the `build` kind's planned estimate `P` by its own
reuse estimate, under this rule:

- The preflight records, after its build of T, the **content list** of T's `.lake/build`: every
  file's path relative to `<T>`, its size and its SHA-256, sorted by path. The list's SHA-256 is
  in `MEASURED.md`, and so in the manifest. The preflight also measures the time `H` to compute
  the list, and the time `R0` of a second `lake build` with nothing changed (15.10, item B1).
- At the decision for `2.build.T`, the driver computes the same list and compares it with the
  recorded one, byte for byte. It appends `build-reuse 2.build.T equal|differ <SHA-256 of the
  list>`. The time of this step counts in `e`.
- Only if the lists are **equal** is `P` for `2.build.T` taken as `H + R0`. `V`, `O` and `S` are
  those of the `build` kind and of the shard, as for any shard. If the lists differ, if the
  recorded list is missing, or if the step fails, `P` stays the `build` kind's, and the shard
  is unrunnable with the label `planned` (test 1), so the run ends with `ended-infeasible`.
- **Answer 6 is not weakened.** The `build` kind's planned estimate stays the largest of B1, B2
  and B3 for every other build shard, and `2.build.T`'s measured time enters the `build` kind's
  `V` like any verified build. One slow build therefore still makes the remaining build shards
  unrunnable (`one-measurement`). In particular, while B1 gives `⌈3 · P_T / 2⌉ > FRESH`, the
  `build` kind's plan makes `2.build.packages` unrunnable (`planned`) after `2.build.T`, and the
  run ends with `ended-infeasible`. The projection prints this (15.10, item P1).
- Sizes, file lists or modification times alone are never enough to use `R0`.
- The shard's result records the list's SHA-256 before and after its build. A build that
  rebuilds more than expected is still bounded by `DEAD` and the overrun rules.
- This is a change of S1 (14.7 planned a build at 30 min, and 15.10 used the time from nothing),
  listed for review in 15.13.

**Measured values.** For the next expected shard `x` of kind `k`, there are four sources:

- `P`: `k`'s planned estimate;
- `V`: the wall times of the verified shards of kind `k` (15.6: the larger of the two clocks for
  `est_max`, `CLOCK_MONOTONIC` alone for the labels);
- `O`: the elapsed times of `x`'s own **overruns** (the driver's deadline, below);
- `S`: the elapsed times of `x`'s own **other interruptions**: a signal to the invocation, or the
  loss of the machine. Each is known from its `start` line and the last heartbeat.

**Estimates.**

- `est_max = max(P, V, O, S)`. This is S1's estimate (the largest wall time of the kind),
  extended by `x`'s own interruptions. `need_max = ⌈3 · est_max / 2⌉`, in whole seconds.
- For the **label** of an unrunnable shard only, three further needs are computed in the same
  way:
  - `need_P` from `P` alone;
  - `need_2` from the second-largest value of `V ∪ O`, or from `P` if `V ∪ O` has fewer than two
    values;
  - `need_1` from `max(P, V, O)`.

  `S` never enters `need_P`, `need_2` or `need_1`.

**The decision.** Before each shard, the driver applies these tests in this order and takes the
first that holds. `e` is the current invocation's elapsed time. `A` is the used time of 15.6,
**including** the current invocation's elapsed time. `≤` includes equality.

1. **Cannot start in any invocation**, if `need_max > FRESH`, or if `x` has two overruns. The
   shard is handled as below ("An unrunnable shard").
2. **Ceiling**, if `A + need_max + RES > CEIL`, with the reserve `RES` of 15.6a (0 in step 8).
3. **Start**, if `e + need_max ≤ BUD` and, when `x` has one overrun, no shard has started in this
   invocation. This is S1's start rule (14.7), unchanged, with the overrun condition added.
4. **Pause**, otherwise.

A shard therefore starts only if 1.5 times the largest estimate fits the time left. No smaller
estimate is ever used to start a shard.

**The driver's deadline** (maintainer's decision, 2026-12-22: approved explicitly as a change of
S1's B3). If a shard is still running when `e` reaches `DEAD`:

- the driver ends it: `SIGTERM` to its process group, then `SIGKILL` after 30 s;
- it deletes the partial output **unread**;
- it appends `overrun <shard id> cause=deadline <elapsed> <progress> <resumes>`, with both clocks
  (15.6), and ends the invocation with `paused`.

This is an **interruption** caused by the driver's timer, which is fixed before the run, not a
failure of the child. It is not an `error` (14.4, B3), and the shard is recomputed.

**What is never an interruption**, fixed now. The change above covers only the driver's own
`DEAD` timer. Each of the following stays an outcome, an `error` result under 14.4 (B3), and is
never relabelled as an interruption, an overrun or a pause:

- a failure of the object being checked: a build or elaboration that fails, a harness or oracle
  that fails on a cell, `Worker.take`'s `RuntimeError`;
- the timeout of a check: any `timeout`, time limit or watchdog of a command inside the shard,
  as distinct from the driver's `DEAD`;
- a mismatch: a hash, a byte comparison, a regenerated copy or an executable hash that differs;
- an abnormal exit of a child: a non-zero exit, or a signal not sent by the driver's deadline.

A child whose exit the driver collects **before** it sends the deadline's `SIGTERM` has ended on
its own, and its end is judged by 14.4, whatever the time. Only an end that follows the
deadline's `SIGTERM` is an overrun. The 14.4 exceptions (the expected exits of 6.3, a build that
fails in step 3, and the logged OOM kill) are unchanged.

**What every interruption records.** Each `overrun`, `interrupted` and `interrupted-oom` line
carries:

- `cause`: `deadline`, `signal <name>` (from the `trap`), `oom`, or `lost` (no end line: the
  machine or the driver was lost, found at the next start);
- the time: both clocks and the UTC time of the end, or of the last heartbeat for `lost`;
- `progress`: the last progress count that 14.5 already allows in the log (cells handed to the
  comparison for a grid shard, the builder's finished jobs for a build shard, or `none`). It is
  taken from the driver's counters, never from the partial output, which is deleted unread;
- `resumes`: the number of earlier interruption lines of the same shard ID, of any cause.

**The limits on resuming stay**, as fixed in S1 and below: two overruns make a shard unrunnable;
a third OOM kill is an `error`; three stalled starts need a recorded cause; an `ENOSPC` is an
`error` (15.8). None of them is loosened.

**Scope.** This change of B3 applies to this supplement's run and to supplementary trials
registered after 2026-12-22 only. It does not reach back: no end of the registered trial's runs
1–3, and no past formal verdict, is relabelled.

Fixed now:

- **One overrun:** `x` may start again only as the **first** shard of an invocation (test 3).
  Its elapsed time enters `O`, and so `est_max`.
- **Two overruns** of the same shard: the shard cannot start (test 1), with the label
  `overruns`, wherever in its invocations the two overruns began. A shard that started late and
  overran after about 20 min is covered too. Its first retry started at the beginning of an
  invocation, so its second overrun shows that it does not fit a fresh window.

**Other interruptions** (`S`) feed only `est_max`, so they can delay a start but never shorten
one.

- If a shard cannot start **only** because of `S`, that is, `need_max > FRESH` but
  `need_1 ≤ FRESH`, the shard is given the label `signal`.
- An end with the label `signal` is reported as a **stop after a result was seen**, never as
  "unrunnable".

**A stalled start.** An invocation whose first decision is a pause has run no shard. Its startup
took longer than `UP`.

- It ends with `paused stalled <shard id> <e>`, and the ledger line carries the duration of each
  phase of its startup (15.10, item T5).
- A stalled start never makes a shard unrunnable, and never makes a row incomplete by itself.
- After **three** consecutive stalled starts for the same shard, the driver refuses (retryably) to
  start a fourth until the operator appends to `stops.md` a cause for the slow starts. The cause
  is reported.
- Stalled starts count toward `A`, so the ceiling bounds them.

**An unrunnable shard**, fixed now. Test 1 gives it one label, the first that applies:

| Label | Condition | Reported as |
| --- | --- | --- |
| `planned` | `need_P > FRESH` | unrunnable |
| `overruns` | two overruns of `x` | unrunnable, subject to "Induced ends" |
| `two-measurements` | `need_2 > FRESH` | unrunnable, subject to "Induced ends" |
| `one-measurement` | `need_1 > FRESH` | unrunnable, subject to "Induced ends", with the note "rests on one measurement" |
| `signal` | none of the above (only `S` exceeds) | a stop after a result was seen |

- The driver writes the shard a final result with `status: infeasible`, by the procedure of 14.4.
  Its `body` holds:
  - the shard ID and the manifest hash;
  - the label;
  - `need_max`, `need_P`, `need_2` and `need_1`;
  - the values that set them, by shard ID, `overrun`, `signal` or `planned`;
  - `BUD`, `UP` and `FRESH`.

  It holds no outcome. It verifies like any result, and it is never recomputed.
- The ledger gets `infeasible <shard id> <label> <need_max> <FRESH>`.
- **Its scope:**
  - in steps 1–5, every later shard depends on it, so the run ends with `ended-infeasible`;
  - in step 6 (`pz`) or step 7 (a path `p`), that path ends. Its later shards are not expected,
    as after an `error` (14.2), and the run goes on with the next path;
  - in step 8, that repeat's control is "not met" (14.6), and the other repeat still runs.
- Every row that rests on an unrun shard is **incomplete**, with the reason "unrunnable shard
  `<id>` (`<label>`)".
- `BUD`, `DEAD`, `UP` and the factor 1.5 are never changed during a run.
- **Under S1 these shards would be paused for ever.** S2 gives them an end. Against S1, 15.7
  starts a shard that S1's rule would not start in two cases only, both listed for review in
  15.13: `2.build.T` on the reuse estimate (above), and a shard with
  `6,000 s < e + need_max ≤ BUD`, because `BUD` replaces 14.7's 100 min. In both cases the
  start test is S1's own, `e + ⌈1.5 · est_max⌉ ≤ BUD`, with S1's estimate (extended by `O` and
  `S`, never lowered) and S1's factor.
- **One slow measurement** (maintainer's decision, 2026-12-22: the strict rule stays). A single
  verified shard whose time gives `need_1 > FRESH` makes every remaining shard of its kind
  unrunnable, with the label `one-measurement`. For `path-grid`, that ends each remaining path of
  step 7 at its next grid shard. No measurement is excluded from `V` for a suspend or a load; the
  rule on induced ends changes only the label. The preflight's projection shows before S how
  much room `path-grid` leaves under `FRESH` (15.10, item P1).

**Induced ends.** Load or a suspend could lengthen measured times. An operator who has seen
results could cause that on purpose, and so record a results-driven stop as "unrunnable" or
"ceiling".

- **The guard.** Each shard's `done` and `overrun` lines record:
  - the suspend time during the shard (`CLOCK_BOOTTIME` minus `CLOCK_MONOTONIC`);
  - the 1-minute load average at its start and its end;
  - the number of other processes above 10 % CPU at its end.
- **The rule.** An `infeasible` or `ended-ceiling` end is **reported as a stop after a result was
  seen** when any shard whose time it rests on shows one of these:
  - a suspend of more than 60 s;
  - a load average above `WORKERS · 2`;
  - another process above 10 % CPU.

  The same holds, whatever the load, for an end labelled `signal`.

  Only an end with none of these is reported as "unrunnable" or "ceiling reached".
- The rows are incomplete in both cases. The rule changes only the label, and it is disclosed.

**A pause** stays as in 14.7: `paused`, status 0, and a later invocation goes on with the same
shard. A pause never changes a row.

**Boundary cases**, fixed now. They use `BUD` = 370 min and, as an example, `UP` = 5 min, so
`FRESH` = 365 min, and the largest estimate that can start is 243 min 20 s. The preflight
repeats these cases with its own `UP` (15.10, item T1).

| Planned | Measured (`V`, `O`, `S`) | `need_max` | `e` | `A` | First shard of the invocation? | Decision |
| --- | --- | --- | --- | --- | --- | --- |
| 30 min | — | 45 | 324 min | small | no | start (369 ≤ 370) |
| 30 min | — | 45 | 325 min | small | no | start (370 ≤ 370) |
| 30 min | — | 45 | 326 min | small | no | pause (371 > 370; fits fresh) |
| 30 min | — | 45 | 326 min | small | yes | pause, `stalled` |
| 243 min 20 s | — | 365 | 5 min | small | yes | start (370 ≤ 370) |
| 243 min 21 s | — | 365 min 2 s | 0 | small | yes | unrunnable, `planned` (365:02 > 365) |
| 246 min 40 s | — | 370 | 0 | small | yes | unrunnable, `planned` (370 > 365; no invocation starts at 0) |
| 250 min | — | 375 | 0 | small | yes | unrunnable, `planned` |
| 12 min | `V` = {250} | 375 | 3 min | small | yes | unrunnable, `one-measurement` |
| 12 min | `V` = {250, 245} | 375 | any | small | any | unrunnable, `two-measurements` (`need_2` = 367:30 > 365) |
| 12 min | `V` = {14}, `O` = {20} (started late, overran) | 30 | 3 min | small | yes | start (first shard) |
| 12 min | `V` = {14}, `O` = {20} | 30 | 40 min | small | no | pause (one overrun: first shard only) |
| 12 min | `O` = {20, 375} | 562:30 | any | small | any | unrunnable, `overruns` |
| 12 min | `V` = {14}, `S` = {250} | 375 | any | small | any | cannot start, `signal`: a stop after a result was seen |
| 12 min | `V` = {14}, `S` = {50} | 75 | 3 min | small | yes | start (78 ≤ 370) |
| 30 min | — | 45 | 10 min | 59 h 15 min 1 s | no | ceiling |
| 30 min | — | 45 | 10 min | 59 h 15 min | no | start (= 60 h) |
| 250 min | — | 375 | 0 | 59 h 30 min | yes | unrunnable, `planned` (test 1 before test 2) |

The ceiling rows take `RES` = 0, as in step 8. Before step 8, the same rows hold with `A`
lowered by `RES` (15.6a).

### 15.8 Disk, per file system

This replaces the single bound `F` of 14.8 and the bound of section 8.3's step 0. Their terms
(`B_T`, `B_P`, `B_S`, `E`, `C`, `G`, `R`, `L`) and their meanings are kept.

**Areas and items.** Each byte that the run writes belongs to one **item**, and each item to one
**area**:

| Area | Path | Items (need) |
| --- | --- | --- |
| `T` | T's worktree | T's `.lake/build` (`B_T`) |
| `WORK` | the checkout of S | `research/assurance-policy/.lake` (`B_P`) and `supplement/.lake` (`B_S`), each **without** the grid executables' paths (`.lake/build/bin/`); each grid executable, on its own path (`E` each, at most two at once) |
| `RUN` | `RUN_DIR`, with `SCRATCH` inside | `RUN_DIR` without `scratch/` and `ledger-git/` (`R`), `scratch/` chunks (`G`), `scratch/` control copy (`C`), `ledger-git/` (`K`) |
| `TMP` | `$TMPDIR`, or `/tmp` when unset | the temporary files of `lean`, `lake`, the C compiler and `python3` (`Q`) |
| `OTHER` | any other directory that the preflight's builds were seen to write (15.10, item D2), for example a Lake cache | its measured growth |

- `K` is the size of `RUN_DIR/ledger-git/`, measured by the preflight on a local clone made the
  way the driver makes it. No push is made for this.
- `Q` is the largest use of `TMP` seen during the preflight's builds.
- `B_S` is **estimated**, not measured, as 15.10, item B3 says. The corrected mutants and SV may
  not be built before S. This changes section 8.3, which says "measured" (15.13).
- With `L` unmeasured, `L` = 8,192 bytes, which section 8.3 allows as "8 KB". Then
  `G = 4 · 2 · 19,926 · 8,192 = 1,305,870,336` bytes.

**File systems.** Two areas share a file system when `stat -c %d` gives the same device for their
paths. For each file system `f`:

- `need(f)`: the sum of the needs of all items in the areas on `f`;
- `margin(f) = max(1 GiB, ⌈0.25 · need(f)⌉)`, with 1 GiB = 1,073,741,824 bytes, computed on the
  **total** `need(f)`;
- `avail(f)`: `df -B1 --output=avail` on one of its paths, which is the space available to an
  unprivileged user, without the reserved blocks.

A size is measured as the larger of `du -sB1` and `du -sB1 --apparent-size`.

**The rule**, the same everywhere, fixed now:

- `held(i)`: the bytes that item `i` holds now. It is measured by `du` on **that item's own
  path(s)** (for example `scratch/` alone, or one executable's file), never on a whole file
  system, and capped at the item's own need.
- `remaining(f) = need(f) − Σ held(i)`, summed over the items on `f`.
- `required(f) = remaining(f) + margin(f)`.
- **Check:** `avail(f) ≥ required(f)` for every file system `f`.

**When it is checked:**

1. In the preflight, **before each step that writes**, as the staged gate `D3.<k>` of 15.10,
   item D3. Each gate applies the rule above (`held`, `remaining`, `required`, the margin on
   the total) with the need of each item taken from the gate's row of the table in 15.10,
   item D3: an item measured by an earlier step at its measured size; **every item that the
   admitted step writes at its planned upper value of 15.10, item D3**, including its writes
   under `PREFLIGHT_DIR` (`PRE`) and `Q`; `G` and `R` at their derived values; `K` at 64 MiB
   until item B5 measures it; and only the items of **later** steps at 0. So each gate asks,
   for the step it admits, for no less than the former single D3 asked for it; it asks less
   than the former D3 only for steps that come later, each of which has its own gate before it.
   A staged gate is not a forecast of the run. The forecast is item `DM`, which has no item at 0
   and no planned value other than its floors, and which is the table the run uses.
2. At the start of every invocation.
3. Before every shard, including the build shards (`2.build.*`, `6.build.pz`, `7.p.build`). At a
   build shard, the item it builds may already hold some bytes from an interrupted try. Those
   bytes are in `held`, so they are not required again.

**The correction of 14.8**, stated for review. 14.8 asked for the full `F` at every invocation.
That counted twice the bytes already written, for example T's build at every resume.

- The rule above is a **change from S1's number**: at a resume it asks for less free space than
  14.8.
- It never asks for less than the true need:
  - every item is capped at its own need, so an item that has grown beyond it lowers nothing;
  - the margin is computed on the total `need(f)`, not on what remains;
  - items are measured on their own paths, so bytes that do not belong to the run are never
    counted as held.

- **Products left by the preflight.** At the run's first invocation, T's build and the registered
  package's build may already exist from the preflight (8.2, item 1). They are counted as held,
  like any other bytes on the items' own paths. This does not go below the true need: those bytes
  are already on the disk, and what remains to be written is still required, with the full
  margin.
- **With nothing held**, every file system needs at least 14.8's `F`. With every area on one file
  system, `margin ≥ 1 GiB > 1 GB`, and `Q`, `K` and `OTHER` are added.

**Shortage.** If any file system is short:

- in the preflight, at a gate `D3.<k>` or at `DM`: the step it guards and every later step are
  not made. The preflight prints the table below and the shortfall, keeps every record made so
  far (15.9, "Its records"), and exits with status 4. A step stopped during a build by the
  guard of 15.9 ("Caps") ends the preflight in the same way. A preflight that exits with status
  4 has no passing `DM` table, so S cannot be made from it;
- in the run, it is a **retryable refusal** (14.5): no shard starts, and the driver prints the
  table.

In both cases the needed size is reported to the maintainer, per file system.

**Local file system.** `RUN_DIR` must be on a local file system, because `flock` (14.5) is not
reliable on a network file system. The type given by `stat -f -c %T` must not be `nfs`, `cifs`,
`smb2` or `fuse.*`. Otherwise it is a retryable refusal.

Item E7 (15.10) narrows this further, for every area, `PRE` and `TMP`: only `ext4` or `xfs` is
accepted, and any other type is refused.

**Printed table** (preflight and refusal). One row per file system:

- the area labels on it and the file-system type, but not the device or the mount path (15.9,
  redaction);
- `need`, `held`, `margin`, `required`, `avail`, and the shortfall `max(0, required − avail)`,
  all in bytes.

**Space during a shard**, fixed now. It replaces "Not covered" and is stricter than it.

- **Watch.** During every shard, the driver samples, every 5 s and for every file system that
  holds an area, `avail(f)` (`df -B1 --output=avail`) and `iavail(f)`
  (`df --output=iavail`). It records in the shard's `done` or interruption line the least
  `avail(f)` and the least `iavail(f)` seen, per file-system label.
- **Space-suspect shard.** A shard is *space-suspect* if any of these holds:
  1. a sample had `avail(f) < margin(f)` on any file system;
  2. a sample had `iavail(f)` below the larger of 100,000 and 1 % of the file system's inodes;
  3. after the shard, on some file system `f`, the **total** by which the items on `f` hold
     more than their needs in `DM` (each measured on its own paths, as above) is at least
     half of `margin(f)`, which shows that the accounting the margin rests on did not hold;
  4. the standard error of any of its children contains one of the **space strings**:
     `No space left on device`, `ENOSPC`, `error code: 28`, `Disk quota exceeded`, `EDQUOT`,
     and every further string that item E8 (15.10) found. Before S, the committed inputs (the
     mutants, the controls, the harness, the oracle) are searched for the space strings, and
     the result is recorded in `MEASURED.md`; a match there is a false alarm that can only
     make a shard `error` (below), and is listed.
     To search it, the driver also writes each child's standard error to
     `RUN_DIR/stderr/<shard id>/<child>`, mode 0400, as 15.5 does for results. The driver
     reads it only to search for the space strings, and records only `space-match yes|no`. No
     one reads it before `complete`, under the same rule and the same disclosure as result files
     (15.5, which replaced 14.11, S2:1158). It is kept, never deleted, and, when
     copied into `supplement/results/` at the end with the rest of `RUN_DIR` (14.1), redacted
     per 15.9 when copied. Its bytes are
     part of item `R`, whose bound gains 64 MiB for them; beyond that, condition 3 holds.
- **A space-suspect shard is always an `error` result** (14.4), whatever its end:
  - it never gets the exceptions of 14.4 (S1:162–163): neither "the expected non-zero exits of
    section 6.3" nor "a build that fails in step 3" (recorded as "not elaborated") is
    recorded with `ok`;
  - it is never an interruption, an overrun, an `interrupted-oom` retry or a pause, and it is
    never recomputed;
  - its `body` records `space-suspect` and which of 1–4 held, and its rows are incomplete
    with the reason "space".
- A shard that is not space-suspect is judged by 14.4 and 15.7 as before.
- A child that gets `ENOSPC` during a shard is an `error` result (14.4, B3), as before. The
  checks above are there so that this does not happen. The staged gate of 15.10, item D3,
  acts only in the preflight, before S: in the run, `need(f)` is always `DM`'s measured table,
  with `B_S` at least 10 GiB, and checks 2 and 3 are as written. It is listed for review
  (15.14).

A false alarm under 1–4 can only turn an outcome into `error` and its row into
"incomplete". It can never make a row caught, held, expected or "not elaborated".

### 15.9 The preflight: purpose and limits

The **preflight** is a set of measurements made **before S**, on the machine that will run S,
within section 8.2. It is not a run, and it creates nothing of a run. Its purpose:

- to measure every cost that can be known without a result;
- to give the maintainer, before S, the projection of the run against the ceiling and the window.

**It may:**

- build T and the registered package, and one grid executable (8.2, item 1);
- build the **registered** mutants M1–M14, for the `B_S` estimate only, under the limits of
  "The estimation build" below (maintainer's decision, 2026-12-22; 8.2, item 1);
- parse every new Lean file with `tools/Parse.lean` (8.2, item 2);
- elaborate the control files RC1–RC5 and `GateControl`, without running either inspection mode
  on them (8.2, item 3);
- build one scratch control copy (section 8.3's `C`), without running any inspection mode on it;
- hash the files of `research/assurance-policy/`;
- run the driver's decision, ledger and lock code on **dummy shards** (15.10, item T);
- run `lean`, `lake`, the C compiler and `python3` on dummy files of `shards.py` under
  `PREFLIGHT_DIR/work/`, writing to `/dev/full`, to record how each reports a full disk
  (15.10, item E8). No input of the trial is read; item T stays free of Lean.
- read the repository's workflow files, dynamic workflows, code-scanning setup, rulesets and
  branch rules, read-only;
- under (P2), read the dedicated issue, read-only; only if a ruleset was separately approved, read
  the result of the maintainer's test push of 15.3a.

**It must not:**

- elaborate or build M2c, M4c, M10c, M11c or SV;
- run `refs`, `libs`, `axioms` or `deps` on any copy or on T;
- run the oracle's `grid` or `subset`, `oracle_range.py`, any harness cell, `compare_supp.py`, or
  any comparison;
- create a run manifest or a run ID, write into any `RUN_DIR`, or post a comment;
- push anything, or post a comment. Under (P2) no push is made at all; a test push, if a ruleset
  were separately approved, would be the maintainer's, not the preflight's;
- change or disable any repository setting, ruleset or security feature;
- delete anything other than `PREFLIGHT_DIR/work/` and the scratch control copy it made. It never
  deletes its own records (below), T's worktree, the registered `results/`, or any other study's
  files;
- use any paid machine or paid service. The preflight and the run are made on the maintainer's
  own machine, and no continuous-integration runner is used for either.

**The estimation build** (maintainer's decision, 2026-12-22). Building the registered mutants to
estimate `B_S` is a measurement of capacity. It is not a preview of any result of this
supplement, and it is kept apart from one. Fixed now, before S:

- **What it builds.** The module `.olean` files of the registered `Mutants/M1.lean` …
  `M14.lean`, unchanged, one at a time, in a copy under `PREFLIGHT_DIR/work/`, which is deleted
  afterwards. It builds no executable of a mutant, and none of M2c, M4c, M10c, M11c, SV or the
  scratch copies.
- **Its inputs are checked first.** Before any build, the SHA-256 of each `Mutants/M<k>.lean` of
  the copy must equal the value printed in `results/mutants.txt`, and its first 16 hex digits the
  value in `results/elaboration.txt` (the fixed inputs of section 1). If any differs, nothing is
  built, and the preflight prints only which file differs.
- **What it may observe**, for each module, and nothing else:
  - the wall time and the peak resident memory of its build;
  - the bytes it adds under the copy's `.lake/build`, as the larger of `du -sB1` and
    `du -sB1 --apparent-size`;
  - whether its `.olean` was written, printed as `size-usable yes|no`. This is the registered
    elaboration fact of `results/elaboration.txt`, already public. It is not compared with
    anything and is not a row.
- **What it must not observe or keep.** The builds' standard output and standard error go to
  `/dev/null`. Lake also writes each module's messages into files under `.lake/build`; those
  files are counted in the bytes by `du` only, and are never opened or read. Nothing but sizes
  and the existence of each `.olean` is read from `.lake/build`. So no message, warning, error
  position or `sorry` report is read or kept. No
  inspection mode, `#print`, axiom report, harness, oracle or grid cell is run on any mutant. No
  result of it enters a run, a shard result, a ledger or a row.
- **Its use.** Only the sizes and times enter `B_S` and the `build` estimate (15.10, item B3). A
  module with `size-usable no` gives no size, and is printed as such.
- **Order.** This text is committed to the branch of S before the estimation build starts.

**What it prints.** Only these:

- sizes in bytes, free bytes, wall times and peak memory;
- the exit statuses of **builds and of its own tests**;
- versions, input hashes and area labels;
- the pass/fail of the driver's tests on dummy shards;
- the trigger and rule data of item C.

Every printed line is one of the forms of 15.10.

It prints **no outcome, comparison or verdict**: no cell, tally, first cell, count of a check,
elaboration status of a corrected mutant or SV, inspection output, or row. The parse and the
control elaboration (8.2, items 2 and 3) are pre-S checks that section 8.2 already allows. Their
pass/fail is printed, and every change they lead to is listed in section 12.

**Redaction**, fixed now. It applies to everything written to `MEASURED.md`, to the preflight log,
to the manifest, to the ledger and to every log of the run, because they are published:

- an absolute path is written relative to its area's root, as `<T>/…`, `<WORK>/…`, `<RUN>/…`,
  `<TMP>/…` or `<OTHER-n>/…`;
- the home directory, user names, host names, mount paths and device names are never written.
  The machine is identified only by an app-specific ID, for the machine-move rule of 14.9:
  `systemd-id128 machine-id --app-specific=a2bdec6fef9d419896e1b00aa7a761af`. That application
  ID is fixed now. The raw machine ID, or a plain hash of it, is never written;
- the manifest records the areas' roots only as these labels. The driver keeps the real paths in
  `RUN_DIR/paths.local`, which is not copied into `supplement/results/` (14.1).

**Caps**, fixed now unless the maintainer changes them before the preflight starts:

- the whole preflight: at most 8 h of wall time;
- each build: at most 4 h, under `timeout`;
- during each build, and during the writes of item T5, `avail(f)` is sampled every **5 s** for
  each file system, by the same sampler that measures `Q`. It also records the largest drop
  of `avail(f)` between two consecutive samples. When a sample is below the `margin(f)` of
  the gate `D3.<k>` that admitted the step, the step is sent `SIGTERM` to its process group
  within 5 s of that sample, then `SIGKILL` after 30 s. Whether a build ran short of space is
  judged only from these samples and its exit status, never from its messages.

A build stopped by the 4 h cap is printed as "exceeds `<cap>`". Its time is then known only to
exceed the cap, and its shard is treated as unrunnable in the projection (item P). A step
stopped by the space guard is printed as "exceeds available space", with the bytes its item
held at the stop as a lower bound `≥ <bytes>`, and the preflight ends with status 4 (15.8).

**Its records**, kept:

- `PREFLIGHT_DIR/log/preflight.log`, never deleted by the preflight or the run;
- `supplement/MEASURED.md` (section 2);
- `supplement/preflight/preflight.log`, a byte copy of the log, redacted as above.

The last two are committed in S and hashed in `MANIFEST.sha256`. `MEASURED.md` records the
SHA-256 of every driver file it tested (`check-supp.sh`, `tools/shards.py`). If any of them
differs in S, the tests of item T are repeated on the files of S before S, and the new record
replaces the old.

**Repeated preflights**, fixed now (Amendment S3). A preflight that ends with status 4 is not a
run and creates nothing of a run. It may be made again after the cause is removed; so may a
completed one, but nothing is ever taken from the better of two. Every preflight's log is kept
and committed in S (`supplement/preflight/`), and section 12 lists each one with its end. Every
measured value in `MEASURED.md` and in `DM` (sizes, times, peak memory, `Q`, `K`, `drop5`, `wmax`,
startup phases) is the **largest over every preflight that measured it**, completed or not;
every test of item T must pass in the last one; and a `fail` of T6 in any preflight is listed in
section 12 with its cause, and blocks S until a recorded change removes that cause and T6 passes
again.

### 15.10 What the preflight measures and prints

Items are printed in this order. "Print" means one line `<item> <name> <value>`.

**E. Environment**

1. Machine: CPU model and count, memory and swap totals, kernel and OS release, and the SHA-256 of
   the app-specific machine ID of 15.9.
2. Versions: `lean`, `lake` (from T's `lean-toolchain`), `python3`, the C compiler used by Lake,
   `git`, `gh`.
3. `WORKERS` and `LEAN_NUM_THREADS`, as they will be in the manifest.
4. Whether `journalctl -k` or `dmesg` can be read, which 14.4's OOM rule needs. If not, it prints
   "OOM kills will be `error`".
5. Whether `CLOCK_BOOTTIME` and `CLOCK_MONOTONIC` are available, and the suspend time since boot.
6. **Quota.** For each file system that holds an area, `PRE` or `TMP`: whether its mount
   options in `/proc/self/mounts` include `usrquota`, `grpquota`, `prjquota`, `quota`,
   `uquota`, `gquota` or `pquota`; on `ext4`, whether `tune2fs -l` of its device lists the
   feature `quota` or `project` (the `tune2fs -O quota` feature need not show in the mount
   options), and `quotaon -p` where it is installed; on `xfs`, `xfs_quota -c state` where it can
   be run. Printed as `quota yes|no|unknown` per area label, with which checks could be run. Any
   `yes` is a refusal of the preflight (status 4) and, in the run, a retryable refusal (14.5).
   An `unknown` (for example `tune2fs -l` not readable without privilege) is listed in section 12
   and disclosed in the report of every row that rests on step 3 or 6.3.
7. **File-system type.** Every area, `PRE` and `TMP` must be on `ext4` or `xfs`
   (`stat -f -c %T`). Any other type, `btrfs`, `zfs`, `tmpfs` and `overlay` included, is a
   refusal of the preflight (status 4) and, in the run, a retryable refusal (14.5). Where `/tmp`
   is `tmpfs`, `TMPDIR` is set, for the preflight and every invocation, to a directory on such a
   file system.
8. **How the tools report a full disk.** In `PREFLIGHT_DIR/work/`, each of `lean` (a dummy
   file, written by `shards.py`, that writes a line to `/dev/full` with `IO.FS.Handle`), `lake`
   (its standard output to `/dev/full`), the C compiler (a dummy C file compiled with
   `-o /dev/full`) and `python3` (a write to `/dev/full`) is run once. Their exit statuses and
   standard errors are recorded; every line that names the failure is printed, and the strings
   it contains are added to the space strings of 15.8 in `MEASURED.md`. A tool that exits 0 or
   prints none of them is printed as `silent` and disclosed under the assumption A-fast
   (Amendment S3, 16.1.5).

None of E6–E8 reads an input of the trial, so none observes a result.

**D. Disk, staged: each gate before the step it admits**

1. For each area of 15.8, and for `PREFLIGHT_DIR` under the label `PRE`: its label, its
   file-system type, which areas share a file system, and whether `RUN_DIR`'s parent is
   local. `PRE` is a label of the preflight only and is never an area of the run; its writes
   (the estimation copy of item B3, the dummy files of items T5 and T6) are counted on its file
   system at the gate of the step that makes them.
2. `avail(f)` for every local file system, before and after each step that writes. A file
   system that holds no area and grows by more than 64 MiB during a build is printed as
   `OTHER-n`, with its growth.
3. **The staged gates.** Before each step below, `tools/shards.py preflight` applies the rule
   of 15.8 (`avail(f) ≥ remaining(f) + margin(f)` on every file system, with
   `margin(f) = max(1 GiB, ⌈0.25 · need(f)⌉)` on the total `need(f)`, S2:703–704, unchanged),
   using the same code that the driver uses for 15.8's checks 2 and 3. It prints the table of
   15.8 for the gate, one line per file system, as `D3.<k> <labels> <type> need=<B> held=<B>
   margin=<B> required=<B> avail=<B> shortfall=<B> pass|short`.

   | Gate | Before | At measured size | At the planned upper value (the admitted step) | At derived or fixed value | At 0 (later steps only) |
   | --- | --- | --- | --- | --- | --- |
   | `D3.0` | B1, and the start of T6 | — | `B_T` 20 GiB; `Q` 5 GiB | `G` (S2:696–697); `R` (60 MB, 14.8, plus 64 MiB for `stderr/`, A3); `K` 64 MiB; T6's records 1 MiB (`PRE`) | `B_P`, `E`, `B_S`, `C` |
   | `D3.1` | B2 | `B_T`; `OTHER-n` so far | `B_P` 10 GiB; `E` 1 GiB; `Q` 5 GiB | as `D3.0` | `B_S`, `C` |
   | `D3.2` | B3's builds (after its hash check, which writes nothing) | `B_T`, `B_P`, `E`; `OTHER-n` so far | the estimation copy under `PRE`, 10 GiB (S2's `B_S`); `Q` 5 GiB | as `D3.0` | `B_S` of the run, `C` |
   | `D3.3` | B4 | as `D3.2`, and the run's `B_S` at `max(B3's estimate, 10 GiB)` | `C` 10 GiB; `Q` 5 GiB | as `D3.0` | — |
   | `D3.4` | B5's local clone | every item but `K`; `Q` at its measured peak | `K` 64 MiB | `G`, `R` | — |
   | gate of T5 | T5, after `DM` | every item | — | T5's writes under `PRE`: `G` (the filled `scratch/`) and the 331 dummy results (bounded by `R`) | — |

   `Q` is counted at 5 GiB for every step that builds, whatever was measured before, since
   each build writes its own temporary files. With every area on one file system, `D3.0`
   requires 28,344,682,240 B of need plus the margin of 7,086,170,560 B, that is
   35,430,852,800 B (about 33.0 GiB), against about 73 GiB under the former single gate. Each later gate requires
   what its items need and do not yet hold, plus the margin on the total. A step therefore
   starts only if its own items fit at the planned upper values; if one of them is larger
   still, the guard of 15.9 ("Caps") stops it.
4. **`DM`, the binding table** (formerly item "D4", renamed by Amendment S3), after B5 and before
   T5: the table of 15.8 with every item at its measured value, with four floors at S2's planned
   upper values: `B_S` at `max(B3's estimate, 10 GiB)`, `E` at `max(measured, 1 GiB)`, `C` at
   `max(measured, 10 GiB)` and `K` at `max(measured, 64 MiB)` (these three were measured once
   each, on one executable, one copy and a young clone); no item at 0, and no planned value other
   than these floors. Each measured value is the largest over every preflight that measured it
   (15.9, "Repeated preflights"). It is the table recorded in `MEASURED.md` and in the manifest,
   and the one that 15.8's checks 2 and 3 use in the run. If any file system is short, the
   preflight stops (15.8), prints the shortfall per file system, and exits with status 4.
5. **The margin against fast writes.** For each file system, the largest drop of `avail(f)`
   between two consecutive 5 s samples, over every step of every preflight, is printed as
   `drop5(f)`, and the largest single file written by any step (an executable, an `.olean`, a
   temporary file seen by the sampler) as `wmax`. `margin(f)` in `DM` and in the run is the
   largest of `max(1 GiB, ⌈0.25 · need(f)⌉)` (S2's rule, the floor), `4 · drop5(f)` and
   `2 · wmax` (a tightening). This bounds how far `avail` can fall between two samples of the
   run's watch, and the size of one write, relative to the margin (15.8, "Space during a shard"; Amendment S3, 16.1.5).

The values that S2 gave as "planned upper values" stay, for the step each gate admits. Items
of later steps are not counted, because each later step has its own gate. No staged gate is a
forecast: what the run needs is `DM`.

**B. Builds**

For each build: its time, its peak resident memory (from `/usr/bin/time -v`), its exit status and
its size.

1. T from nothing: wall time, peak memory and `B_T`. Then a second `lake build` with nothing
   changed, and its wall time `R0`. Then the content list of 15.7 ("A build of T longer than the
   window"): its SHA-256, its number of files, and the time `H` to compute it. The list itself
   is written to `supplement/preflight/t-build.list` (paths relative to `<T>`) and committed in
   S.
2. The registered package, `Harness.Grid` and one grid executable: wall time, peak memory, `B_P`
   and `E`.
3. `B_S` and the build time of the supplement's modules, **estimated without building the
   corrected mutants or SV**:
   - `B_S` is the measured build of RC1–RC5 and `GateControl`, plus 10 times the largest
     per-module build size among the registered mutants M1–M14;
   - the build time is the measured control build time, plus 10 times the largest per-mutant
     time.

   The registered mutants are built by the estimation build of 15.9, and only what it may
   observe is printed (maintainer's decision, 2026-12-22).
4. One scratch control copy (section 8.3's `C`): its size and its build time. No inspection is run
   on it, and it is deleted afterwards.
5. `Q`, the peak use of `TMP` over B1–B4, and `K`.

The planned estimate of the `build` kind (15.7) is the largest of B1's time from nothing, B2 and
B3. Only `2.build.T` may use `H + R0` instead, under the content-hash check of 15.7. For every
other build, a time from nothing is used even though the run may find the preflight's build
products, because nothing in the run checks that those products are unchanged.

**T. Tests of the stop rules on dummy shards** (no Lean, no oracle, no harness)

These run in `PREFLIGHT_DIR/work/` with a dummy shard list. The IDs are prefixed `pf.`, and the
work is `sleep`. Time is scaled: 1 test second stands for 1 minute. Each test prints only `pass`
or `fail`, with its expected and actual decision.

1. Every row of 15.7's boundary table, with the measured `UP` in place of the example, by the
   decision function of `shards.py` on a fake clock.
2. The same rules end to end, with real (scaled) sleeps:
   - a pause, then a fresh invocation that starts the shard;
   - a shard with `need_max > FRESH`, which becomes `infeasible` with the right label and no
     pause;
   - one overrun, after which the shard starts only as the first shard of an invocation;
   - a signal interruption that blocks a start, which gives the label `signal`;
   - two overruns of one shard (the deadline `DEAD`), which become `infeasible` (`overruns`);
   - three stalled starts, which become a retryable refusal until a cause is recorded;
   - the ceiling, with and without the reserve `RES` of 15.6a, which gives `ended-ceiling`;
   - a child that exits non-zero, a child ended by an inner `timeout`, and a hash mismatch, each
     of which gives `error`, never `overrun` or `interrupted`; and an `overrun` line that carries
     `cause`, both clocks, `progress` and `resumes` (15.7);
   - the induced-end labels of 15.7, with an injected suspend and an injected load.
3. The other rules of section 14, on dummy shards:
   - a held lock exits with status 3;
   - `kill -9` during a shard leaves an interrupted shard, which is recomputed;
   - a deleted verified result voids the run;
   - a disk shortage, from an injected `avail`, gives a retryable refusal with the table, and a
     held item is not required twice;
   - a failed push, to a local bare repository that stands in for the remote, gives `paused`;
   - a record tree with an extra path is not pushed.
4. The accounting of `A` (15.6) over a killed invocation, with its heartbeat, and over a suspend.
5. **Startup time.** The wall time from an invocation's start to its first decision, in phases, at
   the **end-of-run size**, on the real files of the pre-S tree:
   - the launcher's start: from the launcher's own start to the driver's first ledger read;
   - the manifest check;
   - `sha256sum -c MANIFEST.sha256`;
   - `git status --porcelain research/assurance-policy`;
   - the ledger chain check on a dummy ledger of **1,100 lines**: 331 results with `start` and
     `done` lines, a `posted` line for each, and the invocation lines of about 40 invocations;
   - the verification of **331 dummy results** of the largest body size of 14.8 (about 0.16 MB
     for each grid shard), to about 51 MB in all;
   - `du` of every item of 15.8 at its measured size;
   - the scratch wipe of a `scratch/` filled to `G`;
   - one read of the branch rules;
   - the publication of a ledger tail: a commit in a local clone, and a push to a local bare
     repository, plus one `git ls-remote` of the real remote for the network time. Nothing is
     pushed to the real remote.

   It is repeated five times. The largest total and each phase's largest are printed. `UP` is set
   from the total (15.7).
6. **The launcher, in real time** (not scaled).
   - **What.** One dummy invocation with one dummy shard `pf.long`, whose work is a `sleep`
     longer than `DEAD`. Its driver is the driver of the run, with a dummy manifest and a dummy
     shard list under `PREFLIGHT_DIR`.
   - **Who and when.** The operator starts it by the launcher of 15.2, in the way the run's
     invocations will be started (15.2, "Who starts it"), right after gate `D3.0` passes. It
     runs while the other items are made: it uses no CPU and writes under 1 MiB.
   - **What it must not do**, as every preflight item (S2:800–803): it creates no run manifest
     and no run ID, writes into no `RUN_DIR`, posts nothing, pushes nothing (its publication
     step has no remote, not even a local bare one), and reads no repository setting.
   - **Its records** go to `PREFLIGHT_DIR/log/t6/` (its dummy ledger, heartbeat, launcher
     record and invocation log), which is kept with the preflight's records and never deleted
     (S2:877–882). Only its `sleep` scratch is in `PREFLIGHT_DIR/work/`.
   - **When the preflight ends early.** On any exit of the preflight (status 4, a cap, an
     error or a signal), the preflight sends `SIGTERM` to T6's process group, then `SIGKILL`
     after 30 s, records `t6 stopped <reason>` in its log, and prints T6 as `not completed`.
     A preflight with T6 `not completed` cannot support S.
   - **Pass.** Judged on the budget clock alone (`CLOCK_BOOTTIME`, the clock of `e`, 15.6):
     the dummy ledger shows `overrun pf.long cause=deadline` with `e ≥ DEAD`, then `paused`
     and `invocation-end`, and the heartbeat file was written at least every 60 s of
     `CLOCK_BOOTTIME` throughout. `CLOCK_MONOTONIC` and the suspend time are printed but do not
     decide the pass, so a short suspend does not fail it; a suspend of more than 60 s is
     printed and listed in section 12, since in the run it would relabel an end (15.7).
   - **Prints** `pass`, `fail` or `not completed`, both clocks at the overrun, the suspend
     time, the largest gap between heartbeats, and the launcher's parent and group (redacted).
     It takes about 6 h 20 min, within the preflight's 8 h cap. A `fail` means that an
     invocation cannot be held for `BUD` on this machine: S is not made until a change
     recorded in section 12 removes the cause and T6 passes again.

The OOM path of 14.4 is not tested, because it needs a kernel OOM kill. It is printed as
"not tested".

**C. Record channel and CI** (read only)

1. The triggers of every workflow file on `main`, as in the table of 15.4, and whether any `push`
   trigger can match `run-ledger/**`.
2. The dynamic workflows (`GET /repos/{owner}/{repo}/actions/workflows`) and the code-scanning
   default setup (`GET /repos/{owner}/{repo}/code-scanning/default-setup`): its state, languages
   and schedule.
3. The rulesets, read only: the two existing ones, unchanged, and no rule applying to
   `run-ledger/**`, which confirms (P2). If a ruleset were separately approved: its rules on
   `run-ledger/preflight-check` and its id.
4. The channel, **(P2)**: the dedicated issue exists and is open, and the run machine's
   credentials can read it and may comment (a read of the issue and of the permission; nothing
   is posted). No test push is made. Only if a ruleset was separately approved: the test push's
   commit SHA-1 and its runs, check runs and analyses, read again, and `git push --dry-run` of a
   dummy ref under `run-ledger/`.
5. The workflow runs with the event `issues` or `issue_comment` so far, which must be none.

**P. Projection, without results**

1. For each kind of 15.7: its planned estimate, `need`, and whether `need ≤ FRESH`. Each kind with
   `need > FRESH` is printed as "unrunnable in advance". For `2.build.T`, both `P_T` and `H + R0`
   are printed, which one 15.7 would use, and whether the `build` kind's plan would then make
   `2.build.packages` unrunnable. For `path-grid`, under the strict rule of 15.7
   (maintainer's decision, 2026-12-22), three cases are printed against `FRESH`, each as an
   assumption, not a measurement:
   - the planned 12 min, so a need of 18 min;
   - 14.7's step 10 rate of about 36 ms per compared cell, so about 12 min per block;
   - the planned estimate plus a cold-cache allowance of 10 min for the first block of an
     invocation, which is unmeasured.
   The reserve `RES` of 15.6a at the planned estimates is printed too.
2. The run's projected used time `A`, for 14.7's cases A, B planned and B worst, with:
   - the measured build times in place of 14.7's 30 min;
   - `UP` per invocation;
   - the reserve `RES` of 15.6a;
   - the number of invocations each case needs.
3. Each case against `CEIL`. If a case is above it, the preflight prints the shard at which the
   ceiling would end the run under that case, and the rows that would be cut.
4. What stays unmeasured, printed as "not measured":
   - the per-cell harness time;
   - the cold-cache cost of a resume;
   - the cause of the step 9/step 10 gap of 14.7;
   - the harness line length `L`;
   - the build of the corrected mutants and SV.

**After the preflight.** The maintainer reads items E, D, B, T, C and P, which contain no result.
Before S, the maintainer either:

- confirms the run as written, with the measured values in `MEASURED.md`; or
- changes this amendment before S, for example over a kind that is unrunnable in advance, a
  projection above the ceiling, or a workflow run in C4. Such a change is listed in section 12, with
  the item that led to it.

After S, none of the constants of 15.6–15.8 changes.

### 15.11 Ledger events, end states and totals

**Ledger events** added to the list of 14.4:

- `infeasible`;
- `overrun`, with the fields of 15.7 ("What every interruption records"). The lines
  `interrupted` and `interrupted-oom` of 14.4 and 14.5 gain the same fields: `cause`, both clocks
  and the UTC time, `progress` and `resumes`;
- `build-reuse` (15.7, a build of T longer than the window);
- `ceiling-reached`;
- `paused stalled` (a `paused` line with the field `stalled` and the startup phases);
- `record-ci` (a workflow run found on the record branch, or under (P2) one with an `issues` or
  `issue_comment` event, 15.3a). There is no exempt run;
- `stopped <UTC time of the stops.md entry> <SHA-256 of that entry>`, appended by
  `shards.py stop` after the operator has written `stops.md`. An operator stop without this line
  is still a stop (8.1), and `complete` reports the line as missing.

**A run ends in exactly one of these states**, printed by `shards.py complete`:

| State | When |
| --- | --- |
| `complete` | every expected shard has a verified result with status `ok` or `error`, and **no** shard is `infeasible` |
| `finished-with-unrunnable` | every expected shard has a verified result, and at least one is `infeasible` (a path of steps 6–7, or a repeat) |
| `ended-infeasible` | a shard of steps 1–5 is unrunnable (15.7) |
| `ended-ceiling` | the ceiling is reached (15.6) |
| `stopped` | the operator stops the run under section 8.1 |
| `void` | a condition of 14.5 or 14.9 |

`ended-infeasible` and `ended-ceiling` carry the label of 15.7's rule on induced ends.

**Totals**, fixed now:

- An `infeasible` result contributes **nothing** to any total:
  - no cell, no count, no failing count;
  - no first cell, no S3 count, no stop.

  Its cells are "not checked", never zero failures and never a pass. The same holds for every
  shard that is not run.
- A row that rests on an `infeasible` or unrun shard is **incomplete**, in every end state. A
  row's "held", "caught" or "not caught" is computed only when every shard it rests on is `ok`.
- `complete` prints, for each row, the shards it rests on that are `infeasible` or not run, with
  their reason.

**At the end**, `complete` checks the run as 14.6 says, with these changes:

- The expected set is cut at the end point. A shard after it is listed as "not run (ceiling)",
  "not run (infeasible `<id>`)" or "not run (stopped)", and is not counted as missing.
- A shard of a path ended by an unrunnable shard is listed as "not run (infeasible `<id>`)".

Every other check of 14.6 is unchanged. `complete` is run in every end state except `void`, so
that the verified shards are still checked and reported.

### 15.12 What stays, and what is never deleted

- The registered trial's verdict (**incomplete**), its rows, its stops (runs 1 and 2) and run 3's
  status (supplementary) stay. Nothing in sections 14 or 15 re-reads them.
- No rule of sections 0–14 is loosened, except the four listed in 15.13 for review. 15.7 starts
  a shard only when S1's rule would start it, with two exceptions: `2.build.T` on the reuse
  estimate `H + R0`, after the content-hash check (15.7); and a shard with
  `6,000 s < e + need_max ≤ BUD`, because `BUD` = 22,200 s replaces 14.7's 100 min, with S1's
  own start test, estimate and factor (15.7). It ends shards that S1 would pause for ever.
  15.8 asks for less free space at a resume than 14.8 did, which is the listed correction. It
  never asks for less than the true need. The preflight's disk gate is staged (15.10, item
  D3); in the run, 15.8's checks use `DM`'s measured table, with `B_S` at least 10 GiB. A
  space-suspect shard is always an `error` (15.8), which tightens 14.4.
- The run and the preflight delete only:
  - `SCRATCH`;
  - `PREFLIGHT_DIR/work/`;
  - the scratch control copies;
  - the grid executables after their path (14.8).

  They never delete the preflight's records, the registered `results/`, a record branch, a
  `RUN_DIR`, a void run's verified shards, or any file of another study.
- No existing protection or security feature is changed or disabled, CodeQL included. **No
  ruleset is added**: one would be added only with the maintainer's separate approval, which has
  not been given (15.3). The channel is therefore (P2), and no record branch and no test-push
  branch is created.
- The run ceiling of about 60 h stays. Only the existing compute resources are used, and no new
  billing is incurred (maintainer's decision, 2026-12-22).
- No workflow file is edited. No paid machine or paid service is used (15.9).

### 15.13 Changes to sections 8, 11, 12 and 14

| Section | Change |
| --- | --- |
| 8.1 | one item replaced ("a restart is a supplementary run") and one narrowed (only "started once" of "Detached from the start") for this supplement, by 15.2. "Detached" and "never as a background task" stay, for every invocation and the preflight, through the launcher of 15.2. Every other item listed there stays |
| 8.2 | item 1 also covers the estimation build of the registered mutants M1–M14, limited by 15.9 (maintainer's decision, 2026-12-22) |
| 8.3 | the bound of step 0 is replaced by 15.8. **`B_S` changes from "measured" to estimated** (15.10, item B3), because the corrected mutants and SV may not be built before S. Before S, the preflight's gate before each step counts the measured items at their measured sizes and the step's own items at the planned upper values (15.10, item D3); the binding table is `DM` (S2's item "D4", renamed), with measured values only and `B_S` at least 10 GiB. `MEASURED.md` also records the preflight items of 15.10 |
| 11 | the cost table is superseded by 14.7, 15.6 and the preflight projection (15.10, item P) |
| 12 | lists the maintainer's decisions of 15.1a, the channel (P2) and its issue, the preflight's record (no outcome) and any change it leads to |
| 14.3 | the manifest also records: `BUD`, `DEAD`, `UP`, `FRESH`, `CEIL` and the factor 1.5; the kinds of 15.7 with their planned estimates; the disk table of 15.8; the record channel and, under (P2), the issue's number; under (P1) only, the ruleset id and the hash of the rules read; the clocks of 15.6; the launcher of 15.2 and the result of item T6 (15.10); `drop5(f)` and the margin per file system (15.10, D5); the result of the search for the space strings (15.8). Paths are redacted (15.9). The `age` items are struck |
| 14.4 | `ct_sha256` struck. `status` may be `ok`, `error` or `infeasible`. `nonce` added (15.3b, option N adopted). Step 6 publishes by the channel of 15.3a. The interruption lines carry cause, time, progress and resumes (15.7). **Tightened (2026-12-22):** a space-suspect shard (15.8) is always `error`; the exceptions of 14.4 (the expected exits of 6.3, a build that fails in step 3) and the OOM retry never apply to it. Each child's standard error is also kept in `RUN_DIR/stderr/`, mode 0400, searched only for the space strings |
| 14.4a | (P2), a dedicated issue (15.3a); answer 1 overrides D3. (P1), made precise by 15.3, only if a ruleset is separately approved and its test push starts no run |
| 14.5 | the retryable refusals also include: under (P1) only, the branch rules missing (15.3); a disk shortage per file system (15.8), `RUN_DIR` not on a local file system; under (P2), a failed read of the issue or a workflow run found by 15.4's check (15.3a); and three stalled starts without a recorded cause (15.7); an area, `PRE` or `TMP` on a file system with a quota (15.10, E6) or of a type other than `ext4` or `xfs` (E7); a launcher started from the experimenter's tool, which exits with status 5 (15.2) |
| 14.6 | the sealed check is struck. The end states, totals and cut expected set of 15.11 are added. Bodies are compared without `nonce` |
| 14.7 | the start rule becomes 15.7. The time report carries no decision (15.6). The kinds and their planned estimates are those of 15.7. **Change, decided by the maintainer on 2026-12-22:** `2.build.T` may use the no-op rebuild time only after the content-hash check of 15.7. Listed for review. **Change, decided by the maintainer on 2026-12-22 after the reduction study:** the budget of 100 min becomes `BUD` = 22,200 s, for invocations started only by the launcher of 15.2; the start test `e + ⌈1.5 · est_max⌉ ≤ BUD`, the estimate and the factor are S1's. Listed for review. The repeats' time is reserved (15.6a) |
| 14.8 | the single bound is replaced by 15.8. **Correction, a change from S1's number:** at a resume, the bytes the run's own items already hold are not required again. It never goes below the true need (15.8) |
| 14.10 | (R) chosen, (K) struck (15.2) |
| 14.11 | struck, and replaced by 15.5 |
| 14.13 | `shards.py`: "the optional sealing of 14.11" is struck. It gains `preflight` (15.10, items T and P) and `stop` (15.11). `supplement/preflight/preflight.log`, `supplement/preflight/t-build.list` (15.10, item B1) and `supplement/PRE-RUN.md` (the registration text and the pre-run checklist) are added to section 2. `supplement/AMENDMENT-S3.md` (Amendment S3, section 16) is added too |
| 14.1 | the copy of `RUN_DIR` into `supplement/results/run-<run id>/` excludes `scratch/` (as before), `paths.local` (15.9) and `ledger-git/` (15.3) |
| 14.4, B3 | **New interruption, approved explicitly by the maintainer on 2026-12-22:** the driver's deadline (15.7) ends a shard as an interruption, not as an `error`. A failure of the checked object, a check's timeout, a mismatch and an abnormal exit stay `error`. It applies to this supplement and to supplementary trials registered after that date only. Listed for review |

### 15.14 Review before S

This amendment is reviewed independently again before S, together with section 14. The review
checks at least:

- that no rule of sections 0–14 is loosened, other than the 14.8 correction, the driver's
  deadline, the reuse estimate of `2.build.T` and the budget `BUD`, and that the four are
  acceptable and limited as written;
- that 15.7 starts nothing that S1's rule would not start, apart from the two cases of 15.12,
  and checks the decision order, the labels, the deadline, the stalled-start rule, the scope of
  an unrunnable shard and every row of the boundary table;
- that the staged disk gate (15.10, item D3) admits no step that 15.9 forbids, leaves `DM` and
  15.8's run checks unchanged, counts the admitted step's items at the planned upper values,
  and sends a step `SIGTERM` within 5 s of a sample below the margin;
- that a space-suspect shard (15.8) is always an `error`, that no failure caused by lack of
  space can be recorded as caught, expected or "not elaborated" (except under the disclosed
  assumption A-fast of Amendment S3, 16.1.5), and that `B_S` counts as at least 10 GiB;
- that the launcher (15.2) and item T6 show, on the machine of S, that an invocation can run
  for `BUD` without an external stop;
- the rule on induced ends and its thresholds (15.7);
- that the channel (P2) starts no unneeded workflow, that no protection is changed, and that the
  conditional (P1) path applies only after a separate approval;
- that the preflight's allowed and forbidden lists (15.9) stay within section 8.2, in particular
  item B3, and that the estimation build observes only what 15.9 allows;
- that the deadline's limits (15.7, "What is never an interruption") leave no path by which an
  outcome could be recorded as an interruption;
- the disclosures of 15.3 and 15.5, and the choice of 15.3b;
- the redaction rule (15.9).

The outcome of the review is listed in section 13.

### 15.15 Changes after review

An independent review of the first draft of this amendment asked for the following.

- **Critical 1, CodeQL.** The repository's CodeQL default setup scans protected branches, so the
  ruleset of 15.3 would likely start a scan on every record push. Item C now reads the dynamic
  workflows and the default setup. CodeQL is never disabled (15.3a, 15.4, 15.12). The record
  channel is returned to the maintainer with options and a recommendation (15.3a).
- **Critical 2, unrunnable from one slow shard.** In the first revision:
  - a second measurement and a "start fresh" test were added. The re-review removed both, because
    they loosened S1's start rule (below);
  - times are on `CLOCK_MONOTONIC`, and the budget is on `CLOCK_BOOTTIME`;
  - stalled starts no longer make a shard unrunnable, and three in a row need a recorded cause;
  - induced ends are labelled as stops after a result was seen (15.7).
- **Important 3, 4.** One disk rule now applies everywhere, build shards included, with items
  measured on their own paths and capped at their needs. The 14.8 correction is stated as a change
  from S1's number that never goes below the true need (15.8).
- **Important 5.** The startup measurement uses the end-of-run sizes: 1,100 ledger lines,
  331 results, `du` of every item, `git status`, and a tail publication (15.10, item T5).
- **Important 6.** Interruption times feed the shard's estimates. The driver's deadline `DEAD`
  ends a shard before the tool's two-hour stop, and two overruns make it unrunnable (15.7).
- **Important 7.** `6.oracle.range` and `8.repeat.*` have kinds, ranges and planned estimates
  (15.7).
- **Important 8.** 15.3 now discloses the durations of stopped shards and the test of a guessed
  body against the `done` hash, and no longer refers to an `error` event. A nonce is offered
  (15.3b).
- **Important 9.** The change of `B_S` to an estimate is listed (15.13). The preflight's log is
  kept and committed (15.9).
- **Important 10.** `complete` requires that no shard be `infeasible`. `finished-with-unrunnable`
  is added, and an `infeasible` shard counts as nothing in any total (15.11).
- **Low.**
  - The symbols are now `BUD`, `UP` and `FRESH`.
  - Durations are rounded up to whole seconds.
  - 15.2 lists every item of 8.1 that stays.
  - A `stopped` event is added.
  - A redaction rule covers paths, user and host names (15.9).

A re-review of the revised draft found no critical issue, and asked for the following.

- **Important 1.** The "start fresh" test and the start on a smaller estimate are removed.
  - S1's start rule is restored: start only if `e + ⌈1.5 · est_max⌉ ≤ BUD`.
  - A shard that can never meet it is unrunnable.
  - The second-largest measurement now sets only the label (`two-measurements` or
    `one-measurement`), not the decision.
  - 15.12 now states the 15.8 correction instead of "never less".
- **Important 2.** Two overruns of the same shard make it unrunnable, explicitly. After one
  overrun, a shard may start only as the first shard of an invocation (15.7).
- **Important 3.** Signal interruptions feed only `est_max`. A shard blocked only by them is
  labelled `signal`, and is reported as a stop after a result was seen (15.7).
- **Important 4.** The options table of 15.3a states, for each option, whether CodeQL runs are
  exempt from the pause, and the exemption is matched exactly (15.3a).
- **Low.**
  - The preflight's build products count as held.
  - Executable paths are excluded from `B_P` and `B_S`.
  - The machine is identified by an app-specific ID.
  - The 14.1 copy's exclusions are listed.
  - In 15.11, a row's result is computed only from its shards.
  - `A` includes the current invocation.
  - The repeat reservation is a «PENDING» choice in 15.6a.

**The maintainer's answers (2026-12-22).** The seven open questions were answered (15.1a). The
option tables of 15.3a, 15.3b and 15.6a were replaced by the decisions. (P1-batch), (P0), the
CodeQL exemption, option 0 of the nonce and option 0 of the reserve were struck. The preflight no
longer pushes. After an independent review of these edits, no ruleset is added and the channel
is (P2) with no test push; (P1) and the test push remain only as a path that needs a separate
approval. The `build` kind keeps its planned estimate and its measured times, `2.build.T`
included (answer 6), and only answer 3's reuse estimate is T's own. The estimation build checks
the mutants' hashes first. 15.7 gained the limits of the deadline,
the interruption fields, the strict one-measurement rule stated as kept, and the content-hash
reuse for `2.build.T`. 15.9 gained the estimation build.

**After the reduction study (2026-12-22).** The maintainer decided to stage the preflight's
disk gate by measured sizes and to lengthen the invocation window outside the tool's two-hour
stop. The planned upper values of D3 were struck; D3 became the staged gates `D3.0`–`D3.4`,
each counting the step it admits at the planned values, and the measured table (renamed `DM`)
became an explicit refusal with `B_S` at least 10 GiB. The space guard samples every 5 s, and a
space-suspect shard is always an `error`. `BUD` became 22,200 s and
`DEAD` `BUD` + 600 s, every invocation and the preflight are started by a detached launcher,
and item T6 tests it. The boundary table was scaled. The exception lists of 15.12, 15.13 and
15.14 gained the budget. The earlier mentions of the tool's two-hour stop in this section
describe the drafts they reviewed and are kept as written.
