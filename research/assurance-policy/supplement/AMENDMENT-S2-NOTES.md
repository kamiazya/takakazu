# Notes on Amendment S2

Sources, all read on 2026-12-22:

- the branch of the supplement at `1759daf`: `supplement/PREREGISTRATION.md` (sections 8.1–8.3),
  `supplement/AMENDMENT-S1.md` and `supplement/RESUME-NOTES.md`;
- the workflow files of `main`;
- the repository's rulesets, dynamic workflows and code-scanning default setup.

`STAGING.md` is a design note on staging mandatory conditions. It has nothing to do with running
the trial, and S2 does not use it.

This version applies an independent review of the first S2 draft and a re-review of the revised
draft (15.15). The re-review found no critical issue. It also carries Amendment S3
(`AMENDMENT-S3.md`, approved by the maintainer on 2026-12-22 at 12:03 UTC): rows 27, 27a and 28
below, and the review items it adds.

The pre-run checklist and the registration text are in `PRE-RUN.md`.

## Changes against S1, with reasons

| # | Change | Section | Reason |
| --- | --- | --- | --- |
| 1 | (R) chosen, (K) struck, for this supplement only. Every item of 8.1 that stays is listed | 15.2 | Maintainer's decision. Under (K) the registered part would be only the run up to its first interruption |
| 2 | (P1) preferred and made precise: an orphan branch, a two-file tree, an explicit refspec, a new ruleset checked before every invocation. The final channel is left to 15.3a | 15.3, 15.3a | Maintainer's decision. The review found that CodeQL default setup scans protected branches, so (P1) may cost about 330 CI runs |
| 3 | No CodeQL change of any kind. A workflow run on a record branch pauses the run, and nothing is cancelled. Under (P1) and (P1-batch) only, CodeQL runs on the run's own record branch are exempt, matched by name, path, event `dynamic` and branch | 15.3a, 15.4 | Disabling or narrowing CodeQL would weaken a protection. Without the exemption, (P1) would pause at its first push |
| 4 | `age` seal struck, with `ct_sha256` and every sealed case. The disclosure of operator discipline, and result files at mode 0400 | 15.5 | Maintainer's decision (no external tool) |
| 5 | Disclosures of the public ledger: stop position from the shard IDs, path ends, stop timing from durations, and the test of a guessed body against the `done` hash. Optional nonce (15.3b) | 15.3, 15.3b | Review. Without a seal these leak before `complete` |
| 6 | Ceiling `CEIL` = 216,000 s of used time, on `CLOCK_BOOTTIME`, with a heartbeat for killed invocations. `ended-ceiling` | 15.6 | Maintainer's decision. A ceiling needs an end rule |
| 7 | The 14.7 time report carries no decision | 15.6 | The review found it too late for the first cost decision. The preflight takes that decision before S |
| 8 | Decision order: cannot start (`need_max > FRESH`, or two overruns), then ceiling, then start, then pause. S1's start rule (`e + ⌈1.5 · est_max⌉ ≤ BUD`) is kept exactly. Fresh window `FRESH = BUD − UP` | 15.7 | Without it, a shard with `1.5 · est > BUD` is paused for ever. The re-review removed a "start fresh" test that loosened S1 |
| 9 | Labels of an unrunnable shard (`planned`, `overruns`, `two-measurements`, `one-measurement`, `signal`). Wall times on `CLOCK_MONOTONIC`. Load, suspend and other processes are recorded. Induced-looking ends, and every `signal` end, are reported as stops after a result was seen | 15.7 | Review: a slow or induced shard must not disguise a results-driven stop |
| 10 | Stalled starts never make a shard unrunnable. Three in a row need a recorded cause | 15.7 | Review: the earlier "two stalled starts" rule could end paths with no recorded cause |
| 11 | The driver's deadline `DEAD` (`BUD` + 600 s, 15.7) ends a shard as an interruption. After one overrun, the shard starts only as the first shard of an invocation. Two overruns make it unrunnable. Signal interruptions feed only `est_max`, never a label other than `signal` | 15.7 | Review: the tool's 2-hour stop could cut the same shard again and again, and an operator could inflate estimates by killing late |
| 12 | Kinds, ranges and planned estimates for `6.oracle.range` and `8.repeat.*` | 15.7 | Review: they had none |
| 13 | Disk per file system: items within areas (executable paths separate from `B_P` and `B_S`), a margin of the larger of 1 GiB and 25 % on the total, and one rule everywhere (`remaining + margin`), build shards included. The preflight's products count as held | 15.8 | Review: one number for one place is not enough, and the first draft's rule 1 reintroduced the double count at build shards |
| 14 | Correction of 14.8, stated as a change from S1's number that never goes below the true need | 15.8, 15.13 | 14.8 counted the bytes already written twice at every resume |
| 15 | Preflight with allowed and forbidden lists, caps, redaction, and the items E, D, B, T, C, P. T5 uses end-of-run sizes | 15.9, 15.10 | Review: measure what can be known without results, before S |
| 16 | `B_S` changes from "measured" to estimated. The preflight's log is kept and committed | 15.9, 15.13 | Review: the change was not listed, and the log would have been deleted |
| 17 | End states: `complete` only with no `infeasible` shard; `finished-with-unrunnable` added. An `infeasible` shard counts as nothing in any total. A `stopped` event | 15.11 | Review: a run could have been `complete` with unrun cells |
| 18 | Redaction: area labels instead of paths, no user, host, mount or device names, and an app-specific machine ID. The 14.1 copy excludes `paths.local` and `ledger-git/` | 15.9, 15.13 | Review, and public-repository hygiene |
| 19 | Time reserved for the repeats is a «PENDING» choice in the amendment itself | 15.6a | Re-review |
| 20 | Record channel (P2), a dedicated issue, with no ruleset and no test push; (P1) only after a separate approval. (P1-batch), (P0) and the CodeQL exemption struck. Nothing is pushed | 15.3a, 15.4, 15.9, 15.10 C | Maintainer's decision, 2026-12-22 (Q1) |
| 21 | Nonce in every result | 15.3b | Maintainer's decision, 2026-12-22 (Q2) |
| 22 | For `2.build.T` only, the no-op rebuild time after a content-hash match; the `build` kind unchanged | 15.7, 15.10 B1 | Maintainer's decision, 2026-12-22 (Q3) |
| 23 | Estimation build of the registered mutants, hashes checked first, with what it may observe | 15.9, 15.10 B3 | Maintainer's decision, 2026-12-22 (Q4) |
| 24 | Reserve `RES` for the repeats from the first shard | 15.6a, 15.7 | Maintainer's decision, 2026-12-22 (Q5) |
| 25 | Strict one-measurement rule kept; three `path-grid` cases printed | 15.7, 15.10 P1 | Maintainer's decision, 2026-12-22 (Q6) |
| 26 | Deadline as an interruption approved, with what never is one, the interruption fields and the scope | 15.7, 15.11, 15.13 | Maintainer's decision, 2026-12-22 (Q7) |
| 27 | The preflight's disk gate D3 is staged: before each step, the rule of 15.8 with earlier items at measured sizes and the step's own items at the planned upper values; `DM` (renamed from D4), with measured values only and `B_S` ≥ 10 GiB, is binding. The space guard samples every 5 s | 15.8, 15.9, 15.10 D | Maintainer's decision, 2026-12-22, after the reduction study: D3 needed about 73 GiB before any build, against an estimated true need of a fraction of that |
| 27a | Space-suspect shards (watch every 5 s, `iavail` floor, overgrowth, space strings) are always `error`; no 14.4 exception; quota refused | 15.8, 15.10 E6 | Review of the S3 draft: S2 could record a space-caused failure in step 3 or 6.3 as a registered outcome |
| 28 | `BUD` = 22,200 s and `DEAD` = `BUD` + 600 s, for invocations started only by a detached launcher; item T6 tests it in real time | 15.2, 15.7, 15.10 T | Maintainer's decision, 2026-12-22, after the reduction study: outside the tool's two-hour stop, fewer invocations, and a build of T up to the preflight's cap is not unrunnable by plan |

## Questions for the maintainer

### Answered on 2026-12-22 (questions 1–7)

The maintainer answered questions 1–7 on 2026-12-22. The answers are binding. They are listed in
15.1a of the amendment and applied where it says, each marked "maintainer's decision,
2026-12-22".

1. **Record channel: (P2), a dedicated issue.** Statically, no workflow file of `main` (at `fee578c`)
   can run on a push to `run-ledger/**`: every `push` trigger is `branches: [main]`
   (`acceptance.yml:22–23`, `experiments.yml:17–18`, `gpu-conformance.yml:26–27`), and
   `commit-messages.yml` and `lean-upstream.yml` have no `push` trigger. No file uses
   `branches-ignore`. The recorded CodeQL runs (event `dynamic`) are on `main` and on pull request
   refs only. The open case is CodeQL default setup on a branch protected only by the new
   ruleset. No protection change was approved, so no ruleset is added and no test push is made:
   the channel is **(P2), a dedicated issue**, and answer 1 overrides D3. A test push would
   decide between (P1) and (P2) only if a ruleset were separately approved. CodeQL and every
   protection stay as they are (15.3a).
2. **Nonce.** Option N, a fresh nonce in every result (15.3b).
3. **Build of T longer than the window.** The no-op rebuild time is used only after the content
   list (path, size, SHA-256 of every file of T's `.lake/build`) equals the preflight's record.
   Only `2.build.T`'s planned value may be replaced; the `build` kind keeps the largest of B1,
   B2 and B3, and T's measured time counts in its `V` (answer 6). So while B1 exceeds the window,
   `2.build.packages` is still unrunnable. Listed as a third exception for review (15.7, 15.13).
4. **`B_S`.** The registered mutants M1–M14 are built for the estimate, apart from any preview of
   results. What the build may observe (time, peak memory, bytes, whether the `.olean` was
   written) and must not (messages, inspection, any run of a mutant) is fixed in 15.9, before S.
5. **Repeats.** Option H, with the reserve `RES` from the first shard of the run (15.6a).
6. **One slow measurement.** The strict rule is kept. The alternative of excluding a shard from
   `V` is struck. The projection prints three `path-grid` cases as assumptions (15.7, 15.10 P1).
7. **The driver's deadline.** Approved explicitly as a change of B3. A failure of the checked
   object, a check's timeout, a mismatch and an abnormal exit stay `error`. Every interruption
   line records cause, time, progress and resumes. The limits on resuming stay. It applies to
   this supplement and to supplementary trials registered after 2026-12-22 only; no past verdict
   changes (15.7).

Also on 2026-12-22: the ceiling of about 60 h stays, only the existing compute resources are used,
no new billing, no change to any existing protection, and no deletion of other research.

### Still open (questions 8–12)

These may stay as written if the reviewer agrees.

8. **The thresholds** of the induced-end rule (60 s suspend, load above `WORKERS · 2`, another
   process above 10 % CPU), of `UP` (×2, at least 5 min), of the 25 % margin, of the preflight
   caps (8 h, 4 h), of the planned disk values of D3 (now per step), of the 5 s sampling of the
   space guard and watch, of the `iavail` floor and the factor 4 on `drop5` (15.8, 15.10), of
   `BUD` = 22,200 s (15.7), and the three stalled starts.
9. **`ENOSPC` during a shard** stays a permanent `error` under S1's B3, and a space-suspect shard is
   always `error` (15.8). S2 does not loosen that; Amendment S3 tightens it.
10. **Pull request comments.** Two per invocation give up to about 72 comments. Are these
   acceptable, or should the record channel alone carry them?
11. **Calendar time.** The ceiling counts invocation time only. Should there also be a calendar
    limit for a paused run?
12. **Moving machines (14.9).** Should items E, D and B of the preflight be repeated on the new
    machine?

## Needs an independent review before registration

- **15.7 in full:**
  - that it starts nothing S1 would not start, apart from the two listed cases: the reuse
    estimate of `2.build.T`, and `BUD` = 22,200 s in place of 100 min (15.12);
  - that the launcher (15.2) is detached, and that item T6 shows an invocation can run for
    `BUD` on the machine of S;
  - the labels, the deadline and the overrun rules;
  - signal interruptions, stalled starts and the induced-end rule;
  - the scope of an unrunnable shard, and each boundary row.
- **15.3–15.4 and 15.3a:**
  - that the chosen channel starts no unneeded workflow, CodeQL included;
  - that no ruleset is added and no protection changes;
  - that the conditional (P1) path and its test push apply only after a separate approval.
- **15.9–15.10:**
  - that every preflight item stays within section 8.2, in particular B3;
  - the scratch control copy built without inspection;
  - that nothing printed can carry an outcome;
  - the redaction rule.
- **15.3 and 15.5:** the disclosures, and the nonce choice.
- **15.11:** the end states and the totals rule.
- **15.2:** that (R) is limited to this supplement, and that the registered trial's
  **incomplete** verdict and stops stay.
- Questions 1–7 were answered on 2026-12-22. Questions 8–12 may stay as written if the reviewer
  agrees.
- **The four exceptions to "nothing loosened"**, now including the content-hash reuse for
  `2.build.T` and the budget `BUD` (15.7).
- **The staged disk gate (15.10, D3)**: that it changes only the preflight, and that `DM` is
  the binding table.
- **The space watch (15.8)**: that a space-suspect shard is always `error`, and the
  assumption A-fast.
- **The estimation build (15.9)**: that it observes only what is listed.
