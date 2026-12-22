# Before the run: registration text and pre-run checklist

Status: **draft, 2026-12-22, before S and before the preflight.** It applies the maintainer's
answers of 2026-12-22 (Amendment S2, 15.1a) and Amendment S3 (`AMENDMENT-S3.md`, approved on
2026-12-22 at 12:03 UTC). It changes no rule of the preregistration or of its
amendments. Where this file and `PREREGISTRATION.md`, `AMENDMENT-S1.md`, `AMENDMENT-S2.md` or
`AMENDMENT-S3.md` differ, those files apply. It is committed in S and hashed in `MANIFEST.sha256`.

## 1. Registration text

The text below is to be placed in section 12 of `PREREGISTRATION.md` ("Changes made before S")
when S is made. The values in angle brackets are filled in from the records named, before S, and
from nothing else.

> **Maintainer's decisions (2026-12-22).** Before S, the maintainer answered the seven open
> questions of Amendment S2 (15.1a):
>
> 1. The record channel is (P2), a dedicated issue. No protection change was approved, so no
>    ruleset is added and no test push is made. Under (P2), this answer overrides D3 (a
>    protected, dedicated branch). CodeQL and every existing protection stay unchanged.
> 2. Every result carries a fresh nonce (15.3b, option N).
> 3. `2.build.T` alone may use the no-op rebuild time, only after the content list of T's
>    `.lake/build` equals the preflight's record. The `build` kind's estimate and measurements
>    are unchanged (15.7).
> 4. The registered mutants M1–M14, after a check of their hashes, are built for the `B_S`
>    estimate only, observing only what 15.9 lists.
> 5. The repeats' time is reserved from the first shard (15.6a, option H).
> 6. One slow measurement makes the remaining shards of its kind unrunnable (15.7, strict).
> 7. The driver's deadline is an interruption, approved explicitly as a change of B3. A failure
>    of the checked object, a check's timeout, a mismatch and an abnormal exit stay `error`. It
>    applies to this supplement and to supplementary trials registered after 2026-12-22 only.
>
> The run ceiling stays at 216,000 s of used time. The run uses the existing compute resources
> only, with no new billing, no change to any existing protection and no deletion of other
> research.
>
> **Maintainer's decisions after the reduction study (approved 2026-12-22, 12:03 UTC; Amendment
> S3).** The preflight's disk gate is staged by measured sizes, and `DM` is binding (15.8, 15.10
> D). A space-suspect shard is always an `error` (15.8). The invocation budget is `BUD` =
> 22,200 s with `DEAD` = `BUD` + 600 s, for invocations started only by a detached launcher,
> tested by item T6 (15.2, 15.7). The start rule, its factor 1.5, the ceiling and every
> evaluation criterion are unchanged.
>
> **Channel: (P2), issue `<number>`**, opened `<UTC>` and linked from the pull request of S. No
> ruleset was added and no test push was made. Preflight item C found no workflow run with the
> event `issues` or `issue_comment` (SHA-256 of the responses `<…>`).
>
> **Preflight.** Run on the machine that will run S, from `<start UTC>` to `<end UTC>`. Its
> record is `supplement/preflight/preflight.log` (SHA-256 `<…>`) and `supplement/MEASURED.md`
> (SHA-256 `<…>`). It printed no outcome. Items E, D, B, T, C and P are summarized in
> `MEASURED.md`. Changes it led to: `<none | list, each with the item that led to it>`.
>
> **Checks of section 8.2.** Parse of every new Lean file: `<pass | list of fixes>`.
> Elaboration of RC1–RC5 and `GateControl`: `<pass | list of fixes; RC2 dropped, with reason>`.
>
> **Review.** Amendments S1, S2 and S3 were reviewed independently before S. The outcome is in
> section 13.

## 2. Pre-run checklist

Every item must hold before the first invocation of the run (step 1). An item that does not hold
means no S, or, after S, a refusal at step 0. Each item names the rule it comes from. "Recorded"
means written in `MEASURED.md` or section 12 before S.

### 2.1 Record channel and CI

- [ ] No ruleset was added, no protection or CodeQL setting was changed, and no test push was
      made (15.3a, 15.12).
- [ ] The channel (P2) is recorded in section 12. The dedicated issue is open, linked from the
      pull request of S, and its number is in the manifest. The run machine can read it and
      comment on it (15.10, C4).
- [ ] Preflight item C, run again just before S: every workflow file's triggers are as in the
      table of 15.4, no `push` trigger can match `run-ledger/**`, no workflow has an `issues` or
      `issue_comment` trigger, no workflow run with either event exists, and the default setup is
      as read on 2026-12-22.
- [ ] No pull request, tag or manual workflow run refers to a record branch (15.4).

### 2.2 Disk, per area and per file system (15.8, 15.10 D)

- [ ] For each area (`T`, `WORK`, `RUN`, `TMP`, and any `OTHER-n` found by D2), its file-system
      type and which areas share a file system are recorded.
- [ ] `RUN_DIR`'s parent is on a local file system (not `nfs`, `cifs`, `smb2` or `fuse.*`).
- [ ] Every staged gate `D3.0`–`D3.4` passed before its step, with measured sizes for the
      items measured so far and S2's planned upper values for the step's own items (15.10,
      item D3). With every area on one file system, `D3.0` needs about **33.0 GiB free**;
      the later gates need what their items need and do not hold yet, plus the margin.
- [ ] E6: no area, `PRE` or `TMP` has a quota (`yes` refuses); each `unknown` is listed in
      section 12 and disclosed for the rows that rest on step 3 or 6.3.
- [ ] E7: every area, `PRE` and `TMP` is on `ext4` or `xfs`.
- [ ] E8 ran; the space strings (the fixed five and those E8 found) are in `MEASURED.md`, and
      were searched for in the committed inputs, with the result recorded; each `silent`
      tool is disclosed under A-fast.
- [ ] `DM` (formerly D4, renamed by Amendment S3), after the builds: the same table with the
      measured `B_T`, `B_P`, `B_S` (at least 10 GiB, or B3's estimate if larger), `E`, `C`, `Q`,
      `K` and `G`, with `avail(f) ≥ required(f)` on every file system. This table is in
      `MEASURED.md` and goes into the manifest. Each value is the largest over every preflight;
      the margin is at least `4 · drop5(f)` and `2 · wmax`. A short `DM` ends the preflight with
      status 4, and S is not made.
- [ ] No step of the preflight was stopped by the space guard of 15.9 (sampled every 5 s).

### 2.3 Shards that cannot progress (15.7, 15.10 P)

- [ ] `UP` and `FRESH` are recorded from T5 (five repetitions at the end-of-run sizes).
- [ ] P1 lists, for every kind, its planned estimate, `need` and whether `need ≤ FRESH`. Any kind
      printed "unrunnable in advance" is resolved before S by a recorded change, or accepted with
      its consequence stated: `ended-infeasible` for a kind of steps 1–5, an ended path for
      steps 6–7.
- [ ] For `2.build.T`: `P_T`, `H` and `R0` are recorded, with the content list's SHA-256 and
      `supplement/preflight/t-build.list`. If `⌈1.5 · P_T⌉ > FRESH`, T's worktree and its
      `.lake/build` are kept unchanged from the preflight until `2.build.T` runs, since any
      difference ends the run at that shard. Even then, the `build` kind's plan (the largest of
      B1, B2, B3) makes `2.build.packages` unrunnable, and this is accepted or resolved before S
      (15.7).
- [ ] The three `path-grid` cases of P1 (18 min, about 12 min per block at the step 10 rate, and
      the planned estimate plus a 10 min cold-cache allowance) are printed against `FRESH`, each
      marked as an assumption.

### 2.4 Pause against infeasible (15.7, 15.10 T)

- [ ] T1: every row of the boundary table passes with the measured `UP`.
- [ ] T2: a pause followed by a start, `infeasible` with the right label and no pause, the
      overrun rules, the `signal` label, two overruns, three stalled starts, the ceiling with
      `RES`, and the induced-end labels all pass.
- [ ] T2 also shows that a child which exits non-zero, a child killed by an inner `timeout`, and
      a hash mismatch each give `error`, never `overrun` or `interrupted`, and that an `overrun`
      line carries `cause`, both clocks, `progress` and `resumes` (15.7).
- [ ] T3 and T4 pass: lock, `kill -9`, deleted result, disk shortage without double counting,
      failed publication, extra path in a record tree, the used time over a killed invocation.
- [ ] T6 passed: a dummy invocation started by the operator through the launcher of 15.2,
      outside the experimenter's tool, reached `e ≥ DEAD` on `CLOCK_BOOTTIME` and ended by the
      driver's own deadline, with heartbeats every 60 s; no T6 of any preflight failed without a
      recorded cause and a later pass.
- [ ] The SHA-256 of every driver file tested equals the file in S, or the tests were repeated on
      the files of S (15.9).

### 2.5 Costs that can be measured before any result (15.10)

- [ ] E: machine, versions, `WORKERS`, `LEAN_NUM_THREADS`, kernel-log access (or "OOM kills will
      be `error`"), and both clocks are recorded.
- [ ] B1–B5: T from nothing, the no-op rebuild, the registered package with one grid executable,
      the estimation build of M1–M14 (hashes checked first; only what 15.9 allows observed), the control build, one
      scratch control copy, `Q` and `K`, each with time, peak memory and size. No build exceeded
      its 4 h cap, or the cap is printed and its shard treated as unrunnable in the projection.
- [ ] P2–P3: cases A, B planned and B worst, with `UP` per invocation and `RES`, against
      `CEIL` = 216,000 s. A case above `CEIL` names the shard where the ceiling would end it and
      the rows it would cut, and the maintainer has read it.
- [ ] P4: what stays unmeasured is printed as "not measured".
- [ ] The whole preflight stayed within 8 h, was started by its launcher (15.2), and used no paid
      machine or service.

### 2.6 Commit S and start

- [ ] Every file of section 2 and of 14.13 exists, and `MANIFEST.sha256` covers
      `research/assurance-policy/`. Amendment 4 is appended to `../PREREGISTRATION.md`.
- [ ] Sections 12 and 13 are filled in; the independent review of S1, S2 and S3 is done (15.14,
      and the open items of `AMENDMENT-S3.md`, 16.10).
- [ ] S is committed. The checkout is clean apart from the two `lakefile.toml` copies (14.5).
- [ ] The run ID and the manifest's SHA-256 are posted on the pull request of S before step 1
      (14.3).

## 3. What remains before the run can start

1. **Maintainer:** open the dedicated issue for (P2) and link it from the pull request of S. No
   ruleset and no test push.
2. **Files not written yet** (section 2 and 14.13): `tools/mutate_supp.py`, `tools/Inspect.lean`,
   `tools/compare_supp.py`, `tools/Parse.lean`, `tools/shards.py`, `tools/oracle_range.py`,
   `GateControl.lean`, `Main/*.lean`, `lakefile.toml.in`, `check-supp.sh`, the generated
   `Mutants/*.lean`, and then `MEASURED.md`, `preflight/preflight.log`,
   `preflight/t-build.list` and `MANIFEST.sha256`. Only `tools/predict.py` and `tools/mech.py`
   exist.
3. **Amendment 4** (section 9) appended to the registered preregistration.
4. **The checks of section 8.2** (parse, control elaboration) and the **preflight**, on the
   machine that will run S.
5. **The independent review** of S1, S2 and S3 (15.14; for S3, the open items of its 16.10),
   and sections 12 and 13.
6. **S**, then the posted manifest hash.

## 4. Can the run be made in the drafting container?

**No.** Checked on 2026-12-22:

| Need | The drafting container | Enough? |
| --- | --- | --- |
| Free disk, one file system for every area | about 0.8–1.0 GB, shared with other work, so it moves | No: the first staged gate `D3.0` needs about 33.0 GiB, the run about 30–32 GiB (estimate), and even S1's fixed terms (`G` and the 1 GB reserve) need about 2.3 GB |
| Exclusive use for the whole run | one heavy build at a time, shared | No: the run needs the heavy-build slot for up to 60 h of invocations, and other builds would change `avail` and the load that 15.7 watches |
| A durable, local `RUN_DIR` for the whole run | the scratch area can be cleared by a reboot or a cleanup | No: a lost verified shard voids the run (14.5) |
| The same machine for the preflight and the run | not assured across sessions | No: a move needs equal versions and hashes (14.9) |
| Lean 4.36.0 and Lake | installed through `elan`, not on `PATH` | Fixable |
| Kernel log, both clocks, app-specific machine ID | available | Yes |
| CPU and memory | 4 CPUs, about 15 GiB | Not yet known to be enough; B1–B2 measure it |

What is missing is a machine of the maintainer's own with, on a local `ext4` or `xfs` file
system with no quota (and `TMPDIR` on one where `/tmp` is `tmpfs`), about 33.0 GiB free to begin
the preflight and `DM`'s `required` for the run (estimated at about 30–32 GiB with the floors of
`B_S`, `E`, `C` and `K`), kept for the run's whole length; a detached launcher that no external
stop reaches before `DEAD` + 120 s (T6); no other heavy work and no suspend; and `RUN_DIR` on
durable storage. None of this needs a paid service.
