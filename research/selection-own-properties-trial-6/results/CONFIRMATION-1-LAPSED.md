# Confirmation, first registration: lapsed at the pre-run checks (no result)

- Registration: `CONFIRMATION.md` at `a2b075257cb703a2e1d0391f1268ade87a3841f7`, pushed to the
  research branch before the attempt.
- Attempt: `confirmation/prerun.sh`, in a fresh clone of the remote repository at that commit,
  2026-12-22T00:57:34Z (attempt directory `prerun-20261222T005734Z`), with `LC_ALL=C` and
  `LEAN_NUM_THREADS=1`.
- Summary line: `PRERUN: FAIL (2)`. 33 checks passed, 2 failed.
- **`run.sh` was not started. No outcome row was produced or observed, and nothing is recorded as
  a result of the confirmation.** The verdict of trial 6 stays run 1's (refuted as registered).

## The failing check

Both failures are FX1, the text check of the four-line fix (CONFIRMATION.md, "The four-line
fix"):

```
PRE FAIL FX1: git diff 52eec87 ad89026 of the trial code equals confirmation/fix-52eec87-ad89026.diff
PRE FAIL FX1: its SHA-256 is 6bf0fb8b…
```

The diff produced in the clone differs from the registered file in two lines only, the `index`
lines, which abbreviate the blob ids:

```
2c2
< index 90c2d23..e50cbd4 100644
---
> index 90c2d23c..e50cbd43 100644
30c30
< index 741caa0..68ef090 100644
---
> index 741caa0b..68ef090e 100644
```

Every other line is equal: the fix is the same four lines. SHA-256 of the clone's output:
`prerun.txt` `79c2079f60732a49aab928f9507876d065d1765b7a9ec5c7acc59ba83ed00361`, `fix.diff`
`8607870cae4a9c0afd2b9a26c727b3382ef8652d5d910f04683a75836799dce2`.

## Cause

When `core.abbrev` is not set, `git diff` abbreviates the blob ids of `index` lines to a length
that git chooses from its estimate of the number of objects in the repository. The registered
file was made in the working repository, where git chose 7; in the fresh clone it chose 8. With `-c core.abbrev=7` the clone's output equals the registered file
(`6bf0fb8b…`). The check depended on the environment, which the registration did not fix.

## Classification

CONFIRMATION.md, "Pre-run checks", classifies a failure of FX1 as a failure of the **pinned
inputs**: "cannot be corrected under this registration … The registration lapses without a
result; any corrected code needs a new registration." This is applied as written: the failure is
**not** reclassified as an environment failure, the pre-run checks were not repeated under this
registration, and the registration has **lapsed without a result**.

## What follows

A new registration (`CONFIRMATION-2.md`, with `confirmation-2/`) is made at a later commit. It
reuses every criterion and procedure of CONFIRMATION.md by reference and changes only FX1 (full
blob ids), the commit constraints and the paths of its scripts, and the environment-dependent
parts of the pre-run and post-run checks that an audit found. Among them: `check.sh`'s own text
check of P1b′ compares `git diff E E′` with `expected/hunks-E-E′.diff`, whose `index` lines are
abbreviated to 7 characters, and `check.sh` is pinned; so the second registration requires
`core.abbrev` 7 in the clone and checks it before the run. This record is not a result and
changes no verdict.
