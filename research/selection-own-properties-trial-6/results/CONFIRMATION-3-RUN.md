# Trial 6 confirmation, third registration: the run

**Result: Incomplete.** `run.sh` was stopped inside mutation K1, before its summary, by the
operator's own tool. Under `CONFIRMATION-3.md` ("D6. Completion rule"), a run that stops before its
summary for any reason is Incomplete, `run.sh` is not run again, and **no fourth registration is
made**. No refutation was observed. Because the pairs step never ran, the absence of a refutation
shows nothing.

Run 1 (`52eec87`) remains the registered result of trial 6, and it is refuted. Run 2 (`ad89026`)
remains supplementary. The first registration lapsed at a pre-run check
(`CONFIRMATION-1-LAPSED.md`), and the second is Incomplete (`CONFIRMATION-2-RUN.md`). None of these
records is changed by this run.

## What ran

- **Registration.** R3 = `f809184` (`f8091841e6183ba9baa957ce6d46ac36d82c08c6`), the only child of
  D = `55953fd`, which was pushed as a draft before its Status change. R3 was on the remote research
  branch before the run.
- **Clone.** A fresh clone of the remote at R3 (`<clone>`). `git config core.abbrev 7` was set, and
  no `GIT_`, `LAKE_` or `ELAN_` variable was set.
- **Pre-run checks** (attempt `20261222T075701Z`): `PRERUN: PASS`, with 73 checks passed and none
  failed, PR4 included. The cache's manifest equalled `cache-manifest.txt` before and after the
  probe, and the probe build compiled exactly the 4 modules of `Select` and its importers in 4 s.
  Free disk was 1597 MB on each file system measured, and available memory 15682320 kB. Output:
  `confirmation-3-run/prerun.txt`.
- **`run.sh`.** It ran once, from 2026-12-22T07:57:12Z, as `LC_ALL=C ./run.sh` from the same shell,
  as step 3 of the registration procedure gives it. `check.sh` sets `LEAN_NUM_THREADS=1` itself.

## Operator errors

These were established by the operator. They are errors of the operator and of the registered
procedure, not events of the machine.

1. **The registered cache was never used.** Step 3 of "Registration procedure" gives
   `TRIAL_CACHE_HOME=/home/user/t6c3/t6c3-cache-Ep-b64ae72` (and `TRIAL_TMPDIR`) only as a prefix of
   the `confirmation-3/prerun.sh` command, and then `LC_ALL=C ./run.sh` "from the same shell". The
   operator ran exactly that. A prefix sets the variable for that one command only, so `run.sh` and
   `check.sh` ran with no `TRIAL_CACHE_HOME`. Every `check.sh` step that uses the cache printed
   `cache: no TRIAL_CACHE_HOME; building without a cache` (console lines 146, 212, 288, 870, 883,
   953, 1023 and 1079). Each step therefore built from an empty build directory. `prerun.sh`
   checked the cache, but nothing in the procedure linked that cache to `run.sh`. This gap is in
   the registration's procedure. Neither the reviews before registration nor the fresh-clone test
   of `prerun.sh` caught it, since that test did not run `run.sh`.
2. **The time limit.** The operator launched the procedure from a script under a background-command
   time limit of 60 minutes. That limit was the operator's choice, based on the registration's
   estimate of 5 to 15 minutes ("Time and disk"), which assumed the cache. Without the cache, the
   limit was reached inside K1, and the tool killed the run at about 08:56Z. There was no machine or
   container restart.

## Where it stopped

- **Step times (cold, from the step headings).**

  | Step | Started | Took |
  | --- | --- | --- |
  | integrity to mutate-selftest | 07:57:12Z | about 17 s |
  | comb main | 07:57:29Z | about 2.4 min |
  | comb Ep | 07:59:54Z | about 13.5 min |
  | p2c, p41, p1, p1b | 08:13:26Z | about 12 s |
  | mutation L6 | 08:13:38Z | about 11.8 min |
  | mutation L7 | 08:25:23Z | about 12.2 min |
  | mutation L8 | 08:37:32Z | about 12.7 min |
  | mutation K1 | 08:50:11Z | stopped at about 08:56Z |

- **Steps whose heading was printed.** integrity, tool-e-selftest, classifier-selftest,
  es-selftest, mutate-selftest, comb main, comb Ep, p2c, p41, p1, p1b, mutation L6, mutation L7,
  mutation L8, and mutation K1 (heading and first lines only). Any output of K1 after its first lines
  was still buffered at the stop and is lost. The last write to
  `out/K1/build.log` in the clone was at 08:55Z.
- **Never reached.** Mutations K2 and K3, `extra-axiom`, `pairs`, `cache-return`, and the summary.
  The final log `results/f809184.log` was never written. `run.sh`'s own partial log,
  `results/f809184.log.tmp` in the clone, is copied as `confirmation-3-run/f809184.partial.log`; it
  is byte-identical to the console output, `confirmation-3-run/console.txt`.
- **Lines printed before the stop.** 158 lines beginning `PASS` and 0 beginning `FAIL`, with no
  line beginning `INCOMPLETE` or `STOP`. These lines were printed before the stop and are not
  judged. They are not results.
- **The six critical pairs were not judged.**
- **Disk.** No separate disk samples were taken. The log's `disk:` lines give a lowest value of
  1439 MB free, above the 350 MB stop.

## Not run or not evaluated

- `postrun.sh` was not run. Like `confirmation-2/postrun.sh` for registration 2, it presupposes a
  completed run, so step 0 (R-cache), the log's SHA-256, check F and the K3 analysis did not run.
- **R-cache (D5) was not evaluated.**

## The cache after the run

`python3 confirmation-3/cachecheck.py manifest <cache>` was run once after the stop, with no other
build. It exited 0 and printed 992 lines whose SHA-256 is
`86747ca8c4a0b4c0ce904cd434bacec82b451a786db360601b072429ad49f54b`. That output is byte-identical
to `confirmation-3/cache-manifest.txt` (`cmp`, exit 0). **The cache is unchanged**, as expected:
`check.sh` never moved it into a worktree. The record is
`confirmation-3-run/cache-manifest-check.txt`.

## Files

| File | SHA-256 |
| --- | --- |
| `confirmation-3-run/prerun.txt` | `8ece04ec8662aa8353d9bf3fa78fbfac1da5ee24c0e6e089f17a45cf3920717d` |
| `confirmation-3-run/console.txt` | `c2cfe1e3f59b2f8e1c1fa514d07ae030f2b7f7f7cd823c420d55ed36f18faa09` |
| `confirmation-3-run/f809184.partial.log` | `c2cfe1e3f59b2f8e1c1fa514d07ae030f2b7f7f7cd823c420d55ed36f18faa09` |
| `confirmation-3-run/cache-manifest-check.txt` | `60158199ccee784c212d19c248adf73a01abd36e8a83884d1779c44a9f02f7a1` |

The first three files are copied unchanged. The scripts already redact paths in them (`<trial>`,
`<cache>`, `<tmp>`, `~`).

## What this does and does not show

- **Does not show.** It neither confirms nor refutes the hypothesis, and it changes neither run 1's
  verdict, nor run 2's status, nor registration 2's Incomplete.
- **Does show.** The pre-run checks of the third registration, PR4 included, pass in a fresh clone
  of the pushed R3. The registered cache was still intact after the run.

## Evidence so far and what is missing

For the maintainer. These are facts from the records named; no new registration is proposed.

**What has been established.**

- **Run 1** (`52eec87`, `RUN1.md`) is trial 6's registered run, refuted as registered.
- **Run 2** (`ad89026`, `RUN2.md`) is supplementary. With a warm cache, it ran from integrity to
  its summary in 3 to 4 minutes.
- **Registration 1** (`CONFIRMATION.md`) lapsed without a result at the pre-run check FX1
  (`CONFIRMATION-1-LAPSED.md`).
- **Registration 2** (`CONFIRMATION-2.md`, R2 = `8abcd30`) passed its pre-run checks in a fresh
  clone. Its run was Incomplete: the machine restarted inside mutation K3, after over 85 minutes
  with an effectively empty cache (`CONFIRMATION-2-RUN.md`).
- **Registration 3** (`CONFIRMATION-3.md`, R3 = `f809184`) passed its pre-run checks, PR4 included,
  in a fresh clone of the pushed R3. Its run was Incomplete: the operator's tool stopped it inside
  mutation K1, after about 59 minutes with no cache (this file). The registered cache is unchanged.

**What is still unconfirmed.**

- **The six critical pairs.** No confirmation run has reached the `pairs` step. Run 1 is the only
  registered run whose pairs were judged.
- **Also never reached in a confirmation run:** mutations K2 and K3 (and, in this run, the
  completion of K1), `extra-axiom`, `cache-return`, a summary, `postrun.sh` with check F and the K3
  analysis, and, for registration 3, R-cache.

**What a completed run would need (facts from these runs).**

- **The cache in `run.sh`'s environment.** `check.sh` reads `TRIAL_CACHE_HOME` from its own
  environment. A prefix on the `prerun.sh` command does not reach `run.sh`; the variable has to be
  exported in the shell, or given on the `run.sh` command as well. The same holds for
  `TRIAL_TMPDIR`.
- **Enough time.** Without the cache, the steps up to the mutations took about 16 minutes, and each
  mutation step took about 12 minutes (L6, L7, L8). A cold run has at least six mutation steps
  before `extra-axiom` and `pairs`, so a time limit below roughly 16 + 6 × 12 minutes, plus the
  remaining steps, stops a cold run before its summary. With the cache, the registration estimated
  5 to 15 minutes; no run has measured that.
- **Under D6 of registration 3**, this run is not repeated and no fourth registration is made.
