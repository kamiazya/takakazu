# Trial 6 confirmation, second registration: the run

**Result: Incomplete.** The run stopped before its summary because the machine restarted. Under `CONFIRMATION.md` ("Decision rule"; reused by `CONFIRMATION-2.md`), a run that stops before its summary is Incomplete, and `run.sh` is not run again within this registration. No refutation was observed. Because the pairs step never ran, the absence of a refutation shows nothing.

Run 1 (`52eec87`) remains the registered result of trial 6, and it is refuted. Run 2 (`ad89026`) remains supplementary. The first registration of this confirmation lapsed at a pre-run check: see `CONFIRMATION-1-LAPSED.md`, with its pre-run output in `confirmation-2-run/lapse1/`.

## What ran

- **Registration.** R2 = `8abcd30`, a child of L = `dd97768`, which is a child of `a2b0752`.
- **Clone.** A fresh `git clone --no-local` with `origin` set to the public repository. The remote head of the research branch was R2, and every pinned commit was present. `git config core.abbrev 7` was set, no `GIT_` variable was set, and no global diff, colour, status or excludes setting existed.
- **Pre-run checks** (2026-12-22T01:12:15Z): `PRERUN: PASS`, with 48 checks passed and none failed. Free disk was 1135 MB and available memory 15.9 GB. Output: `confirmation-2-run/prerun.txt`.
- **`run.sh`.** It ran once, from 2026-12-22T01:12:20Z, as `LC_ALL=C ./run.sh` with `LEAN_NUM_THREADS=1`.

## Where it stopped

- **Before the stop.** The log shows every section from integrity to mutation K2, which started at 02:26:46Z. `.work/cache-at` named `.work/K3`, so the run was inside mutation K3 when the machine restarted, at about 02:37Z.
- **Lost output.** K3's output was still buffered and is lost. No `lean`, `lake` or `run.sh` process survived the restart.
- **Never reached.** The run never reached `extra-axiom`, `pairs` or `cache-return`, or the summary. The final log `results/8abcd30.log` was never written. The partial log is `confirmation-2-run/8abcd30.partial.log` (SHA-256 `710e5e85be8f56f3b630f95c052f58f479ddbd9d9632438279b0ed6f3a73fd63`). The console output is `confirmation-2-run/console.txt` (SHA-256 `101e295108c83e9e1fdd6cbc4ff5d564f06ccf297e75189f71c8325b06ac811e`). Disk samples are in `confirmation-2-run/disk-samples.txt`.
- **Counts before the stop.** These were counted from the console, not taken from a summary: PASS 159, FAIL 0, INCOMPLETE 0, and no `FAIL` or `STOP` line. The six critical pairs were not judged. These counts are not a result.
- **Disk.** The lowest free space was 852 MB (01:30:03Z) in the samples and 977 MB on the log's `disk:` lines. Both are above the 350 MB floor.

## Not run

- `postrun.sh`, and so check F, ran after `run.sh` only; neither ran.
- The K3 re-run (analysis) did not run.

## Deviations and observations

- **Cold cache.** `CONFIRMATION.md` allows a warm build cache but names none, so the run built its cache from an empty directory. It took over 85 minutes before the stop; runs 1 and 2 took 3–4 minutes with a warm cache. The long duration exposed the run to the restart.
- **Report.** None other than this file.

## What this does and does not show

- **Does not show.** It does not confirm or refute the hypothesis, and it changes neither run 1's verdict nor run 2's status.
- **Does show.** The pre-run checks of the second registration pass in a fresh clone. Every section that ran before the stop reported PASS.
