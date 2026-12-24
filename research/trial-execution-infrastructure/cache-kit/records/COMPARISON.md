# Before/after comparison: main as built and checked by tests/library/check.sh

**Kit version.** These records were made with earlier versions of the kit. The manifest digests
they report are:
- `6fd2434…`, printed by the format 1 pins in `pin-1.txt` and `pin-2.txt` (that manifest is
  not committed);
- `c257a47e…`, printed by the format 2 pin in `checks-2-4/pin-main.txt`, for the manifest of
  main `b680e47` as written at `$SCRATCH/pins/main/manifest.txt`. The committed copy,
  `manifest-b680e47.txt`, has SHA-256 `90bbe7a6…`: its `checkout-root` line has the scratch
  path replaced by `$SCRATCH`, which is the only substitution the README names; byte equality
  of the other lines with the original was not re-checked.

None of them verifies under the current manifest format 3 (README.md, "Expected modules"):
`verify.sh` refuses a format 1 or 2 manifest with `format differs`. The comparison was not
re-run with the current kit.

**Requirement.** main `b680e47`, built and checked by `tests/library/check.sh`, unchanged. The
script has no offline flag. A text search of it and of the scripts it calls finds no network
access, so it was run as it is.

**Configurations.** Both used a fresh `git worktree add --detach` at the same root,
`$SCRATCH/mainwt`. That root is the one the cache was pinned for, since `verify.sh` refuses any
other. Each worktree was removed after its configuration.
- **Before:** no cache: a cold `lake build`, then `check.sh`.
- **After:** `launch-guard.sh -- use.sh --no-replay` (verify against the registered manifest
  digest, copy the pinned cache, hash the copy, no-op build, log check, verify), then
  `check.sh`.
  - The `lake build` inside use.sh runs under launch-guard's `env -i`, with only the checked
    variables.
  - check.sh ran in compare.sh's own environment, not under `env -i`, in both configurations.
  - The kernel replay was skipped in this run, and it is measured on its own below.
- **Not counted in After:** the one-time cost of making the cache. That cost is the pin, see
  "Pin cost and break-even".

**Run.** `compare.sh` measured every phase with `measure.py` (`/usr/bin/time` is not
installed), and it waited for the build lock before each phase. Environment:
`LEAN_NUM_THREADS=1 RUSTUP_TOOLCHAIN=1.97.1`, Lean v4.36.0, 4 CPUs, 15 GiB of RAM. The raw
outputs are in `comparison/`. This is the second run of compare.sh, made with the kit after the
review fixes. The first run, with the kit at `691514a`, gave the same verdicts: Before took
1024.7 s and After 78.0 s.

## Phases

CPU is user + sys of all waited-for descendants. Peak RSS is the largest single process.
Built and Replayed count Lake's job lines in the phase's log.

| Configuration | Phase | Exit | Wall s | CPU user s | CPU sys s | Peak RSS MiB | Built | Replayed |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| before | setup (worktree) | 0 | 0.1 | 0.1 | 0.0 | 14 | 0 | 0 |
| before | build (`lake build`, cold) | 0 | 972.8 | 1299.5 | 44.1 | 1916 | 123 | 0 |
| before | check.sh | 0 | 78.0 | 61.6 | 14.4 | 1657 | 3 | 49 |
| after | setup (worktree) | 0 | 0.1 | 0.1 | 0.0 | 13 | 0 | 0 |
| after | launch-guard + use.sh (verify 2×, copy 0.3 s, verify-copy, build 0.2 s) | 0 | 1.7 | 1.1 | 0.5 | 116 | 0 | 0 |
| after | check.sh | 0 | 82.7 | 64.7 | 15.7 | 1647 | 3 | 49 |
| before | control: axiom | 1 | 16.4 | 17.0 | 2.8 | 1657 | 8 | 47 |
| before | control: statement | 1 | 17.5 | 18.2 | 3.1 | 1657 | 8 | 47 |
| after | launch-guard + use.sh (fresh cache copy) | 0 | 1.6 | 1.0 | 0.4 | 116 | 0 | 0 |
| after | control: axiom | 1 | 19.1 | 19.6 | 3.5 | 1648 | 11 | 47 |
| after | launch-guard + use.sh (fresh cache copy) | 0 | 1.5 | 1.1 | 0.4 | 116 | 0 | 0 |
| after | control: statement | 1 | 17.8 | 17.7 | 3.6 | 1648 | 10 | 47 |

**Totals, setup to the end of check.sh.** Before took 1050.9 s and After took 84.5 s.

**Disk.** After check.sh, `.lake` was 117 MB and `std/.lake` 12 MB in both configurations.
Free disk stayed between 10819 and 10969 MB (`comparison/disk.tsv`).

**Cache hits.**
- check.sh compiled the same 3 modules in both configurations: `EvidentStd.Contract`,
  `EvidentStd.Assurance` and `EvidentStd`.
- Its other 123 modules came from Lake's up-to-date check:
  - Before, from the checkout's own cold build;
  - After, from the pinned cache.
- 49 up-to-date modules printed a `Replayed` line in each configuration. In these logs,
  `Replayed` lines were seen only for up-to-date modules whose output has messages (here,
  deprecation warnings). That is an observation of these runs, not a statement about Lake in
  general.

**Finding: the pinned cache does not cover all of check.sh.**
- The three `EvidentStd` modules are not in the pinned cache. `pin.sh` runs `lake build` at the
  root, whose default target `Evidentc` does not import the `EvidentStd` library. check.sh also
  runs `lake build` in `std/`, whose default targets include it.
- They are rebuilt in about 1 s, and they are rebuilt in the Before configuration too.
- In the After controls, each fresh copy of the cache drops them again, so they are rebuilt.
  This explains the counts of 11 and 10 against 8.
- The finding was not fixed. A fix would make `pin.sh` also build `std/`'s default targets, and
  it would need a new pin.

## Same verdict

**check.sh.** The exit code was 0 in both configurations, and both outputs have 4841 lines.
The raw diff (`comparison/diff-raw-check.txt`, 32 lines) has two hunks:
- lines 45-55: the names of `mktemp -d` directories in `check_test.sh`'s cases, for example
  `/tmp/tmpkv6f6ugn/3/axioms/A.Sub.txt` against `/tmp/tmpqg28qq3w/3/axioms/A.Sub.txt`;
- lines 140-142: Lake's durations, for example `✔ [15/25] Built EvidentStd.Contract (206ms)`
  against `(238ms)`, and one job counter, `[19/25]` against `[18/25]` for `EvidentStd.Assurance`.

The first run also had a hunk in Lake's job counters (`[9/25]` against `[10/25]`).

`normalize.sh` makes exactly three replacements, and compare.sh diffs its outputs
(`comparison/diff-normalized-*.txt`, counts in `comparison/diffs.tsv`):
- `/tmp/tmp<8 chars>` → `/tmp/TMP`;
- the first `[n/m]` on a line → `[N/M]`;
- a trailing `(<n>ms)` or `(<n>s)` → `(T)`.

That was normalize.sh when compare.sh ran. It also erased a counter that is not Lake's, and a
change of Lake's job total. normalize.sh now replaces only the position n of a Lake job line
(`[n/m]` → `[N/m]`, at the start of a line before the verb) and keeps the total and any other
`[a/b]`. Applied afterwards to the recorded logs, it gives the same counts: 0, 106 and 140
lines of diff (not re-recorded in `comparison/`).

After it, the check.sh outputs are byte-identical (0 lines of diff). So the raw diff is not only
timing lines: one kind of hunk is the names of temporary directories. No verdict line differs.
The last line in both configurations is `library: boundary, build and the axioms of 2279
theorems checked`.

## Capability kept: the two negative controls in both configurations

| Control | Edit (`comparison/*-control-*.diff.txt`) | Before | After | After: `runcheck` |
| --- | --- | --- | --- | --- |
| axiom | appended to `Evidentc/Outcomes/Execution/Lang.lean`: `axiom cacheKitExtra : 1 = 2` and `theorem cacheKitUsesExtra : (1 : Nat) = 2 := cacheKitExtra` (namespace `CacheKitControl`) | **detected**: exit 1, `missing shard tests/library/axioms/Evidentc.Outcomes.Execution.Lang.txt: a module declares theorems but has no shard` | **detected**: same exit and message | HOLDS: `Lang` and its 7 importers compiled (8 modules), no other pinned module; 2 Lake build sections, all succeeded |
| statement | `Evidentc.Outcomes.Execution.not_terminates_of_diverges` (Props.lean) restated as `True := trivial` | **detected**: exit 1, `shard tests/library/axioms/Evidentc.Outcomes.Execution.Props.txt differs`, with `-… depends on axioms: [propext, Classical.choice, Quot.sound]` and `+… does not depend on any axioms` | **detected**: same exit and message | HOLDS: `Props` and its 6 importers compiled (7 modules), no other pinned module; 2 Lake build sections, all succeeded |

Each edit was reverted with `git checkout`, and the worktree was confirmed clean afterwards.

**What the control outputs share.**
- The last 3 lines of each control's output are byte-identical between Before and After.
- After the normalization, every hunk of the diff lies inside step 2's build output. That
  output ends at line 2553 in Before and at 2555–2556 in After.
- There are 106 and 140 lines of diff.

**Where they differ.** All the differences are inside step 2's build output.
- After rebuilds the three `EvidentStd` modules, for the reason above.
- In Before's statement control, `Lang` was also Built, because it had to be compiled back after
  the axiom control was reverted. After starts each control from a fresh cache copy.
- The order of replayed messages varies.

**The stale-cache side (check 4).** It is tested in `checks-2-4/probe.txt`:
- on a real log built before the change, `runcheck` reports `changed module not rebuilt (stale
  cache used): Evidentc.Outcomes.Execution.Lang (no Built line)`;
- on the same log with `Built` changed to `Replayed`, it reports the same with `(Replayed)`.

## Kernel replay

**Why.** A restored `.olean` is not re-checked by the kernel during `lake build`.

**Positive control, external.** Another lane's experiment showed that a declaration the kernel
never checked can be carried in an `.olean`, and that `#print axioms` misses it. It also showed
that ordinary leanchecker runs on importing modules miss it. That experiment is not
published in this repository. This kit does not reproduce it, so no such declaration was made
here, and this control is unshown by the records of this kit.

**What runs.** `use.sh` therefore runs `cachekit.py replay` by default, after the log check:
- `lake env leanchecker --fresh <Module>` once per pinned module, one after another;
- any nonzero exit fails the run;
- a death by a signal is a crash, never a pass. When lake relays the signal as exit 128+N, the
  report says so. No such exit occurs in the committed records.

**Run on main.** The kit is the one after the review fixes. The setup and the parts were:
- `use.sh --no-replay` on `$SCRATCH/mainwt`;
- then `cachekit.py replay`, the code use.sh calls, on the 123 pinned modules in three parts of
  44, 41 and 38 modules;
- the parts were split only so that no part outlived the 2-hour limit of one background task.

The outputs are `replay/part*.txt` and `replay/part*.tsv`.

| | Value |
| --- | --- |
| modules replayed | 123 |
| exit 0 | 123 |
| nonzero exit or crash | 0 |
| total wall | 10762.9 s (3.0 h; the sum of the three parts, 4118.4 + 3673.2 + 2971.2 s) |
| per module | 59.6–420.7 s, median 78.7 s |
| peak RSS of one leanchecker run | 2032 MiB (`Evidentc`, the root module, which also took longest) |

`--fresh` replays every constant a module sees, its imports included, into a fresh
environment. Each run therefore pays for the module's whole import closure, and the per-module
costs add up to far more than one pass over all declarations would. That is an inference from
the flag's description in leanchecker's source, not a measurement.

**Negative control: one flipped byte, verify bypassed (scratch only).**
- `probe.sh` copies the cache into a scratch worktree and replays the module on the copy: exit
  0 for all three modules probed.
- It then flips the byte at the middle of that module's `.olean`, in the copy only, and replays
  again. For all three modules (`Evidentc.Outcomes.Execution.Lang`, `Evidentc.ContractTarget`,
  `Evidentc.StringEq`), the replay **still exited 0. The control as specified is NOT
  DETECTED**, and probe.sh reports FAIL for that reason.
- `replay/flip-sweep.sh` flipped one byte at seven offsets of `Evidentc/ContractTarget.olean`
  (20832 bytes), one at a time (`replay/flip-sweep.txt`):

| Offset | Fraction | Replay exit | First line of leanchecker's output |
| --- | --- | --- | --- |
| 0 | 0 | 1 | `uncaught exception: failed to read file '…/ContractTarget.olean', invalid header` |
| 1041 | 0.05 | 1 | none |
| 5208 | 0.25 | 1 | `uncaught exception: while replaying declaration 'Evidentc.ContractTarget.weslText':` |
| 10416 | 0.5 | 0 | none |
| 15624 | 0.75 | 0 | none |
| 19790 | 0.95 | 0 | none |
| 20831 | 1 | 0 | none |

**Reading (test, single samples).**
- The replay catches some byte damage: a bad header, a declaration that no longer
  type-checks, or an exit 1 with no output (offset 1041; the cause was not recorded).
- It does not catch other damage. 4 of the 7 flips passed.
- This was expected: the replay checks that the declarations are kernel-valid, not that the
  bytes are the pinned ones. A flip in data the kernel does not check, or one that leaves a valid
  declaration, passes.
- Byte integrity is the manifest's job: `verify.sh` before the copy, `verify-copy` after it and
  `verify.sh` at the end. Selftest's flipped-byte control and the `cp` that changes the cache
  between verify and copy are both detected.
- The replay is an extra kernel check on top of those, not a replacement for them.

## Pin cost and break-even

**Pin cost.** A pin is a cold `lake build` plus hashing.

| Pin | `lake build` wall |
| --- | --- |
| main `b680e47` | 842.8, 921.7, 923.8 and 933.9 s (`pin-1.txt`, `pin-2.txt`, `checks-2-4/pin-main.txt`; 923.8 s is in that file at commit 691514a) |
| `fee578c` | 969.9 and 946.2 s (969.9 s is in `checks-2-4/pin-other.txt` at commit 691514a) |
| main, Before's cold builds in the two comparison runs | 950.2 s (`comparison/phases.tsv` at commit 691514a) and 972.8 s |

Each run had a peak RSS of about 1.9 GiB. The manifest step adds a few seconds.

**Break-even without the replay.**
- Each use saves 1050.9 − 84.5 = 966.4 s (this run). The first run saved 946.7 s.
- k uses cost P + 84.5·k against 1050.9·k, so the cache pays for itself once k ≥ P / 966.4.
- With P from 842.8 to 972.8 s, that is k ≥ 0.87 to 1.01:
  - nominally from the first use;
  - from the second use for every pin measured, since the slowest pin, 972.8 s, is above one
    use's saving.

**Break-even with the replay on (use.sh's default).**
- Each use also pays 10762.9 s of replay, which is more than the 966.4 s a use saves.
- Without a change to the kit, then, a run with the replay on is slower than a cold build. The
  cache never pays for itself.
- If the replay were run once per pin instead, the break-even would be at about k ≥ (P +
  10762.9) / 966.4 ≈ 12.0–12.1 uses. This would rely on the manifest binding the same bytes to every
  use. It is not implemented, and it is a design option, not a measured result.

## Pre-run and real run read the same settings

- `launch.sh` refuses a `run.env` whose SHA-256 is not the registered one. It then starts the
  pre-run (`prerun.sh`) and the run from that one file under `env -i`. The pre-run writes a
  stamp.
- The run's first step, `stampcheck.sh`, re-checks against the stamp: `run.env`'s digest, every
  variable's value in the environment, HOME, PATH, `lean --version`, HEAD and the cache's
  manifest digest.
- Three selftest controls show that a difference is refused (`checks-2-4/selftest.txt`):
  - `control run.env changed after the pre-run: DETECTED (exit 4): stampcheck: REFUSED:
    run.env's digest … is not the registered …`;
  - `control environment: one changed value at the run (LEAN_NUM_THREADS=2): DETECTED (exit
    4)`;
  - `control a stamp from another HEAD (fee578c): DETECTED (exit 4)`.
- These are tests of the listed changes, not a proof that no other difference can pass.

## Counterfactual: trial 7's budget with the cache in place of the cold build

**This is a counterfactual estimate only.** It does not resume, re-run or re-judge trial 7, and
it uses no trial candidate's outcome. It takes the arithmetic of trial 7's RESULT.md and swaps one
term:

- RESULT.md's form: (BM-cold + n × c_unc) × 1.5, against a 60 min limit.
- Its terms: c_unc = 26.77 s. For n = 57 items without prints, n × c_unc = 1525.89 s; for
  n = 105 items with prints, 2810.85 s.
- RESULT.md gave 59.8 min and 91.9 min with BM-cold = 865.0 s.
- Here BM-cold is replaced by W = warm use + replay + P / k. The warm use is 1.7 s, the replay
  10762.9 s, and P = 933.9 s, the last pin of main, amortised over k uses of one pin.
- Every other term, the factor 1.5 and the 60 min limit are kept.

| W | n = 57 | n = 105 |
| --- | --- | --- |
| k = 1, replay on: 1.7 + 10762.9 + 933.9 = 11698.5 s | 330.6 min | 362.7 min |
| k = 10, replay on: 10858.0 s | 309.6 min | 341.7 min |
| k = 100, replay on: 10773.9 s | 307.5 min | 339.6 min |
| k = 1, replay off: 1.7 + 933.9 = 935.6 s | 61.5 min | 93.7 min |
| k = 10, replay off: 95.1 s | 40.5 min | 72.6 min |
| k = 100, replay off: 11.0 s | 38.4 min | 70.5 min |
| RESULT.md, BM-cold = 865.0 s | 59.8 min | 91.9 min |

**Reading.**
- With the replay on, W alone is larger than BM-cold. The counterfactual is then worse than
  RESULT.md's, and above 60 min in every row.
- Without the replay:
  - n = 57 falls from 61.5 min (k = 1, which is above RESULT.md's 59.8 min, since a pin costs
    more than BM-cold) to 38.4 min (k = 100);
  - n = 105 stays above 60 min in every row (70.5–93.7 min).
- RESULT.md also notes that under P1c the fixed part of run 1 alone was 348.6 s. Every term it
  lists is positive. This estimate is therefore a lower bound of run 1's cost, not a finding
  that the trial would have fit. It also says nothing about registrability.

## Rebuild per change (probe.sh, one run each)

The modules were chosen from the cold build's log and the import graph. The widely imported
module has the most importers, 101.

| Change | Target | Pinned modules compiled | `lake build` wall | runcheck |
| --- | --- | --- | --- | --- |
| leaf module | `Evidentc.ContractTarget` (1 importer) | 2 | 0.9 s | OK |
| widely imported module | `Evidentc.StringEq` (101 importers) | 102 | 822.1 s | OK |
| a module in the middle (check 2) | `Evidentc.Outcomes.Execution.Lang` (7 importers) | 8 | 9.1 s | OK |
| test file, outside every library | `tests/library/EntryModules.lean` (a comment line appended) | 0 | 0.2 s | OK with a note (earlier kit); refused by the current runcheck |

The records are `rebuild/probe-*.txt` and `checks-2-4/probe.txt`.
- The module probes also passed their stale-log, doctored-Replayed and failing-build controls.
- They reported FAIL only because of the flipped-byte replay control above.
- The test-file probe passed its control: a log with a pinned module's `Built` line added is
  refused.
- With the kit of these records, runcheck listed the test file as a note, not as a problem
  (`rebuild/runcheck-tests_library_EntryModules.lean.txt`). The current runcheck refuses this
  change instead: `tests/library/EntryModules.lean` is read by check.sh (README.md, "Checks
  after a change"), and probe.sh's file mode now refuses such a target before building.

What the cache saves on a change depends on where the change is. A change to `StringEq` costs
almost a cold build, 822.1 s against 972.8 s.

## Cost of measuring

- `compare.sh` ran for 1211 s of wall time, including the 972.8 s cold build. The build lock
  was free at every phase.
- The replay took 10762.9 s, the probes about 22 min and the flip sweep about 7 min.
- Writing this file took more time, which was not timed.

## Limits

- One run of each configuration on one machine, two runs of compare.sh in all. The times are
  single samples.
- The replay's total is one run in three parts. Waiting for the build lock between parts is not
  counted.
- The flip sweep is seven offsets of one file. It shows that some damage passes the replay. It
  does not measure how much.
