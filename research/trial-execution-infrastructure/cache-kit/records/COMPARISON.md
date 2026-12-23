# Before/after comparison: main as built and checked by tests/library/check.sh

**Requirement.** main `b680e47`, built and checked by `tests/library/check.sh`, unchanged. The
script has no offline flag. A text search of it and of the scripts it calls finds no network
access, so it was run as it is.

**Configurations.** Both used a fresh `git worktree add --detach` at the same root,
`$SCRATCH/mainwt`. That root is the one the cache was pinned for, since `verify.sh` refuses any
other. Each worktree was removed after its configuration.
- **Before:** no cache: a cold `lake build`, then `check.sh`.
- **After:** `launch-guard.sh -- use.sh` (verify, copy the pinned cache, no-op build, log check,
  verify), then `check.sh`.

**Run.** `compare.sh` measured every phase with `measure.py` (`/usr/bin/time` is not
installed), and it waited for the build lock before each phase. Environment:
`LEAN_NUM_THREADS=1 RUSTUP_TOOLCHAIN=1.97.1`, Lean v4.36.0, 4 CPUs, 15 GiB of RAM. The raw logs
are in `comparison/`.

## Phases

CPU is user + sys of all waited-for descendants. Peak RSS is the largest single process.
Built and Replayed count Lake's job lines in the phase's log.

| Configuration | Phase | Exit | Wall s | CPU user s | CPU sys s | Peak RSS MiB | Built | Replayed |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| before | setup (worktree) | 0 | 0.1 | 0.1 | 0.0 | 14 | 0 | 0 |
| before | build (`lake build`, cold) | 0 | 950.2 | 1271.7 | 42.5 | 1903 | 123 | 0 |
| before | check.sh | 0 | 74.4 | 57.7 | 14.5 | 1650 | 3 | 49 |
| after | setup (worktree) | 0 | 0.1 | 0.1 | 0.0 | 14 | 0 | 0 |
| after | launch-guard + use.sh (verify 2×, copy 0.1 s, build 0.2 s) | 0 | 1.3 | 0.8 | 0.5 | 116 | 0 | 0 |
| after | check.sh | 0 | 76.6 | 59.7 | 14.9 | 1640 | 3 | 49 |
| before | control: axiom | 1 | 16.8 | 16.9 | 3.1 | 1650 | 8 | 47 |
| before | control: statement | 1 | 15.3 | 15.7 | 2.9 | 1650 | 8 | 47 |
| after | use.sh (fresh cache copy) | 0 | 1.3 | 0.9 | 0.3 | 117 | 0 | 0 |
| after | control: axiom | 1 | 17.2 | 17.6 | 3.2 | 1641 | 11 | 47 |
| after | use.sh (fresh cache copy) | 0 | 1.2 | 0.9 | 0.3 | 116 | 0 | 0 |
| after | control: statement | 1 | 16.6 | 16.7 | 3.1 | 1641 | 10 | 47 |

**Totals, setup to the end of check.sh.** Before took 1024.7 s, and After took 78.0 s.

**Disk.** After check.sh, `.lake` was 117 MB and `std/.lake` 12 MB in both configurations.
Free disk stayed between 10943 and 11087 MB (`comparison/disk.tsv`).

**Cache hits.**
- check.sh compiled the same 3 modules in both configurations: `EvidentStd.Contract`,
  `EvidentStd.Assurance` and `EvidentStd`.
- Its other 123 modules came from Lake's up-to-date check:
  - Before, from the checkout's own cold build;
  - After, from the pinned cache.
- Lake prints a `Replayed` line only for an up-to-date module that has stored messages. That
  gives 49 such lines in each configuration.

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
`diff` of the raw outputs gives three kinds of hunks:
- lines 45-55: the names of `mktemp -d` directories in `check_test.sh`'s cases, for example
  `/tmp/tmphjxucue7/3/axioms/A.Sub.txt` against `/tmp/tmp5vwhxgv_/3/axioms/A.Sub.txt`;
- line 93: Lake's job counter, `⚠ [9/25] Replayed Evident.Numerics.Binary32` against
  `[10/25]`;
- lines 140-142: Lake's job counters and durations, for example `✔ [15/25] Built
  EvidentStd.Contract (269ms)` against `✔ [16/25] Built EvidentStd.Contract (313ms)`.

After normalizing exactly these three things, the outputs are byte-identical. The normalization
replaces `/tmp/tmp<8 chars>` by `/tmp/TMP`, `[n/m]` by `[N/M]`, and a trailing `(<n>ms)` or
`(<n>s)` by `(T)`. The diff is therefore not only timing lines: two of the three kinds of hunk
are temporary directory names and job order. No verdict line differs. The last line in both
configurations is `library: boundary, build and the axioms of 2279 theorems checked`.

## Capability kept: the two negative controls in both configurations

| Control | Edit (`comparison/*-control-*.diff.txt`) | Before | After | After: `runcheck` |
| --- | --- | --- | --- | --- |
| axiom | appended to `Evidentc/Outcomes/Execution/Lang.lean`: `axiom cacheKitExtra : 1 = 2` and `theorem cacheKitUsesExtra : (1 : Nat) = 2 := cacheKitExtra` (namespace `CacheKitControl`) | **detected**: exit 1, `missing shard tests/library/axioms/Evidentc.Outcomes.Execution.Lang.txt: a module declares theorems but has no shard` | **detected**: same exit and message | HOLDS: `Lang` and its 7 importers were Built, no pinned module was Replayed or rebuilt beyond them |
| statement | `Evidentc.Outcomes.Execution.not_terminates_of_diverges` (Props.lean) restated as `True := trivial` | **detected**: exit 1, `shard tests/library/axioms/Evidentc.Outcomes.Execution.Props.txt differs`, with `-… depends on axioms: [propext, Classical.choice, Quot.sound]` and `+… does not depend on any axioms` | **detected**: same exit and message | HOLDS: `Props` and its 6 importers were Built, nothing else pinned |

Each edit was reverted with `git checkout`, and the worktree was confirmed clean afterwards.

**What the control outputs share.** Both configurations agree, after the normalization above,
on step 1 (80 lines) and on everything from `== 2a.` to the end. The two control lines are
identical: the failure messages, and the 6-line and 17-line tails.

**Where they differ.** All the differences are inside step 2's build output.
- After rebuilds the three `EvidentStd` modules, for the reason above.
- In Before's statement control, `Lang` was also Built, because it had to be compiled back after
  the axiom control was reverted. After starts each control from a fresh cache copy.
- The order of replayed messages varies.

**The stale-cache side (check 4).** It is tested in `checks-2-4/probe.txt`:
- on a real log built before the change, `runcheck` reports `changed module not rebuilt (stale
  cache used): Evidentc.Outcomes.Execution.Lang (no Built line)`;
- on the same log with `Built` changed to `Replayed`, it reports the same with `(Replayed)`.

## Cost of measuring

`compare.sh` ran from 13:44:47 to 14:04:20 UTC: 1173 s of wall time, including the 950 s cold build.
The build lock was free at every phase. Normalizing the diffs and writing this file took a few
more minutes, which were not timed.

## Limits

- One run of each configuration on one machine. The times are single samples.
- `runcheck` reports `build did not complete` on the control logs, because check.sh's last line
  is its own failure message, not Lake's. Its other checks do not depend on that, and importers
  were required not to be Replayed. The extra requirement that importers be compiled in a
  completed build was not applied there. They were compiled anyway (8 and 7 modules).
