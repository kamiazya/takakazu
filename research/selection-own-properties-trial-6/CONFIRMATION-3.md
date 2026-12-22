# Preregistration: trial 6, a confirmation run of the fixed trial code, third registration

Status: **REGISTERED.** This file is registered only at the commit R3, D's child,
as described under [D1](#d1-the-commits) and [Registration](#registration-procedure). Later edits are only appended under
[Amendments](#amendments), each dated and marked "before results" or "after results".

Notation as in `T6/CONFIRMATION.md` ("CONFIRMATION.md") and `T6/CONFIRMATION-2.md`
("CONFIRMATION-2.md"): `T6` is `research/selection-own-properties-trial-6/`, and section names in
quotation marks are sections of CONFIRMATION.md unless another file is named.

## Relation to run 1, run 2 and the two earlier registrations

These records stay as written:

- **Run 1** (`52eec87`, `T6/results/RUN1.md`) is trial 6's registered run. Its verdict, **refuted
  as registered**, stands.
- **Run 2** (`ad89026`, `T6/results/RUN2.md`) is supplementary.
- **The first registration** (CONFIRMATION.md at `a2b0752`) **lapsed without a result** at FX1
  (`T6/results/CONFIRMATION-1-LAPSED.md`).
- **The second registration** (CONFIRMATION-2.md at R2 = `8abcd30`) was run once and is
  **Incomplete**: the machine restarted inside mutation K3, about 85 minutes after the start
  (`T6/results/CONFIRMATION-2-RUN.md`, recorded at REC2 = `38660b8`).

**This file is the third and last registration of the same confirmation.** The maintainer asked
for one more formal run under a new preregistration. The conditions:

- a warm build cache may be used, if its name and content are fixed;
- the evaluation criteria and the detection conditions stay unchanged;
- run 1's refutation and registration 2's Incomplete are kept;
- it must be shown that the cache causes no wrong reuse of a checked object and skips no needed
  check;
- if this run also fails to complete for an environmental reason, there is no further
  registration; the evidence and the gaps go back to the maintainer.

This file, like the first two registrations, registers a reproducibility check, not a rerun to
overturn run 1.

## What is identical to registration 2 (by reference, unchanged)

Every section of CONFIRMATION.md, as changed by CONFIRMATION-2.md's C1 to C6, applies to this
registration as written. The only exceptions are listed under [Changes](#changes). In particular,
these are unchanged and are not restated:

- **Criteria and rows.** Every criterion and every row of PREREGISTRATION.md (Amendment 0); the
  six critical pairs, the held-out K1, K2 and K3, the controls, the instruments, the counting rule
  and "Verdict, fixed in advance", as listed in CONFIRMATION.md, "Criteria kept unchanged".
- **Pinned inputs.** The pinned commits (main, E, E′, REG, T5, T5PREREG, T4PREREG, `52eec87`,
  `ad89026`, `dae0344`), the 41 trial-code blobs, `check.sh` (SHA-256 `6f1ce20a…`) and `run.sh`
  (SHA-256 `a2c9df59…`), the toolchain and Python lines, and `LEAN_NUM_THREADS=1`
  (CONFIRMATION.md, "Pinned inputs").
- **The fix.** FX1′ (CONFIRMATION-2.md, C1), FX2, FX3, and F with its registered lines
  (CONFIRMATION.md, "The four-line fix").
- **The rest of registration 2.**
  - The environment requirements E1 to E6 (C4) and the audit of C5.
  - The pre-run checks PR1 to PR3, including PR3's thresholds: 1000 MB free disk on each file
    system and 4 GiB of available memory.
  - The run: one invocation of `run.sh`, and the 350 MB stop inside it.
  - "K3", the "Decision rule" and its precedence, with refuted before Incomplete.
  - The re-run rule of `postrun.sh`: `postrun.sh` alone may be re-run after an environment stop;
    `run.sh` is never re-run.
- **The files of the earlier registrations.** The files of `confirmation/` and `confirmation-2/`,
  at the SHA-256 values of their registrations' tables. They are not changed, and
  `confirmation-3/prerun.sh` checks them again.

Nothing in this file loosens any of these. Every change below adds a way for the run not to start
or to be Incomplete, and none adds a way for a row to pass.

## Changes

### D1. The commits

- **D** = `55953fd2861dd3761a1e7b2a502c4ec1e8d78568` has the single parent **REC2** =
  `38660b855979691350433fd8dddb18a7e9afbc33`, and adds only `T6/CONFIRMATION-3.md` and files of
  `T6/confirmation-3/`. D was pushed as a draft, before the Status change, and nothing was run
  from it; it is not a registration.
- **R3** (this registration) has the single parent D. It changes only `T6/CONFIRMATION-3.md` and
  files of `T6/confirmation-3/` (those listed under [D2](#d2-the-scripts-and-files)). In
  CONFIRMATION-3.md, the title loses "(DRAFT)" and the Status line reads `Status:
  **REGISTERED.**` in place of `Status: **DRAFT, not registered.**`; `prerun.sh` checks both.
- The commits before it are fixed:
  - REC2's only parent is R2 = `8abcd3023fcc1d24bad3bbb2fa1b6da5a42aef41`, and REC2 changes only
    paths under `T6/results/`;
  - R2's only parent is L = `dd97768b056673ec4872e9736ae3c2fb4f783f1e`;
  - L's only parent is `a2b0752`, whose only parent is `dae0344`.
- These files are unchanged:
  - `confirmation/` since `a2b0752`;
  - `confirmation-2/` and `CONFIRMATION-2.md` since R2;
  - `CONFIRMATION.md` since L.
- **Where the earlier registrations name R or R2, this registration reads R3.** That covers the
  clean start at R3, the log `results/<R3>.log`, "R3 is on the remote research branch (pushed
  before the run)", and "R3's tree outside `T6/` equals `ad89026`'s".
- **The paths left out of the 41-blob comparison** are `results/`, `CONFIRMATION.md`,
  `CONFIRMATION-2.md`, `CONFIRMATION-3.md`, `confirmation/`, `confirmation-2/` and
  `confirmation-3/`. In the log's file list ("Decision rule"), the lines of those six non-results
  paths are removed before the comparison with run 2's 41 lines.

### D2. The scripts and files

`confirmation-3/prerun.sh` and `confirmation-3/postrun.sh` take the place of
`confirmation-2/prerun.sh` and `confirmation-2/postrun.sh`:

- **`confirmation-3/prerun.sh`** is `confirmation-2/prerun.sh` with these changes:
  - PR1 uses D1's commits and file lists;
  - the table check also reads files that are not yet committed (`git ls-files --cached
    --others`; the clean-start check still fails on any such file);
  - PR4 is added, between PR2 and PR3.
- **`confirmation-3/postrun.sh`** is `confirmation-2/postrun.sh` with step 0 (R-cache, D5) added,
  and with its output among the copies.

The report is `T6/results/CONFIRMATION-3-RUN.md`.

| File | Purpose | SHA-256 |
| --- | --- | --- |
| `confirmation-3/prerun.sh` | the pre-run checks PR1, PR2, PR4, PR3 of this registration | `61efccdee9408d4d206fccd642e55c418cb11dd2e5eac74c7938227c54bb3a6d` |
| `confirmation-3/postrun.sh` | after the run: R-cache, the log's SHA-256, F, the K3 analysis, the section comparison, copies into `results/` | `03c50f58800f619132077f52e443ca194004468ac9fdc15c0c82345ffe04a589` |
| `confirmation-3/cachecheck.py` | the manifest of the cache and the checks (a), (b) and R-cache | `253ff4d4af359b4497e4223fe64a0b63da47b0e41c1494cc08c55da82908d851` |
| `confirmation-3/LakeHash.lean` | Lake's own hashes of a source text and of an artifact (`import Lake` from the toolchain only) | `4aed457ec3ba4f20bf05d856943fd74c0f708b18546ccd36ca3ee14dec727114` |
| `confirmation-3/make-cache.sh` | how the cache was produced (run once, before registration) | `88329a9349d34c00adda192972b685f747e4829594fb0153d7113570ca843701` |
| `confirmation-3/cache-manifest.txt` | the content manifest of the cache | `86747ca8c4a0b4c0ce904cd434bacec82b451a786db360601b072429ad49f54b` |
| `confirmation-3/fresh-clone-prerun.txt` | the record of the pre-registration test in a fresh clone | `b837cacc937037ccabb96cb3f64512f32c6a2f5f50f39532a1a791332cd4a75b` |

### D3. The cache (a pinned input)

**Name and location.** `TRIAL_CACHE_HOME` must be **`/home/user/t6c3/t6c3-cache-Ep-b64ae72`**: a directory named
`t6c3-cache-Ep-b64ae72`, outside the clone and outside the session's scratch area (which a restart
or a cleanup can clear). It was built in the scratch area and then moved there with `mv` alone; after
the move, `cachecheck.py manifest` of it equals `cache-manifest.txt` (`cmp`, exit 0). Its name,
location and content are fixed.

**How it was produced.** `confirmation-3/make-cache.sh` was run once, before registration, on
2026-12-22. It did the following:

1. It extracted the tree of the pinned, unmutated **E′** (`b64ae728…`) by `git archive` into a
   new directory. That tree has no `.git`, no `.lake` and no trial directory.
2. It ran **`lake build`** there, with `LEAN_NUM_THREADS=1`, no `LAKE_` variable set, and no Lake
   artifact-cache directory present. This builds the default target of the root package
   (`Evidentc`, every module of the library) and the modules of `std` (package `evident`) that it
   imports. It is the build of comb Ep's first step.
3. It moved the two build directories Lake wrote, `.lake` and `std/.lake`, into
   `t6c3-cache-Ep-b64ae72/.lake` and `t6c3-cache-Ep-b64ae72/std/.lake`, and deleted the rest of
   the tree.

The build finished with exit 0 in 649 s: `Build completed successfully (251 jobs)`, with 124
`Built` lines, 0 `Replayed` and 0 `error:` lines. No other source was built into the cache: no
main, no E, no mutant, no probe and no trial package. Only this summary of the build log is
recorded.

**What it holds.**

- **Size and count.** 992 regular files, 126 MB (`du -sm`: `.lake` 115 MB, `std/.lake` 11 MB).
  They are the `.olean`, `.ilean`, `.c`, `.setup.json`, `.trace` and `.hash` files of 124
  modules: 113 of `Evidentc` and 11 of `std`.
- **The manifest.** `confirmation-3/cache-manifest.txt` has one line `<SHA-256>  <path>` per
  regular file, with the path relative to the cache directory, sorted by bytes. It has 992 lines,
  and its SHA-256 is **`86747ca8c4a0b4c0ce904cd434bacec82b451a786db360601b072429ad49f54b`**.
- **The layout.** The cache holds `.lake` and `std/.lake`. It has no symbolic link, no special
  file and no empty directory.

**Why building E′ before registration previews nothing new.** The cache build elaborates E′'s
library, as Amendment 0 (`amendment-0/logs/build-Ep.log`), run 1, run 2 and the analysis already
did. Its outcome (exit 0) was known before. It builds no trial module, runs no
`tests/library/check.sh`, and applies no mutation. CONFIRMATION.md ("Registration procedure",
step 1) lists what may be built before the run. This build is the same as those, and it is
recorded here.

**What the run does with it.**

- **During the run.** `check.sh` moves the cache into each worktree and back (`cache_to`,
  `cache_return`) and lets Lake update it. Its content after the run therefore differs from the
  manifest. That difference is expected and is recorded only.
- **Before the run.** The manifest is checked once, in PR4, immediately before `run.sh`.
- **If the cache is lost or changed before the run.** `prerun.sh` refuses (PR4). The cache cannot
  be rebuilt byte for byte, because the traces hold the absolute path of the build and their logs
  carry timings. Its loss is therefore handled by the completion rule (D6); the cache is not
  re-made under this registration.

**A finding about registration 2's slow run (observation, post hoc; it changes no criterion).**
Registration 2's `TRIAL_CACHE_HOME` was an empty directory with no `std/` in it. So `check.sh`'s
`cache_return`, at every step, failed to move `std/.lake` back. The partial log shows this at
lines 160, 278, 812, 870, 950, 1022, 1080 and 1138:
`mv: cannot move '<trial>/.work/<w>/std/.lake' to '<cache>/std/.lake': No such file or
directory`. The std build was then deleted with each worktree, and every step recompiled `std`
and the about 100 library modules above it. The mutation steps L6, L7, L8, K1 and K2 each took 12
to 15 minutes; in run 2, with a warm cache, each took about 2 s. The registered cache has
`std/.lake`, so `cache_return` can move it back. PR4 checks this layout.

### D4. PR4, the cache checks (before the run; they produce no outcome rows)

PR4 runs between PR2 and PR3. Like PR1 to PR3, it builds no trial module, elaborates no
registered row and no mutant, and does not run `check.sh`. It only reads the cache: the probe
works on a copy under `TRIAL_TMPDIR`, which is deleted before PR3.

- **PR4.1, Lake fetches nothing from elsewhere (environment).**
  - No `LAKE_` environment variable is set, and no `ELAN_` variable (`ELAN_HOME` and
    `ELAN_TOOLCHAIN` would move the toolchain and the Lake cache directory that PR4.1 looks for).
  - Lake's artifact-cache directories do not exist: `~/.elan/toolchains/leanprover--lean4---v4.36.0/lake`
    and `${XDG_CACHE_HOME:-~/.cache}/lake`. Both are checked again at the end of PR4.
  - E′'s lakefiles do not configure the artifact cache (pinned).
- **PR4.2, the cache is the registered one.**
  - `TRIAL_CACHE_HOME`'s name is `t6c3-cache-Ep-b64ae72`, and it is `/home/user/t6c3/t6c3-cache-Ep-b64ae72` (environment).
  - `confirmation-3/cache-manifest.txt` has the SHA-256 above.
  - The manifest of `TRIAL_CACHE_HOME`, computed by `cachecheck.py manifest`, equals it byte for
    byte. The cache's top level is exactly `.lake/build` and `std/.lake`.
- **PR4.3 (b), no output in the cache was produced from any mutated source.** E′ is extracted by
  `git archive`. The six registered mutations are applied by the pinned `tools/mutate.py` to copies
  of E′'s `Select.lean` (text only; nothing is built). The probe text (PR4.4) is written. Then
  `confirmation-3/LakeHash.lean` computes **Lake's own hashes**: `Lake.Hash.ofText` of each source,
  as `Module.recFetchInput` hashes it, and `Lake.computeFileHash` of each artifact. Then
  `cachecheck.py traces` checks:
  - for each of the 124 module traces in the cache, the recorded hash of its source equals Lake's
    hash of that file at E′, and the trace's `Module.name` is that module;
  - no trace records the hash of any of the six mutated texts or of the probe text, and those
    seven hashes are distinct;
  - each `.hash` file holds Lake's hash of its artifact (Lake trusts these files, `fetchFileHash`);
  - each output a trace names (`<hash>.olean`, `.ilean`, `.c`) is the hash of the artifact on
    disk;
  - no path of the cache belongs to a trial package (`OfferTrial`, `research/`), and every trace is
    of a module of `evidentc` or `evident`.
- **PR4.4 (a) and (c), on a copy of the cache.** The cache's `.lake` and `std/.lake` are copied
  (`cp -a`) into the extracted E′ tree.
  - **The cache is complete for E′ (a).** `lake build --no-build` exits 0 and compiles nothing:
    every target of E′ is up to date by Lake's own check.
  - **The probe change.** These lines, which are no registered mutation, are appended to
    `Select.lean`: a blank line, `namespace Evidentc.Realization`, a blank line,
    `def trialCacheProbe : Nat := 0`, a blank line, `end Evidentc.Realization`.
  - **A changed source is recompiled with every module that imports it (a).** `lake build` exits
    0, and `cachecheck.py probe` checks that the modules it compiled (`] Built <module>`) are
    exactly `Evidentc.Realization.Select` and every module of E′ that imports it, directly or not.
    The importers are read from the `import` lines of E′'s sources.
  - **The changed text was re-elaborated, not read from the cache (c).** After the probe build,
    the copy's trace of `Select` records Lake's hash of the probe text, not E′'s.
  - **The cache is unchanged by all of this.** Its manifest equals `cache-manifest.txt` again.

PR4 elaborates E′'s `Select` with one added definition, and the modules importing it. That library
code is E′'s, which the cache build already elaborated. No trial module, no mutated text and no
registered row is built or elaborated. The probe build is also the measurement of a
single-change rebuild (see [Time and disk](#time-and-disk)).

**Failures.**

- **Environment (correctable).** A failure of PR4.1's environment items or of the cache's name may
  be corrected, and the pre-run checks repeated, since no outcome is observed.
- **Not correctable.** Any other PR4 failure means the registered cache is lost, changed, or does
  not behave as argued below. This registration then **lapses without a result**. There is no
  fourth registration (D6).

### D5. R-cache, a post-run check of the run's own build logs (registered; it can only make the outcome Incomplete)

`confirmation-3/postrun.sh` step 0 runs `cachecheck.py runlogs` on the run's `out/` and prints
`R-cache: HOLDS` only when all of these hold:

- in each of the six mutation steps, `out/<k>/build.log` shows Lake compiling
  `Evidentc.Realization.Select`, by a `Built` or a failing `Building` line, and has no `Replayed`
  line for it;
- tool E's self-test build of its scratch change (`out/selftest-scratch-build.log`), comb Ep's
  library build (`out/Ep/build.log`) and P1b′'s build at E (`out/E/build.log`) show the same;
  comb main's build is not checked, since main's `Select` is rightly replayed there from tool E's
  self-test at the same text;
- a trial package build log exists for comb main, comb Ep and every mutation with which the
  library built;
- in each trial package build log, `OfferTrial.T5Cands` and, except at main, `OfferTrial.T6` and
  `OfferTrial.T6Scratch` are compiled, and no `OfferTrial` module is replayed.

If R-cache does not hold, **the confirmation is Incomplete** unless it is refuted. R-cache never
turns a FAIL or an Incomplete row into a PASS. It reads files that the run wrote and observes no
new outcome. Checked before registration (tool):

- on run 2's `out/`, every line is OK (exit 0), as it must be, since run 2's rows are known;
- on a copy in which L6's `Building … Select` was changed to `Replayed`, and `T6Scratch`'s `Built`
  to `Replayed`, the check printed `BAD` for both (exit 1).

### D6. Completion rule (decided in advance; there is no fourth registration)

- **If `run.sh` stops before its summary** for any reason (a machine restart, a killed process, the
  350 MB stop, or any other environment event), the confirmation is **Incomplete**. The partial log,
  the console and the disk record are kept, and the report says where the run stopped. `run.sh`
  is not run again.
- **If the pre-run checks fail on anything but a correctable environment item** (PR1's pinned
  inputs, PR2, or PR4 beyond D4's environment items), the registration lapses without a result.
- **In either case, no fourth registration is made.** The evidence and the gaps are organized and
  returned to the maintainer.
- `postrun.sh` alone keeps its registered re-run rule.

## Why the cache causes no wrong reuse and skips no needed check

This section argues from how Lake 5.0.0 (the pinned toolchain's, source under
`~/.elan/toolchains/leanprover--lean4---v4.36.0/src/lean/lake/Lake/`) decides what to rebuild.
PR4 and R-cache test the argument; they do not replace it.

**How Lake decides (read from the source; tested by PR4).**

- **The source hash.** For each module, Lake reads the source file and hashes its text at every
  build (`Build/Module.lean`, `Module.recFetchInput`: `hash := .ofText contents`). The source hash
  is never read from a cached `.hash` file.
- **The input hash (`depHash`).** The module's input hash mixes, among others:
  - that source hash;
  - the hashes of the artifacts of its imports, transitively (`importAllArts`);
  - the toolchain line, the options, the module name and the package id.
  The captions, absolute paths included, are labels only and do not enter the hash. Two
  observations are consistent with this. Run 2's replays across worktrees at different paths;
  and, observed before registration, two traces of `Evident.Verification.Assurance` built at two
  different paths, which hold the same `depHash` (`9474d2c82f6c4dea`).
- **When a module is reused.** A module is up to date only when the saved trace's `depHash` equals
  the new one and its artifacts exist (`Build/Common.lean`, `checkHashUpToDate'`; modification
  times count only with `--old`, which `check.sh` does not pass). Otherwise Lake compiles it again
  and writes a new trace (`Module.recBuildElabArts`, `fetchCore`).
- **The artifact cache.** Lake's artifact cache is readable by default but stores nothing by
  default (`Config/Monad.lean`). With no `LAKE_` variable and no cache directory (PR4.1), there is
  nothing to fetch.

**What follows for each kind of checked object in `check.sh`.**

- **Mutants.** Each mutation step makes a new worktree `.work/<k>` of E′. The clean start
  guarantees none exists. `tools/mutate.py` changes `Select.lean`, and the new text has a hash
  different from E′'s (PR4.3 shows this for the six registered texts). The trace of `Select` in
  the cache therefore cannot match, and Lake compiles the mutated `Select.lean`. The error set
  (`tools/errset.py`) is read from that compilation's log. The cache holds no output of any
  mutated text (PR4.3). So no mutant's result can come from the cache: a mutant's text could
  match a trace only if that same text had been built before, and each mutant is built once, in
  its own step. If the mutated `Select` builds, every importer of it is compiled again, because its
  imports' artifact hashes changed (PR4.4 shows this for a probe change). If it fails, its
  importers are not built, as in every earlier run.
- **The trial package.** The negation, selectivity, soundness, `StmtEq`, COR, NCOR, guard, B, D,
  W and P50 rows live in the trial package. `check.sh` builds it in `<worktree>/T6`, which
  `trial_package` and `mutation` first delete and re-create (`rm -rf`; `tools/package.py`). The
  cache never holds a trial package's build: `check.sh` moves only `<worktree>/.lake` and
  `<worktree>/std/.lake`, and PR4.3 shows that the registered cache has no trial path. So every
  trial theorem is elaborated in the run, at every step that builds the package. R-cache confirms
  this from the run's own logs.
- **The library rows (P10, the shards, tool E).**
  - **Where `Select` is re-elaborated.** The steps run in the order main → E′ → E → mutants, and
    `Select.lean` differs between those trees. So `Select`, and every module that imports it, is
    compiled again at comb Ep and at P1b′, as in runs 1 and 2. In particular the five theorems
    are re-elaborated in the run.
  - **What is replayed rather than re-elaborated.** Library modules that do not import `Select`
    are replayed from the cache when their trace matches. Their outputs were produced from E′'s
    identical sources (PR4.3) when the cache was built. This is how CONFIRMATION.md already
    registered the cache ("The build cache `TRIAL_CACHE_HOME` may be warm. Lake's trace hashes
    decide what is rebuilt"), and it is how runs 1 and 2 ran.
  - **`tests/library/check.sh` and tool E.** These read the environment of the built oleans
    (`#print axioms`, tool E's statement records). They read it from whatever Lake produced or
    kept, which is E′'s.
  - **So nothing is skipped.** Every check of `check.sh` runs, on outputs that are E′'s or that
    the run itself produced.

**Assumptions (not proven here).**

- **Hash collisions.** Lake's hashes are 64-bit and not cryptographic. A collision between a
  mutated text and E′'s text would make Lake reuse an output. PR4.3 shows that no such collision
  exists for the six texts, and R-cache checks from the run's logs that each mutated `Select` was
  compiled.
- **A file changed by hand.** If an artifact were changed without its trace and `.hash`, Lake
  would not notice. PR4.2 rules this out for the cache's bytes before the run. During the run,
  only `check.sh` and Lake write to the cache.
- **The reading of Lake's source.** It is a reading of the cited functions, not a proof about
  Lake. PR4.4 and R-cache test its consequences on this machine.

## Time and disk

**Measured before registration.**

- **The cache build.** 649 s, cold, single-threaded.
- **The cache.** 126 MB, 992 files.
- **The probe.** On a copy of the cache, `lake build --no-build` at E′ exited 0 and compiled
  nothing (`All targets up-to-date`). The single-change rebuild after the probe change compiled 4
  modules (`Select` and its 3 importers) in 4 to 5 s (see the fresh-clone record). The whole
  `prerun.sh` took about 10 to 30 s.
- **Each mutation step compiles less than the probe.** A mutation step compiles the mutated
  `Select` (1.9 to 2.9 s in earlier runs). When `Select` fails, nothing above it is compiled. So
  each mutation step should take seconds, plus the trial package (about 1 minute) when the library
  builds.

**Estimate for the run (not a guarantee).** Run 2, with a warm cache, took 3 to 4 minutes from
integrity to summary. The registered cache differs from run 2's in holding only E′, so main's
`Select` and `SelectControls` are compiled once at tool E's self-test and once at comb main (a few
seconds each; main's `std` sources equal E′'s). The estimate is **5 to 15 minutes**. Registration 2
took over 85 minutes because of the `std/` defect described under D3.

**Disk.**

- **PR3.** PR3 is unchanged: at least 1000 MB free on `/`, on the checkout, on `TRIAL_CACHE_HOME`
  and on `TRIAL_TMPDIR` when `prerun.sh` ends.
- **What the run takes.** In runs 1 and 2, free disk fell by 143 and 146 MB from the first probe
  to the lowest point. Tool E's self-test copies the root `.lake`, 115 MB here. In registration 2,
  with the `std/` defect, it fell by 283 MB.
- **What remains.** From 1500 MB (below), the run is expected to stay above 1200 MB, and from PR3's
  1000 MB above 700 MB; both are well above the 350 MB stop.
- **The probe.** PR4's probe takes about 145 MB of disk under `TRIAL_TMPDIR` for the copy and the
  tree. It frees that space before PR3 measures.
- **Operational precondition (not a change of any threshold).** The run is started only when at
  least **1500 MB** are free on `/` (`df -P -m /`) right before `prerun.sh`. PR3's registered
  threshold stays 1000 MB, and the 350 MB stop inside the run is unchanged; the 1500 MB margin
  only makes an environment stop less likely. With the cache in place at its location, about
  1637 MB were free when this was written.

## Nothing is loosened

Compared check by check with CONFIRMATION-2.md's "Nothing is loosened":

| Check in registration 2 | Here |
| --- | --- |
| Every pre-run and post-run check of registration 2 (PR1 to PR3, F, the re-run rule) | same, with D1's commits; stricter: three more commits constrained (REC2 limited to `results/`, D and R3 to this registration's files), and R3's Status checked |
| The table check of `confirmation-2/` and `confirmation/` | same, and `confirmation-3/` against this file's table |
| The 41 trial-code blobs; the log's file list | same, with `CONFIRMATION-3.md` and `confirmation-3/` left out as well |
| The build cache: "may be warm", recorded only (CONFIRMATION.md, "Clean start") | stricter: one named cache, byte for byte, checked by PR4 |
| — | new: PR4 (the cache, the absence of mutated outputs, the probe) |
| — | new: R-cache (the run's own logs) |
| CONFIRMATION.md, "Registration procedure", step 1: "Nothing beyond run 2 and the analysis is built before the run" | **exception, stated here:** before registration, E′ was built once more for the cache (D3), and PR4 builds, on a copy, E′ with one added definition `trialCacheProbe : Nat := 0` in `Select.lean` (the probe; again in every `prerun.sh` attempt). Why neither previews a registered row: both elaborate only E′'s library code, whose build at E′ Amendment 0, run 1, run 2 and the analysis had already shown; the probe adds a definition no row uses, and compiles only `Select` and its 3 importers; no trial module, no mutated text, no `tests/library/check.sh`, no tool E and no registered row is built or run, and only exit codes and the list of compiled modules are read |
| — | new: the completion rule D6 |

The verdict, the decision rule, F, every row and every criterion of PREREGISTRATION.md are read
from CONFIRMATION.md unchanged. The decision rule gains one more condition for "Confirmed",
R-cache holds, and one more cause of "Incomplete", R-cache fails. Neither can produce a PASS.

## Registration procedure

1. **Commit and push.** Commit R3 as D's only child, with exactly the files of D1, and with this
   file's title and Status changed as D1 says and nothing else edited. **R3's commit SHA is the
   registration.** Push R3 to the research branch before the run.
2. **Disk.** Start only with at least 1500 MB free on `/` (see [Time and disk](#time-and-disk));
   PR3's threshold is unchanged.
3. **Check and run.** In a **fresh clone** of the remote at R3:
   - run `git config core.abbrev 7`;
   - from `T6/`, in a shell with no `GIT_`, `LAKE_` or `ELAN_` variable set, run
     `LC_ALL=C LEAN_NUM_THREADS=1 TRIAL_CACHE_HOME=/home/user/t6c3/t6c3-cache-Ep-b64ae72 TRIAL_TMPDIR=<abs> confirmation-3/prerun.sh`;
   - if it prints `PRERUN: PASS`, run `LC_ALL=C ./run.sh` once, at once, from the same shell,
     with no other Lean build running on the machine.
4. **After the run.**
   - Run `LC_ALL=C confirmation-3/postrun.sh`.
   - Write the report `results/CONFIRMATION-3-RUN.md`, giving the outcome under the decision rule
     with R-cache, or under D6.
   - Commit the report with the log and the copies that `postrun.sh` makes, in one commit whose
     parent is R3 and which changes only `T6/results/`.

## Checked before registration (fresh clone)

The last test was made on 2026-12-22 on a **local, simulated R3**, never pushed:

- **The clone.** A clone made with `git clone --no-local --no-checkout` of the working
  repository. D was fetched into `FETCH_HEAD` and checked out detached, and no branch was made.
  `origin` was set to the public repository, which answers with D as the research branch's head.
  `core.abbrev` was 7, and `http.sslCAInfo` was set in the clone. No `GIT_`, `LAKE_` or `ELAN_`
  variable was set.
- **The simulated R3.** A local commit `d242b245649718a76927b79fa8b151c09cf064e1`, D's only child,
  made in the clone only and deleted with it. It held this file and `confirmation-3/` as they then
  stood, with the title and Status changed as D1 says. One difference from R3: in place of the
  record below, it kept D's `fresh-clone-prerun.txt` (SHA-256 `0d67f3a2…`) with that hash in its
  table row, since a record cannot hold its own hash. So R3's SHA and R3's record differ from the
  simulated ones; the record names the simulated commit as `HEAD (R3)`.
- **The cache and the disk.** `TRIAL_CACHE_HOME` was the registered cache at its registered
  location. Free disk was 1603 MB when PR3 measured.

| Attempt | Result | Failing checks |
| --- | --- | --- |
| as recorded (`prerun-20261222T075512Z`, simulated R3) | `PRERUN: FAIL (1)`, 72 PASS | "R3 is on the remote research branch" only (the simulated R3 was never pushed) |
| uncommitted files at REC2, after the first review's fixes (`prerun-20261222T075056Z`) | `PRERUN: FAIL (4)`, 66 PASS | R3's two commit checks; the two clean-start checks (untracked files) |
| the same, cache in the scratch area (`prerun-20261222T074117Z`) | `PRERUN: FAIL (8)`, 60 PASS | the same four; the four 1000 MB checks of PR3 (668 MB free) |
| earlier, by mistake: `core.abbrev` not set, `origin` the local repository (`prerun-20261222T073912Z`) | `PRERUN: FAIL (12)` | the same eight; E1 and E2 (the blob ids abbreviated to 8 characters); the two remote checks |

**What the failure means.** It needs the pushed R3. Every other check passed on the simulated
R3, among them D's and R3's commit and file checks, R3's Status check, the clean start, PR3, the
`ELAN_` and location checks of PR4, and:

- PR1 (FX1′, the 41 blobs, E1 to E6, and the tables of `confirmation/`, `confirmation-2/` and
  `confirmation-3/`) and the parse-only gate of PR2 (exit 0);
- **every check of PR4**:
  - the cache's manifest equals `cache-manifest.txt` (992 files, `86747ca8…`), before and after the
    probe;
  - (b): Lake's hashes of 503 files; 124 traces on E′'s sources; 372 `.hash` files; no mutated or
    probe hash, the seven being distinct; no trial path;
  - (a): `lake build --no-build` exit 0, `All targets up-to-date (251 jobs)`; then the probe build,
    exit 0 in 4 to 5 s in each attempt, compiled exactly the 4 modules `Select`,
    `SelectControls`, `Offer` and `OfferExamples`, which are `Select` and its importers at E′;
  - (c): the copy's trace of `Select` then records the probe text's hash `966c527c1ad6caa7`, not
    E′'s `97fabcf45326d769`.

The output of the attempt on the simulated R3 is `confirmation-3/fresh-clone-prerun.txt`, redacted as the
script redacts. `run.sh` and `postrun.sh` were not run.

**Negative controls of the tools (checked before registration (tool)).** Each was run on copies,
never on the cache:

- `cachecheck.py traces` with E′'s hash of `Select.lean` replaced by M6's printed `BAD` for the
  source check (exit 1);
- on a one-trace copy whose `Select` trace records M6's hash, it printed `BAD … records the hash of
  a mutated or probe text` (exit 1);
- `cachecheck.py probe` on the probe log with `SelectControls` removed, or with a `Built
  Evidentc.Realization.Plan` line added, printed `BAD` (exit 1 each);
- R-cache: see D5.

## Amendments

(none)
