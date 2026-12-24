# Pinned-cache kit (research prototype)

A prototype of ANALYSIS.md 4.4 option (a), a separately pinned main cache, and of prototype 2.
It is a local research harness. It is not a CI cache, and it uses no Lake artifact cache:
`pin.sh` and `use.sh` refuse when Lake's artifact cache directory exists, and no `LAKE_` or
`ELAN_` variable may be set. It reuses trial 6's recipe (`confirmation-3/make-cache.sh`:
`git archive` → `lake build` → move `.lake` and `std/.lake`), its manifest of every cache file,
its probe (PR4.4) and its import-graph reading (`cachecheck.py`), and trial 6's launcher design
(`ANALYSIS-2.md`, "Design").

| File | What it does |
| --- | --- |
| `pin.sh CHECKOUT OUTDIR` | Archives the checkout's HEAD to `<parent of OUTDIR>/cache-kit-build-<commit>`, runs `lake build` once, moves `.lake` and `std/.lake` into OUTDIR, and writes `OUTDIR/manifest.txt`, `build.log` and `pin.log`. The manifest step refuses unless the cache holds exactly the expected modules (below). |
| `verify.sh OUTDIR CHECKOUT MANIFEST_SHA256` | MANIFEST_SHA256 is the registered digest that pin.sh printed. The manifest's bytes are read once, hashed against it, and then parsed. verify.sh exits 1 with a `BAD` line per difference when anything differs from the manifest. That covers the commit, the checkout root, the toolchain line, the hashes of `lean-toolchain` and `lake-manifest.json` (and std's), the toolchain binaries, the expected modules, and the set and SHA-256 of every cache file. It also refuses a symbolic link anywhere in the cache (OUTDIR, `.lake`, `std`, `std/.lake`, `manifest.txt`, or any depth), a `build.log` or `pin.log` that is not a regular file, a tracked change in the checkout, an untracked or ignored build input in the checkout (below), a `LAKE_`/`ELAN_` variable, a trial path in the cache, and an elan that resolves `lake` to another toolchain directory. No difference can be listed and explained instead of refused. |
| `use.sh [--no-replay] OUTDIR CHECKOUT MANIFEST_SHA256 [LOG]` | Runs `verify.sh`, then copies the cache in. It then hashes the copy (`cachekit.py verify-copy`) against the same registered manifest, refusing on any difference, missing file, extra file or link inside the copied `.lake` trees (a link at `CHECKOUT/std` itself is not refused there; only `verify.sh`'s `git status` would stop it), so a change of the cache between the verification and the copy is refused. Next it runs `lake build`, the post-run log check (a Lake build section that succeeded, and no `Built`/`Building` line for any pinned module) and `verify-copy` of the working tree again, so a file of the copy that the build changed or replaced is refused. Unless `--no-replay` is given, it then runs the kernel replay (below), which is on by default for producing evidence. At the end it runs `verify-copy` of the working tree once more and `verify.sh`. Under launch.sh it then writes the success stamp `TRIAL_TMPDIR/use.ok` ("Launch"). |
| `launch-guard.sh [-- CMD...]` | Refuses to start unless each of `CACHE_DIR`, `CACHE_MANIFEST_SHA256`, `CHECKOUT` and `PKG_DIR` is set and non-empty, the cache directory and its `.lake` exist, the manifest has the registered SHA-256, and `CHECKOUT/PKG_DIR` does not exist. If all of that holds, it runs CMD under `env -i` with only those variables and HOME, PATH, LC_ALL, LEAN_NUM_THREADS and RUSTUP_TOOLCHAIN. |
| `launch.sh RUN_ENV RUN_ENV_SHA256 --preflight-only \| -- CMD...` | The one launch command. `run.env` holds `KEY=VALUE` lines from a fixed allowlist, and its digest is pinned. launch.sh refuses on a digest mismatch, a key outside the allowlist, a repeated or missing key, or `REQUIRE_CACHE` other than 1. It then starts `prerun.sh` under `env -i` with only the file's lines. |
| `prerun.sh` | Started by launch.sh only. It runs launch-guard.sh and verify.sh, then writes the stamp `TRIAL_TMPDIR/prerun.ok` (run.env digest, HOME, PATH, `lean --version`, HEAD, manifest digest, time), or continues from a preflight's stamp of the same run.env. It then runs `stampcheck.sh`, the command, and the post-run checks ("Launch"). |
| `stampcheck.sh` | The run's preamble, run before any outcome line. It re-verifies run.env's digest against the pin and the stamp, checks each variable's value, HOME, PATH, `lean --version` and HEAD against the stamp, and (with `REQUIRE_CACHE=1`) the cache's digest and `verify.sh`. It exits 4 on any mismatch. |
| `probe.sh OUTDIR CHECKOUT MANIFEST_SHA256 MODULE SCRATCH` | Prototype 2 check 2, check 4's controls, and one real failing build; see below. |
| `cachekit.py` | Manifest, comparison, `verify-copy` (exact), `verify-after` (pinned files unchanged, new files listed), `logcheck` (no pinned module rebuilt) and `runcheck` (after a change), run with `python3 -I`. Its docstring defines the log format it reads (`LOG_FORMAT`). |
| `selftest.sh OUTDIR CHECKOUT SCRATCH OTHER_OUTDIR SHA256 OTHER_SHA256` | Runs the negative controls on hard-linked copies of the cache, on scratch worktrees and on scratch run.env files. It never writes OUTDIR. OTHER_OUTDIR is a cache pinned at another commit with the checkout at the same root. The controls that run use.sh put a fake `lake` first on PATH, which only prints Lake's success end line (and, for one control, first replaces a copied `.olean`); no control runs Lean. use.sh refuses while another `lake` or `lean` process runs, so the selftest needs the build lock. |
| `compare.sh`, `measure.py`, `normalize.sh` | The before/after comparison against `tests/library/check.sh` (`records/COMPARISON.md`). `normalize.sh` is the only normalization applied before the diff. It replaces the position n of a Lake job line, one that starts with a Lake icon (`✔`, `⊘`, `ℹ`, `⚠` or `✖`, from the Lake v4.36.0 source), a space and `[n/m] <verb>`, and keeps the total m, the verb and the module. A `[a/b]` after any other first word (for example `info: [117/118]`) or elsewhere on a line is kept. In the recorded logs only `✔`, `⚠` and `✖` occur. |

A manifest is a set of lines. Every line is significant:

```
format cache-kit-manifest 3
commit <40 hex>
checkout-root <absolute real path of the checkout it was pinned for>
lean-toolchain <line>
meta <sha256>  lean-toolchain | lake-manifest.json | std/lean-toolchain | std/lake-manifest.json
toolchain <sha256>  bin/lean | bin/lake | lib/lean/libleanshared.so | lib/lean/libLake_shared.so
module <Name>                                      (every expected module, below)
file <sha256>  <path under .lake or std/.lake>     (every regular file: .olean, .ilean, .trace, .c, .hash, ...)
```

Format 2 (no `module` lines) is refused by `verify.sh` (`format differs`). The manifest files
committed in `records/` (`manifest-b680e47.txt`, `checks-2-4/manifest-fee578c.txt`) are format 2;
`pin-1.txt` and `pin-2.txt` report the digest of format 1 manifests, which are not committed.
None of these digests verifies with this kit; a cache pinned then must be pinned again.

## Expected modules

- The `module` lines are written at pin time: the modules of the libraries `Evident` and
  `Evidentc` that `tests/library/boundary.py modules` finds from the checkout's files
  (`EXPECTED_LIBRARIES` in cachekit.py). `EvidentStd` is left out because pin.sh's `lake build`
  at the root does not build it (records/COMPARISON.md, "Finding"). At `b680e47` this list
  equals the 123 modules with a `.trace` in the recorded manifest.
- The manifest step (pin.sh) and `verify.sh` both refuse unless the modules with a `.trace`
  under `build/lib/lean` in the cache are exactly these, each with a `.olean`
  (`expected module not in the cache`, `module in the cache but not expected`).
- `verify.sh` recomputes the list from the checkout and compares it with the `module` lines, so
  a manifest that lists fewer modules and is registered with its own digest is refused too.
- The list is read from the checkout's own boundary.py, at the pinned commit (verify.sh refuses
  a tracked change). A commit whose boundary.py has no `modules` command cannot be pinned.

## Paths

**A cache is valid only for the checkout root it was pinned for, and its manifest is
reproducible only for the same parent path.**
- Observed: in every pin recorded here, each `.trace` file held the absolute build path, in the
  logged command. `pin.sh`
  builds at `<parent of OUTDIR>/cache-kit-build-<commit>`. Pins of one commit into the same
  parent therefore have byte-identical manifests: this happened three times (records). Pins
  under different parents have different `.trace` hashes.
- Observed as well: 21 of the 125 `.olean` files of a build of the offer-narrowing branch held the
  absolute path of the checkout (checked with `grep -a` on each file). A build at another path
  therefore gives other `.olean` bytes, not only other `.trace` files.
- The manifest records the checkout root (`checkout-root`), and `verify.sh` refuses any other
  root, even one at the same commit. To use a cache again, re-create the checkout at the same
  path (`git worktree add --detach` after removing the old one).
- This is a rule of the kit, not a measured need of Lake. A cache built at one path was reused
  in a checkout at another path with no module rebuilt (`records/use.log`). That observation is
  consistent with trial 6's reading of the Lake source, that paths do not enter `depHash`; this
  kit did not verify that reading.

## Kernel replay (`cachekit.py replay`)

- A restored `.olean` is used as Lake left it, and the kernel does not check its declarations
  again during `lake build`.
- Another lane's experiment showed two things, which this kit cites and does not reproduce:
  - such a file can hold a declaration that the kernel never checked;
  - `#print axioms` and an ordinary leanchecker run on importing modules both miss it.
- The replay therefore runs `lake env leanchecker --fresh <Module>` once per pinned module,
  sequentially, in the checkout.
- Any nonzero exit fails the run. A death by a signal is reported as a crash and fails too.
- `records/` gives its time and peak memory on main.
- `probe.sh` runs the negative control on a scratch copy only, with verify bypassed: one flipped
  byte in a cache `.olean` must make the replay fail.
  - It did not fail for a flip at the middle of the file, so the probes report FAIL.
  - A sweep of seven offsets caught 3 of them (`records/COMPARISON.md`, "Kernel replay").
  - The replay is a kernel check, not a byte-integrity check; integrity rests on the manifest.
- On main the replay took 10762.9 s for the 123 modules, more than one use saves. Running it
  once per pin instead of once per use is not implemented.

## Launch (`launch.sh`, `prerun.sh`, `use.sh`)

- **Preflight.** `--preflight-only` needs an empty `TRIAL_TMPDIR`. It writes `prerun.ok` and
  `preflight.ok` (run.env's digest and the SHA-256 of `prerun.ok`). A later run continues from
  it only when `TRIAL_TMPDIR` holds exactly these two files, both carry this run.env's digest,
  and `prerun.ok` is the one the preflight wrote; `preflight.ok` is then renamed
  `preflight.used`. A run with another run.env, a deleted or replaced `prerun.ok`, a second
  preflight and a second run are refused. A run without a preflight needs an empty
  `TRIAL_TMPDIR`.
- **The run used the cache.** After the command exits 0, prerun.sh fails the run (exit 5)
  unless `TRIAL_TMPDIR/use.ok` exists and names this run.env's digest, `CACHE_MANIFEST_SHA256`,
  `CACHE_DIR`, `CHECKOUT` and the SHA-256 of this run's `prerun.ok`. use.sh writes it as its
  last step, only under launch.sh and only when every step passed. So `launch.sh ... -- true`
  fails, and so does a `use.ok` copied from another launch or naming another cache, checkout
  or manifest digest.
- **The working tree after the run.** prerun.sh then runs `cachekit.py verify-after` on
  `CHECKOUT`: every `file` line of the manifest must still hold in `.lake` and `std/.lake`, byte
  for byte (no pinned file removed, replaced or altered). The command may create files the
  manifest does not list (check.sh's `lake build` in `std/` writes the `EvidentStd` modules
  into `std/.lake`); each is printed as `new file: <path>`. Every other `.lake` directory under
  `CHECKOUT` is walked as well (for example `PKG_DIR/.lake`; `.lake/packages/*/.lake` lies inside
  `.lake`), and each of its files is printed as `new file`.
- A symbolic link is refused at or under any `.lake` of the checkout (the root's and std's
  included), at `std`, and at `PKG_DIR` or a directory above it. The walk does not follow
  links, so a package or a `build/lib/lean` behind one would not be seen.
- A new file or link in any of these trees is refused when it shadows a pinned module: it lies
  under a `.lake/build/lib/lean/` and, without its suffix, has the name of a `module` line. The
  suffixes are the per-module artifacts that Lake v4.36.0 writes under `build/lib/lean`
  (`Lake/Config/Module.lean`, `leanLibPath`): `.olean`, `.olean.server`, `.olean.private`,
  `.ilean`, `.ir`, `.ir.sig`, `.trace`, `.ir.trace`, each with or without `.hash`. The reason:
  a package that the run builds (the root, `std`, the trial package in `PKG_DIR`, or a package
  under `.lake/packages`) reads its imports through the `build/lib/lean` directories of the
  packages on its search path, so a file with a pinned module's name in any of them could be
  read instead of the pinned one. This is a reading of how the search path works; which copy
  Lean v4.36.0 reads in that case was not tested. A new file elsewhere (for example under
  `build/ir`) is only listed.
- use.sh itself, which runs only a no-op `lake build`, checks the copy exactly
  (`verify-copy`: no new file either) after the build and at its end.
- The POSTRUN line reports `kernel replay yes` or `no` from use.ok. A run whose use.sh was given
  `--no-replay` passes; the replay is on by default in use.sh, and skipping it is the caller's
  choice, visible only in that line and in use.ok.
- Last, prerun.sh runs `stampcheck.sh --post-run`: every check of the preamble again (run.env,
  environment, HEAD, the cache's digest and `verify.sh`). The only difference is that untracked
  files under `PKG_DIR/` (the trial package) are not counted as build inputs. So a tracked
  change made by the command (a script such as check.sh, a source) and a new build input
  outside `PKG_DIR` (for example `Evidentc/Zz.lean`) fail the run, and so does a file added to
  `CACHE_DIR/.lake` (verify.sh of the cache).
- A nonzero exit of the command is passed on, and the post-run checks are then not run.

## Untracked build inputs

`verify.sh` lists the checkout's untracked and ignored files (`git ls-files --others`) outside
`.lake/` and `std/.lake/`. It refuses any `.lean`, `.olean` or `.ilean` file, any
`lakefile.lean` or `lakefile.toml`, and any `lake-manifest.json` or `lean-toolchain`. The
reason is that `Evidentc`'s library is built by globs (`Evidentc.+`), so an untracked
`Evidentc/X.lean` would be built and would change the build. A trial package (for example
`research/t7pkg`) must therefore be created after the verification, as trial 7's `run.sh`
does. It also refuses every untracked or ignored symbolic link whose name is valid UTF-8, and
every nested git work tree.
git lists either as a single entry: a link to a directory (for example `Evidentc/Sub`) hides
the `.lean` files behind it, which Lake builds by the globs, and a nested work tree appears
only as its directory with a trailing `/`, without its files. Other untracked files, such as
check.sh's generated `tests/library/axioms.txt`, are allowed. After the run
(`stampcheck.sh --post-run`) the same rules hold, except under `PKG_DIR/`.

## Checks after a change (`cachekit.py runcheck CACHE SHA256 CHECKOUT LOG`)

- The log is read only through its Lake build sections. A section ends with a Lake end line:
  - success: `Build completed successfully (<n> jobs).`, `All targets up-to-date (<n> jobs).`,
    or `Nothing to build.`;
  - failure: `Some required targets logged failures:`, or `error: build failed`.

  Only the job lines inside sections (`<icon> [<n>/<m>] <verb> <module>`) are read. These
  markers were taken from the Lake source shipped with v4.36.0 and checked against the recorded
  logs, including one real failing build in `probe.sh`.
- An empty log, a log without an end line, and job lines after the last end line are BAD.
- Limit: a line in Lake's job format printed by another program before an end line is read as
  a job line. No control tests this; `compare.sh` passes the whole of check.sh's log.
- When nothing changed, every section must end with a success line.
- The changed modules are the pinned modules whose source in CHECKOUT differs from the pinned
  commit, a deleted or renamed source included. Their importers are read from the `import`
  lines. The paths come from `git diff --name-only --no-renames -z` and `git ls-files
  --others --exclude-standard -z`: a rename is read as the old path and the new one, and a
  non-ASCII path as it is (without `-z`, git quotes it, and the quoted name matched no rule).
- BAD when any of these holds:
  - a changed module has no `Built`/`Building` line, or has a `Replayed` line (a stale cache was
    used);
  - an importer was `Replayed`, or was not compiled although the build completed;
  - any other pinned module was compiled;
  - a library source (a `.lean` file under a `[[lean_lib]]` of either lakefile) that the cache
    does not pin differs;
  - a file that `tests/library/check.sh` runs or reads differs from the pinned commit, or is
    new and not ignored: anything under `tests/library/` (check.sh, native.txt, Axioms.lean,
    the shards, boundary.py, ...), `scripts/check-axioms.py` and `scripts/lean-mem.py`. This is
    refused, not passed with a note, and runcheck does not fall back to a full check itself:
    it only reads a log after the run, and a run with a changed check is not the check that the
    comparison was made for. The operator runs the full check without the cache instead. A
    theorem added together with its shard (`check.sh --update`) is therefore refused here. A
    theorem added to a library source without a shard change is not refused by runcheck: in
    the axiom control of `records/COMPARISON.md`, runcheck HOLDS (the changed module and its
    importers were compiled) and check.sh itself fails (`missing shard`);
  - a new `.lean` file exists outside a trial path.
- A tracked file outside every library and outside those check inputs (for example under
  `docs/`) is reported as a note, not BAD.
- `logcheck` remains the check for an unchanged checkout: no pinned module was rebuilt.

## Records (`records/`)

All runs used `PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 RUSTUP_TOOLCHAIN=1.97.1`, Lean
`v4.36.0`, and one build at a time, on a 4-CPU machine with 15 GiB of RAM. `$SCRATCH` stands
for the session's scratch directory, which was substituted into the records.

- `manifest-b680e47.txt` is the format 2 manifest of main `b680e47`: 996 lines, 984 of them
  cache files, SHA-256 `c257a47e…6738f` before the substitution. Its file lines equal those of
  the two earlier format 1 pins.
- `pin-1.txt` and `pin-2.txt` record the two first cold pins, 842.8 s and 921.7 s. They are
  byte-identical manifests (format 1). `checks-2-4/pin-main.txt` records a later pin, 933.9 s,
  with the same manifest (SHA-256 `c257a47e…6738f`); an earlier one took 923.8 s (that file at commit 691514a). The cache is 128 MB. Each build had 123 `Built`, 0 `Replayed` and
  249 jobs. The peak RSS of the largest child was about 1.9 GiB (`mem-1.txt`: summed peak
  2026 MiB).
- `use.log` and `checks-2-4/use.txt`: the warm `use.sh` took 0.1 s to copy and 0.2 s for
  `lake build`, 1.2 s in all. No module was rebuilt.
- `checks-2-4/`: the probe of `Evidentc.Outcomes.Execution.Lang`, the selftest (copied from a
  real run, with only the `$SCRATCH` substitution; made with an earlier kit, so it has no
  section 11 and its manifest is format 2) and the pin at `fee578c` (946.2 s) for the
  cache-side commit control.
- `recheck/`: the current kit (manifest format 3) on a pin of `edeccf5` (`pin.txt`: 905.7 s
  `lake build`, 123 `Built`, 984 files, 123 expected modules, manifest `b3ca7a2d…8837`).
  - `selftest.txt`: the selftest on that cache, 92 controls detected and 19 positive controls
    passed, 99 s (the kit after the fourth re-review). Its OTHER_OUTDIR was not made by pin.sh: it is a hard-linked copy of the
    cache whose manifest was written by pin.sh's manifest step with the checkout at `e710cf5`,
    which differs from `edeccf5` only in a kit file, so only the `commit` line differs.
  - `launch-check.txt`: the intended flow under launch.sh, use.sh `--no-replay` with the real
    `lake` and then `tests/library/check.sh`, rc 0 in 125 s, with the kit at `f4563e9` (the
    post-run stamp check included). The later change (untracked links and nested work trees
    refused) touches only `untracked_inputs`, and the flow was not run again after it. After it, all 984 pinned files were
    unchanged; check.sh's builds had created 24 new files, all of the `EvidentStd` modules in
    `std/.lake`. The no-op `lake build` of use.sh left the copy exactly equal to the manifest.
    The kernel replay (leanchecker) was not run here, so whether it writes into `.lake` is not
    recorded.
  - `mutants.tsv`: nine mutants of the kit, each run through the selftest; each made it
    fail, at the controls listed.
- `review-fixes/`: `old-kit-controls.sh` runs the controls added by the review fixes against
  the kit at `691514a`; `old-kit.txt` is its output.
- `rebuild/`: the probes of a leaf module, a widely imported module and a test file.
- `replay/`: the kernel replay of every pinned module, its flipped-byte controls and
  `flip-sweep.sh`.
- `COMPARISON.md` holds the before/after comparison with check.sh, the replay, the break-even
  and the trial-7-style counterfactual. `comparison/` holds its raw outputs.

## Limits

- `.lake/packages` (Lake's checkouts of git dependencies) is not verified as sources: the kit
  does not compare a package's files or git revision with `lake-manifest.json`, and the
  untracked-input check skips `.lake/`. If the cache held one, its files would only be hashed
  like any other cache file.
- Sources, scripts and the cache are checked as they are at the end of the command. A tracked
  file changed and restored during the command, or an untracked build input created and
  deleted, is not seen. Untracked files under `PKG_DIR/` are not checked as build inputs.
- `use.sh` runs the first `lake` on `PATH`. verify.sh checks that elan resolves `lake` to the
  pinned toolchain, but not that `PATH` reaches elan's `lake` first, so an earlier `lake` on
  `PATH` (as in the selftest's fake lake) passes.
- A package that the run requires, in `PKG_DIR` through a link or by an absolute path outside
  the checkout, can hold an `.olean` with a pinned module's name. When it is required before
  evidentc, `lake env lean` reads that one and the post-run checks pass; `lake build` reads the
  pinned one (observed by an independent check; not reproduced by this kit). The kit does not
  read the lakefiles of the trial package, so such a `require` is not seen.
- The shadow search reads `.lake/build/lib/lean` only. A package whose output directory is
  configured elsewhere (Lake's `buildDir` or `leanLibDir`) has `.olean` files that the kit does
  not see.
- A new file that the command creates is not checked beyond the shadowing rule above; what
  it contains, and whether a later Lake build would prefer it, is not verified.
- The working tree is compared with the manifest after the build, after the replay and after
  the command. A file changed and restored between two of these points, or changed after the
  last one, is not seen. The comparison is of bytes; whether Lake or leanchecker would notice
  a replaced `.olean` by itself is not tested here.
- `use.ok` and the preflight files guard against a run that skipped use.sh or used another
  configuration, not against a command that writes them on purpose: the command can read
  `prerun.ok`. A `TRIAL_TMPDIR` emptied by hand cannot be told from a new one.

## Not implemented

- launch.sh does not run detached and keeps no heartbeat file.
- An untracked link whose name is not valid UTF-8 (for example `Evidentc/Zq\xffb`) is not
  refused. In the independent check, the real Lake did not build behind such a link.
- `TIME_BUDGET_MIN` is not in the allowlist, and no time limit is enforced.
- The toolchain hash covers four files. It does not cover the toolchain's own `.olean` files.
- The probe checks that the changed module's `.trace` differs from the cache's. Unlike trial
  6's PR4.4 (c), it does not compute Lake's own hash of the probe text.
