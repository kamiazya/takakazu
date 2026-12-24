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
| `pin.sh CHECKOUT OUTDIR` | Archives the checkout's HEAD to `<parent of OUTDIR>/cache-kit-build-<commit>`, runs `lake build` once, moves `.lake` and `std/.lake` into OUTDIR, and writes `OUTDIR/manifest.txt`, `build.log` and `pin.log`. |
| `verify.sh OUTDIR CHECKOUT MANIFEST_SHA256` | MANIFEST_SHA256 is the registered digest that pin.sh printed. The manifest's bytes are read once, hashed against it, and then parsed. verify.sh exits 1 with a `BAD` line per difference when anything differs from the manifest. That covers the commit, the checkout root, the toolchain line, the hashes of `lean-toolchain` and `lake-manifest.json` (and std's), the toolchain binaries, and the set and SHA-256 of every cache file. It also refuses a symbolic link anywhere in the cache (OUTDIR, `.lake`, `std`, `std/.lake`, `manifest.txt`, or any depth), a `build.log` or `pin.log` that is not a regular file, a tracked change in the checkout, an untracked or ignored build input in the checkout (below), a `LAKE_`/`ELAN_` variable, a trial path in the cache, and an elan that resolves `lake` to another toolchain directory. No difference can be listed and explained instead of refused. |
| `use.sh [--no-replay] OUTDIR CHECKOUT MANIFEST_SHA256 [LOG]` | Runs `verify.sh`, then copies the cache in. It then hashes the copy (`cachekit.py verify-copy`) against the same registered manifest, refusing on any difference, missing file, extra file or link inside the copied `.lake` trees (a link at `CHECKOUT/std` itself is not refused there; only `verify.sh`'s `git status` would stop it), so a change of the cache between the verification and the copy is refused. Next it runs `lake build` and the post-run log check (a Lake build section that succeeded, and no `Built`/`Building` line for any pinned module). Unless `--no-replay` is given, it then runs the kernel replay (below), which is on by default for producing evidence. It runs `verify.sh` again at the end. |
| `launch-guard.sh [-- CMD...]` | Refuses to start unless each of `CACHE_DIR`, `CACHE_MANIFEST_SHA256`, `CHECKOUT` and `PKG_DIR` is set and non-empty, the cache directory and its `.lake` exist, the manifest has the registered SHA-256, and `CHECKOUT/PKG_DIR` does not exist. If all of that holds, it runs CMD under `env -i` with only those variables and HOME, PATH, LC_ALL, LEAN_NUM_THREADS and RUSTUP_TOOLCHAIN. |
| `launch.sh RUN_ENV RUN_ENV_SHA256 --preflight-only \| -- CMD...` | The one launch command. `run.env` holds `KEY=VALUE` lines from a fixed allowlist, and its digest is pinned. launch.sh refuses on a digest mismatch, a key outside the allowlist, a repeated or missing key, or `REQUIRE_CACHE` other than 1. It then starts `prerun.sh` under `env -i` with only the file's lines. |
| `prerun.sh` | Started by launch.sh only. It runs launch-guard.sh and verify.sh, then writes the stamp `TRIAL_TMPDIR/prerun.ok` (run.env digest, HOME, PATH, `lean --version`, HEAD, manifest digest, time). It then runs `stampcheck.sh` and the command. |
| `stampcheck.sh` | The run's preamble, run before any outcome line. It re-verifies run.env's digest against the pin and the stamp, checks each variable's value, HOME, PATH, `lean --version` and HEAD against the stamp, and (with `REQUIRE_CACHE=1`) the cache's digest and `verify.sh`. It exits 4 on any mismatch. |
| `probe.sh OUTDIR CHECKOUT MANIFEST_SHA256 MODULE SCRATCH` | Prototype 2 check 2, check 4's controls, and one real failing build; see below. |
| `cachekit.py` | Manifest, comparison, `verify-copy`, `logcheck` (no pinned module rebuilt) and `runcheck` (after a change), run with `python3 -I`. Its docstring defines the log format it reads (`LOG_FORMAT`). |
| `selftest.sh OUTDIR CHECKOUT SCRATCH OTHER_OUTDIR SHA256 OTHER_SHA256` | Runs the negative controls on hard-linked copies of the cache, on scratch worktrees and on scratch run.env files. It never writes OUTDIR. OTHER_OUTDIR is a cache pinned at another commit with the checkout at the same root. |
| `compare.sh`, `measure.py`, `normalize.sh` | The before/after comparison against `tests/library/check.sh` (`records/COMPARISON.md`). `normalize.sh` is the only normalization applied before the diff. |

A manifest is a set of lines. Every line is significant:

```
format cache-kit-manifest 2
commit <40 hex>
checkout-root <absolute real path of the checkout it was pinned for>
lean-toolchain <line>
meta <sha256>  lean-toolchain | lake-manifest.json | std/lean-toolchain | std/lake-manifest.json
toolchain <sha256>  bin/lean | bin/lake | lib/lean/libleanshared.so | lib/lean/libLake_shared.so
file <sha256>  <path under .lake or std/.lake>     (every regular file: .olean, .ilean, .trace, .c, .hash, ...)
```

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

## Untracked build inputs

`verify.sh` lists the checkout's untracked and ignored files (`git ls-files --others`) outside
`.lake/` and `std/.lake/`. It refuses any `.lean`, `.olean` or `.ilean` file, any
`lakefile.lean` or `lakefile.toml`, and any `lake-manifest.json` or `lean-toolchain`. The
reason is that `Evidentc`'s library is built by globs (`Evidentc.+`), so an untracked
`Evidentc/X.lean` would be built and would change the build. A trial package (for example
`research/t7pkg`) must therefore be created after the verification, as trial 7's `run.sh`
does. Other untracked files, such as check.sh's generated `tests/library/axioms.txt`, are
allowed.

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
  commit. Their importers are read from the `import` lines.
- BAD when any of these holds:
  - a changed module has no `Built`/`Building` line, or has a `Replayed` line (a stale cache was
    used);
  - an importer was `Replayed`, or was not compiled although the build completed;
  - any other pinned module was compiled;
  - a library source (a `.lean` file under a `[[lean_lib]]` of either lakefile) that the cache
    does not pin differs. A tracked file outside every library is reported as a note, not BAD;
  - a new `.lean` file exists outside a trial path.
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
  real run, with only the `$SCRATCH` substitution) and the pin at `fee578c` (946.2 s) for the
  cache-side commit control.
- `review-fixes/`: `old-kit-controls.sh` runs the controls added by the review fixes against
  the kit at `691514a`; `old-kit.txt` is its output.
- `rebuild/`: the probes of a leaf module, a widely imported module and a test file.
- `replay/`: the kernel replay of every pinned module, its flipped-byte controls and
  `flip-sweep.sh`.
- `COMPARISON.md` holds the before/after comparison with check.sh, the replay, the break-even
  and the trial-7-style counterfactual. `comparison/` holds its raw outputs.

## Not implemented

- launch.sh does not run detached and keeps no heartbeat file.
- `TIME_BUDGET_MIN` is not in the allowlist, and no time limit is enforced.
- The toolchain hash covers four files. It does not cover the toolchain's own `.olean` files.
- The probe checks that the changed module's `.trace` differs from the cache's. Unlike trial
  6's PR4.4 (c), it does not compute Lake's own hash of the probe text.
