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
| `verify.sh OUTDIR CHECKOUT` | Exits 1 with a `BAD` line per difference when anything differs from the manifest. That covers the commit, the checkout root, the toolchain line, the hashes of `lean-toolchain` and `lake-manifest.json` (and std's), the toolchain binaries, and the set and SHA-256 of every cache file. It also refuses a tracked change in the checkout, a `LAKE_`/`ELAN_` variable, a trial path in the cache, and an elan that resolves `lake` to another toolchain directory. No difference can be listed and explained instead of refused. |
| `use.sh OUTDIR CHECKOUT [LOG]` | Runs `verify.sh`, copies the cache in, and runs `lake build`. It then runs the post-run log check (no `Built`/`Building` line for any pinned module, and a successful end) and runs `verify.sh` again. |
| `launch-guard.sh [-- CMD...]` | Refuses to start unless each of `CACHE_DIR`, `CACHE_MANIFEST_SHA256`, `CHECKOUT` and `PKG_DIR` is set and non-empty, the cache directory and its `.lake` exist, the manifest has the registered SHA-256, and `CHECKOUT/PKG_DIR` does not exist. If all of that holds, it runs CMD under `env -i` with only those variables and HOME, PATH, LC_ALL, LEAN_NUM_THREADS and RUSTUP_TOOLCHAIN. |
| `launch.sh RUN_ENV RUN_ENV_SHA256 --preflight-only \| -- CMD...` | The one launch command. `run.env` holds `KEY=VALUE` lines from a fixed allowlist, and its digest is pinned. launch.sh refuses on a digest mismatch, a key outside the allowlist, a repeated or missing key, or `REQUIRE_CACHE` other than 1. It then starts `prerun.sh` under `env -i` with only the file's lines. |
| `prerun.sh` | Started by launch.sh only. It runs launch-guard.sh and verify.sh, then writes the stamp `TRIAL_TMPDIR/prerun.ok` (run.env digest, HOME, PATH, `lean --version`, HEAD, manifest digest, time). It then runs `stampcheck.sh` and the command. |
| `stampcheck.sh` | The run's preamble, run before any outcome line. It re-verifies run.env's digest against the pin and the stamp, checks each variable's value, HOME, PATH, `lean --version` and HEAD against the stamp, and (with `REQUIRE_CACHE=1`) the cache's digest and `verify.sh`. It exits 4 on any mismatch. |
| `probe.sh OUTDIR CHECKOUT MODULE SCRATCH` | Prototype 2 check 2, plus check 4's controls; see below. |
| `cachekit.py` | Manifest, comparison, `logcheck` (no pinned module rebuilt) and `runcheck` (after a change), run with `python3 -I`. |
| `selftest.sh OUTDIR CHECKOUT SCRATCH OTHER_OUTDIR` | Runs the negative controls on hard-linked copies of the cache, on scratch worktrees and on scratch run.env files. It never writes OUTDIR. OTHER_OUTDIR is a cache pinned at another commit with the checkout at the same root. |
| `compare.sh`, `measure.py` | The before/after comparison against `tests/library/check.sh` (`records/COMPARISON.md`). |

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
- Lake writes the absolute build path into each `.trace` file, in the logged command. `pin.sh`
  builds at `<parent of OUTDIR>/cache-kit-build-<commit>`. Pins of one commit into the same
  parent therefore have byte-identical manifests: this happened three times (records). Pins
  under different parents have different `.trace` hashes.
- The manifest records the checkout root (`checkout-root`), and `verify.sh` refuses any other
  root, even one at the same commit. To use a cache again, re-create the checkout at the same
  path (`git worktree add --detach` after removing the old one).
- This is a rule of the kit, not a measured need of Lake. A cache built at one path was reused
  in a checkout at another path with no module rebuilt (`records/use.log`). That is consistent
  with trial 6's reading that paths do not enter Lake's `depHash`.

## Checks after a change (`cachekit.py runcheck CACHE CHECKOUT LOG`)

- The changed modules are the pinned modules whose source in CHECKOUT differs from the pinned
  commit. Their importers are read from the `import` lines.
- BAD when any of these holds:
  - a changed module has no `Built`/`Building` line, or has a `Replayed` line (a stale cache was
    used);
  - an importer was `Replayed`, or was not compiled although the build completed;
  - any other pinned module was compiled;
  - a tracked file other than a module source differs;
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
  byte-identical manifests (format 1). `checks-2-4/pin-main.txt` records a third pin, 923.8 s,
  with the same file lines. The cache is 128 MB. Each build had 123 `Built`, 0 `Replayed` and
  249 jobs. The peak RSS of the largest child was about 1.9 GiB (`mem-1.txt`: summed peak
  2026 MiB).
- `use.log` and `checks-2-4/use.txt`: the warm `use.sh` took 0.1 s to copy and 0.2 s for
  `lake build`, 1.2 s in all. No module was rebuilt.
- `checks-2-4/`: the probe, the selftest and the pin at `fee578c` for the cache-side commit
  control.
- `COMPARISON.md` holds the before/after comparison with check.sh.

## Not implemented

- launch.sh does not run detached and keeps no heartbeat file.
- `TIME_BUDGET_MIN` is not in the allowlist, and no time limit is enforced.
- The toolchain hash covers four files. It does not cover the toolchain's own `.olean` files.
- The probe checks that the changed module's `.trace` differs from the cache's. Unlike trial
  6's PR4.4 (c), it does not compute Lake's own hash of the probe text.
