# Pinned-cache kit (research prototype)

A prototype of ANALYSIS.md 4.4 option (a), a separately pinned main cache, and of part of
prototype 2. It is a local research harness. It is not a CI cache, and it uses no Lake artifact
cache: `pin.sh` and `use.sh` refuse when Lake's artifact cache directory exists, and no `LAKE_`
or `ELAN_` variable may be set. It reuses trial 6's recipe (`confirmation-3/make-cache.sh`:
`git archive` → `lake build` → move `.lake` and `std/.lake`) and its manifest of every cache
file (`confirmation-3/cachecheck.py manifest`).

| File | What it does |
| --- | --- |
| `pin.sh CHECKOUT OUTDIR` | Archives the checkout's HEAD to `<parent of OUTDIR>/cache-kit-build-<commit>`, runs `lake build` once, moves `.lake` and `std/.lake` into OUTDIR, and writes `OUTDIR/manifest.txt`, `build.log` and `pin.log`. |
| `verify.sh OUTDIR CHECKOUT` | Exits 1 with a `BAD` line per difference when anything differs from the manifest. That covers the commit, the toolchain line, the hashes of `lean-toolchain` and `lake-manifest.json` (and std's), the toolchain binaries, and the set and SHA-256 of every cache file. It also refuses a tracked change in the checkout, a `LAKE_`/`ELAN_` variable, a trial path in the cache, and an elan that resolves `lake` to another toolchain directory. No difference can be listed and explained instead of refused. |
| `use.sh OUTDIR CHECKOUT [LOG]` | Runs `verify.sh`, copies the cache in, and runs `lake build`. It then runs the post-run log check (no `Built`/`Building` line for any pinned module, and a successful end) and runs `verify.sh` again. |
| `launch-guard.sh [-- CMD...]` | Refuses to start unless each of `CACHE_DIR`, `CACHE_MANIFEST_SHA256`, `CHECKOUT` and `PKG_DIR` is set and non-empty, the cache directory and its `.lake` exist, the manifest has the registered SHA-256, and `CHECKOUT/PKG_DIR` does not exist. If all of that holds, it runs CMD under `env -i` with only those variables and HOME, PATH, LC_ALL, LEAN_NUM_THREADS and RUSTUP_TOOLCHAIN. |
| `selftest.sh OUTDIR CHECKOUT SCRATCH` | Runs the negative controls on hard-linked copies of the cache and on scratch worktrees. It never writes OUTDIR. |
| `cachekit.py` | Shared code for the manifest, the comparison and the log check (`python3 -I`). |

A manifest is a set of lines. Every line is significant:

```
format cache-kit-manifest 1
commit <40 hex>
lean-toolchain <line>
meta <sha256>  lean-toolchain | lake-manifest.json | std/lean-toolchain | std/lake-manifest.json
toolchain <sha256>  bin/lean | bin/lake | lib/lean/libleanshared.so | lib/lean/libLake_shared.so
file <sha256>  <path under .lake or std/.lake>     (every regular file: .olean, .ilean, .trace, .c, .hash, ...)
```

## Records (`records/`)

All runs used main `b680e47`, `PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1
RUSTUP_TOOLCHAIN=1.97.1`, Lean `v4.36.0`, and one build at a time, on a 4-CPU machine with 15
GiB of RAM. `$SCRATCH` stands for the session's scratch directory.

- `manifest-b680e47.txt`: 995 lines, 984 of them cache files. SHA-256
  `6fd2434a6ec9443c0549ec4ce3a8c42ff28e5dd3afa9ce18c4b3ec8cf82d2a39`.
- `pin-1.txt` and `pin-2.txt` are two cold pins of the same commit into two OUTDIRs in the same
  parent, so both built at the same path. Results: 842.8 s and 921.7 s, exit 0, 123 `Built`, 0
  `Replayed`, 249 jobs. The cache is 128 MB (`du -sm`). The two manifests are byte-identical. The
  build logs differ only in timings and job counters. `build-1.log` is the first build's log.
- `mem-1.txt` holds samples taken every 5 s during the first build: the summed RSS of lean and
  lake, and the free disk. The peak sample is 2026 MiB. The largest single child peaked at
  1905 MiB (`ru_maxrss`).
- `use.log` is the warm `use.sh` in a fresh worktree of main. It took 0.1 s to copy and 0.2 s
  for `lake build`, 1.2 s in all with both verifications. The post-run log check found no
  rebuilt job for any of the 123 pinned modules. After the build, the checkout's `.lake` and
  `std/.lake` were byte-equal to the manifest's file lines. That was checked once by hand, and
  `use.sh` does not do it.
- `selftest.txt` is the output of `selftest.sh`. Every control was detected for its expected
  reason, and the positive controls passed.

## Limits

- Lake writes the absolute build path into each `.trace` file, in the logged command. So a
  manifest is reproducible only for pins built at the same path, which is why `pin.sh` derives
  the build path from the parent and the commit. Pins built under different parents give
  different `.trace` hashes.
- Prototype 2 asks for more than this kit provides: a `run.env` file, a stamp, a heartbeat, a
  probe build, and a log check that a changed module was `Built` and not `Replayed`. None of these
  is implemented.
- The toolchain hash covers four files. It does not cover the toolchain's own `.olean` files.
