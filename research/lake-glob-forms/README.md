# What each `globs` form of a `[[lean_lib]]` builds, measured with real Lake

Research record for two hardening items of the library checks (issue #681):

- **Item 2.** `tests/library/boundary.py` and the collector rely on a reading of Lake's
  `Glob.lean` for what each `globs` form builds. Nothing measured it with real Lake.
- **Item 3.** `boundary.py modules` turns file paths into module names without checking that
  Lean and Lake would name the file the same way.

This directory is a record, not a test suite: nothing here is wired into CI.

## Pre-registration (written and committed before any measurement)

### Toolchain and source read

The repository pins `leanprover/lean4:v4.36.0` (`lean-toolchain`). Predictions come from that
toolchain's sources (`src/lean/lake/Lake/...` and `src/lean/Lean/Util/Path.lean` under the
elan toolchain directory):

- `Lake/Config/Glob.lean`: `one n` selects `n`; `submodules n` (`n.+`) selects every module
  found under the directory of `n`, not `n` itself; `andSubmodules n` (`n.*`) selects `n` and
  every module under its directory. Enumeration is `Lean.forEachModuleInDir`.
- `Lean/Util/Path.lean`, `forEachModuleInDir`: every directory entry that is a directory adds
  one name component `Name.mkSimple <dir name>`; every `*.lean` file adds one component
  `Name.mkSimple <file name without .lean>`. No validation: a file `Foo.Bar.lean` becomes the
  single component `«Foo.Bar»`, a directory `my-dir` the component `«my-dir»`.
- `Lake/Config/LeanLibConfig.lean`: `globs` defaults to `roots.map Glob.one`; `roots` defaults
  to `#[name]`. `Lake/Load/Toml.lean` (`decodeRoots`): the default is taken only when the
  table has no `globs` key, so an explicit `globs` replaces it, and `globs = []` selects
  nothing. `Array Glob` decodes with `decodeArrayOrSingleton`, so a bare string is accepted.
- `Lake/Load/Toml.lean`, `Glob.ofString?`: reads a name, then, if a `.` follows, looks only at
  the next character (`+` or `*`); anything after it is not checked. So `"L.+x"` decodes as
  `L.+`, and `"L.?"` is a decode error.
- `Lake/Build/Library.lean`, `recCollectLocalModules`: a library builds the modules its globs
  select plus their transitive imports.

### Scratch package

`src/`: library `L` with `L` (imports `L.A`, `L.B.C`), `L.A`, `L.B.C` (imports `L.A`) and
`L.Orphan`, which nothing imports. No dependencies, no mathlib. `variants/*.toml` are the
lakefiles; `overlays/<variant>/` adds files for the item-3 variants.

### Prediction per form (item 2) — `expected.tsv`

Observed quantity: the `.olean` files under `.lake/build/lib/lean` after `lake build` (default
target `L`) in a fresh directory with no `.lake`, written as paths without `.olean`, plus
whether `lake build` exits 0. Paths, not dotted names, because the dotted spelling is the
ambiguity item 3 is about.

| variant | lakefile | predicted .olean set | predicted exit |
|---|---|---|---|
| 01-absent | no `globs` | L, L/A, L/B/C | 0 |
| 02-empty | `globs = []` | none | 0 |
| 03-root | `["L"]` | L, L/A, L/B/C | 0 |
| 04-sub | `["L.+"]` | L/A, L/B/C, L/Orphan (no L) | 0 |
| 05-root-and-sub | `["L", "L.+"]` | L, L/A, L/B/C, L/Orphan | 0 |
| 06-star | `["L.*"]` (valid) | L, L/A, L/B/C, L/Orphan | 0 |
| 07-roots-and-glob | `roots = ["L"]`, `globs = ["L.Orphan"]` | L/Orphan | 0 |
| 08-roots-only | `roots = ["L.A", "L.Orphan"]`, no globs | L/A, L/Orphan | 0 |
| 09-string-singleton | `globs = "L.+"` | as 04 | 0 |
| 10-trailing-junk | `["L.+x"]` | as 04 | 0 |
| 11-invalid | `["L.?"]` | none | nonzero |

**Refutation.** Any variant whose observed set or exit class differs from its row refutes the
reading for that form. In particular: 02 building anything (or failing), 04 building `L` or
not building `L/Orphan`, 07 building `L` or its imports, 10 being rejected.

### Prediction per file name (item 3)

Lake, variants 12–14 (`globs = ["L.+"]` plus one extra file each):

| variant | extra file | predicted Lake module name | predicted .olean path |
|---|---|---|---|
| 12-dotted-file | `L/Foo.Bar.lean` | `L.«Foo.Bar»` | `L/Foo.Bar` |
| 13-dash-dir | `L/my-dir/X.lean` | `L.«my-dir».X` | `L/my-dir/X` |
| 14-digit-file | `L/1X.lean` | `L.«1X»` | `L/1X` |

Each is predicted to build (exit 0), with the escaped name in `lake build -v`'s output.
Refuted if Lake skips or rejects the file, names it differently, or writes the `.olean`
elsewhere.

`boundary.py`, run unmodified by `item3.sh` on a tree with `Evidentc/Foo.Bar.lean`,
`Evidentc/my-dir/X.lean`, `Evidentc/1X.lean` (and the same tree built by Lake with the
repository's globs `["Evidentc", "Evidentc.+"]`):

- `modules` exits 0 with no diagnostic and prints `Evidentc.1X`, `Evidentc.Foo.Bar`,
  `Evidentc.my-dir.X` (it joins path components with `.`).
- Mismatch with Lake, predicted for all three: Lake's names are `Evidentc.«Foo.Bar»`,
  `Evidentc.«my-dir».X`, `Evidentc.«1X»`. As `import` lines (what `check.sh` writes),
  `import Evidentc.Foo.Bar` names a different module (`Evidentc/Foo/Bar`) and fails as
  missing; `import Evidentc.my-dir.X` and `import Evidentc.1X` fail to parse or resolve. The
  escaped spellings import successfully (positive control).
- `built` reports `Evidentc.Foo.Bar` as missing (it looks for `Evidentc/Foo/Bar.olean`, Lake
  wrote `Evidentc/Foo.Bar.olean`); for `my-dir/X` and `1X` the path it looks for coincides
  with Lake's, so `built` reports nothing for them.

Refuted if `modules` rejects any of these names, if any unescaped import succeeds, if an
escaped one fails, or if `built` disagrees with the above.

### Negative controls (planned)

1. Comparing the observed sets of two forms predicted to differ (03 vs 04) reports
   `different`; a second clean build of one form (04) compared with the first reports `same`.
2. Running the driver against `expected-control.tsv`, a copy of `expected.tsv` with one row
   deliberately wrong (04 expected to build `L` too), reports `MISMATCH` for that row and
   exits 1.

### Not in scope

Timings of the repository's library suite (item 4). The clean-build time of the scratch
package is recorded for reference only.

## Reproduce

```sh
export PATH=$HOME/.elan/bin:$PATH MALLOC_ARENA_MAX=2 LEAN_NUM_THREADS=3
research/lake-glob-forms/run.sh                 # item 2 and the Lake half of item 3
research/lake-glob-forms/item3.sh               # boundary.py against Lake and Lean
```

## Results (measured after the pre-registration commit)

### Environment

- Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` (Release, x86_64 Linux);
  `lake --version` prints `Lake version 5.0.0-src+611c117 (Lean version 4.36.0)`. The
  toolchain is installed through elan as `leanprover--lean4---v4.36.0`, a linked install.
  sha256: `bin/lean` `db7f559d…e20c00`, `bin/lake` `42678ccb…1a52d2`,
  `Lake/Config/Glob.lean` `2b6e32b0…a6e7d`, `Lean/Util/Path.lean` `d882f4f9…d0d95`,
  `Lake/Load/Toml.lean` `55591d25…1fe21e`.
  Lake has its own version number, separate from Lean's: `5.0.0-src` is the Lake bundled
  with Lean 4.36.0 (same commit `611c117`), and "Lake v4.36.0" elsewhere means that Lake.
- Python 3.13, Linux x86_64. `boundary.py` at repository commit `07e05fe`, unmodified.

### Item 2: every form matched its prediction (tested)

`run.sh` printed `MATCH` for all 14 variants and exited 0 (`results/summary.tsv`, one log and
one `.oleans` file per variant).

| variant | built (.olean paths) | exit |
|---|---|---|
| 01-absent | L, L/A, L/B/C | 0 |
| 02-empty `[]` | none (`lake build` succeeds with 1 job) | 0 |
| 03-root `["L"]` | L, L/A, L/B/C | 0 |
| 04-sub `["L.+"]` | L/A, L/B/C, L/Orphan | 0 |
| 05-root-and-sub | L, L/A, L/B/C, L/Orphan | 0 |
| 06-star `["L.*"]` | L, L/A, L/B/C, L/Orphan | 0 |
| 07-roots-and-glob | L/Orphan | 0 |
| 08-roots-only | L/A, L/Orphan | 0 |
| 09-string-singleton `"L.+"` | L/A, L/B/C, L/Orphan | 0 |
| 10-trailing-junk `["L.+x"]` | L/A, L/B/C, L/Orphan | 0 |
| 11-invalid `["L.?"]` | none; `error: lakefile.toml:6:9: expected glob` | 1 |

What this shows, for this toolchain and this package only:

- `globs = []` builds nothing and still succeeds: a library with empty globs is silently
  empty. An explicit `globs` replaces the default from `roots` (07).
- `L.+` does not build `L`; only `["L", "L.+"]` or `L.*` build the root and the orphan.
- Lake accepts `"L.+x"` as `L.+` without a diagnostic, and a bare string for `globs`.
  `boundary.py` accepts only the exact strings `L`, `L.+`, `L.*` in a list, so it is stricter
  than Lake on both (read from its source; not exercised here).

### Item 3: the names disagree (tested)

Lake (variants 12–14) builds each odd file and names it with Lean's escaping, as predicted:
`Built L.«Foo.Bar»`, `Built L.«my-dir».X`, `Built L.«1X»`, with `.olean` files at
`L/Foo.Bar`, `L/my-dir/X`, `L/1X`.

`item3.sh` (`results/item3/`): `boundary.py modules` exits 0 with no diagnostic and prints
`Evidentc.1X`, `Evidentc.Foo.Bar`, `Evidentc.my-dir.X`. With those names:

| file | Lake's module | `boundary.py` name | `import <name>` (as check.sh writes it) | `built` |
|---|---|---|---|---|
| `Evidentc/Foo.Bar.lean` | `Evidentc.«Foo.Bar»` | `Evidentc.Foo.Bar` | fails: object file `Evidentc/Foo/Bar.olean` does not exist | reports it missing (looks for `Evidentc/Foo/Bar.olean`; Lake wrote `Evidentc/Foo.Bar.olean`) |
| `Evidentc/my-dir/X.lean` | `Evidentc.«my-dir».X` | `Evidentc.my-dir.X` | fails: read as `Evidentc.my`, whose object file does not exist | passes (same path) |
| `Evidentc/1X.lean` | `Evidentc.«1X»` | `Evidentc.1X` | fails: `unexpected token; expected identifier` | passes (same path) |

The escaped imports `Evidentc.«Foo.Bar»`, `Evidentc.«my-dir».X`, `Evidentc.«1X»` succeed,
and `import Evidentc`, `import Evidentc.A` succeed (positive controls). The probes of `Evident`
and `EvidentStd` fail because this scratch tree does not build `std`; they are not part of
the finding.

So the mismatch is real for all three names. The dotted file is caught first by step 2a
(`built`), with a misleading "no .olean" message, and the other two pass step 2a and fail only
at step 3 (the axiom listing's imports), as the issue describes. That step 1
(`boundary.py check`) lets all three pass is from reading the source, not run (the scratch
tree has no `std/lakefile.toml`): for a library of `RELAXED` with a `.+` glob, `check` counts
every module found from files as built (`boundary.py`, the `built = set(modules) if library
in RELAXED ...` line). A direct diagnostic in
`boundary.py` would need to reject a path component that is not a Lean identifier (or a file
stem containing `.`), or else print the escaped name.

### Negative controls (observed)

Commands, run from `research/lake-glob-forms/` after `./run.sh`:

```sh
./run.sh expected.tsv results/rerun 04-sub
{ ./run.sh compare results/03-root.oleans results/04-sub.oleans; echo "EXIT $?"
  ./run.sh compare results/04-sub.oleans results/rerun/04-sub.oleans; echo "EXIT $?"
} > results/control-compare.txt
./run.sh expected-control.tsv results/control-wrong-expectation 04-sub \
  > results/control-wrong-expectation.txt; echo "EXIT $?" >> results/control-wrong-expectation.txt
```

1. `run.sh compare` of 03 and 04: `different` (`L` only in 03, `L/Orphan` only in 04), exit 1.
   A second clean build of 04 compared with the first: `same`, exit 0
   (`results/control-compare.txt`, `results/rerun/`).
2. `run.sh expected-control.tsv results/control-wrong-expectation 04-sub`:
   `MISMATCH 04-sub … (expected L L/A L/B/C L/Orphan)`, exit 1
   (`results/control-wrong-expectation.txt`).

### Timing (reference only)

Per-variant clean-build times in the committed run (`results/summary.tsv`, wall clock of
`lake build -v`): 0.1 s (11-invalid) to 0.8 s (03-root, 05-root-and-sub); 01-absent took
0.7 s; the 14 builds sum to 7.4 s. The total time of that run was not recorded. These are
not timings of the repository's library suite (item 4).

### Classification

- **Tested** (this toolchain, this package, Linux): the build sets of the 11 forms above and
  the Lake names of the three odd files; the `boundary.py` / Lake mismatch of item 3.
- **Assumed**: that the same holds for the repository's `Evidentc` library, whose layout is
  the same shape but larger; that the toolchain's linked install is the official release
  (only its version and commit string were checked).
- **Unknown**: behaviour on other platforms (directory-listing order, case-insensitive file
  systems) and on other toolchains. This record is not a regression test: an upgrade changes
  nothing here unless someone reruns `run.sh`.

### Limitations

- A tiny package: one library, no dependencies, no `module` system keywords, no imports from
  other packages, no Windows or macOS.
- `lake build` of the default target only; `lake build L.A` style targets and other facets
  were not tried.
- Only `.olean` files and `lake build -v` lines were read, not `.ilean` or `.c` artefacts.
