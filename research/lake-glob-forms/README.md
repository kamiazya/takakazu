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
