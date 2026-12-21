# Prediction: deriving the file placement of a generated library (neutral fixtures)

Written before any file of this directory other than this one exists, and before anything here is
compiled. The base is `main` at `ffff998ced64671ad689bcaca2f32cf1d352cb73`, where
`Evidentc/GenerationRequest.lean` is placed; this directory does not change it.

## Background

An earlier scratch study, run outside this repository on two downstream projects, derived each
project's hand-written `GenerationRequest` from its Lean declaration names plus a Layout, and
reproduced both byte for byte. It was reviewed independently ("accept with fixes"). This directory
reproduces the two shapes it met on neutral fixtures, with no downstream code: shape A (few roots,
two contract-glue items of one contract placed in different files, one item override) and shape B
(many roots, no item override, unit-level explicit paths).

## The scheme under test (`FilePlacement.lean`, Lean core and evidentc only)

- `Target`: an id, a path template over `{dir}` and `{stem}`, and whether it carries exports
  (`carriesExports := false` for a data target such as test vectors).
- `UnitRule`: a Lean name prefix, `dir`, `stem`, the targets generated for the unit in order,
  unit-level explicit paths per target, extra data files appended after the unit's files.
- `Override`: an emitted name and a target, mapped to a path.
- `Layout`: targets, unit rules, overrides.
- `Root` (the Export, an input): emitted name, `Source`, and per-target placements (target, role,
  `enforcedBy`, optional per-target `Source`). Roots are keyed by emitted name.
- `derive layout roots hand`: the unit of a root is the unit rule with the longest prefix of its
  source name. Its path for a target is the item override if one matches (name, target), else the
  unit's explicit path for the target, else the target's template filled with the unit's `dir` and
  `stem`. Files are emitted unit by unit (layout order) and target by target (unit order): the
  default file, then the override files of that unit and target in order of first use, then the
  unit's extra data files. Exports keep the order of the roots. Errors, returned beside the request:
  `noUnit`, `unknownTarget`, `targetNotInUnit`, `exportOnDataTarget`, `unusedOverride`,
  `duplicateOverride`, `duplicatePrefix`.
- The boundary: the module's `handWrittenOf tree r`; the checks: the module's `check has tree r`,
  with `has` an explicit list of the fixture's declarations.

## Shape A (`ShapeA.lean`): 3 targets, 4 unit rules, 2 extra data files, 1 item override

Targets: `rs` `src/{dir}/{stem}.rs`; `wesl` `src/shaders/{dir}/{stem}.wesl`; `vec`
`src/{dir}/{stem}/vectors.txt` (data). Every unit has targets `[rs, wesl, vec]`.

| unit prefix | dir | stem | extra data files |
| --- | --- | --- | --- |
| `Demo.Prng` | `random` | `prng` | |
| `Demo.Word` | `random` | `word` | |
| `Demo.Tile` | `image` | `tile` | `src/image/tile/vectors_masked.txt`, `src/image/tile/vectors_pixel.txt` |
| `Demo.Check` | `checksum` | `crc` | |

Item override: `buffer_seed` on `rs` → `src/random/prng/host.rs`.

Roots (9 roots, 16 placements; role `api` and no `enforcedBy` unless stated):

| name | source | placements |
| --- | --- | --- |
| `prng_step` | decl `Demo.Prng.step` | rs [`prng_next`]; wesl testOnly [`buffer_seed`] |
| `prng_next` | glue `Demo.Prng.stepContract` | rs |
| `buffer_seed` | glue `Demo.Prng.stepContract` | rs |
| `word_chip` | decl `Demo.Word.chip` | rs; wesl |
| `word_state` | decl `Demo.Word.state` | rs; wesl |
| `tile_word` | decl `Demo.Tile.word` | rs testOnly; wesl testOnly |
| `tile_masked` | decl `Demo.Tile.masked` | rs testOnly; wesl |
| `tile_pixel` | decl `Demo.Tile.pixel` | rs; wesl testOnly |
| `check_id` | decl `Demo.Check.crc` | rs; wesl |

`prng_next` and `buffer_seed` are contract glue of the same contract, placed in different files.

Stated hand-written list (7): `Cargo.toml`, `src/lib.rs`, `src/random.rs`, `src/image.rs`,
`src/checksum.rs`, `src/tests.rs`, `src/shaders/link_entry.wesl`. The reference request is written
out literally in `ShapeA.lean` (not built with `derive`), with 15 generated files in this order:

1. `src/random/prng.rs` [`prng_step`, `prng_next`]
2. `src/random/prng/host.rs` [`buffer_seed`]
3. `src/shaders/random/prng.wesl` [`prng_step`]
4. `src/random/prng/vectors.txt`
5. `src/random/word.rs` [`word_chip`, `word_state`]
6. `src/shaders/random/word.wesl` [`word_chip`, `word_state`]
7. `src/random/word/vectors.txt`
8. `src/image/tile.rs` [`tile_word`, `tile_masked`, `tile_pixel`]
9. `src/shaders/image/tile.wesl` [`tile_word`, `tile_masked`, `tile_pixel`]
10. `src/image/tile/vectors.txt`
11. `src/image/tile/vectors_masked.txt`
12. `src/image/tile/vectors_pixel.txt`
13. `src/checksum/crc.rs` [`check_id`]
14. `src/shaders/checksum/crc.wesl` [`check_id`]
15. `src/checksum/crc/vectors.txt`

The tree is these 15 paths followed by the 7 hand-written files. The independent record of
generated files (what a generator would write beside its output) is the list of these 15 paths,
also written out literally.

## Shape B (`ShapeB.lean`): many roots, 0 item overrides

Targets: `rs` `src/{stem}.rs`; `wesl` `src/{stem}.wesl`; `manifest` `{stem}-manifest.json` (data);
`vec` `tests/{stem}-vectors.txt` (data). Every unit has targets `[rs, wesl, manifest, vec]`.

Units: `Lib` (stem `core`; explicit paths rs → `src/lib.rs`, manifest → `manifest.json`, vec →
`tests/vectors.txt`; extra data file `cost.json`), then `Lib.Alpha` `alpha`, `Lib.Beta` `beta`,
`Lib.Gamma` `gamma`, `Lib.Delta` `delta`, `Lib.Mix` `mix`, `Lib.Tri` `tri`.

Roots (27 roots, 52 placements):

- `Lib`: `rng_next` decl `Lib.next`, rs and wesl, each [`seed_lo`]; `seed_lo` glue
  `Lib.seedContract`, rs and wesl; `rng_jump` decl `Lib.jump`, rs; `rng_unit` decl `Lib.unit`, wesl.
- `Lib.Alpha`, `Lib.Beta`, `Lib.Gamma`, `Lib.Delta`, `Lib.Mix`: four roots each, `<stem>_<i>` with
  source decl `<unit>.p<i>` for `i` in 0..3, rs and wesl.
- `Lib.Tri`: three roots `tri_r`, `tri_g`, `tri_b`, all with source decl `Lib.Tri.program` (one
  declaration, three emitted names), rs and wesl.

Variant B-relabel: the WESL placement of `seed_lo` carries the per-placement source
`decl Lib.seedContract` (the relabelling a request-wide glue rule forces; not a recommendation).

Stated hand-written list (3): `Cargo.toml`, `src/tests.rs`, `src/link_entry.wesl`. The expected
files are written out literally as (path, export names), 29 files: `src/lib.rs` [`rng_next`,
`seed_lo`, `rng_jump`], `src/core.wesl` [`rng_next`, `seed_lo`, `rng_unit`], `manifest.json`,
`tests/vectors.txt`, `cost.json`, then for each of alpha, beta, gamma, delta, mix:
`src/<s>.rs` and `src/<s>.wesl` [`<s>_0` .. `<s>_3`], `<s>-manifest.json`,
`tests/<s>-vectors.txt`; then `src/tri.rs` and `src/tri.wesl` [`tri_r`, `tri_g`, `tri_b`],
`tri-manifest.json`, `tests/tri-vectors.txt`. The tree is these 29 paths followed by the 3
hand-written files.

## Predictions

Each is a `#guard` (or a pair of them); the build fails when one does not hold.

| case | prediction |
| --- | --- |
| A-H1 | `derive` reports `[]`; `generated` `==` the reference's, and the `Repr` text of the derived request equals the reference's; 15 paths, 16 exports; `handWrittenOf tree` `==` the stated list (7); `check` with the stated list `[]`; layout entries `(3, 4, 0, 2, 1)` = 10 |
| A-H2 (override forgotten) | `derive` reports `[]`; 14 paths; `src/random/prng.rs` exports [`prng_step`, `prng_next`, `buffer_seed`]; no `host.rs`. `check` with the stated list: exactly `[unowned "src/random/prng/host.rs"]`. `check` with `handWrittenOf tree`: `[]` (the module does not detect it); that derived list has 8 entries, the extra one being `src/random/prng/host.rs`. The independent record minus the derived paths is exactly `[src/random/prng/host.rs]` |
| A-N1 | `Demo.Word` stem `wrd`: `derive` `[]`; `check` = `[missingFile src/random/wrd.rs, missingFile src/shaders/random/wrd.wesl, missingFile src/random/wrd/vectors.txt, unowned src/random/word.rs, unowned src/shaders/random/word.wesl, unowned src/random/word/vectors.txt]` |
| A-N2 | no `Demo.Check` rule: `derive` = `[noUnit "check_id" Demo.Check.crc, noUnit "check_id" Demo.Check.crc]` |
| A-N3 | override name `buffer_sed`: `derive` = `[unusedOverride "buffer_sed" "rs"]`; `check` = `[unowned "src/random/prng/host.rs"]` |
| A-N4 | override path `src/random/prng/hosts.rs`: `derive` `[]`; `check` = `[missingFile "src/random/prng/hosts.rs", unowned "src/random/prng/host.rs"]` |
| A-N5 | wesl template `src/{dir}/{stem}.wesl`: `derive` `[]`; `check` = 4 `missingFile` (`src/random/prng.wesl`, `src/random/word.wesl`, `src/image/tile.wesl`, `src/checksum/crc.wesl`) then 4 `unowned` (the four `src/shaders/...` paths, in tree order) |
| A-N6 | `Demo.Prng` rule stated twice: `derive` = `[duplicatePrefix Demo.Prng]` |
| A-U1 (a limit, not caught by `check`) | WESL `prng_step` role `api`: `derive` `[]`; `check` `[]`; `generated` differs from the reference's |
| B-H3 | `derive` `[]`; (path, names) of `generated` `==` the literal list; 29 paths, 52 exports; `handWrittenOf tree` `==` the stated list; layout entries `(4, 7, 3, 1, 0)` = 15; `check` = `[duplicateGlue "seed_lo", duplicateGlue "seed_lo"]` (the module's glue-name rule is request-wide) |
| B-H4 | B-relabel: same (path, names); `check` = `[]` |
| B-H5 | `src/tri.rs` exports [`tri_r`, `tri_g`, `tri_b`]; no derivation error for three roots of one declaration |
| B-N7 | (on B-relabel) `Lib` without the explicit rs path: `derive` `[]`; `check` = `[missingFile "src/core.rs", unowned "src/lib.rs"]` |
| B-N8 | (on B-relabel) an extra unit `Lib.Extra` stem `extra`, no roots: `derive` `[]`; `check` = `[missingFile src/extra.rs, missingFile src/extra.wesl, missingFile extra-manifest.json, missingFile tests/extra-vectors.txt]`; the derived files differ from the literal list |

Also predicted: `lake build` in this directory succeeds (with the guards above); `python3 -I
scripts/lint-experiments.py --strict .` at the repository root exits 0.

## Refutation

Any guard above failing, with the fixtures as written here; any negative control (A-N1 to A-N6,
B-N7, B-N8) accepted, that is, with neither a derivation error nor a `check` result. A-H2 is
refuted if the module reports the misplacement with the derived hand-written list.
