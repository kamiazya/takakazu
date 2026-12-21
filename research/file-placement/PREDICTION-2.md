# Prediction 2: checking the placement independently of the derivation

Written before any change to the Lean files of this directory for this follow-up, and before
anything new is built. The base is this branch at `37b485e0fd509cc85b30f7419f98eda3c6ce1b11`
(`PREDICTION.md`, `FilePlacement.lean`, `ShapeA.lean`, `ShapeB.lean` as committed there).
`Evidentc/GenerationRequest.lean` is not changed.

## Background

The first study derived a `GenerationRequest` from an Export and a Layout. Its review found that
an independent record of generated files catches a forgotten item override only when that override
alone produces its file; that a catch-all prefix hides a missing rule; that override and
extra-file paths repeat their unit's `dir` and `stem`; and that `derive` accepts an undeclared
target id, a mistyped path key and a duplicate root. This follow-up asks seven questions:

1. detecting a forgotten item override;
2. detecting one forgotten override when several overrides point to the same file;
3. a prefix rule that accepts declarations it was not meant to (catch-all);
4. reducing the repetition between override or extra-file paths and the unit's `dir`/`stem`;
5. names of several crates or modules within one target;
6. unknown or mistyped extensions;
7. that an Export's items, roles, sources and `enforcedBy` survive placement.

Framing. Logical information is decided before generation: emitted names, the Export, targets,
the Layout. Physical information is known only after lowering: file contents, the item names
actually printed, internal helpers. A check is independent of the derivation only if its
comparator comes from a different source than the Layout; a different form of the same source
(a manifest written by a generator that consumed the derived request) is not independent.

## Hypotheses

- H-A. No check that reads only logical information (Layout, Export, declared names) can detect a
  forgotten override: the layout without it is a valid layout of a different intent.
- H-B. The list of generated paths (and so the tree check) cannot detect one forgotten override
  among several to the same file; the per-file item names (a manifest) can, when the manifest
  comes from a source other than the derived request.
- H-C. A manifest produced by a generator that follows the derived request always agrees with it,
  helpers excepted; the check then verifies realization, not intent. This is a theorem.
- H-D. A content digest per file (a lock) detects the forgotten override but also fires on a
  lowering change that moves no item (a helper renamed); the per-file projection to Export names
  fires only on the first.
- H-E. A catch-all can be made explicit: a unit rule accepts only declarations directly in its
  namespace unless it is marked catch-all. On the fixtures this reports the forgotten rule and
  accepts both shapes.
- H-F. Relational overrides and extra files (`under f`: inside the directory named by the unit's
  default file of that target without its extension; `beside f`: in the same directory) reproduce
  shape A byte for byte with no literal path, and follow a renamed stem, where literal paths stay
  behind silently.
- H-G. Emitted names are not unique across crates in one target. A request-wide name rule gives a
  false duplicate and resolves `enforcedBy` across crates, so a missing enforcer in one crate is
  hidden by the other's. Keying a root by (source, name) and checking names and enforcers within a
  namespace derived from the path (one number per target: how many leading path segments name it)
  removes both on the fixture.
- H-H. Extensions can be checked without a new statement: a path bound to a target must have the
  target's template extension, and an extra data file one of the templates' extensions. A wrong
  extension that is in the known set, and a mistyped template, are not caught by this.
- H-I. The Export is copied, not changed: every resolved placement carries exactly `exportOf r p`
  (name, per-target source else the root's, role, `enforcedBy`) [theorem], and with no derivation
  error the resolved exports are exactly the Export's, in order [theorem]. The file-assembly step
  is checked as multiset equality on the fixtures only.

## What is added (research only; no DSL or API proposed)

In `FilePlacement.lean`: `Rel` (`under`, `beside`); `Override.rel` (optional; `path` then
unused); `UnitRule.extraRel` (target, relation) and `UnitRule.catchAll` (default false);
`Target.nsDepth` (default 0); `exportOf`, a functional `resolveOne`/`resolve` (same output as
before: every existing guard must still hold), theorems `resolveOne_export` and `resolve_exports`;
`audit` with errors, in this order of clauses: `duplicateRoot source name` (key (source name,
emitted name)), `undeclaredTarget unit target`, `unknownPathKey unit key`,
`nestedUnderUnit name decl unit`, `extensionMismatch path target` (overrides, then unit explicit
paths, then relational extra files), `unknownExtension path` (extra files),
`emptyCodeFile path` (a default file of an exporting target with no export),
`duplicateInNamespace target ns name`, `missingEnforcerInNamespace ns name enforcer`;
`Manifest` (path, printed names), `manifestCheck names r m` with errors in this order of clauses:
`notWritten path`, `notDerived path`, `notPrinted path name`, `misplaced path name` (only names of
the Export count; others are helpers); `realize r helpers`; theorems `misplaced_mem` and
`manifestCheck_realize`; `digestOf`, `lockDiff`, `project`, `sameMultiset`, `intended`,
`literalPaths`.

In a new `Independent.lean` (one `[[lean_lib]]` with a name only): the cases below. A mutants
script `mutants.py` with six mutants.

## Fixtures

- `namesA` = names of shape A's roots. `manifestA` (written literally): shape A's 15 files with the
  names they print: `src/random/prng.rs` [`prng_step`, `prng_next`, `mix32`],
  `src/random/prng/host.rs` [`buffer_seed`, `pack_u32`], every other code file its reference
  export names, data files []. `helpersA`: `mix32` in `prng.rs`, `pack_u32` in `host.rs`.
- Shape A2: shape A plus glue root `buffer_len` (contract `Demo.Prng.stepContract`, rs) after
  `buffer_seed`, with a second override `buffer_len` rs → `src/random/prng/host.rs`.
  `manifestA2` = `manifestA` with `host.rs` printing [`buffer_seed`, `buffer_len`, `pack_u32`].
- Shape C: one target `rs`, template `{dir}/{stem}.rs`, `nsDepth` 2; units `A.Prng` dir
  `crates/a/src` and `B.Prng` dir `crates/b/src`, stem `prng`; roots `step` (decl
  `A.Prng.step`, enforcedBy [`seed`]), `seed` (glue `A.Prng.c`), `step` (decl `B.Prng.step`,
  enforcedBy [`seed`]), `seed` (glue `B.Prng.c`). Tree: the two generated files and
  `crates/a/src/lib.rs`, `crates/b/src/lib.rs` (hand-written).

## Predictions

Each row is one or more `#guard`s; the build fails when one does not hold.

| case | prediction |
| --- | --- |
| P0 | every guard of `ShapeA.lean` and `ShapeB.lean` still holds; `audit` is `[]` on shape A, shape B (both Export variants) and A2 |
| Q1-a | shape A without its override: `derive` `[]`, `audit` `[]` |
| Q1-c | `manifestCheck namesA` (that derivation) `manifestA` = [`notDerived "src/random/prng/host.rs"`, `notPrinted "src/random/prng.rs" "buffer_seed"`, `misplaced "src/random/prng/host.rs" "buffer_seed"`] |
| Q1-d | `realize` of shape A's derivation with `helpersA` `==` `manifestA`; `manifestCheck namesA` (shape A) `manifestA` = `[]` |
| Q1-e | `manifestCheck namesA d2 (realize d2 helpersA)` = `[]` (circular) |
| Q1-f | `lockDiff (digestOf manifestA) (digestOf (realize d2 helpersA))` = [`src/random/prng.rs`, `src/random/prng/host.rs`] |
| Q1-g | `mix32` renamed `mix32b`: `lockDiff` = [`src/random/prng.rs`]; `project namesA` of both manifests equal |
| Q2-a | A2: `derive` `[]`; `host.rs` [`buffer_seed`, `buffer_len`], `prng.rs` [`prng_step`, `prng_next`]; paths `==` shape A's `recorded` |
| Q2-b | A2 with the `buffer_len` override forgotten: `derive` `[]`; paths `==` `recorded`; `chk` `[]`; `audit` `[]`; `prng.rs` [`prng_step`, `prng_next`, `buffer_len`]; `host.rs` [`buffer_seed`] |
| Q2-c | `manifestCheck` (A2 names) (forgotten) `manifestA2` = [`notPrinted "src/random/prng.rs" "buffer_len"`, `misplaced "src/random/prng/host.rs" "buffer_len"`]; with the full A2 derivation `[]` |
| Q2-e | `lockDiff (digestOf manifestA2) (digestOf (realize forgotten helpersA))` = [`src/random/prng.rs`, `src/random/prng/host.rs`] |
| Q3-a | shape B (relabelled) without the `Lib.Tri` rule: `derive` `[]`; `src/lib.rs` [`rng_next`, `seed_lo`, `rng_jump`, `tri_r`, `tri_g`, `tri_b`] |
| Q3-b | its `audit` = [`nestedUnderUnit` `tri_r`, `tri_g`, `tri_b`, each `Lib.Tri.program` `Lib`] |
| Q3-c | with `Lib` marked catch-all: `audit` `[]` |
| Q4-a | relational shape A (override `buffer_seed` rs `under "host.rs"`; Tile `extra` [] and `extraRel` [(vec, `beside "vectors_masked.txt"`), (vec, `beside "vectors_pixel.txt"`)]): `derive` `[]`, `generated` `==` the reference's; `audit` `[]` |
| Q4-b | `literalPaths`: shape A 3, relational 0, shape B 4 |
| Q4-d | `Demo.Prng` stem `rng`: literal layout keeps `src/random/prng/host.rs` [`buffer_seed`]; relational gives `src/random/rng/host.rs` [`buffer_seed`] |
| Q5-a | C: `derive` `[]`; files [(`crates/a/src/prng.rs`, [`step`, `seed`]), (`crates/b/src/prng.rs`, [`step`, `seed`])] |
| Q5-b | C: module `check` = [`duplicateGlue "seed"`, `duplicateGlue "seed"`] |
| Q5-c | C: name-keyed duplicates [`step`, `seed`]; `audit` `[]` |
| Q5-d | C without crate b's `seed`: module `check` `[]`; `audit` = [`missingEnforcerInNamespace "crates/b" "step" "seed"`] |
| Q5-e | C with `nsDepth` 0: `audit` = [`duplicateInNamespace "rs" "" "step"`, `duplicateInNamespace "rs" "" "seed"`] |
| Q5-f | C with override `seed` rs → `crates/a/src/prng/host.rs`: `derive` `[]`; paths [`crates/a/src/prng.rs`, `crates/a/src/prng/host.rs`, `crates/b/src/prng.rs`, `crates/a/src/prng/host.rs`] (the key (name, target) is ambiguous) |
| Q6-a | override path `src/random/prng/host.sr`: `derive` `[]`; `audit` = [`extensionMismatch "src/random/prng/host.sr" "rs"`]; `chk` = [`missingFile` it, `unowned "src/random/prng/host.rs"`] |
| Q6-b | Tile extra `src/image/tile/vectors_masked.tx`: `derive` `[]`; `audit` = [`unknownExtension` it] |
| Q6-c | relational `under "host.sr"`: `audit` = [`extensionMismatch "host.sr" "rs"`] |
| Q6-d (limit) | Tile extra `.json` instead of `.txt`: `audit` `[]`; `chk` = [`missingFile "src/image/tile/vectors_masked.json"`, `unowned "src/image/tile/vectors_masked.txt"`] |
| Q6-e (limit) | wesl template `.wsel`: `audit` `[]`; `chk` = 4 `missingFile` (`.wsel`) then 4 `unowned` (`.wesl`) |
| R-c | Demo.Check targets `[rs, wesl, vec, wsl]`: `derive` `[]`; `chk` = [`missingFile ""`]; `audit` = [`undeclaredTarget Demo.Check "wsl"`] |
| R-d | shape B (relabelled) explicit path key `manfest`: `derive` `[]`; `chk` = [`missingFile "core-manifest.json"`, `unowned "manifest.json"`]; `audit` = [`unknownPathKey Lib "manfest"`] |
| R-e | shape A plus a second root `check_id` (decl `Demo.Check.crc`, rs): `derive` `[]`; `chk` = 2 × `duplicateName "src/checksum/crc.rs" "check_id"`; `audit` = [`duplicateRoot Demo.Check.crc "check_id"`, `duplicateInNamespace "rs" "" "check_id"`] |
| R-f | B-N8 (extra unit, no roots): `audit` = [`emptyCodeFile "src/extra.rs"`, `emptyCodeFile "src/extra.wesl"`] |
| Q7-a | exports of shape A's derivation and of the literal reference are equal as multisets |
| Q7-b | the same for: no override (A-H2), relational, A-N4, Q6-a; A2 forgotten against the reference's plus `buffer_len`; shape B (relabelled) against `intended`; shape B's two `seed_lo` sources [glue, decl] in file order |
| Q7-c | A-N2 (rule missing): not equal |
| Q7-d | theorems `resolveOne_export`, `resolve_exports` compile, together with `misplaced_mem` and `manifestCheck_realize` |
| M | `mutants.py`: the unmutated concatenation compiles with no error; each mutant is rejected with errors in at least these cases: M1 misplaced clause dropped: `misplaced_mem`, Q1-c, Q2-c; M2 `enforcedBy` dropped in `resolveOne`: `resolveOne_export`, Q7-a; M3 nested check off: Q3-b; M4 `under` computed as `beside`: Q4-a; M5 override extension check off: Q6-a; M6 override files dropped in `derive`: Q7-a |

Also predicted: `lake build` here succeeds; `python3 -I scripts/lint-experiments.py --strict .`
exits 0 (it does not read this directory).

## Refutation

Any guard failing with the fixtures as written here; any theorem above not provable as stated
(then reported, not weakened silently); a mutant accepted, or rejected with none of its named
cases failing; the unmutated concatenation failing. H-A is refuted if a logical check added here
reports the forgotten override of Q1-a or Q2-b; H-C if `manifestCheck_realize` needs a hypothesis
beyond helpers not being Export names.
