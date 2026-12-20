# Prediction for the trial of `Evidentc.GenerationRequest` (written before any run)

Written before the module `Evidentc/GenerationRequest.lean` or the trial in this directory was
compiled or run. Its sha256 and the UTC time it was recorded are in `README.md`.

The module is the earlier prototype (see `README.md`, Mapping) with these changes only: names
moved to the namespace `Evidentc.GenerationRequest` (the request type is
`Evidentc.GenerationRequest`), the field `File.target` and the field `File.handRegion` removed
(neither is read by `check`), `Source.decl?` renamed `Source.name`, and `#guard` examples added.
The statements of `check`, `Valid`, `handWrittenOf` and the six theorems are unchanged.

## P1 module

`lake build Evidentc.GenerationRequest` succeeds with Lean core only (`import Lean`); every
`#guard` holds; `#print axioms` of each of the six theorems (`dups_eq_nil_iff`,
`enforcerErrors_eq_nil_iff`, `check_eq_nil_iff`, `handWrittenOf_partition`,
`handWrittenOf_disjoint`, `check_derived`) lists a subset of `propext`, `Classical.choice`,
`Quot.sound`. Refuted by a build error, a failing `#guard`, a `sorry`, or another axiom.

## P2 trial (neutral fixture, `Trial.lean`)

Shape: 15 generated files, 17 hand-written files, tree of 32; 9 exports in `.rs` files, 7 in
`.wesl` files; the only test-only export in `.rs` files is `tile_word`; `handWrittenOf tree good`
equals the hand-written list. Results of `checkInEnv`:

| case | expected result |
| --- | --- |
| good | `[]` |
| N1 duplicate name | `[duplicateName "src/random/mix.rs" "mix_step", duplicateName "src/random/mix.rs" "mix_step"]` |
| N2 unknown declaration | `[unknownDecl Demo.Word.frist]` |
| N3 missing generated file | `[missingFile "src/image/tile/vectors_pixel.txt"]` |
| N4 both owners | `[bothOwners "src/random/mix.rs"]` |
| N5 unowned file | `[unowned "src/stray.rs"]` |
| N6 same path twice | `[duplicatePath "src/random/mix.rs", duplicatePath "src/random/mix.rs", unowned "src/random/mix/host.rs"]` |
| N7 contract-glue export dropped | `[missingEnforcer "src/random/mix.rs" "mix_step" "seed_buffer", missingEnforcer "src/shaders/random/mix.wesl" "mix_step" "seed_buffer"]` |
| N8 glue with an unknown contract | `[unknownDecl Demo.Mix.contrakt]` |
| N9 (new) hand-written file missing from the tree | `[missingHand "build.rs"]` |

Refuted if a case gives another list (order included), or a shape value differs.

## P3 mutation

Two mutants of `check`, each made in a scratch copy of the module:

- M1: the `unowned` clause deleted. `check_eq_nil_iff` fails to elaborate. With the theorems
  removed so that the mutant compiles, the trial fails at N5 (and at no case before it).
- M2: `enforcerErrors r` replaced by `[]`. `check_eq_nil_iff` fails to elaborate. With the
  theorems removed, the trial fails at N7.

Refuted if a mutant's proof elaborates, or the trial accepts a mutant.

## P4 library suite

`bash tests/library/check.sh --update` adds exactly one shard,
`tests/library/axioms/Evidentc.GenerationRequest.txt`, with the six theorems and standard axioms
only, changes no other shard, and passes; a following `bash tests/library/check.sh` passes.
Refuted if another shard changes, a check fails, or the shard lists other theorems.
