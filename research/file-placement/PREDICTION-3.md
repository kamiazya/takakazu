# Prediction 3: the review of the follow-up

Written before any change to the Lean files for this round, and before anything new is built. The
base is this branch at `05fb7cb`. The review accepted the follow-up with fixes; this round adds
the guards below and narrows the README's claims.

## Hypotheses

- H-J. The comparison with an approved output detects a change since approval, not a departure
  from intent. For an item that is NEW since approval (A2's `buffer_len`, absent from
  `manifestA`), the derivation with its override and the one without it each give exactly one
  `notPrinted`, differing only in path; nothing tells which is right.
- H-K. A mistyped `extraRel` target makes `pathOf` answer `none`, so the relation is taken from
  `""` and a file is created at the root with no derivation or audit error (before this round).
  After `undeclaredTarget` covers `extraRel` targets and override targets, `audit` reports it.
- H-L. One `nsDepth` per target cannot serve crates at different depths: on one fixture, depth 1
  gives a false duplicate and depth 2 a false missing enforcer. Different depths on two targets
  give a false missing enforcer across targets.
- H-M. An override with both `rel` and `path` silently uses `rel`; `audit` will report it.

## Changes predicted to the scheme

`audit`'s `undeclaredTarget` clause also covers, per unit, the targets of `extraRel` (after the
unit's own targets), then every override's target, reported with the anonymous unit name (an
override belongs to no unit). A new error `overrideRelAndPath name target`, a clause after
`unknownPathKey`. Nothing else in `derive` or `audit` changes.

## Fixtures

- `typoRel`: `relLayout` with Tile's `extraRel` [(`vce`, `beside "vectors_masked.txt"`),
  (`vec`, `beside "vectors_pixel.txt"`)].
- `crates3` (target `rs` `{dir}/{stem}.rs`, depth d): units `A.Prng` dir `a`, `B.Prng` dir
  `crates/b/src`, `C.Prng` dir `crates/c/src`, stem `prng`; roots `step` (decl `A.Prng.step`,
  enforcedBy [`seed_a`]), `seed_a` (glue `A.Prng.c`), `step` (decl `B.Prng.step`), `step` (decl
  `C.Prng.step`); one override `seed_a` rs `under "host.rs"`.
- `twoDepths`: shape A with `rs` depth 1 and `wesl` depth 2.

## Predictions

| case | prediction |
| --- | --- |
| P0 | every earlier guard holds unchanged (ShapeA, ShapeB, Independent) |
| F1-a | `manifestCheck namesA2 a2.2 manifestA` = [`notPrinted "src/random/prng/host.rs" "buffer_len"`] |
| F1-b | `manifestCheck namesA2 a2f.2 manifestA` = [`notPrinted "src/random/prng.rs" "buffer_len"`] |
| F2-a | `typoRel`: `derive` `[]`; paths contain `vectors_masked.txt` (root level); `chk` = [`missingFile "vectors_masked.txt"`, `unowned "src/image/tile/vectors_masked.txt"`]; `audit` = [`undeclaredTarget Demo.Tile "vce"`] |
| F2-b | `relLayout` with the override's target `rz`: `derive` = [`unusedOverride "buffer_seed" "rz"`]; `audit` = [`undeclaredTarget` (anonymous) `"rz"`] |
| F2-c | `relLayout` with the override also given `path := "src/x.rs"`: `derive` `[]` and `generated` `==` the reference's; `audit` = [`overrideRelAndPath "buffer_seed" "rs"`] |
| F3-a | `crates3` depth 1: `derive` `[]`; `audit` = [`duplicateInNamespace "rs" "crates" "step"`] |
| F3-b | `crates3` depth 2: `audit` = [`missingEnforcerInNamespace "a/prng.rs" "step" "seed_a"`] |
| F3-c | `twoDepths`: `audit` = [`missingEnforcerInNamespace "src/shaders" "prng_step" "buffer_seed"`] |
| M | `mutants.py` as before (six mutants, same named cases), plus M7 `extraRel` targets not checked: F2-a; M8 rel-and-path not checked: F2-c |

Also: `lake build` succeeds; the five theorems keep their axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Refutation

Any guard above failing with the fixtures as written; an earlier guard failing; a mutant accepted
or rejected without its named case.
