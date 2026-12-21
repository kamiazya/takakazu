# Prediction, addendum 3: one name, the same contract, two other targets

Written after the re-review of the second run (at `3b8b217`) and before the case is added.
`PREDICTION.md` and `PREDICTION-2.md` are not changed.

## The change (decided before the run)

- No change to any rule. The module documentation states, as a deliberate decision, that
  contract glue of one name in two or more other targets is rejected as `ambiguousEnforcer` even
  when every such glue names the same contract: roles may differ per target, so it is not decided
  which glue guards the precondition. The workaround is to emit the glue in the export's own
  target, or to rename it.
- New case N12 in `PerTarget.lean`, appended after N11.

## N12

The fixture `good` with a fifth file `src/k.wgsl` exporting `rng_next` (decl `Demo.Rng.next`,
api, enforcedBy [`seed_lo`]). `seed_lo` is glue of `Demo.Rng.seedContract` in `src/lib.rs` and
`src/rng.wesl`, none in a `.wgsl` file. The tree is the generated paths and the hand-written list.

Expected: exactly `[ambiguousEnforcer "src/k.wgsl" "rng_next" "seed_lo"]` (no `enforcerMismatch`:
the bound contracts are the same set as those of the Rust and WESL `rng_next`).

## Other cases, mutants, suite

- Every earlier case (16 of `PerTarget.lean`, 19 of `Earlier.lean`) unchanged; `Compat.lean`
  still proven.
- Mutants: M0 passes; M1 fails at all 17 cases of `PerTarget.lean` and `Earlier.lean` N16; M2 at
  N4, N6, N9; M3 at N5, N6, N9; M4 at N11 and N12. First errors as before.
- `tests/library/check.sh`: exit 0, 2279 theorems, no shard changes (documentation only).

## Refutation

Any other list, mutant outcome or count.
