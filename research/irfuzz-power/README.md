# Detection power of tests/ir-fuzz (mutation study)

Research record, not for merging. Question: how many plausible bugs in the code that
`tests/ir-fuzz` guards does it actually detect?

## Hypothesis, criteria, refutation (written before measuring)

`tests/ir-fuzz` checks *acceptance*: every program that the IR checks accept must compile
with `rustc -D warnings` and validate with naga, and a set of minimum counts must be reached.
It does not run the printed code and compare its values with the IR.

**Hypothesis H.** At 8000 rounds from the fixed seed 1 (the pull-request mode of
`check.sh`), ir-fuzz kills printer mutants that break syntax or types, but misses a
substantial share of *semantic* mutants (wrong operator, swapped arguments, off-by-one
loops) because those still compile and validate.

**Criteria.**

- A mutant is *killed by ir-fuzz* if one of the fuzz steps of `check.sh` fails on it: the teeth,
  the generator (it throws, e.g. when a rewrite is not checked), `compile.py check`, or a
  minimum count.
- A mutant is *killed by the build* if `lake build` of `tests/ir-fuzz` (the generator and every
  module it imports, with their `#guard` tests and proofs) fails. That is a step of `check.sh`
  too, but it is not the fuzz; it is reported apart. If only `#guard` tests fail, the mutant
  is built again with the `#guard`s of the mutated file turned into `#eval`s, to measure the
  fuzz alone (variant `+noguard`).
- Semantic mutant classes: `printer-semantic`, `lowering-semantic`. Syntax/type classes:
  `printer-syntax`, `printer-type`, `printer-precedence` is reported apart (it can be either).
- H is **refuted** if the fuzz-alone kill rate of the semantic printer mutants that reach the
  fuzz is at least that of the syntax/type mutants minus 20 percentage points.
- H is **supported** if at least half of the semantic printer mutants that reach the fuzz
  survive 8000 rounds from seed 1 *and* seeds 2, 3 and 24000 rounds from seed 1, while the
  syntax/type mutants are killed.

**Controls.**

- Baseline: the unmutated tree, through the same commands, must pass (observed, not assumed).
- Blatant control: `r06-no-semicolon` (a `let mut` without its `;`) must be killed by the fuzz.
- Equivalent controls: `w08-f32-suffix` (a suffix the WGSL printer never uses) and
  `r11-param-separator` (`,` without a space between Rust parameters) do not change what the
  code means; they must survive the fuzz (they may still be killed by a `#guard`, which
  compares text).

## Method

To be completed with the results.
