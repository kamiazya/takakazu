# f32-maxnum: pre-registration

This document was written before any definition, proof, script or code of the experiment it
describes, and is committed alone. It fixes the question, the definitions, the hypotheses, the
controls, what would refute each hypothesis, the stopping rule and the records, so that the
results in `README.md` can be read against it. It is not updated as the work changes; a later
deviation is recorded in `README.md` with its reason. The skeleton of the experiment
(`scripts/new-experiment.py f32-maxnum`) and its unit file
`governance/units/f32-maxnum/package.json` are committed after this document, not with it.

Notation: `rne` is `Evidentc.Binary32.rne`; `lt` is `Evidentc.Binary32.lt`; `isNaN` is
`Evidentc.Binary32.isNaN`. "Kernel-decided" means proven by `decide` or `rfl` in the Lean kernel,
without `Lean.ofReduceBool` (`native_decide`). `selectLt a b t f` is `Evidentc.Ir.FExpr.selectLt`:
`t` if `a < b`, otherwise `f`.

## 1. Question

Issue #453 asks for `FExpr.maxNum` and `FExpr.minNum` with the semantics of Rust's `f32::max` and
`f32::min`: when exactly one operand is a NaN, the result is the other operand. `FExpr.max a b`
(`selectLt a b b a`) returns `a` when either operand is a NaN, so a port of Rust code that calls
`x.max(y)` on two variables has no order of comparison that gives Rust's answer on a NaN.

This experiment asks: can `maxNum` and `minNum` be written as definitions on what the shared IR
already has (`selectLt` and literals), with a theorem that they equal a separately stated
specification bit for bit on every pair of inputs under `rne`, NaNs and both zeros included, and
with the existing Rust and WGSL lowering theorems applying to them unchanged?

Out of scope: any change to `Evidentc/`, `std/` or another experiment (moving the definitions into
the shared library is a later pull request, after the result); a new constructor of `FExpr`; any
GPU run; directed rounding.

## 2. Searched before writing

- `Evidentc/Ir.lean`: `FExpr.min a b = selectLt b a b a` and `FExpr.max a b = selectLt a b b a`,
  with `FExpr.min_evalWith` and `FExpr.max_evalWith`; their documentation says that in `rne` they
  return `a` when either operand is a NaN and keep the signs of two zeros, "neither IEEE 754
  minimum nor minimumNumber, and not Rust's `f32::min`", and that an operand printed more than
  once "is better bound by a declaration first". There is no automatic binding of repeated
  subexpressions in the lowerings; the only binding is a declaration of `F32Program.decls`.
- `Evidentc/Target/Binary32.lean`: `lt x y = !isNaN x && !isNaN y && decide (signedUnits x <
  signedUnits y)`; `lt_of_isNaN_left`, `lt_of_isNaN_right`, `lt_zero_zero`, `lt_trans`. So on
  two values that are not NaNs, `lt` is the order of the integers `signedUnits`, which is total.
- `Evidentc/Target/Wgsl.lean` (module documentation): WGSL's built-in `min`, `max` and `clamp`
  are not used; under the Finite Math Assumption (§ 15.7.2) an operand of `<` that is a NaN or an
  infinity may be an indeterminate value, and so may the comparison. So no WGSL expression is
  guaranteed to give Rust's answer on a NaN on a real implementation; this experiment proves the
  WGSL lowering in the semantics of the WGSL AST only, as for every other `selectLt`.
- `experiments/posterize-f32/PosterizeF32/Kernel.lean`, lines 18–25: posterize-f32 uses
  `FExpr.max` and `FExpr.min` and chooses on purpose that a NaN gives a NaN, not Rust's answer.
  `maxNum` is a different operation from `FExpr.max`, not a fix of it.
- `experiments/posterize-f32/PosterizeF32/Mutant.lean`: a lowering that prints the built-ins
  `f32::max` and `f32::min` is a negative control there; its output is rejected.
- What `f32::max` and `f32::min` return, as the repository's sources state it: issue #453 says
  that when one operand is a NaN they return the other; `posterize-f32/PosterizeF32/Kernel.lean`
  says they "would return `0` for a NaN" `x` in `max(x, 0)`. Which operand they return on two
  operands that compare equal (such as `+0.0` and `-0.0`) is not settled by any source in this
  repository. So the specification below fixes the first operand there, and the definitions
  are combinations of `selectLt`, whose value the lowering theorems already cover, rather than
  a call of `f32::max`, whose value on equal operands nothing here establishes.
- No experiment of the repository uses a workaround for `maxNum` or `minNum` (searched:
  `FExpr.max`, `FExpr.min`, `.max(`, `.min(`, `f32::max`, `f32::min`, `maxNum`, `minNum` under
  `experiments/`).

## 3. Definitions fixed now

### 3.1 The specification

On bit patterns `x y : BitVec 32`:

- `maxNumSpec x y` = `y` if `isNaN x`; otherwise `x` if `isNaN y`; otherwise `y` if `lt x y`;
  otherwise `x`.
- `minNumSpec x y` = `y` if `isNaN x`; otherwise `x` if `isNaN y`; otherwise `y` if `lt y x`;
  otherwise `x`.

On two operands that compare equal (two zeros of either sign, or the same value), both return
the first operand, as `FExpr.max` and `FExpr.min` do on equal operands. Whether `f32::max`
returns the same there is not settled by the repository's sources (section 2) and is observed
only, in H5. When both are NaNs, both return `y`, a NaN.

### 3.2 The definitions

With `one = .lit 1 0` and `zero = .lit 0 0` (the literals `1.0` and `0.0`):

- `nanOr a b r` = `selectLt a one r (selectLt zero a r b)`: `b` when `a` is a NaN, else `r`. For
  a value `a` that is not a NaN, either `a < 1` or `1 ≤ a`, and then `0 < a`; a NaN gives false to
  both comparisons.
- `maxNum a b` = `nanOr a b (selectLt a b b a)`.
- `minNum a b` = `nanOr a b (selectLt b a b a)`.

When `b` is a NaN and `a` is not, the inner choice gives `a`, since `lt` is false on a NaN.
`a` is printed four times and `b` three times; an operand that is not a variable or a literal is
better bound by a declaration first, as for `FExpr.max`. No new mechanism is added for this.

## 4. Hypotheses

- **H1 (bits).** For every `env`, `fenv`, `a`, `b`, under `rne`:
  `(maxNum a b).evalWith rne env fenv` is `some (maxNumSpec x y)` when `a` and `b` evaluate to
  `some x` and `some y`, and `none` when either evaluates to `none`; the same for `minNum` with
  `minNumSpec`. This covers every pair of bit patterns, NaNs, infinities, subnormals and both
  zeros included.
- **H2 (lowerings).** The lowered Rust and WGSL of `maxNum a b` and `minNum a b` evaluate, in the
  semantics of the Rust and WGSL ASTs of `Evidentc/Target/`, to the value of H1, as instances of
  the existing lowering theorems (`Ir.FExpr.toRust_evalF32`, `Ir.FExpr.toWgsl_evalF32` or the
  program-level ones), with no new lowering code.
- **H3 (controls, kernel-decided).** The facts of section 5 hold as stated.
- **H4 (Rust, tested).** The generator prints a Rust function `max_num(x: f32, y: f32) -> f32` and
  `min_num` from the lowering. Compiled with `rustc` and run on every ordered pair of a fixed list
  of at least 20 bit patterns (section 6), they agree with `f32::max` and `f32::min` on every
  pair whose operands do not compare equal and are not both NaNs; give the first operand's bits
  on every pair that compares equal; and give a NaN on every pair of two NaNs. The printed WGSL
  passes `naga` validation. This is a tested claim at one revision on one machine.
- **H5 (the built-in differs, observed).** The check of H4, run on functions that print
  `f32::max(x, y)` and `f32::min(x, y)`, fails on at least one pair of two zeros of different
  sign (`(-0, +0)` or `(+0, -0)`), because it requires the first operand there. This is an
  observation of one compiled binary (the pinned toolchain, one target, one optimization level,
  one machine), recorded with those settings.
  - If it fails: the observed `f32::max` or `f32::min` returned the second operand, or a fixed
    sign, on that pair, in that build. It does not show that every build does so.
  - If it does not fail: the observed build happened to return the first operand on every pair
    of zeros. It does not show that `f32::max` returns the first operand in general: nothing in
    the repository settles that (section 2), and another toolchain, target, optimization level
    or call site may differ. The choice of definitions over `selectLt` (section 3.2) does not
    rest on H5: it rests on the specification fixing one value, which the lowering theorems
    cover for `selectLt` and which nothing here establishes for a call of `f32::max`.

## 5. Controls (kernel-decided)

- **C1 (NaN cases).** Under `rne`, with `n = 0x7FC00000`: `maxNum` on `(n, 1.0)` and `(1.0, n)`
  gives `1.0`, and `minNum` likewise; on `(n, n)` it gives `n`.
- **C2 (zeros).** `maxNum` on `(-0, +0)` gives `-0` and on `(+0, -0)` gives `+0`; the same for
  `minNum` (the first operand, section 3.1).
- **C3 (not `FExpr.max`).** `FExpr.max` on `(n, 1.0)` gives `n` while `maxNum` gives `1.0`; the
  same for `FExpr.min` and `minNum`.
- **C4 (the NaN test needs two constants).** The mutant whose test uses one constant,
  `selectLt a one r (selectLt one a r b)`, gives `b` on `a = 1.0` (not a NaN): on `(1.0, 0.0)`
  its `maxNum` gives `0.0`, not `maxNumSpec 1.0 0.0 = 1.0`.
- **C5 (infinities).** `maxNum` on `(+∞, n)` gives `+∞`, on `(-∞, 1.0)` gives `1.0`; `minNum` on
  `(-∞, n)` gives `-∞`.

Negative control of H4: the same Rust check run on functions that print `f32::max(x, y)` and
`f32::min(x, y)` instead. Whether it fails is hypothesis H5, not a fact assumed here: what the
compiled `f32::max` returns on two zeros has not been tried.

## 6. The Rust check

The list of bit patterns (fixed now): `+0`, `-0`, the smallest positive subnormal `0x00000001`
and its negative, the largest subnormal `0x007FFFFF`, the smallest normal `0x00800000`, `1.0`,
`-1.0`, `0.5`, `1.5`, `2.0`, `-2.0`, the largest finite `0x7F7FFFFF` and its negative, `+∞`, `-∞`,
the quiet NaN `0x7FC00000`, a NaN with a payload `0x7FC00001`, a negative NaN `0xFFC00000`, a
signalling NaN `0x7F800001`, and `0x3DCCCCCD` (`0.1`). That is 21 patterns and 441 ordered pairs.
The check program is written by hand in Rust (no crates), compiled with `rustc` (the repository's
pinned toolchain, offline), and compares by bits except where both operands are NaNs, where it
requires a NaN. The expected values come from Rust's `f32::max` and `f32::min` and from the rule
of section 3.1 for equal operands, not from the Lean model.

## 7. Design and placement

- A new experiment `experiments/f32-maxnum` (library `F32Maxnum`), Lean core, evident-std and
  evidentc only. No mathlib, no other experiment.
- Modules: `F32Maxnum/Spec.lean` (section 3.1), `F32Maxnum/Defs.lean` (section 3.2, H1),
  `F32Maxnum/Lower.lean` (H2), `F32Maxnum/Controls.lean` (H3), `Main.lean` (the generator: Rust,
  WGSL, the manifest; H4), `check_maxnum.rs` (H4), `Axioms.lean`. `check.sh` builds,
  searches for `native_decide`, runs the shared axiom check (allowed: `propext`,
  `Classical.choice`, `Quot.sound`), runs the generator, compiles and runs the Rust check and its
  negative control, validates the WGSL with `naga`, and runs every Lean process under the shared
  memory bound of 4 GiB.
- Placement: one unit, `f32-maxnum/package`, **proposed for** `evidentc-core` (incubation): the
  definitions are meant to move next to `FExpr.max` and `FExpr.min` in `Evidentc/Ir.lean`, as
  definitions on what the core already has. The proposal is not a decision; the assessment follows
  `docs/placement-policy.md`.

## 8. Claims and status (planned)

| Claim | Planned status | Basis |
|---|---|---|
| `maxnum_bits`, `minnum_bits` (H1) | proven | Lean theorem, every pair under `rne` |
| `maxnum_lowerings` (H2) | proven | instances of the existing lowering theorems, AST semantics |
| controls C1–C5 (H3) | proven | kernel-decided |
| `maxnum_rust` (H4) | tested | compiled Rust against `f32::max` / `f32::min`, 441 pairs, one machine |
| `maxnum_wgsl_valid` (H4) | tested | `naga` validation of the printed WGSL |
| WGSL gives Rust's answer on a NaN on a real implementation | not claimed | Finite Math Assumption (§ 15.7.2) |
| `f32_max_zero_observed` (H5) | observed | one compiled binary, settings recorded; either outcome is reported as in section 4 |
| `f32::max` gives the first operand on two zeros | not claimed | not settled by the repository's sources |

`scripts/tested-claims.py` checks that each tested claim states what the check observed.

## 9. What would refute

- **H1**: no proof for the definitions as written; a pair of bit patterns where they differ from
  the specification is recorded as a counterexample. The definitions are not changed without
  recording a deviation.
- **H2**: an existing lowering theorem that does not apply without new lowering code.
- **H3**: a control that does not hold.
- **H4**: one pair on which the compiled function disagrees with the rule of section 4, or WGSL
  that `naga` rejects.
- **H5**: the built-in check passes on every pair of zeros; this is then reported as in
  section 4 (H5), not hidden, and no other control is substituted.

## 10. Stopping rule

**Counting convention.** Counted: the physical lines (comments and blank lines included) of every
`.lean` file under `experiments/f32-maxnum/` written for this experiment, except `Axioms.lean`
and `lakefile.toml`. A module counts toward the hypothesis it serves; a module serving two
hypotheses counts in full toward both. A definition goes in the module of the first hypothesis
(in the order H1–H5) that uses it; if that rule is not followed, the strict whole-file reading
applies: every hypothesis that uses anything in a file counts the whole file. Where the counting
is ambiguous, the reading that gives the larger count is used. `Spec.lean` and the root module
count toward every hypothesis. The Rust check is counted separately. **Lines are counted and
logged in `README.md` when each module is first written, before the next module is started**,
not after the build.

**Caps.** Guide about 300 Lean lines in all. Caps: H1 200 (with `Spec.lean`), H2 100, H3 120,
H4 150 (`Main.lean`); H5 adds no Lean module (it reuses the generator of H4, which then counts
toward H5 as well, against the same cap of 150). Package cap 600 Lean lines, twice the guide,
the same ratio as earlier pre-registrations in the repository, because the proof of H1 by cases
on NaN and order may need more lemmas on `signedUnits` than estimated. Rust check cap 150
lines, H4 and H5 together. Any Lean process
needing more than 4 GiB is a cap too.

**At a cap.** Work on that hypothesis stops at once; its statement stays as written and is
recorded `unknown`; what is proven of it is reported. A hypothesis that depends on it (H2 and
H4 on H1; H5 on the check of H4) is stated with the unknown one as an explicit premise, or recorded unknown with it. At
the package cap, the remaining hypotheses are recorded "not done". No cap is raised after the
work starts.

## 11. Records

`records/build.json`: for each package that `check.sh` builds, one run from a state with no build
output, committed once (wall time, peak resident set size and its method, exit code, toolchain,
CPU, date, revision). `check.sh` writes its own measurements to `out/`, which is not tracked, and
does not change the committed record. `records/rust-check.json`: the pairs, the expected and
observed bits, and the result of the negative control.
