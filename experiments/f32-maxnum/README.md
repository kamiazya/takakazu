# f32-maxnum

The question, the definitions, the hypotheses H1–H5, the controls and the stopping rule were
fixed before the work in [PREREGISTRATION.md](PREREGISTRATION.md); this README reports the
outcome against it, departures included.

Issue #453 asks for `maxNum` and `minNum` with the semantics of Rust's `f32::max` and
`f32::min`: when exactly one operand is a NaN, the result is the other operand. This experiment
writes them as definitions on what the shared IR already has, `Evidentc.Ir.FExpr.selectLt` and
two literals (`F32Maxnum/Defs.lean`):

- `nanOr a b r = selectLt a 1.0 r (selectLt 0.0 a r b)`: `b` when `a` is a NaN, else `r`;
- `maxNum a b = nanOr a b (selectLt a b b a)`, `minNum a b = nanOr a b (selectLt b a b a)`.

**`maxNum` is a different operation from `FExpr.max`, not a fix of it.** `FExpr.max a b`
(`selectLt a b b a`) returns `a` when either operand is a NaN. posterize-f32 uses `FExpr.max` and
`FExpr.min` on purpose, so that a NaN input gives a NaN result
(`experiments/posterize-f32/PosterizeF32/Kernel.lean`, lines 18–25); that choice stays as it
is. `maxNum` and `minNum` are for ports of Rust code that calls `x.max(y)` and wants Rust's
answer on a NaN.

## Stopping rule as applied

The counting convention, as pre-registered (section 10, verbatim):

> **Counting convention.** Counted: the physical lines (comments and blank lines included) of
> every `.lean` file under `experiments/f32-maxnum/` written for this experiment, except
> `Axioms.lean` and `lakefile.toml`. A module counts toward the hypothesis it serves; a module
> serving two hypotheses counts in full toward both. A definition goes in the module of the
> first hypothesis (in the order H1–H5) that uses it; if that rule is not followed, the strict
> whole-file reading applies: every hypothesis that uses anything in a file counts the whole
> file. Where the counting is ambiguous, the reading that gives the larger count is used.
> `Spec.lean` and the root module count toward every hypothesis. The Rust check is counted
> separately.

Caps (section 10): H1 200 (with `Spec.lean`), H2 100, H3 120, H4 150 (`Main.lean`), H5 the same
150 (it reuses the generator of H4, which counts toward H5 as well); the package 600 Lean lines;
the Rust check 150 lines; any Lean process needing more than 4 GiB. The guide of about 300 Lean
lines is not a cap.

How the modules are assigned. `Spec.lean` and the root module `F32Maxnum.lean` count toward
every hypothesis. `Defs.lean` holds the definitions of section 3.2, first used by H1, and the
theorems of H1. `Lower.lean` holds only the theorems of H2 and the two lemmas on checkedness that
they use. `Controls.lean` holds C1–C5 and the two definitions only they use (`ev` and C4's
mutant). `Main.lean` (H4 and H5) defines the two programs, which H4 uses first, and imports
`Defs.lean` for `maxNum` and `minNum` only. The placement rule is followed, so the whole-file
reading does not apply.

Which modules a hypothesis counts is ambiguous, and section 10 settles an ambiguity: "Where the
counting is ambiguous, the reading that gives the larger count is used." So a hypothesis counts
every module of the experiment that its modules import, directly or through another module, and
that includes the imports of the root module: section 10 counts the root module toward every
hypothesis, and the root module `F32Maxnum.lean` imports `Spec.lean`, `Defs.lean`, `Lower.lean`
and `Controls.lean`. Counted so:

- H1, H2 and H3: the root module and every module it imports, 4 + 21 + 87 + 60 + 65 = 237 lines,
  against caps of 200, 100 and 120;
- H4 and H5: those and `Main.lean`, 237 + 71 = 308 lines, against 150.

**Every hypothesis, H1 included, is therefore recorded `unknown`**, as written and not weakened;
what was shown for them is reported in "Shown at this revision, past the caps", not as claims. The
caps are not raised and the counts are not redone to come within a cap.

Smaller readings, for information only and not used for any claim: counting each hypothesis by
the modules its own modules import, with the root module for its own 4 lines only, gives H1 112
(within 200), H2 172, H3 177, H4 and H5 183 (each past its cap); counting each by its own modules
only gives the rows of the log below. The smaller reading rests on this: the root module counts
by rule for its own lines, and its imports reach a hypothesis only through a module of that
hypothesis that imports it. Searched with `grep` for `import F32Maxnum`: only `Axioms.lean`, which
is not counted, imports the root module. Two reviews of this pull request read the root module
differently (by its own lines only, or with its imports); since the reading is ambiguous, the
larger count is used. If the maintainers later settle the reading, the record can be revised
accordingly.

Running log (each row appended when the module was first written, before the next module was
started; counts by `wc -l`; times are UTC):

| After | UTC | H1 | H2 | H3 | H4 | H5 | Package | Rust |
|---|---|---|---|---|---|---|---|---|
| `Spec.lean` 21, root 4 | 2026-12-06T16:23:51Z | 25 / 200 | 25 / 100 | 25 / 120 | 25 / 150 | 25 / 150 | 25 / 600 | — |
| `Defs.lean` 87 (H1) | 2026-12-06T16:24:27Z | 112 / 200 | 25 / 100 | 25 / 120 | 25 / 150 | 25 / 150 | 112 / 600 | — |
| `Lower.lean` 60 (H2) | 2026-12-06T16:25:18Z | 112 / 200 | 85 / 100 | 25 / 120 | 25 / 150 | 25 / 150 | 172 / 600 | — |
| `Controls.lean` 65 (H3) | 2026-12-06T16:25:39Z | 112 / 200 | 85 / 100 | 90 / 120 | 25 / 150 | 25 / 150 | 237 / 600 | — |
| `Main.lean` 71 (H4, H5) | 2026-12-06T16:26:32Z | 112 / 200 | 85 / 100 | 90 / 120 | 96 / 150 | 96 / 150 | 308 / 600 | — |
| `check_maxnum.rs` 84 (H4, H5) | 2026-12-06T16:26:52Z | 112 / 200 | 85 / 100 | 90 / 120 | 96 / 150 | 96 / 150 | 308 / 600 | 84 / 150 |

The rows count each module by itself. The counts at this revision are the same as in the last
row. That the counts did not change between the first writing of a module and the fixes made
after it (two `simp` calls in `Defs.lean`, a comment in `Controls.lean`, the text of one claim in
`Main.lean`) cannot be checked: no commit was made in between, so only the rows above record the
first counts. The package, 308 Lean lines, is
just over the guide of about 300, which is not a cap. No Lean process exceeded 4 GiB: every one
ran under `ulimit -v` of 4 GiB and none failed (peak resident set sizes in `records/build.json`).

## Outcome

| Hypothesis | Outcome |
|---|---|
| H1 bits | **unknown** by the stopping rule (cap of 200 lines passed: 237, counting the modules imported, the root module's included) |
| H2 lowerings | **unknown** by the stopping rule (cap of 100 lines passed: 237) |
| H3 controls | **unknown** by the stopping rule (cap of 120 lines passed: 237) |
| H4 Rust and WGSL | **unknown** by the stopping rule (cap of 150 lines passed: 308) |
| H5 the built-in differs | **unknown** by the stopping rule (cap of 150 lines passed: 308) |

No hypothesis holds under the pre-registration.

## Shown at this revision, past the caps (not counted as claims)

At this revision the caps are passed (by the count above); these are checked on every run.
They are reported because they exist, not as outcomes of the hypotheses.

- **For H1**: `maxnum_bits` and `minnum_bits` are proven: under `rne`, on every pair of bit
  patterns, NaNs and both zeros included, the value of `maxNum a b` (`minNum a b`) is that of
  `maxNumSpec` (`minNumSpec`). `Defs.lean`, which holds them, was written at 16:24:27 UTC, when H1
  counted 112 lines under the larger count (only `Spec.lean`, `Defs.lean` and the root module
  had been written); with `Lower.lean` (16:25:18) it counted 172, and it passed its cap of 200 at
  16:25:39, when `Controls.lean` was written (237). After that, `Defs.lean` changed only in two
  `simp` calls.
- **For H2**: `maxNum_toRust`, `minNum_toRust`, `maxNum_toWgsl`, `minNum_toWgsl` are proven,
  instances of `Ir.FExpr.toRust_evalF32` and `Ir.FExpr.toWgsl_evalF32` with no new lowering code,
  under the premise that the expression is checked; `maxNum_checked` and `minNum_checked` give a
  sufficient condition (`a` reads a variable, and `a`, `b` are checked).
- **For H3**: `c1`–`c5` are proven, kernel-decided (`decide +kernel`; below).
- **For H4**: 0 of 882 comparisons failed on the 441 pairs; the printed WGSL validates with naga
  (below).
- **For H5**: the check fails on the built-ins, 4 of 882 comparisons, all on two zeros of
  different sign, in one recorded build (rustc 1.97.1, x86_64-unknown-linux-gnu; settings in
  `records/rust-check.json`); not a property of `f32::max` in general (below).

Any statement that relies on H1–H5 holds only as "assuming Hn (unknown under the
pre-registration)". For example: assuming H1 and H2, the Rust and WGSL lowerings of a checked
`maxNum a b` have the value of `maxNumSpec`.

Axioms (`Axioms.lean`, 15 theorems, `scripts/check-axioms.py`): `propext` and `Quot.sound` for
`maxnum_bits`, `minnum_bits` and `c1`–`c5`; `propext` only for `maxNum_checked` and
`minNum_checked`; `propext`, `Classical.choice`, `Quot.sound` for the four lowering theorems and
the two library theorems they instantiate; no `Lean.ofReduceBool`.

How the theorems of H1 are proven. A value `x` that is not a NaN has `signedUnits x < signedUnits 1.0` or
`0 < signedUnits x` (`lt_one_or_zero_lt`, since the move to the core
`Binary32.lt_one_or_zero_lt`, with the values of the two literals decided by the kernel), so
`nanOr` gives `r` on it and `b` on a NaN (`nanOr_val`, since the move `FExpr.nanOr_val`, by
`Binary32.lt_of_isNaN_left` and `Binary32.lt_of_isNaN_right`); when `b` is a NaN and `a` is not,
the inner choice gives `a`. The theorem is one equation: the value of `maxNum a b` is
`do let x ← a; let y ← b; pure (maxNumSpec x y)`, which is `some (maxNumSpec x y)` when both
operands have values and `none` when either has none.

## Controls (H3)

At this revision the cap of H3 is passed (by the count above); these are not claims, and H3 is
recorded unknown. Each evaluates the definitions under `rne` on the variables `x` and `y` bound to bit patterns
(`n = 0x7FC00000`).

| Control | Statement (theorem) |
|---|---|
| C1 | `maxNum` and `minNum` give `1.0` on `(n, 1.0)` and `(1.0, n)`, and `n` on `(n, n)` (`c1`) |
| C2 | on `(-0, +0)` both give `-0`, on `(+0, -0)` both give `+0`: the first operand (`c2`) |
| C3 | `FExpr.max` and `FExpr.min` give `n` on `(n, 1.0)`; `maxNum` and `minNum` give `1.0` (`c3`) |
| C4 | the mutant whose NaN test uses one constant, `selectLt a one r (selectLt one a r b)`, gives `0.0` on `(1.0, 0.0)`, where `maxNumSpec 1.0 0.0 = 1.0` (`c4`) |
| C5 | `maxNum (+∞, n) = +∞`, `maxNum (-∞, 1.0) = 1.0`, `minNum (-∞, n) = -∞` (`c5`) |

## The Rust check (H4) and the built-ins (H5)

This section reports what is observed at this revision, **past the caps of H4 and H5; these
are not claims**, and H4 and H5 are recorded unknown.

`lake exe generate rust` prints `max_num(x: f32, y: f32) -> f32` and `min_num` from the checked
lowering (`if (x) < (1.) { … } else { if (0.) < (x) { … } else { y } }`), and `generate wgsl` the
WGSL functions (`select(…)`); neither calls a built-in `min` or `max` (searched by `check.sh`).
`check_maxnum.rs` (hand-written, no crates) runs the functions of a library `maxnum` on every
ordered pair of the 21 bit patterns of section 6 (441 pairs, 882 comparisons for max and min) and
requires: on two NaNs, a NaN; on operands that compare equal (`x == y`), the first operand's
bits; otherwise the bits of `f32::max` / `f32::min` computed in the check program. For H5 this
last case compares the built-ins with themselves: on pairs that do not compare equal, H5 can only
pass, and only the pairs that compare equal and the pairs of two NaNs test the built-ins. For H5 the
same program is linked against `generate rust-builtin`, which prints `f32::max(x, y)` and
`f32::min(x, y)`.

Build settings observed (`records/rust-check.json`, `settings`):

- rustc 1.97.1 (8bab26f4f 2026-07-14), LLVM 22.1.6, target `x86_64-unknown-linux-gnu`;
- the library (printed functions, or the built-ins): `scripts/check-generated.sh rust`, that is
  `rustc --edition=2021 --crate-type lib -Dwarnings`, no `-O` (opt-level 0);
- the check program: `rustc --edition=2021 -Dwarnings -O` (opt-level 2), linked with `--extern`;
- CPU: `Intel(R) Xeon(R) Processor`, 4 logical CPUs; Linux.

Results:

- **H4 (printed functions)**: 0 of 882 comparisons failed. On `(+0, -0)` both `max_num` and
  `min_num` gave `0x00000000`, on `(-0, +0)` both gave `0x80000000`: the first operand. On two
  NaNs they gave the second operand's bits (`maxNumSpec`), a NaN.
- **H5 (built-ins)**: the check fails, 4 of 882 comparisons, exactly the four on two zeros of
  different sign: `f32::max(+0, -0) = 0x80000000`, `f32::min(+0, -0) = 0x80000000`,
  `f32::max(-0, +0) = 0x00000000`, `f32::min(-0, +0) = 0x00000000`. In this build both built-ins
  returned the **second operand** on those pairs. On every other pair they agreed with the
  check (on two NaNs they returned the first operand's bits, a NaN; the signalling NaN
  `0x7F800001` was returned unchanged by both the printed functions and the built-ins).

What could be concluded (section 4, H5), **assuming H5 (unknown under the pre-registration)**.
The observed `f32::max` and `f32::min`, in this compiled binary with these settings, returned the
second operand on two zeros of different sign, so calling them would not meet `maxNumSpec`
there. **It does not show that every build does so**:
another toolchain, target, optimization level or call site may differ, and whether the check
program, built with `-O`, inlined the library's function across the crate boundary was not
examined. Nothing here shows what `f32::max` returns on two zeros in general; the repository's
sources do not settle it (section 2), and the choice of definitions over `selectLt` does not rest
on H5.

`check.sh` compares both outcomes and every row (expected and observed bits) with the committed
`records/rust-check.json` on each run, and fails if they differ; whichever way H5 comes out, the
run of the built-ins alone does not fail `check.sh`.

WGSL: the printed WGSL validates with naga (naga-cli 30.0.2), observed past the cap of H4. The
WGSL lowering theorem (shown after H2's cap, not a claim) is about the semantics of the WGSL AST
only. No WGSL is run here, and on a WGSL implementation a NaN or an
infinite operand of `<` may be an indeterminate value under the Finite Math Assumption
(§ 15.7.2), so Rust's answer on a NaN is **not claimed** for WGSL on a real implementation.

## Records

- `records/build.json`: per package that `check.sh` builds (evident-std, evidentc, this package):
  the command, wall time, peak resident set size (KiB) and its method, exit code, toolchain, CPU
  model, logical CPUs, date (UTC), and the revision (null: neither `REVISION` nor `GITHUB_SHA`
  was set). It is the record of one run of `check.sh` from a state with no build output of this
  package (its `.lake` and `out` removed; evident-std and evidentc were already built, which is
  why their builds took 0.1 s); `check.sh` writes its own measurements to `out/build.json`, which
  is not tracked, and does not change the record.
- `records/rust-check.json`: the settings above, the summaries of both runs (pairs,
  comparisons, failures, the failing rows of H5), and one row per pair: `x`, `y`, and for max and
  for min the expected bits (`nan` on two NaNs), the printed function's bits and the built-in's
  bits. Compared by `check.sh` on every run (the settings are not compared).

## Departures from the pre-registration

- **The count was corrected twice in review.** The first version of this README counted each
  hypothesis by its own modules only, reported H1–H3 proven, H4 tested and H5 observed, and left
  the reading to the maintainers. Review pointed out that section 10 settles an ambiguous count by
  the larger reading; with the modules each hypothesis imports, H2–H5 passed their caps (172,
  177, 183, 183) and were recorded unknown, H1 (112) still within its cap. Two reviews then read
  the root module differently (by its own 4 lines, or with the modules it imports); since that
  reading is ambiguous too, the larger count is used: with the root module's imports, every
  hypothesis passes its cap (237, 237, 237, 308, 308), and H1 is recorded unknown as well. The
  maintainers can settle the reading later, and the record can be revised then.
- **H5 is a claim of the manifest** (`f32_max_zero_observed`), whose statuses are proven, tested,
  assumed, unknown and refuted, with no "observed"; it is recorded unknown, and its evidence says
  what is observed past the cap, in one compiled binary.
- **The claims of H1 are two** (`maxnum_bits`, `minnum_bits`) and C1–C5 are one claim
  (`maxnum_controls`); section 8 named them as a group.
- **H2 has the premise that the expression is checked**, the premise of the existing lowering
  theorems; `maxNum_checked` and `minNum_checked` give a sufficient condition. An expression whose
  first operand reads no variable (such as a literal) is refused by the checked lowering and is
  not covered.
- **Two optimization levels.** Section 4 speaks of one optimization level. The library holding
  the function under test is built by the repository's shared checker without `-O`; the check
  program that calls it is built with `-O`. Both are recorded.
- **`check.sh` writes `out/build.json`, not `records/build.json`**, so that a warm run does not
  replace the record of the run from a state with no build output.
- **The revision in `records/build.json` is null**: the run was local, with neither `REVISION`
  nor `GITHUB_SHA` set.
- **The package is just over the guide** of about 300 Lean lines (308), which is not a cap.

## Lessons

- A root module that imports the modules of the hypotheses makes every hypothesis count every
  module once the root module counts toward each of them. A pre-registration should state how
  the root module is counted (its own lines only, or with its imports).

## Not checked

- Any GPU or other WGSL implementation; what such an implementation returns on a NaN.
- Other toolchains, targets, optimization levels or call sites of `f32::max` and `f32::min`.
- Whether `-O` inlined the library function into the check program.
- Inputs outside the 21 bit patterns, for the compiled Rust (the theorems shown for H1, past its cap, cover every pair in the model).
- The placement of the unit (`docs/placement-policy.md`); proposed in section 7, not assessed
  here.
- What Rust's documentation says `f32::max` and `f32::min` return on two operands that compare
  equal. It was not quoted verbatim: the tools available here returned the documentation of
  Rust 1.97.1 only in part, and only the first line of the documentation of `f32::max` was
  confirmed word for word ("Returns the maximum of the two numbers, ignoring NaN."). So the
  reason for not printing `f32::max` stays the one of the pre-registration: which operand it
  returns there is not settled by any source in this repository. Quoting the documentation is
  left to later work.
- Whether `check.sh` fails when `records/rust-check.json` differs from the run (no altered
  record was tried).

## Running

```sh
bash experiments/f32-maxnum/check.sh
```

## After the move to the core (2026-12-07)

`nanOr`, `maxNum` and `minNum` moved to `Evidentc/Ir.lean` as `FExpr.nanOr`, `FExpr.maxNum` and
`FExpr.minNum` (the same expressions; `maxNum a b` is `nanOr a b (FExpr.max a b)`), with
`FExpr.nanOr_val`, `FExpr.maxNum_rne`, `FExpr.minNum_rne`, `FExpr.maxNum_checked` and
`FExpr.minNum_checked`; the test for a NaN uses the core's `Binary32.lt_one_or_zero_lt`. Here
`nanOr`, `maxNum` and `minNum` are abbreviations of the core's, and `maxnum_bits`,
`minnum_bits`, `maxNum_checked` and `minNum_checked` are proved by the core's theorems, so this
experiment's `lt_one_or_zero_lt` and `nanOr_val` are gone. The results above are those of the
revision before the move; after it, the generated Rust, WGSL and manifest and the axioms of
`Axioms.lean` were compared with those of that revision and are byte-identical. The line counts
above are of that revision. The pre-registration (section 3.2) and the first docstring of `Defs.lean` said that `a` is
printed four times and `b` three times; the printed functions show `a` six times and `b` five
times, as the core's docstring says. The docstring is corrected; the pre-registration is not
changed.
