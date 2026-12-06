# f32-mix-smoothstep

Issue #451 asks for `mix a b t` and `smoothstep lo hi x` in the shared `f32` IR, defined by fixed
formulas and printed as those formulas, never as WGSL's built-ins `mix` and `smoothstep`. This
experiment writes the two formulas as functions on `Evidentc.Ir.FExpr`, with the shared library
unchanged, and checks them against the hypotheses fixed in [PREREGISTRATION.md](PREREGISTRATION.md):

- `mix a b t = a * (1 - t) + b * t`;
- `smoothstep lo hi x = u * u * (3 - 2 * u)` with `u = clamp((x - lo) / (hi - lo), 0, 1)`
  (`Evidentc.Ir.FExpr.clamp`), one rounding per operation.

Result: H1, H2 and H3 hold as proven. H4 and H5 are recorded `unknown`: together they reached
their cap of 200 lines, and the pre-registration stops the work "at a cap" without saying
whether a count equal to the cap is allowed, so the reading less favourable to the claims is
taken (see "Stopping rule as applied"). What the Rust check and `naga` showed for them is
reported below, at the cap, not as claims. Moving the definitions into `Evidentc/Ir.lean` is a
later change.

## Stopping rule as applied

The counting convention, quoted from PREREGISTRATION.md section 9:

> Counted: the physical lines (comments and blank lines included) of every `.lean` file under
> `experiments/f32-mix-smoothstep/` written for this experiment, except `Axioms.lean` and
> `lakefile.toml`. A hypothesis counts its own modules (section 8) and every module of the
> experiment they import, directly or through another module (the import closure). `Defs.lean`
> therefore counts toward every hypothesis whose modules import it. The root module
> `F32MixSmoothstep.lean` counts toward every hypothesis for its own lines only; its imports are
> not followed. [...] Where the counting is still ambiguous, the reading that gives the larger
> count is used.

Caps: H1 200, H2 150, H3 200, H4 and H5 together 200, package 700 (guide about 350), Rust check
250, any Lean process 4 GiB.

Running log (each row when a module was first written, before the next was started; the root
module was written first, with its final imports, so that its lines count toward every row).
`Main.lean` imports `F32MixSmoothstep.Programs` (and so `Defs`), not the root module.

| Module | UTC | H1 (cap 200) | H2 (cap 150) | H3 (cap 200) | H4+H5 (cap 200) | Package (cap 700) | Rust (cap 250) |
|---|---|---|---|---|---|---|---|
| `F32MixSmoothstep.lean` (root) | 2026-12-06T18:17Z | 14 | 14 | 14 | 14 | 14 | 0 |
| `F32MixSmoothstep/Defs.lean` | 2026-12-06T18:17Z | 44 | 44 | 44 | 44 | 44 | 0 |
| `F32MixSmoothstep/Nan.lean` | 2026-12-06T18:18Z | 131 | 44 | 44 | 44 | 131 | 0 |
| `F32MixSmoothstep/Controls.lean` | 2026-12-06T18:18Z | 131 | 105 | 44 | 44 | 192 | 0 |
| `F32MixSmoothstep/Programs.lean` | 2026-12-06T18:19Z | 131 | 105 | 128 | 128 | 276 | 0 |
| `Main.lean` | 2026-12-06T18:20Z | 131 | 105 | 128 | 200 | 348 | 0 |
| `check_mix_smoothstep.rs` | 2026-12-06T18:20Z | 131 | 105 | 128 | 200 | 348 | 125 |

Final counts (after the edits listed under Departures, none of which changed a line count): the
same as the last row. H4+H5 is at its cap of 200 exactly (`Main.lean` 72, `Programs.lean` 84,
`Defs.lean` 30, root 14). Every Lean process ran under `ulimit -v` of 4 GiB (check.sh), and none
failed.

**Is 200 within the cap of H4 and H5?** The pre-registration (section 9) says:

> **Caps** (Lean lines, by the convention above): H1 200, H2 150, H3 200, H4 and H5 together 200

and

> **At a cap.** Work on that hypothesis stops at once; its statement stays as written and is
> recorded `unknown`; what is proven of it is reported, not as a claim.

Neither sentence says whether a count equal to a cap is allowed ("200 or fewer") or already
stops the work ("fewer than 200"). The reading taken here is the one less favourable to the
claims: "at a cap" means a count that reaches it. Work on H4 and H5 stopped, by this reading,
when `Main.lean` was first written, and H4 and H5 are recorded `unknown`. After that point
`Main.lean` was edited three times (the counts of the tested claims filled in from the first run
of the Rust check, and a detail removed from a claim, as Departures lists), each keeping 72
lines; these edits are work after the cap, and the results they report are shown at the cap,
not as claims. The same position was taken where earlier experiments of this repository had two
readings of their stopping rules: the less favourable one. (The other reading, that a cap is the
largest count allowed and 200 is within it, would have recorded H4 and H5 as tested.)

The pre-registration's rule for ambiguity ("the reading that gives the larger count") is about
counting lines, not about reading the cap, so it does not by itself settle this.

The status change was made after the results were seen: the first version of this README
recorded H4 and H5 as tested under the other reading. Only the status and the wording changed;
the code, the inputs and the observed counts did not.

**The evidence that `Main.lean` was at 72 lines when first written.** The repository holds only
the running log above, written during the work. The session record of the work, which is not
part of the repository, shows `Main.lean` created in one write at 2026-12-06T18:20:20Z and
`wc -l` reporting 72 lines in the same second, before any edit of it; the three later edits
(18:21:05Z, 18:21:06Z, 18:22:16Z) each left it at 72 lines. No line was removed to fit the cap.

## Outcome per hypothesis

| Hypothesis | Claim | Status | Basis |
|---|---|---|---|
| H1 (NaN) | `mix_smoothstep_nan` | proven | `F32MixSmoothstep.mix_nan`, `F32MixSmoothstep.smoothstep_nan` |
| H2 (predicted values) | `mix_smoothstep_predicted` | proven, every prediction confirmed | `F32MixSmoothstep.mix_predicted`, `smoothstep_unit_predicted`, `smoothstep_equal_predicted` (`decide +kernel`) |
| H3 (lowerings) | `mix_smoothstep_lowerings` | proven | `F32MixSmoothstep.mix_smoothstep_lowerings`, instances of `Evidentc.Ir.F32Program.toRust?_eval`, `toWgsl?_eval`, `toWgsl?_noConstArith`; `mixProgram_checked`, `smoothstepProgram_checked` |
| H3 (no built-in printed) | part of the scope of `mix_smoothstep_lowerings` | tested, not proven | `#guard` tests in `Programs.lean`, a search in check.sh with a negative control |
| H4 (Rust) | `mix_smoothstep_rust` | unknown (at the cap) | observed, not claimed: check_mix_smoothstep.rs, rustc 1.97.1, x86_64 Linux, 1331 + 637 inputs |
| H4 (WGSL) | `mix_smoothstep_wgsl_valid` | unknown (at the cap) | observed, not claimed: naga-cli 30.0.2 |
| H5 (told apart) | `mix_smoothstep_told_apart` | unknown (at the cap) | observed, not claimed: the same run |
| WGSL's built-ins equal the formulas | none | not claimed | not run here |

- **H1.** For every environment and operands that have values, under `Binary32.rne`: a NaN value
  of `a`, `b` or `t` gives `mix a b t` the value `Binary32.nan`, and a NaN value of `lo`, `hi` or `x`
  gives `smoothstep lo hi x` that value. The proof uses that `+`, `-`, `*`, `/` give `nan` on a NaN
  operand, and that `clamp` keeps a NaN (both comparisons are false, `Binary32.lt_of_isNaN_left`,
  `Binary32.lt_of_isNaN_right`).
- **H3.** Both programs are checked by the kernel (`decide`), and the four ASTs are the outputs of
  the existing checked lowerings; no lowering code was added. The printed `smoothstep_of` writes
  `(x - lo) / (hi - lo)` nine times (three per `u`, three `u`), as `FExpr.clamp` and section 3
  fix it; nothing binds it once.
- **Axioms** (check.sh, `scripts/check-axioms.py`, 8 theorems): `mix_nan`, `smoothstep_nan` and the
  three H2 theorems depend on `propext` and `Quot.sound`; the two `_checked` theorems on `propext`;
  `mix_smoothstep_lowerings` on `propext`, `Classical.choice` and `Quot.sound`. None on
  `Lean.ofReduceBool`.

## H2: predictions and values found

Every value below was predicted in PREREGISTRATION.md section 4 before any computation, and the
kernel confirmed each one as predicted. No prediction was missed.

| Expression | Input | Predicted | Found |
|---|---|---|---|
| `mix a b t`, `(a, b) = (1.0, 2.0)` | `t = 0`, `1`, `0.5` | `1.0`, `2.0`, `1.5` | the same |
| `mix a b t`, `(a, b) = (-1.0, 0.5)` | `t = 0`, `1`, `0.5` | `-1.0`, `0.5`, `-0.25` | the same |
| `mix a b t`, `(a, b) = (0.25, -2.0)` | `t = 0`, `1`, `0.5` | `0.25`, `-2.0`, `-0.875` | the same |
| `smoothstep 0.0 1.0 x` | `x = -0.5`, `+0`, `0.5`, `1.0`, `2.0`, `+∞`, `-∞` | `+0`, `+0`, `0.5`, `1.0`, `1.0`, `1.0`, `+0` | the same |
| `smoothstep 1.0 1.0 x` | `x = +0`, `1.0`, `2.0` | `+0`, `nan`, `1.0` | the same |

## The Rust check (H4, H5): shown at the cap, not claimed

H4 and H5 are recorded `unknown` by the stopping rule. What follows is what the check showed at
this revision, after the work reached the cap; it is not counted as either claim.

`check_mix_smoothstep.rs` (written by hand, no crates) calls the printed `mix_of` and
`smoothstep_of`, compiled from `lake exe generate rust` by `scripts/check-generated.sh rust`, on
the inputs of PREREGISTRATION.md section 7. One run of check.sh with rustc 1.97.1 (`-O`) on
x86_64 Linux observed:

| | Inputs | Differ from the hand-written formula | NaN on both sides (with different bits) | Differ from the alternative |
|---|---|---|---|---|
| `mix` | 1331 | 0 | 563 (14) | 293 (`a + t * (b - a)`) |
| `smoothstep` | 637 | 0 | 217 (0) | 6 (`u * (u * (3 - 2u))`) |

The first input where `mix` and `a + t * (b - a)` differ is `a = +0, b = -0, t = 2` (`-0` and
`+0`); the first for `smoothstep` is `lo = -1, hi = 0.5, x = 0.25` (`0x3F6D097B` and `0x3F6D097C`).
For the 14 `mix` inputs, both sides gave a NaN but with different sign or payload bits; the cause
was not investigated (which NaN an operation returns when it gets more than one NaN can depend on
the order of the operands, which the compiler may change). H4 accepts any NaN for a NaN, as PREREGISTRATION.md section 5 says. H5 counts an input as
differing when the bits differ and the two results are not both NaN. The WGSL passes `naga`
validation (naga-cli 30.0.2). These are tests at one revision on one machine, not proofs.

A negative control (`check_mix_smoothstep --mutant`, the two alternatives in place of the
hand-written formulas) must fail the H4 comparison; it does, on 293 and 6 inputs. A copy of the WGSL
with one call of the built-in `mix` must be found by the search for built-in calls; it is. A
manifest with a wrong count must fail `scripts/tested-claims.py verify`; it does.

## Records

- `records/build.json`: one run of check.sh from a state with no build output of this package
  (`experiments/f32-mix-smoothstep/.lake` and `out` removed; the build output of evident-std and
  evidentc kept), copied from `out/build.json`. It holds the wall-clock seconds of the three
  builds, an observation on a shared machine, not a tested claim. check.sh writes its own
  measurements to `out/build.json` and never writes to `records/`.
- No GPU record.

## Departures

- `Defs.lean` defines `smoothU lo hi x` (the expression `u`) as a Lean function, used at each of
  the three places where `smoothstep` reads `u`. The resulting expression still has `u` written out
  at each use, with no declaration inside it, as section 3 fixes.
- Literals are `FExpr.lit 10 1`, `20 1`, `30 1` and `0 1`, printed `1.0`, `2.0`, `3.0`, `0.0`.
- `Main.lean` was first written with the counts of the tested claims as placeholders; they were
  filled in from the first run of check_mix_smoothstep.rs (the same lines; no line count changed).
  A detail naming the first differing input was then removed from a claim, since no rule checks it.
  A comment of `Controls.lean` was reworded after the first write, because the check for native
  evaluation in check.sh matched the word in it (same line count).
- Not in the pre-registration, added as controls: the `--mutant` run of the Rust check, the
  teeth of the search for built-in calls, and the teeth of the tested claims.
- H5 counts two NaN results as equal whatever their bits, so a difference that is only a NaN
  payload does not count toward telling the formulas apart.
- No experiment on this branch has a `measure.py` for build times, so check.sh measures the
  builds itself and writes `out/build.json`.

## Not checked

- WGSL's built-ins `mix` and `smoothstep`, and any GPU run: nothing here runs the WGSL.
- That the printed code calls no built-in is a text search and `#guard` tests, not a theorem.
- The Rust check covers the fixed inputs of section 7 only, on one machine; other inputs,
  platforms and rustc versions are not tested.
- Directed rounding: the theorems of H1 and H2 are about `Binary32.rne`; H3 holds over every
  binary32 interface.

## Running

```sh
bash experiments/f32-mix-smoothstep/check.sh
```

It requires lake, python3, rustc 1.97.1 (for example `RUSTUP_TOOLCHAIN=1.97.1`) and naga-cli.
