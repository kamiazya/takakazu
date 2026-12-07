# f32-mix-smoothstep: pre-registration

This document was written before any definition, proof, script or code of the experiment it
describes, and is committed alone. It fixes the question, the definitions, the hypotheses, the
controls, what would refute each hypothesis, the stopping rule and the records, so that the
results in `README.md` can be read against it. It is not updated as the work changes; a later
deviation is recorded in `README.md` with its reason. The skeleton (`scripts/new-experiment.py
f32-mix-smoothstep`) is created after this document is committed.

Notation: `rne` is `Evidentc.Binary32.rne`; `nan` is `Evidentc.Binary32.nan` (`0x7FC00000`);
`isNaN` is `Evidentc.Binary32.isNaN`. "Kernel-decided" means proven by `decide` or `rfl` in the
Lean kernel, without `native_decide`.

## 1. Question

Issue #451 asks for `FExpr.mix a b t` and `FExpr.smoothstep lo hi x` in the shared `f32` IR,
defined by fixed formulas and printed as those formulas, never as WGSL's built-ins `mix` and
`smoothstep`. No experiment of the repository writes either formula today, so they are tried
here first, as functions on `FExpr` in an experiment, with the shared library unchanged; moving
them into `Evidentc/Ir.lean` is a later pull request, after the result.

Can the two formulas be written on what the IR already has, so that their value under `rne` on a
NaN operand is known, their Rust and WGSL lowerings are covered by the existing lowering theorems,
the printed Rust agrees with an independent hand-written Rust of the same formulas, and a check
can tell the formulas from common alternatives?

Out of scope: any change to `Evidentc/`, `std/` or another experiment; a GPU run (the issue
reports one; it is cited, not repeated); WGSL's built-ins themselves; directed rounding.

## 2. Searched before writing

- `Evidentc/Ir.lean`: `FExpr.min`, `FExpr.max`, `FExpr.clamp` are definitions on `selectLt`,
  printed as comparisons and choices, never as built-ins. `clamp x lo hi = selectLt hi x hi (max
  x lo)`: a NaN `x` gives `x`; a NaN bound is never chosen.
- `Evidentc/Target/Binary32.lean`: `addWith`, `mulWith`, `divWith` give `nan` when an operand is a
  NaN; `subWith x y = addWith x (neg y)`.
- Issue #451 gives the formulas: `mix(a, b, t) = a * (1 - t) + b * t`, and `smoothstep(lo, hi, x) =
  u * u * (3 - 2 * u)` with `u = clamp((x - lo) / (hi - lo), 0, 1)`, one rounding per operation.
- Searched for `smoothstep`, `mix(`, `FExpr.mix`, `lerp` under `Evidentc/` and `experiments/`: no
  experiment writes either formula (`smoothstep` appears only in the list of WGSL predeclared
  names).

## 3. Definitions fixed now

In `F32MixSmoothstep/Defs.lean`, on `Evidentc.Ir.FExpr`, with literals `1.0`, `2.0`, `3.0`, `0.0`:

- `mix a b t = add (mul a (sub 1.0 t)) (mul b t)`;
- `smoothstep lo hi x = mul (mul u u) (sub 3.0 (mul 2.0 u))` with
  `u = clamp (div (sub x lo) (sub hi lo)) 0.0 1.0` (`FExpr.clamp`).

`u` is written out wherever it occurs (no declaration inside the expression); the programs of
section 6 may bind operands by declarations.

## 4. Hypotheses

- **H1 (NaN, proven).** Under `rne`, for every `env`, `fenv` and operands that have values: if any
  of `a`, `b`, `t` has a NaN value, `mix a b t` has the value `nan`; if any of `lo`, `hi`, `x` has
  a NaN value, `smoothstep lo hi x` has the value `nan`.
- **H2 (predicted values, kernel-decided).** The values below are predicted now, by hand from the
  formulas and the IEEE operations, before any computation; each is then checked as a theorem.
  A prediction the kernel does not confirm is recorded as missed, with the value found; it is
  not rewritten.
  - `mix a b t`, on `(a, b)` in `(1.0, 2.0)`, `(-1.0, 0.5)`, `(0.25, -2.0)`:
    - `t = 0`: `a` (`a * 1 = a`, `b * 0` is a zero, and `a` plus a zero is `a` for `a ≠ 0`):
      `1.0`, `-1.0`, `0.25`;
    - `t = 1`: `b`: `2.0`, `0.5`, `-2.0`;
    - `t = 0.5`: `1.5`, `-0.25`, `-0.875` (every product and sum exact).
  - `smoothstep 0.0 1.0 x`:
    - `x = -0.5`: `+0` (`u` clamps to the literal `0.0`, and `+0 * 3 = +0`);
    - `x = +0`: `+0`;
    - `x = 0.5`: `0.5` (`u = 0.5`, `0.25 * 2`);
    - `x = 1.0`: `1.0`;
    - `x = 2.0`: `1.0` (`u` clamps to `1.0`);
    - `x = +∞`: `1.0`; `x = -∞`: `+0`.
  - `smoothstep 1.0 1.0 x` (`hi - lo = +0`):
    - `x = 0.0`: `+0` (`-1 / +0 = -∞`, which clamps to `0.0`);
    - `x = 1.0`: `nan` (`+0 / +0` is a NaN, which `clamp` keeps);
    - `x = 2.0`: `1.0` (`1 / +0 = +∞`, which clamps to `1.0`).
  No other point is part of H2. Further values of the check of section 7 are observations, not
  predictions.
- **H3 (lowerings, proven).** Two programs (section 6) are checked, and their Rust and WGSL
  lowerings evaluate to the programs' values, as instances of the existing program-level lowering
  theorems, with no new lowering code; the WGSL has no constant arithmetic (as the floor programs
  of posterize-f32 state it). That no built-in `mix` or `smoothstep` is printed is checked by
  `#guard` tests and a search in `check.sh`, not proven.
- **H4 (Rust, tested).** The printed Rust `mix_of` and `smoothstep_of`, compiled with `rustc`,
  agree by bits with a hand-written Rust of the same formulas in `f32` (`a * (1.0 - t) + b * t`;
  `u * u * (3.0 - 2.0 * u)` with `u = ((x - lo) / (hi - lo))` clamped as `FExpr.clamp` does) on a
  fixed list of inputs (section 7), NaNs and both zeros included. The printed WGSL passes `naga`
  validation. A test at one revision on one machine.
- **H5 (the formulas are told apart, tested).** On the same inputs, the check finds at least one
  input where `mix` differs by bits from `a + t * (b - a)`, and at least one where `smoothstep`
  differs from `u * (u * (3 - 2u))`. If it finds none, that is recorded, and the inputs do not
  tell the formulas apart.

## 5. What would refute

- **H1**: an operand with a NaN value for which the value is not `nan`; or no proof for the
  definitions as written (recorded, not worked around by changing the definitions without a
  recorded deviation).
- **H2**: a predicted value that the kernel does not confirm. Each missed prediction is recorded
  with the value found; H2 holds only if every prediction is confirmed.
- **H3**: a program that is not checked, or a lowering theorem that does not apply without new
  lowering code.
- **H4**: one input on which the printed Rust and the hand-written Rust differ by bits (except
  between two NaNs, where any NaN is accepted), or WGSL that `naga` rejects.
- **H5**: no differing input for a formula; recorded as such.

## 6. Programs

`mixProgram`: parameters `a`, `b`, `t`, result `mix a b t`. `smoothstepProgram`: parameters
`lo`, `hi`, `x`, result `smoothstep lo hi x`. Both in `F32MixSmoothstep/Programs.lean`.

## 7. The Rust check

Inputs, fixed now: for `mix`, every ordered triple from `{+0, -0, 1.0, -1.0, 0.5, 0.1, 2.0,
largest finite, +∞, -∞, a quiet NaN}` (1331 triples); for `smoothstep`, `lo` and `hi` from
`{+0, -0, 1.0, -1.0, 0.5, 2.0, a quiet NaN}` and `x` from the same set plus `0.25`, `0.75`,
`1.5`, `-0.5`, `+∞`, `-∞` (7 × 7 × 13 = 637 triples). `check_mix_smoothstep.rs` is written by hand
(no crates), compiled with `rustc` (the repository's pinned toolchain, offline), and reports the
counts of H4 and H5.

## 8. Design and placement

- A new experiment `experiments/f32-mix-smoothstep` (library `F32MixSmoothstep`), Lean core,
  evident-std and evidentc only. No mathlib, no other experiment.
- Modules: `Defs.lean` (section 3), `Nan.lean` (H1), `Controls.lean` (H2), `Programs.lean` (H3),
  `Main.lean` (the generator: Rust, WGSL, manifest; H4, H5), `check_mix_smoothstep.rs` (H4, H5),
  `Axioms.lean`, and the root module `F32MixSmoothstep.lean`.
- Placement: one unit, `f32-mix-smoothstep/package`, **proposed for** `evidentc-core`
  (incubation of definitions on what the core already has). The proposal is not a decision.

## 9. Stopping rule

**Counting convention**, fixed now, including the root module:

- Counted: the physical lines (comments and blank lines included) of every `.lean` file under
  `experiments/f32-mix-smoothstep/` written for this experiment, except `Axioms.lean` and
  `lakefile.toml`.
- A hypothesis counts its own modules (section 8) and every module of the experiment they
  import, directly or through another module (the import closure). `Defs.lean` therefore counts
  toward every hypothesis whose modules import it.
- The root module `F32MixSmoothstep.lean` counts toward every hypothesis for its own lines only;
  its imports are not followed. No module of a hypothesis may import the root module (`Main.lean`
  imports the modules it needs); if one does, that hypothesis counts the root module's imports
  too, and this is recorded.
- A definition goes in the module of the first hypothesis (in the order H1–H5) that uses it,
  except the definitions of section 3, which are in `Defs.lean`.
- Lines are counted and logged in `README.md` when each module is first written, before the next
  module is started.
- Where the counting is still ambiguous, the reading that gives the larger count is used.

**Caps** (Lean lines, by the convention above): H1 200, H2 150, H3 200, H4 and H5 together 200
(`Main.lean` serves both, with the modules it imports). Package cap 700 Lean lines; guide about
350. Rust check cap 250 lines. Any Lean process needing more than 4 GiB is a cap too.

**At a cap.** Work on that hypothesis stops at once; its statement stays as written and is
recorded `unknown`; what is proven of it is reported, not as a claim. A hypothesis that depends on
it (H3 and H4 on the definitions only, none on another hypothesis's outcome) is stated with the
unknown one as an explicit premise, or recorded unknown with it. No cap is raised after the work
starts.

## 10. Claims and status (planned)

| Claim | Planned status | Basis |
|---|---|---|
| `mix_smoothstep_nan` (H1) | proven | Lean theorems |
| `mix_smoothstep_predicted` (H2) | proven, if every prediction is confirmed; refuted otherwise, with the missed points | kernel-decided |
| `mix_smoothstep_lowerings` (H3) | proven | instances of the existing lowering theorems |
| `mix_smoothstep_rust` (H4) | tested | compiled Rust against a hand-written Rust, fixed inputs |
| `mix_smoothstep_wgsl_valid` (H4) | tested | `naga` validation |
| `mix_smoothstep_told_apart` (H5) | tested | counts of differing inputs |
| WGSL's built-ins equal the formulas | not claimed | not run here |

`scripts/tested-claims.py` checks that each tested claim states what the check observed.

## 11. Records

`records/build.json`: one run of `check.sh` from a state with no build output, committed once;
`check.sh` writes its own measurements to `out/`, which is not tracked. No GPU record.
