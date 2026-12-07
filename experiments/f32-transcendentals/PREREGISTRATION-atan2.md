# f32-transcendentals: pre-registration of `atan2` and of a kernel that reads a hue angle

This document was written before the definitions, the proofs and the checks of `atan2` and of
the hue kernel were written, and is committed on its own, before them. It fixes the question,
the design, the hypotheses, the predictions, the negative controls, the stop rule and the
placement, so that the results in `README.md` can be read against it. It is not updated as the
work changes; a later deviation is recorded in `README.md` with its reason.

No prototype of the program was run before this document was written. The predictions below
are estimates by hand from the design, and from the ratio between the proven bounds and the
largest measured errors of `log` and of `sin` and `cos` (`README.md`). Three things were
computed or observed before it, and are disclosed here as the prototype of `sin` and `cos` was:

- the high and low parts of the four offsets (section 4), with a Python script using `fractions`
  and `decimal` (120 digits), outside the repository;
- the values of Rust's `f32::atan2` at zeros, infinities, NaN and a few extreme finite values
  (section 2), with a small Rust program compiled by `rustc -O` of Rust 1.97.1 on x86_64 Linux
  (Ubuntu, glibc 2.39), outside the repository. This observes the target, not the program;
- the text of the C standard's Annex F for `atan2`, read in the committee draft N1570.

The decimal literals of the coefficients are fixed by a rule (section 4) and computed when the
code is written.

## 1. Question

Can `atan2(y, x)` on `f32` be written as one program of the shared IR
(`Evidentc.Ir.F32Program`) from the IR's present operations, without changing `Evidentc/`,
lowered to Rust and WGSL by the existing checked lowerings, with an error bound against the
exact angle that is proven in Lean with mathlib on every pair of finite inputs (both zeros
excepted), with its values at zeros, infinities and NaN stated and compared with Rust's
`f32::atan2`; and can a shading kernel that reads a hue angle with it and turns the angle back
into a direction with `cos` and `sin` be generated as one program with a bound composed from the
parts?

## 2. Searched before writing

- **This repository.** The issue search of the GitHub repository for `atan2` finds only the issue
  that asks for it (open); no pull request. `git log --all --oneline | grep -i atan` finds
  nothing. A search of the files (not `.lake/`) for `atan` finds the reserved word `atan2` in
  `Evidentc/Target/WgslPredeclared.lean`, the row `asin` of `docs/transcendentals.md`, whose
  WGSL accuracy is inherited from `atan2`, and the series `2·atanh(s)` of `log`. No program, no
  bound, no test of an arctangent exists.
- **The IR** (`Evidentc/Ir.lean`, `FExpr`): `var`, `lit` (non-negative decimals of at most 20
  digits, at most `10^20` in value), `add`, `sub`, `mul`, `div`, `neg` (sign bit flipped, exact),
  `ofU32`, `pow`, `sqrt`, `trunc`, `floor`, `ofBits`, `selectLt`, and the definitions on them
  `FExpr.min`, `FExpr.max`, `FExpr.clamp`, `FExpr.selectLeGuard`, `FExpr.selectLe`,
  `FExpr.step`, `FExpr.fract`, and the renaming `Evidentc.Ir.renameDecls`, `prefixDecls`
  (`Evidentc/Ir/Rename.lean`). There is no `maxNum` in the IR (only in
  `experiments/f32-maxnum`), no bit cast from `f32` to `u32` and no read of the sign bit.
  Negative constants are written `neg (lit …)`; the program below needs none.
- **mathlib** (the revision pinned by `experiments/exp-f32`): `Real.hasSum_arctan` (the series
  of `arctan x` for `|x| < 1`), `Real.arctan_add`, `Real.arctan_one`, `Real.arctan_inv_of_pos`,
  `Real.arctan_neg`, `Real.arctan_tan`, `Real.arctan_lt_pi_div_two`, `Real.hasDerivAt_arctan`,
  `Complex.arg`, `Complex.tan_arg`, `Complex.arg_of_re_nonneg`,
  `Complex.arg_of_re_neg_of_im_nonneg`, `Complex.arg_of_re_neg_of_im_neg`, and the alternating
  series bounds `Antitone.alternating_series_le_tendsto`, `Antitone.tendsto_le_alternating_series`
  (`Mathlib/Analysis/SpecificLimits/Normed.lean`). There is no real `atan2` (the angle is
  `Complex.arg`), no lemma that connects `Complex.arg` with `arctan` directly, and nothing about
  a floating point arctangent.
- **Reusable parts of this repository**: `F32Transcendentals.SinCos.hornerAlt` (Horner's form with
  alternating signs in a declaration named `r2`), `ExpF32.SinCosBound.sincos_step` (one step
  `c - y·q` with `0 ≤ c ≤ 1`, `|y| ≤ 1`), `add_exact_grid`, `add_rel`, `zero_sub_exact`,
  `pi_bounds`, and `Binary32Real.div_rel`, `div_err`, `mul_rel` (`experiments/binary32-real`).
- **The targets** (read for this document; paraphrases, not quotations):
  - WGSL, W3C Candidate Recommendation Draft of 28 November 2026 (the version that
    `docs/transcendentals.md` cites): § 17.5.8 `atan2` returns an angle in `[-π, π]` whose tangent
    is `y ÷ x`, the quadrant chosen by the signs; as an example of an implementation it gives
    `atan(y/x)` for `x > 0` and `atan(y/x) ± π` for `x < 0` by the sign of `y`; it notes that the
    error is unbounded when `|x|` is very small (for example subnormal), at the origin, and when
    `y` is subnormal or infinite. It states no value for zeros, infinities or NaN. § 15.7.4.1
    gives for `f32` an accuracy of 4096 ULP when `|x|` is in `[2^-126, 2^126]` and `y` is finite
    and normal. § 15.7.2 lets an implementation ignore the sign of a zero and give an
    indeterminate value for an infinity or a NaN.
  - Rust 1.97.1, `f32::atan2`: the four-quadrant arctangent of `self` (`y`) and `other` (`x`),
    with a table by the signs of `x` and `y` including signed zeros (`x ≥ +0`: `arctan(y/x)`, in
    `[+0, π/2]` for `y ≥ +0` and `[-π/2, -0]` for `y ≤ -0`; `x ≤ -0`: `arctan(y/x) + π` in
    `[π/2, π]` for `y ≥ +0`, `arctan(y/x) - π` in `[-π, -π/2]` for `y ≤ -0`); precision
    unspecified and non-deterministic; it currently corresponds to `atan2f` of the C library on
    Unix and Windows. It states nothing about infinities and NaN. Rust's behaviour is therefore
    tested on the platform of CI (x86_64 Linux, glibc), not assumed.
  - C, ISO/IEC 9899:201x committee draft N1570 (12 April 2011),
    <https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf>, Annex F, read for this
    document. F.10.1.4 lists: `atan2(±0, −0)` returns `±π`; `atan2(±0, +0)` returns `±0`;
    `atan2(±0, x)` returns `±π` for `x < 0` and `±0` for `x > 0`; `atan2(y, ±0)` returns `−π/2`
    for `y < 0` and `π/2` for `y > 0`; `atan2(±y, −∞)` returns `±π` and `atan2(±y, +∞)` returns
    `±0` for finite `y > 0`; `atan2(±∞, x)` returns `±π/2` for finite `x`; `atan2(±∞, −∞)` returns
    `±3π/4`; `atan2(±∞, +∞)` returns `±π/4`. F.10 ¶11: a function with a NaN argument returns a
    NaN; ¶13 (recommended practice): that NaN should be one of the NaN arguments, except perhaps
    for the sign. The published standard was not read; the draft is cited as such.
- **Rust's `f32::atan2`, observed** before this document (Rust 1.97.1, `rustc -O`, x86_64 Linux,
  glibc 2.39, `libm.so.6`), on every pair of `±0`, `±1`, `±2^-149`, `±(2^128 - 2^104)`, `±∞` and
  the NaNs `0x7FC00000`, `0xFFC00000` (144 pairs): every pair with a zero or an infinity gives
  the value that F.10.1.4 lists, as the binary32 values `±0`, `±0x3F490FDB` (π/4),
  `±0x3FC90FDB` (π/2), `±0x4016CBE4` (3π/4) and `±0x40490FDB` (π), signs of zeros included.
  A NaN input gives a NaN with the bits of `x` when `x` is a NaN (also when `y` is one), and
  those of `y` otherwise. On three finite pairs and their negations the result is not the
  binary32 value nearest the exact angle: `(1, −2^-149)`, `(2^128 − 2^104, −1)` and
  `(2^128 − 2^104, −2^-149)` give `0x3FC90FDA`, where the nearest value of `π/2 + ε` is
  `0x3FC90FDB` (the C library's `atan2f` is not correctly rounded there).
- **The alternative of an assumed primitive** (`experiments/assumed-ops`, and the opaque call of a
  target built-in asked for elsewhere): see section 3.

## 3. Why a program, not an assumed primitive

`docs/transcendentals.md` decides by four principles. Rust promises nothing for `f32::atan2`
(principle 2 excludes lowering to it), and WGSL promises 4096 ULP on a restricted domain only,
with no special values and an unbounded error where the hue of a grey colour is read (near the
origin). An assumed primitive would carry those two statements as assumptions, and
`experiments/assumed-ops` found an implementation (lavapipe) outside WGSL's stated bound for
`exp`, so such an assumption can be false in practice. A program has a bound that is a theorem
and fixed bits on the CPU (principle 4). It is feasible: the angle passes through one rounded division (four in all, section 5), exact
comparisons and exact negations, and the polynomial is a Taylor series whose remainder mathlib
bounds; the pieces are those of `sin` and `cos`. If the bound cannot be completed within the stop
rule (section 9), the program and its tests stay, the bound is recorded as unknown, and the
assumed primitive remains the route for a caller that needs a stated accuracy; no weaker bound is
put in its place.

## 4. Definitions

- `u = 2^-24`. `fl(c)` is the `f32` value nearest the real `c`.
- **The reference angle** `θ(y, x)` of finite `y`, `x`, not both zero: `Complex.arg (x + y·i)`
  (in `(-π, π]`), except `θ = -π` when `y` is `-0` and `x < 0`. This is the convention of
  Rust's table above for a signed zero; the proof connects `Complex.arg` with `arctan` through
  `Complex.tan_arg` and `Real.arctan_tan` (or the three lemmas `Complex.arg_of_re_*`).
- **Domain of the bound** `D`: every pair of finite `f32` values `(y, x)` that are not both
  zero (of either sign), as bit patterns: `(2^32 - 2^24)^2 - 4` pairs. Nothing is excluded for
  large or subnormal values.
- **Special values** (the program's specification outside `D`: the list of N1570 F.10.1.4 quoted
  in section 2, with `π`, `π/2`, `π/4`, `3π/4` read as their high parts below, and for a NaN the
  choice of this document; the tests compare it with Rust): `(±0, +0) → ±0`,
  `(±0, -0) → ±fl(π)`, `(±0, x < 0) → ±fl(π)`, `(±0, x > 0) → ±0`, `(y > 0, ±0) → fl(π/2)`,
  `(y < 0, ±0) → -fl(π/2)`, `(±y, +∞) → ±0` and `(±y, -∞) → ±fl(π)` for finite `y`,
  `(±∞, x) → ±fl(π/2)` for finite `x`, `(±∞, +∞) → ±fl(π/4)`, `(±∞, -∞) → ±fl(3π/4)`, and a NaN
  input gives a NaN: the input `x` when it is a NaN, otherwise the input `y` (the order Rust was
  observed to follow; the claims compare NaN as NaN, not its bits).
- **The high and low parts of the four offsets** `K ∈ {π/4, π/2, 3π/4, π}`. `Khi` is the binary32
  value just above `K`, which for all four is also the nearest; `Klo` is the binary32 value nearest
  `Khi − K`, written as the shortest decimal literal that rounds to it. Computed exactly with
  Python's `fractions` and `decimal` (120 digits), with `π` from the 100-digit literal
  `3.14159265358979323846264338327950288419716939937510582097494459230781640628620899862803482534211706`
  (cross-checked to 98 digits against Machin's formula `16·arctan(1/5) − 4·arctan(1/239)` summed
  in `decimal`), and the bit patterns cross-checked with Python's `struct` rounding:

  | `K` | `Khi` | `Khi` exact | `Khi − K` | `Klo` | `Klo` literal (`lit m e`) | `\|Khi − Klo − K\|` |
  |---|---|---|---|---|---|---|
  | `π/4` | `0x3F490FDB` | `0.785398185253143310546875` | `2.1855695000931214·10^-8` | `0x32BBBD2E` | `2.1855694e-8` (`21855694`, `15`) | `8.6·10^-16` |
  | `π/2` | `0x3FC90FDB` | `1.57079637050628662109375` | `4.3711390001862428·10^-8` | `0x333BBD2E` | `4.371139e-8` (`4371139`, `14`) | `1.7·10^-15` |
  | `3π/4` | `0x4016CBE4` | `2.35619449615478515625` | `5.9624402274030175·10^-9` | `0x31CCDE2E` | `5.9624403e-9` (`59624403`, `16`) | `9.2·10^-17` |
  | `π` | `0x40490FDB` | `3.1415927410125732421875` | `8.7422780003724857·10^-8` | `0x33BBBD2E` | `8.742278e-8` (`8742278`, `14`) | `3.4·10^-15` |

  Each `Khi` is above `K`, so each low part is subtracted and every literal is non-negative. The
  literals of `Khi` are `lit 7853982 7`, `lit 15707964 7`, `lit 23561945 7`, `lit 31415927 7`
  (the shortest decimals that round to them). Every `m` is below `10^20`, and every value is
  finite, so each literal passes `Binary32.literalOk`. Each `Klo` is below half a unit in the
  last place of its `Khi` (`2.98·10^-8`, `5.96·10^-8`, `1.19·10^-7`, `1.19·10^-7`), so
  `Khi − Klo` rounds to `Khi`: at `q = 0` the program returns `Khi` itself. The `Klo` of `π/2` is
  the `pio2Mid` of `SinCos` (`0x333BBD2E`), an independent check. The proof re-checks the bits
  of every literal with the kernel (as `SinCosBound.lit_bits` does).
- **Coefficients**: the Taylor series `arctan q = q - q^3/3 + q^5/5 - … - q^23/23`, that is the
  coefficients `1/3, 1/5, …, 1/23` (11), written with alternating signs as subtractions, each as
  the shortest decimal of its binary64 value (the rule of `sinCoeffs`). No fit and no tool:
  Taylor is chosen because its remainder is bounded by `Real.hasSum_arctan` and the alternating
  series bound, while a minimax fit of lower degree would need a pointwise certificate of its
  error that the stop rule does not allow for.

## 5. The program

`atan2_f32(y, x)`, with the parameters `y` and `x` in that order (as `f32::atan2` and WGSL):

```
ay  = y < 0 ? -y : y                      // |y| (a -0 stays -0; only magnitudes are read)
ax  = x < 0 ? -x : x
n   = ax < ay ? ax : ay                   // the smaller magnitude (swap: ax < ay)
d   = ax < ay ? ay : ax                   // the larger
n1  = d - d < 1 ? n : (n - n < 1 ? 0 : 1) // d infinite: (0, 1) if n is finite, (1, 1) if not
d1  = d - d < 1 ? (0 < d ? d : 1) : 1     // both zero: (0, 1)
big = !(d1 / 2^64 < 2^62)                 // d1 ≥ 2^126 (2^64, 2^62 are literals of ≤ 20 digits)
n2  = big ? n1 * 0.25 : n1                // exact where it matters; keeps n2 + d2 finite
d2  = big ? d1 * 0.25 : d1
fold = d2 < n2 + n2                       // ratio n2/d2 above 1/2 (exact comparison)
num = fold ? n2 - d2 : n2                 // exact when folded (Sterbenz: d2/2 < n2 ≤ d2)
den = fold ? n2 + d2 : d2
q   = num / den                           // q in [0, 1/2], or in [-1/3, 0] when folded
r2  = q * q
p   = q - q * (r2 * hornerAlt [1/3, 1/5, …, 1/23])  // arctan q, Taylor degree 23
rx  = 1 / x;  ry = 1 / y                  // only to read the sign of a zero
xneg = x < 0 or rx < 0;  yneg = y < 0 or ry < 0     // nested selectLt
(Khi, Klo, σ) by (xneg, swap, fold):
   x ≥ 0: (0, 0, +) | (π/4, +) folded | swapped: (π/2, −) | swapped, folded: (π/4, −)
   x < 0: (π, −)    | (3π/4, −) folded | swapped: (π/2, +) | swapped, folded: (3π/4, +)
v   = σp - Klo                            // σp is p or -p (neg, exact)
w   = Khi + v                             // Khi + Klo = 0 for the first case
z0  = yneg ? -w : w
z   = selectLeGuard x (selectLeGuard y z0 y) x   // a NaN input is returned
```

All of it is `+`, `-`, `*`, `/`, `neg`, decimal literals, `selectLt` and `FExpr.selectLeGuard`
(two `selectLt` each); no `trunc`, `floor`, `sqrt`, conversion or bit cast, so the program has
a value on every pair of bit patterns. The program has four divisions: `d1 / 2^64` (a test of
magnitude, exact wherever its result is near the threshold `2^62`), `num / den` (the only
division whose rounding enters the angle), and `1 / x` and `1 / y` (read only through the sign of
the result, to tell `−0` from `+0`). Estimate (not a prediction that is judged): about 40
arithmetic operations, these 4 divisions among them, 4 negations and about 35 `selectLt`.

Error budget by hand, first order, each rounding at most `u` relative: `q` within `u`
(direct) or `2u` (folded; the numerator is exact); `p` within about `2.5u` (direct) or `3.4u`
(folded) of `arctan` of the exact ratio (the final subtraction `u`, the rounding of `q·(r2·h)`
weighted by `|q²·h| ≤ 0.08`, the remainder below `0.05u`); the two sums of the reconstruction
`u·|v| + u·|θ|`. The worst case is the folded first octant at the ratio `1/2`, where
`|p| / |θ| ≤ 0.694`: about `0.694·(3.4 + 1)·u + u ≈ 4.0·u` relative. Below the normal range
the division and the products round absolutely (at most `2^-150` each, or to zero), hence the
absolute term `2^-149` in H1.

## 6. Hypotheses, predictions, and what refutes them

- **H1 (error bound, proof).** For every `(y, x)` in `D`, the program returns, in
  `Binary32.rne`, a finite `z` with `|z - θ(y, x)| ≤ C·u·|θ(y, x)| + 2^-149`, against mathlib's
  `Complex.arg` (and `Real.arctan`), with no axiom beyond `propext`, `Classical.choice` and
  `Quot.sound`, in `experiments/exp-f32` (`ExpF32/Atan2Bound.lean`), named
  `ExpF32.Atan2Bound.atan2_f32_error`. Prediction: `C ≤ 4.5` (hand estimate `4.0`); the theorem
  states the smallest value in steps of `0.1` that the proof gives. A larger `C` refutes the
  prediction, not H1. A pair of `D` found outside any bound of this form with `C ≤ 8` (by a test
  or a counterexample in the proof) refutes the design, and is recorded as such.
- **H2 (special values, proof and test).** (a) Proven by the kernel (`decide`) on the 8 pairs of
  zeros and of infinities, `(±0, ±0)` and `(±∞, ±∞)`: the program returns the values of section 4.
  (b) Tested: on every pair of the special set `V × V` (section 7, S4) that has a zero, an
  infinity or a NaN, the program's bits equal the values of section 4 and those of Rust's
  `f32::atan2` on the platform of CI (NaN compared as NaN). A pair where Rust differs from
  section 4 refutes the reading of Rust and is recorded with both values; a pair where the
  program differs from section 4 is a defect. The pairs of `V × V` with two finite nonzero values
  are in `D` and are judged by the bound of H1, not by equality with Rust: Rust was observed to
  differ there from the nearest value (section 2), and the program is predicted to give
  `0x3FC90FDB` on `(1, −2^-149)`, `(2^128 − 2^104, −1)` and `(2^128 − 2^104, −2^-149)`, where Rust
  gives `0x3FC90FDA`. The number of finite pairs of `V × V` with other bits than Rust's is
  recorded as information.
- **H3 (lowering, proof).** The Rust and WGSL ASTs return the program's value over every binary32
  interface, from `Evidentc.Ir.F32Program.toRust?_eval` and `toWgsl?_eval`, without a change to
  `Evidentc/`; the WGSL AST has no constant arithmetic (`toWgsl_noConstArith`).
- **H4 (independent implementation, test).** The Lean vectors (S4 and 4000 pairs from S3) equal an
  implementation in Python with exact rational arithmetic (the rounding of
  `../exp-f32/check_vectors.py`) on every pair, and those in `D` are within the bound of H1 of
  `θ(y, x)` computed with `decimal` to at least 60 digits by a method other than the program's
  (repeated halving `arctan t = 2·arctan(t / (1 + √(1 + t²)))` before the series, and `π` from
  Machin's formula).
- **H5 (measurement, test).** The compiled Rust has the bits of the Lean vectors, and is within
  the bound of H1 (with a margin of `2^-40·|θ|` for the reference) of Rust's `f64::atan2` on every
  pair of S1, S2 and S3. Prediction: the largest relative error over the pairs with
  `|θ| ≥ 2^-100` is between `1.5·u` and `3.0·u`; a value outside refutes the prediction. A pair
  outside the proven bound refutes the assumption that Rust's `f32` arithmetic is the model's or
  the accuracy of the reference, and is reported as such.
- **H6 (negative controls, test).** Section 8.
- **H9 (WGSL on lavapipe, test with a record).** WGSL states no special values for `atan2`
  (section 2), so the reading of WGSL can be observed on an implementation only. Section 7, S6,
  runs on Mesa lavapipe (the CPU Vulkan driver that `experiments/gpu-conformance` already uses,
  installed on this machine and in CI's `gpu-conformance` workflow) (a) WGSL's built-in `atan2`
  and (b) the emitted WGSL `atan2_f32`, both on `V × V`, and (b) also on the 4000 pairs of S3
  that are Lean vectors. Predictions: (b) has the bits of the IR program on every pair (NaN as
  NaN), since lavapipe computes binary32 with round-to-nearest on the CPU; a pair that differs
  refutes it and is recorded with both values. (a) is observed, not predicted: the values it
  gives at each special pair, and which of them equal section 4, are recorded. A difference of
  (a) from section 4 is a fact about lavapipe, which WGSL allows, and not a failure; it is what a
  caller of the built-in would get, and why the program does not lower to it.
- **H7 (the hue kernel, proof and test).** Section 10.
- **H8 (no change elsewhere).** `Evidentc/`, `std/`, `experiments/binary32-real` and the
  programs, generator outputs, costs and tested claims of `log`, `sin` and `cos`, `sin(ln x)` and
  the bumps are unchanged (their committed costs and tested claims still pass; the outputs of
  `generate` for them are compared byte for byte once, by hand, with those of this document's
  commit). The bound module imports `ExpF32.SinCosBound` and adds to it nothing.

## 7. Measurement

Exhaustive measurement of pairs (`2^64`) is impossible; every set below is fixed here, and the
pseudo-random ones are drawn with SplitMix64 from the stated seeds. The reference for S1 to S3 is
Rust's `f64::atan2` of the two inputs converted exactly; for S4 the section 4 values and
`f32::atan2`.

- **S1, ratio sweep, `x > 0`:** `x = 1.0` and every finite `y ≥ +0` (bit patterns `0x00000000` to
  `0x7F7FFFFF`, 2139095040 pairs). Every representable ratio with one magnitude equal to `1`:
  the direct and the folded branch, swapped and not, subnormal and huge `y`.
- **S2, ratio sweep, `x < 0`:** `x = -1.0` and the same `y`, 2139095040 pairs.
- **S3, pseudo-random pairs** (seed `0x61746E3200000000` plus the index of the part): (a) 2^26
  pairs of uniform finite bit patterns; (b) 2^27 pairs whose exponents differ by at most 2, with
  uniform mantissas, signs and a uniform exponent of `x` in the normal range, so that the ratio
  is near `1/2` or `1` often; (c) 2^24 pairs with both exponents at least 125 (the scaling `big`);
  (d) 2^24 pairs with both values subnormal or one subnormal and one normal; (e) 2^22 pairs at
  `y = ±(x/2)·(1 + k·2^-23)` and `y = ±x·(1 + k·2^-23)`, `|k| ≤ 8`, around the threshold of the
  fold and the diagonal. 4000 of S3 (the first 800 of each part) are also Lean vectors.
- **S4, special set:** `V` = `±0`, `±2^-149`, `±(2^-126 - 2^-149)`, `±2^-126`, `±0.5`, `±1`, `±2`,
  `±2^126`, `±(2^128 - 2^104)`, `±∞`, and the NaNs `0x7FC00000`, `0xFFC00000`, `0x7F800001`:
  25 values, `V × V` = 625 pairs.
- **S6, lavapipe:** a program `src/bin/atan2.rs` of `experiments/gpu-conformance` (cargo feature
  `atan2`, as `exp`), with `run-atan2.sh` and the record `records/atan2.json`, following
  `run-exp.sh`: the inputs are read from a storage buffer, so that naga cannot evaluate the
  built-in as a const-expression; results are compared with `scripts/f32_results.rs` (bit
  equality up to NaN). The record holds the driver and loader versions, the adapter, wgpu and
  wesl, the counts, and for (a) the bits of each special pair. A negative control: a copy of the
  emitted WGSL with the coefficient `1/5` replaced by `1/4` must make (b) report mismatches. The
  run is made by hand, as the runs of most run scripts there are (`run-exp.sh` among them), and its claims name the
  record and its date (AGENTS.md: a GPU run that CI cannot repeat on every pull request). Adding
  it to the `gpu-conformance` workflow, as `run-posterize.sh` is, needs an edit of
  `.github/workflows/`, which a pull request that places a result may not make; it is proposed
  as a separate pull request after this work, not part of it. Without the record, H9 and the
  claims on WGSL stay unknown and the issue's second condition is unmet for WGSL.

The counts, the largest errors and their inputs, the rustc version (pinned to CI), the platform
and the glibc version are recorded by the run and checked against the manifest
(`scripts/tested-claims.py`). Only S3 and S4 are run for the mutants, to keep the job within its
timeout.

## 8. Negative controls

Each mutant changes one part of the program and is emitted through the same generator and run
through the same measurement (S3, S4). Predictions:

- (a) `octant`: `σ` of the two folded cases with `x < 0` exchanged: caught (errors of order `1`).
- (b) `coef`: the coefficient `1/5` replaced by `1/4`: caught (about `0.0016` absolute at `q = 1/2`).
- (c) `threshold`: the fold test `d2 < n2 + n2` replaced by `d2 < n2` (never folds): caught near
  the diagonal (Taylor at `q = 1`), on S3 (b) and (e).
- (d) `zero-sign`: the reciprocal tests removed (`yneg = y < 0`, `xneg = x < 0`): no change on `D`
  but for `y = -0`, so caught by S4 against section 4 and Rust (`(-0, 1)` gives `+0`).
- (e) `no-scale`: `big` never taken: caught on S3 (c), where `n2 + d2` overflows and `q` is `-0`.
- (f) `no-23`: the last coefficient `1/23` dropped (degree 21): predicted **not** caught; the
  remainder grows to about `0.2·u` relative, inside the bound. It is recorded as a limit of the
  measurement (it cannot tell degree 21 from 23), as the third mutant of `sin` and `cos` was.

In addition, a Lean vector moved by one unit in the last place must be rejected by the Python
check, and a manifest with a wrong count by `tested-claims.py teeth`.

## 9. Stop rule

Lines are counted as `wc -l` reports them for the committed file: comments, docstrings and blank
lines included. Caps:

- `ExpF32/Atan2Bound.lean`: a guide of 1400 lines and a hard cap of 1800. Beyond the guide, work
  continues only after `README.md` lists what remains and an estimate of its lines; at the hard
  cap it stops.
- `ExpF32/HueBound.lean`: hard cap 400 lines.
- `F32Transcendentals/Atan2.lean` (program, values, `decide` of H2 (a), lowerings): 500 lines;
  `Atan2Mutant.lean` 150; `Hue.lean` 250; `HueMutant.lean` 100.
- Checks: `check_atan2.py` 500 lines, `atan2_cpu.rs` 600 lines, `hue_cpu.rs` 400 lines.

When a cap is reached before its theorem or check is complete, the work stops there, what exists
is committed, the claim is recorded as unknown with the reason and an estimate of what remains,
and no weaker statement is put in its place. A refutation of the design (H1) also stops the
work at that point.

## 10. The hue kernel

- **Kernel.** Two programs of the parameters `a`, `b` (the two chroma axes of a colour), as the
  colour helpers of shading kernels that read a hue angle write it:
  `h = (10^-12 < a·a + b·b) ? atan2(b, a) : 0`, then `hue_cos_f32 = cos h` and
  `hue_sin_f32 = sin h`, the unit vector of the hue. Each is one `F32Program`: the declarations of
  `atan2_f32` renamed by `Evidentc.Ir.renameDecls` with an injective renaming (`y` read as `b`,
  `x` as `a`, the rest prefixed `t_`), the guard, then the declarations of `SinCos.cosProgram`
  (or `sinProgram`) renamed alike with the prefix `c_` and `x` read as `h`, composed as `sin(ln x)`
  is (`Rings.lean`). No hue shift: a shifted angle leaves `[-π, π]`, where the bound of `sin` and
  `cos` holds, and a wrap is not part of this work.
- **H7 (a), value and lowering, proof.** Each program is checked, its value over every binary32
  interface is the composition of `Atan2.value` and `SinCos.cosValue` (`sinValue`) with the guard,
  and its Rust and WGSL ASTs return it.
- **H7 (b), bound, proof** (`ExpF32/HueBound.lean`). For finite `a`, `b`: where the computed guard
  holds, `|z - cos θ(b, a)| ≤ (4.2 + π·C)·u + 2^-149` (and the same for `sin`), absolute, from
  H1, `sin_f32_error`, `cos_f32_error` and `|cos s - cos t| ≤ |s - t|`; where it does not, `z` is
  `1` (`cos`) and `0` (`sin`) exactly. The bounds of `sin` and `cos` assume `|x| ≤ π`, and the
  program's angle can be `±fl(π)`, the one `f32` value above `π` that it can reach (proven from the
  monotonicity of rounding); those two inputs are covered by two lemmas that evaluate the programs
  there and compare with `π` to 20 digits. The stated constant is `4.2 + π·C` rounded up to an
  integer (19 for `C = 4.5`).
- **H7 (c), measurement, test.** S5: 2^26 pairs with `a`, `b` uniform in value in
  `[-0.5, 0.5]` (24-bit mantissas, seed `0x6875650000000000`), 2^22 pairs of uniform finite bit
  patterns, and 2^20 pairs with `a² + b²` within a factor of 2 of `10^-12`; the reference is
  `a / hypot(a, b)` and `b / hypot(a, b)` in `f64` where the program's guard holds, and `1`, `0`
  where it does not. Prediction: the largest absolute error is at most `6·u` for both; a larger
  value refutes the prediction. No input outside the bound of H7 (b).
- **H7 (d), negative controls, test.** `cos` and `sin` exchanged, and `atan2(a, b)` in place of
  `atan2(b, a)`: each must leave the bound on S5.

## 11. Placement and files

- `experiments/f32-transcendentals`: `F32Transcendentals/Atan2.lean` (the program, its value, the
  `decide` of H2 (a), the Rust and WGSL ASTs; Lean core and evidentc), `Atan2Mutant.lean`,
  `Hue.lean`, `HueMutant.lean`; the generator commands `atan2-rust`, `atan2-wesl`,
  `atan2-vectors`, `atan2-mutant NAME`, `atan2-manifest`, `atan2-cost` and the same for `hue-`;
  `check_atan2.py`, `atan2_cpu.rs`, `hue_cpu.rs`, `atan2-cost.json`, `hue-cost.json`,
  `tested-claims-atan2.txt`, `tested-claims-hue.txt`; the steps in `check.sh`; a section of
  `README.md`.
- `experiments/exp-f32`: `ExpF32/Atan2Bound.lean`, `ExpF32/HueBound.lean` and their lines in
  `Axioms.lean`; no change to its unit.
- `governance/units/f32-transcendentals/atan2.json`, destination `evidentc-core`, as
  `sin-cos.json`: `atan2` on `f32` as a program of the shared IR, checked, with its value and its
  lowerings proven, Lean core and evidentc only (the bound needs mathlib and is in
  `experiments/exp-f32`). `governance/units/f32-transcendentals/hue.json`, destination
  `model-kernel`, as `rings.json`. Two new unit files, nothing else under `governance/`.
- `docs/transcendentals.md`: a section `atan2: (b)`, with the WGSL, Rust and C readings of
  section 2.
- `experiments/gpu-conformance`: `src/bin/atan2.rs`, the feature `atan2` in `Cargo.toml`,
  `run-atan2.sh`, `records/atan2.json`, a section of its `README.md` (S6). The step in
  `.github/workflows/gpu-conformance.yml` is proposed separately (S6).

## 12. Claims planned

| Claim | Planned status | Evidence |
|---|---|---|
| The program is checked; its value is `Atan2.value ops y x` over every binary32 interface | proven | `F32Transcendentals.Atan2.program_checked`, `program_evalWith` |
| On `D`, a finite `z` with `\|z - θ\| ≤ C·u·\|θ\| + 2^-149` | proven, in `experiments/exp-f32` | `ExpF32.Atan2Bound.atan2_f32_error` |
| The values at `(±0, ±0)` and `(±∞, ±∞)` | proven | `F32Transcendentals.Atan2.special_zero_inf` (`decide`) |
| The Rust and WGSL ASTs return the program's value | proven | `atan2Rust_evalF32`, `atan2Wgsl_evalF32`, `atan2Wgsl_noConstArith` |
| On `V × V`, the program's bits equal section 4 and Rust's `f32::atan2` | tested | `atan2_cpu.rs` (x86_64 Linux, Rust 1.97.1, glibc version recorded) |
| The Lean vectors equal the Python implementation and are within the bound of `θ` to 60 digits | tested | `check_atan2.py` |
| The compiled Rust is within the bound on S1, S2, S3 | tested | `atan2_cpu.rs` (reference `f64::atan2`) |
| Mutants (a) to (e) leave the bound or the special values; (f) does not | tested | `check.sh`, `Atan2Mutant.lean` |
| Rust's `f32` arithmetic is binary32 with round-to-nearest-even | assumed | as for `sin` and `cos` |
| WGSL computes the program's value, or its special values, on every implementation | unknown | WGSL fixes no rounding, may ignore the sign of zero and leaves infinities indeterminate |
| On lavapipe, the emitted WGSL `atan2_f32` has the program's bits on `V × V` and the 4000 vector pairs | tested, with the record `gpu-conformance/records/atan2.json` and its date | `run-atan2.sh` (S6 (b)) |
| On lavapipe, WGSL's built-in `atan2` at the special pairs: the values observed, and which equal section 4 | tested, with the same record | `run-atan2.sh` (S6 (a)) |
| The same on another driver or on GPU hardware | unknown | not run |
| Hue kernel: value and lowerings | proven | `F32Transcendentals.Hue.*` |
| Hue kernel: absolute bound `(4.2 + π·C)·u + 2^-149` where the guard holds | proven, in `experiments/exp-f32` | `ExpF32.HueBound.hue_cos_error`, `hue_sin_error` |
| Hue kernel: within the bound on S5; two mutants leave it | tested | `hue_cpu.rs`, `check.sh` |

Out of scope: the one-argument `atan`, `asin` and `acos`, the wrapped difference of two angles
`atan2(sin(a - h), cos(a - h))`, a hue shift with a wrap, a GPU run of the hue kernel, a GPU run
of `atan2_f32` on S1 to S3, and a tolerance between CPU and GPU.
