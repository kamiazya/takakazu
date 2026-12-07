# f32-cbrt: pre-registration

This document was written before any definition, proof, script or code of the experiment it
describes, and is committed alone. It fixes the question, the program, the hypotheses, the
predictions, the controls, what would refute each hypothesis, the stopping rule and the records,
so that the results in `README.md` can be read against it. It is not updated as the work changes;
a later deviation is recorded in `README.md` with its reason. Line numbers cited as `path:line`
are those of the main branch at 048ae1c. The pull request #476 (reading the exponent field of an
`f32`) is not merged at that revision; its definitions are cited by name, as they are at its head
2a98597, not by line. The names used here are brought in line with the names #476 has once it is
merged, before implementation, and the change is recorded in `README.md` as a departure.

Notation: `rne` is `Evidentc.Binary32.rne`; `u = 2^-24` (`Binary32Real.u`,
`experiments/binary32-real/Binary32Real/Basic.lean:42`); `toReal` is the real value of a bit
pattern (`Basic.lean:45`). `ops` ranges over every binary32 interface (`Binary32Ops`).
**Kernel-decided** means proven by `decide` (also `decide +kernel`) or `rfl` in the Lean kernel; it
excludes `#guard`, which is evaluated by compiled code and not checked by the kernel, and
`native_decide` (`Lean.ofReduceBool`), which is not used anywhere in this experiment. The word is
used in this sense only. **Prediction (made now)** marks a prediction made in this document, before
any measurement or proof.

## 1. Question

Issue #440: the `f32` IR has no cube root. A model that needs `x^(1/3)` builds the range reduction
from 15 comparisons and exact scalings, and the issue reports that this runs about 6 times slower
than the target's `powf` on the CPU (three cube roots 92 ns against three `powf` 15 ns, median of
31 runs; 0.9502 ULP measured on every finite `x > 0`, not proven). Its second "done when" item
asks for "a cube root as an `f32` library program with a proven error bound, as `Exp.program` does
for `exp`".

This experiment asks: can the cube root be written as an `f32` program of the shared IR
(`Evidentc.Ir.F32Program`) from the IR's own operations and the exponent field of #476, without
division, checked and lowered to Rust and WGSL by the existing checked lowerings; is its range
reduction exact; does it return, for every finite nonzero `x` of either sign, a finite value
within 1 ULP of the real cube root, proven over ℝ in `experiments/binary32-real`'s setting by the
route of `ln` and `sin`; what does it return at `±0`, `±∞` and NaN; does the compiled Rust meet the
bound on every bit pattern; and how fast is it against the 15-stage reduction of #440 and against
`powf(x, 1/3)`?

Out of scope: any change to `Evidentc/`, `std/` or another experiment; a primitive `cbrt` or `pow`
in the IR, and an assumed target operation (the third "done when" item of #440, section 10);
correct rounding (the bound is 1 ULP; how often the result is the nearest `f32` is measured, not
claimed); a GPU run and a tolerance between CPU and GPU; WGSL's flushing of subnormals and its
reassociation (§ 15.7.2, § 15.7.5, as summarized in `docs/transcendentals.md:18`); `f16` and
vector types.

### 1.1 Design decisions reflected here

Three questions were settled before writing, by the author of this document under the
maintainer's standing delegation of design choices, and reported when made; they are not
decisions that the maintainer recorded. Each is stated with the answer chosen and how this
document makes it precise.

| # | Question | Answer chosen | Made precise here |
|---|---|---|---|
| 1 | Where and how is the error bound proven? | Over ℝ, with mathlib, through `experiments/binary32-real`, by the same route as `ln` and `sin` | The program and its lowerings are in a package with Lean core and evidentc only; the bound is in a second package that requires `experiments/binary32-real` (section 9), as `F32Transcendentals.Log` and `ExpF32.LogBound` are split |
| 2 | What accuracy is targeted? | Within 1 ULP | `\|z − y\| ≤ ulp(y)` for every finite nonzero `x`, subnormals included, with `y` the real cube root and `ulp` as defined in section 3.1; a relative form `\|z − y\| ≤ 2·u·\|y\|` follows and is stated for comparison with the precedents (section 3.1) |
| 3 | What does it do for negative inputs? | `cbrt(x) = −cbrt(−x)`, the real cube root | Odd symmetry bit for bit on every pattern that is not a NaN; `±0` give `±0`, `±∞` give `±∞`, a NaN gives a NaN (the input itself) (section 3.3, H4) |

## 2. Searched before writing

- **The IR's operations** (`Evidentc/Ir.lean`). `FWord` (`:1258-1266`): an `f32` variable converted
  to `u32` (`ofF32`, truncated toward zero) and shifted left by constants; there is no word read
  from the bits of an `f32`. `FExpr` (`:1269-1306`): variables, decimal literals `m / 10^e`
  (`:1274`), `+`, `-`, `*`, `/`, negation (`:1283`), the conversion of a `u32` expression
  (`:1285`), `pow x n` with a **variable base and a constant natural exponent** (`:1286-1288`,
  evaluated as a product tree, `:1428`; checked only for `2 ≤ n ≤ 16`, `:1741`), `sqrt`, `trunc`
  and `floor` (`:1290-1296`), `ofBits` of a word (`:1297-1299`, `:1432`; no value unless the
  pattern is normal) and `selectLt` (`:1300-1305`; all four operands evaluated). `FWord.evalWith`
  (`:1413-1415`), `FWord.checked` (shift below 32, `:1684-1686`), `FExpr.checked` (`:1735-1744`:
  every `+`, `-`, `*`, `/` has an operand that reads a variable; the operand of `trunc`, `floor`
  and `sqrt` reads a variable; a comparison operand reads a variable). A literal has at most 20
  digits in `m` (`Binary32.literalOk`, `Evidentc/Target/Binary32.lean:929`). `F32Program`:
  `params`, `body`, `decls`, `result` (`Evidentc/Ir.lean:1308-1314`).
- **What a `2^k` can be built from.** `pow` cannot take a variable exponent (above). `ofBits` of
  `ofF32 b << 23`, with `b` an `f32` variable holding an integer `1 ≤ b ≤ 254`, is the normal number
  `2^(b − 127)`; `Exp.program` builds `2^k` this way (`Evidentc/Ir/Exp.lean:33-34`, `:94`), and
  `Binary32Real.ofBits_shift` gives its value over ℝ
  (`experiments/binary32-real/Binary32Real/Convert.lean:172-177`). `toU32` of a nonnegative `f32`
  integer is exact (`Binary32Real.toU32_of_pos`, `Convert.lean:139`). So no new operation is needed
  for `2^k`; there is no `u32` integer arithmetic on the exponent either, and none is needed: the
  exponent arithmetic is done on small `f32` integers, which is exact.
- **The exponent field (#476, not merged; head 2a98597).** The pull request adds `FExpr.exponentField x` for an
  `f32` variable `x`: the biased exponent field `E` (bits 23 to 30) as an `f32` integer, through
  `Binary32Ops.exponentField` (a `u32` value) and `Binary32Ops.ofU32`; in `rne`
  (`Binary32.exponentField`) `E` for every finite pattern (`0` for `±0` and every subnormal,
  `1` to `254` for normal numbers) and no value for `±∞` and NaN. Lowered to
  `((x.to_bits() >> 23u32) & 255u32) as f32` in Rust (`Rust.Expr.exponentField`) and
  `f32((bitcast<u32>(x) >> 23u) & 255u)` in WGSL (`Wgsl.Expr.exponentField`). Theorems:
  `Evidentc.Ir.FExpr.exponentField_evalWith_rne` (the value in `rne`: `ofU32 E` for a finite
  pattern, `none` otherwise), `Evidentc.Ir.FExpr.exponentField_evalWith_rne_exact` (for a finite
  pattern, a finite `z` with `signedUnits z = E·2^149`: the conversion is exact) and
  `Evidentc.Binary32.ofU32_exact_of_lt` (every integer below 256 converts exactly, kernel-decided);
  the existing lowering theorems `Ir.FExpr.toRust_evalF32` and `Ir.FExpr.toWgsl_evalF32` gain the
  case. The two `exponentField_evalWith_rne` theorems are stated for a variable at the head of the
  `f32` environment (`(n, x) :: fenv`) only. In the program of section 3.2 each `exponentField`
  reads the declaration made just before it (`e1` reads `xf`, `E` reads `xs`), which is the head
  of the environment there; the declarations are kept in that order. An earlier version of #476
  also added a program `F32Transcendentals.Bits.program` (`exponentField(x) − 127`); that use was
  split into a later pull request, and this experiment does not rely on it. After #476 there is no
  operation that reads the bits of an `f32` as a `u32` word.
- **The precedents.** `exp`: `Evidentc.Ir.Exp.program` (`Evidentc/Ir/Exp.lean:86-94`, Lean core
  only), bound `Binary32Real.exp_f32_error` (`experiments/binary32-real/Binary32Real/Exp.lean:617`,
  `|z − e^x| ≤ 6·u·e^x` on `|x| ≤ 87`). `ln`: `F32Transcendentals.Log.program`
  (`experiments/f32-transcendentals/F32Transcendentals/Log.lean:96-115`; the exponent by seven
  levels of comparisons and exact divisions, `:31-40`, since the IR could not read it; a value on
  every pattern, `:47`), its lowerings (`F32Transcendentals/LogKernel.lean:36-60`), and its bound
  `ExpF32.LogBound.log_f32_error` (`experiments/exp-f32/ExpF32/LogBound.lean:1296-1298`:
  `|z − ln x| ≤ 5.5·u·|ln x|` for every positive normal `x`), proven with exact scalings on
  positive normal patterns (`nb`, `:64`; `roundMag_grid`, `:143`; `exactRat_grid`, `:179`;
  `mul_nb`, `:301`), a kernel decision over the 254 exponents (`nChain_all`, `:428`) and the
  standard model of `experiments/binary32-real` (`mul_err`, `div_err`, `add_err`, `sub_err`,
  `Full.lean:323`, `:340`, `:368`, `:399`; `horner_step`, `Exp.lean:362`). `sin` and `cos`:
  `|z − sin x| ≤ 4.2·u·|sin x|` on `|x| ≤ π` (`docs/transcendentals.md:97`). All three bounds are
  relative to the exact value in units of `u`, not in ULP.
- **`experiments/binary32-real`.** The standard model with `|δ| ≤ u` relative
  (`README.md:11-12`); truncation, conversion and bit cast are exact operations proven per program,
  not composed (`README.md:50`); addition and subtraction are not composed (`README.md:51`);
  there is no lemma that bounds a rounding by half the spacing of the binade, which a bound in ULP
  needs (searched: `ulp`, `half`, `spacing`; the one match of `ulp`, `Basic.lean:25`, is a search
  note).
- **Decisions on the targets** (`docs/transcendentals.md`). WGSL's ULP is the distance between the
  two finite `f32` values around the exact result (`:18`); WGSL's `/` is accurate to 2.5 ULP
  (`:24`), which is why no GPU tolerance is derived for `ln` (`:85`); `pow` with a real exponent is
  left out of the IR (`:87-90`); error-free transformations (TwoSum, TwoProduct) are not relied on,
  since WGSL may reassociate (`:107`).
- **Placement** (`docs/placement-policy.md`). The shared cores admit by incubation only (`:33-35`,
  `:41`); a small addition counts as incubated when experiments already use a workaround for it,
  and the rule for a unit whose workaround needs mathlib (`:41`) is about such a small addition (as
  #476's operation is), not about a program like this one; the closure of a unit starts from the Lake requirements of its experiment's package
  (`:281`), so a unit proposed for `evidentc-core` must sit in a package that does not require
  mathlib. Precedents: `governance/units/f32-transcendentals/log.json:16-19` (the `ln` program for
  `evidentc-core`, its bound left in `experiments/exp-f32`) and
  `experiments/exp-total/PREREGISTRATION.md:308-320` (a program for `evidentc-core`, its bound for
  `model-kernel`).
- **Memory.** The packages without mathlib build every Lean process under `ulimit -v 4194304`
  with `MALLOC_ARENA_MAX=2` (`experiments/f32-transcendentals/check.sh:63-66`, `:101-107`). The
  packages with mathlib fetch mathlib's build cache (`lake exe cache get`,
  `experiments/exp-f32/check.sh:90-100`, `experiments/binary32-real/check.sh:70-81`), do not compile
  mathlib's C code in the generator (`experiments/exp-f32/check.sh:27-29`), and run `lake build` of
  the mathlib layer **without** a memory bound (`experiments/exp-total/check.sh:8-11`, `:82-83`;
  `experiments/assumed-ops/README.md:188-192`, recorded there as a departure: "mathlib's build
  cannot create its threads under 4 GiB of virtual memory"). This experiment uses that exemption
  only for the bound package's `lake build`, only if Step 0 shows it is needed, and then with a cap
  on the peak resident set size (section 9).
- No cube root exists in the repository (searched, case-insensitive: `cbrt`, `cube root`,
  `cuberoot`, `cubeRoot`, `x^(1/3)`, `oklab`: no file). The 15-stage program of #440 is not in the
  repository; its stages are known from the issue's text only.

## 3. Definitions fixed now

### 3.1 The cube root and ULP

- For a real `x`, `cbrt x` is the real `y` with `y^3 = x` (unique; negative for negative `x`). The
  theorems state it as "every real `y` with `y^3 = toReal x`", so no real power (`Real.rpow`) is
  needed.
- For a real `y ≠ 0`, `ulp y = 2^(⌊log₂ |y|⌋ − 23)`: the spacing of the binary32 numbers in the
  binade of `y`. For every finite nonzero `x`, `2^-50 ≤ |cbrt x| < 2^43`, so `cbrt x` is in the
  normal range and its ULP is never that of a subnormal. Where `y` is not an `f32`, this is WGSL's
  ULP (`docs/transcendentals.md:18`); where `y` is a power of two (only for `x = ±2^(3k)`), it is the
  spacing above `y`, the larger of the two, so the ULP used here is looser than WGSL's there. At
  those points the result is exact (kernel-decided on all 184 inputs `±8^k`, H4 (d)), so the bound
  holds there under either definition. Whether #440's "0.9502 ULP" used the same definition is
  not known; it is quoted, not compared.
- **The relative form.** Since `ulp y ≤ 2^-23·|y| = 2·u·|y|`, a bound of 1 ULP implies
  `|z − y| ≤ 2·u·|y|`, the form of the precedents (`6·u` for `exp`, `5.5·u` for `ln`, `4.2·u` for
  `sin`). The converse does not hold, which is why the bound is proven in ULP (H3).

### 3.2 The program `F32Cbrt.program`

One `f32` parameter `x`, no `u32` statements, no division anywhere. Declarations, in order (the
names are fixed now; the polynomial's coefficients are fixed in section 3.4):

| Name | Expression | Meaning |
|---|---|---|
| `ax` | `selectLt(x, 0, −x, x)` | `\|x\|` (`−0` stays `−0`, a NaN stays itself) |
| `d` | `ax − ax` | `+0` for finite `x`, a NaN for `±∞` and NaN |
| `xf` | `selectLt(d, 1, selectLt(0, ax, ax, 1), 1)` | `\|x\|` for finite nonzero `x`, otherwise `1` (so every later operation has a value) |
| `e1` | `exponentField(xf)` | biased exponent of `xf`; `0` exactly when `xf` is subnormal |
| `xs` | `selectLt(e1, 1, xf · 16777216, xf)` | a subnormal multiplied by `2^24` (exact, normal) |
| `E` | `exponentField(xs)` | `1 ≤ E ≤ 254` |
| `Ec` | `selectLt(E, 1, 1, E)` | `E` clamped away from `0` (`1` if `E < 1`, otherwise `E`); equal to `E` in `rne`, so that H4 (a) needs no lemma that `xs` is normal |
| `qn` | `trunc((Ec + 2) · 0.3333333333333333)` | `⌊(Ec + 2)/3⌋`, so `E − 127 = 3·(qn − 43) + r`, `r ∈ {0, 1, 2}` |
| `bm` | `256 − 3 · qn` | biased exponent of `2^(−3(qn − 43))`, in `[1, 253]` |
| `bo` | `(qn + 84) − selectLt(e1, 1, 8, 0)` | biased exponent of the output scale `2^q`, `q = qn − 43` (`− 8` after the pre-scale) |
| `m` | `xs · ofBits(ofF32 bm << 23)` | the reduced argument, `1 ≤ m < 8`, exact |
| `z0` | a cubic in `m`, Horner's form | `≈ m^(−1/3)` |
| `z1`, `z2`, `z3` | `zᵢ₊₁ = zᵢ + zᵢ·((1 − m·(zᵢ·zᵢ·zᵢ))·0.3333333333333333)` with the products in declarations of their own | three Newton steps for `z^-3 = m`, without division, as in #440 |
| `zz` | `z3 · z3` | `≈ m^(−2/3)` |
| `yh` | `m · zz` | `≈ m^(1/3)`, in about `[1, 2)` |
| `nn` | `trunc(yh · 128 + 0.5)` | the nearest integer `N` to `128·yh`, `128 ≤ N ≤ 256` |
| `y0` | `nn · 0.0078125` | `N / 128`: a value with at most 8 significant bits |
| `y2`, `y3` | `y0 · y0`, `y2 · y0` | `y0²` and `y0³`, both exact (at most 16 and 24 bits) |
| `rho` | `m − y3` | `m − y0³`, exact (a multiple of `2^-23` below 2 in magnitude) |
| `w` | `zz · z3` | `≈ 1/m` |
| `s` | `rho · w` | `≈ 1 − y0³/m`, `\|s\| ≤ 0.012` |
| `c` | `s·(0.3333333333333333 + s·(0.2222222222222222 + s·(0.1728395061728395 + s·0.1440329218106996)))` | `(1 − s)^(−1/3) − 1` to the term `s^4` (the series coefficients `1/3`, `2/9`, `14/81`, `35/243`) |
| `y` | `y0 + y0 · c` | `≈ m^(1/3)`, one rounding of a small correction |
| `so` | `ofBits(ofF32 bo << 23)` | `2^q`, a normal number |
| `r` | `y · so` | `cbrt \|x\|`, exact scaling |

Result: `selectLt(0, ax, selectLt(d, 1, selectLt(x, 0, −r, r), x), x)`: `±r` for finite nonzero `x`;
`x` itself for `±0` (`0 < ±0` is false), for `±∞` (`d` is a NaN) and for a NaN.

Why each part is exact or small:

- **Reduction.** `xs`, `E`, `qn`, `bm`, `bo` and `m`: `E` is an integer from `1` to `254`, every
  integer expression stays below `2^24`, the product `(E + 2)·0.3333333333333333` (whose literal rounds to
  `0x3EAAAAAB`, slightly above `1/3`) truncates to `⌊(E + 2)/3⌋` for each of the 254 values (a
  kernel decision), and the products by powers of two are exact when the result is normal. For
  `E = 254`, `qn = 85` and `bm = 1`; for the smallest subnormal, `xs = 2^-125` and `q = −50`.
- **The short root.** `y0 = N/128` with `128 ≤ N ≤ 256`, so `y0²` has at most 16 and `y0³` at most
  24 significant bits: both products are exact (a kernel decision over the 129 values of `N`).
  `m` and `y0³` are multiples of `2^-23` and `|m − y0³| < 2`, so `rho` is exact. The residual is
  therefore computed without the rounding error of `y0³` that a full-precision `y0` would carry
  (about `2·u·m`, which alone would cost up to about `0.67` ULP after the correction), and without
  an error-free product (TwoProduct), which `docs/transcendentals.md:107` advises against.
- **The correction.** `m^(1/3) = y0·(1 − s₀)^(−1/3)` with `s₀ = rho/m` exactly; `s = rho·w`
  differs from `s₀` by the relative error of `w ≈ 1/m` (a few `u`), which enters the result
  multiplied by `|s|/3 ≤ 0.004`. The series is cut after `s^4`; the remainder is below `2^-34`
  relative. The correction `y0·c` is at most about `0.004·y0` and is rounded relative to its own
  size; the one large rounding is the last addition `y0 + y0·c`, at most half a ULP.
- **No division.** The program has no `/`. A division would enter only in `s`, multiplied by
  `|s|/3`, so even WGSL's 2.5 ULP division (`docs/transcendentals.md:24`) would cost little there;
  the division-free form of #440 is kept anyway, since it removes one operation whose accuracy
  differs between the targets.

Every literal satisfies `Binary32.literalOk`; `16777216`, `128`, `0.5`, `0.0078125`, `256`, `3`,
`84`, `8`, `2` and `1` are exact, and the coefficients round once (their roundings are part of
H3). Every `+`, `−`, `·` has an operand that reads a variable; where a constant sum would be
needed, a literal is bound to a declaration (`Evidentc/Ir.lean:1715-1734`).

### 3.3 Values on every bit pattern

`xf` is a finite nonzero `f32` on every pattern, so `exponentField` has a value; `bm` and `bo` are
integers in `[1, 253]`, so both `ofBits` have a value; `trunc` and `ofF32` act on nonnegative
integers below `2^32`. The program therefore has a value on every bit pattern (H4), like
`Log.program` and unlike `Exp.program`. Its value at `±0`, `±∞` and NaN is the input itself, so the
sign of a zero and the payload of a NaN are kept in `rne`. On WGSL, a subnormal input may be flushed
and the value at `±∞` and NaN is not fixed (`docs/transcendentals.md:18`); neither is claimed.

### 3.4 What is fixed when the program is first written

The four coefficients of the cubic `z0` are not fixed by this document. They are fixed in
`F32Cbrt/Program.lean` when it is first written, before any proof, test or measurement, by a fit of
`m^(−1/3)` by relative minimax, degree 3, on [1,8], 9 significant digits (the script
recorded in `README.md`), written as decimal literals of 9 significant digits, and never changed after
a proof attempt or a measurement has been seen except as a recorded departure. The bound H3 is
proven for the coefficients so fixed. The order of the products inside each Newton step is fixed at
the same time. **Prediction (made now):** the cubic's relative error `|z0·m^(1/3) − 1|` on `[1, 8]`
is at most `0.07`, so that three Newton steps reach the rounding level (about `2^-22`); the proof
of H3 is planned for a cubic error below 0.08 (three steps then leave |e3| ≤ 3·10^-7 before
rounding).

### 3.5 The 15-stage variant `F32Cbrt.stagesProgram` (control and fallback)

The reduction of #440 written in the IR: `ax`, `d` and `xf` as above, then 15 stages, each a
comparison and an exact multiplication of the running value by a power of two, up by `2^48`
three times, `2^24`, `2^12`, `2^6`, `2^3`, down by `2^-24` five times, `2^-12`, `2^-6`, `2^-3`,
carrying the exact output scale (the cube root of each stage's factor) beside it, so that the
running value ends in `[1, 8)`; then the same declarations from `z0` to `y` (spliced from one
definition, so the two programs cannot drift apart), the scale applied, and the same result
expression. Every stage factor is a power of eight, so the reduced value is the same `m` as in the
main program for every finite nonzero `x`. Its literals are checked to round exactly (kernel-decided).
It is not given an error bound here; it is the control of H5 and H6, and the fallback of section 4.

## 4. Premise: #476 is merged first

Implementation starts only after #476 is merged into main. Until then nothing but this document
is committed.

- If #476 is merged with the definitions summarized in section 2 (an `f32` integer `E` for finite
  patterns, `0` for zeros and subnormals, no value for `±∞` and NaN, the two lowerings, and the
  theorems `FExpr.exponentField_evalWith_rne`, `FExpr.exponentField_evalWith_rne_exact`), the
  program of section 3.2 is written as stated.
- If it is merged with other definitions, the program and the statements of H2 and H4 are adapted
  to the merged semantics **before** any module is written, and the adaptation is recorded in
  `README.md` as a departure with its reason. Examples: a different name (the program uses the new
  name); a `u32` result instead of an `f32` integer (a conversion `ofU32` is added after it); a value
  at `±∞` and NaN (the guard `xf` stays, since it is also needed for zeros); no value for
  subnormals (the pre-scale is decided from a comparison with the literal `2^-126` instead of
  `e1`); a word of the full bit pattern instead of the field (the field is computed from it). The
  hypotheses, the bound of 1 ULP, the controls and the caps do not change.
- If #476 is closed without merge, the experiment uses `stagesProgram` (section 3.5) as its main
  program, H2 is restated for the 15 stages (each stage exact, the scale exact), H6 compares it with
  `powf` only, and this is recorded as a departure; the caps do not change.

## 5. Hypotheses

What every hypothesis rests on besides its proof or test is **assumed**, as elsewhere in the
repository: the Rust and WGSL AST semantics agree with rustc and WGSL implementations on the emitted
subset; the printers print the ASTs; Rust's `f32` `+`, `−`, `·`, `trunc`, comparisons, `as u32`,
`from_bits` and `to_bits` are those of `rne`.

- **H1 (the program and its lowerings; proven, existing theorems).** `program.checked = true` and
  `stagesProgram.checked = true` (kernel-decided). For every interface `ops` and every `x`,
  `program.evalWith ops [.inr x] = value ops x` with `value : F → Option F` (as
  `Exp.program_evalWith`, `Evidentc/Ir/Exp.lean:130-134`).
  The Rust and WGSL ASTs of the checked lowerings return that value over every interface, and no `+`, `−`, `·` of the WGSL AST is a
  const-expression: `cbrtRust_evalF32`, `cbrtWgsl_evalF32`, `cbrtWgsl_noConstArith`, obtained from
  the existing `Ir.F32Program.toRust?_eval` (`Evidentc/Ir/RustLower.lean:782`),
  `Ir.F32Program.toWgsl?_eval` and `Ir.F32Program.toWgsl?_noConstArith`
  (`Evidentc/Ir/WgslLower.lean:1043`, `:1055`), as `LogKernel.lean:36-60` does, with no new
  reasoning about `FExpr`. Modules: `F32Cbrt/Program.lean`, `F32Cbrt/Lower.lean`.
- **H2 (the reduction is exact; proven over `rne`, with mathlib).** For every finite nonzero `x`,
  with `q = qn − 43 − 8·[x subnormal]` (an integer, `−50 ≤ q ≤ 42`): in `rne`, `m` is a finite
  normal value with `1 ≤ toReal m < 8` and `toReal m · 2^(3q) = |toReal x|`; `so` is the normal
  value `2^q`; and `r = y · so` is exact, `toReal r = toReal y · 2^q`, whenever `1/2 ≤ toReal y ≤ 4`.
  The integer chain from `E` through `Ec` to `qn`, `bm`, `bo` is kernel-decided for each of the 255
  values `E ∈ [0, 254]` and both values of the pre-scale (`reduce_all`, the 510 cases of H4 (a)); the exactness of the products by powers of two is
  proven for every significand (with lemmas copied from `LogBound.lean:62-323`, section 9). Module:
  `F32CbrtBound/Reduce.lean`.
- **H3 (the error bound; proven over ℝ, with mathlib).** For every finite `x` with
  `toReal x ≠ 0`, the program returns, in `rne`, a finite `z` with
  `|toReal z − y| ≤ ulp y` for every real `y` with `y^3 = toReal x` (`cbrt_f32_error`), and hence
  `|toReal z − y| ≤ 2·u·|y|` (`cbrt_f32_rel`). Axioms: `propext`, `Classical.choice`,
  `Quot.sound` only. The proof follows the program: H2; the cubic's error on `[1, 8]`; three Newton
  steps with their roundings; `128 ≤ N ≤ 256`; the exact `y0²`, `y0³` and `rho`
  (kernel-decided over `N`); the series `(1 − s)^(−1/3)` cut after `s^4`, bounded algebraically
  (by cubing `1 + c` against `1/(1 − s)`, no real power); the rounding of `w`, `s`, `c` and `y0·c`;
  the last addition within half a ULP of its exact sum `S` (a lemma new to this experiment, since
  `binary32-real` has relative bounds only); where y < 2^k ≤ S, z = 2^k and |z − y| ≤ |S − y| is
  used instead; the exact scaling and negation. Modules:
  `F32CbrtBound/Ulp.lean` (the half-ULP rounding lemma and `ulp`), `F32CbrtBound/Core.lean` (from
  `m` to `y`), `F32CbrtBound/Bound.lean` (the assembly).
- **H4 (special values, symmetry, a value everywhere; proven, Lean core and evidentc).**
  (a) For every bit pattern `x`, `∃ z, program.eval [.inr x] = some z` (`program_total`); through
  `Ec`, the integer chain is kernel-decided over the 510 cases `E ∈ [0, 254]` × {pre-scaled or not},
  so (a) closes in Lean core and evidentc.
  (b) `program.eval [.inr x] = some x` for `x = +0`, `−0`, `+∞`, `−∞`, `0x7FC00000`, `0xFFC00000`,
  `0x7F800001` (kernel-decided), and for every NaN pattern (`program_eval_of_isNaN`) and both
  infinities (proven). (c) For every pattern that is not a NaN,
  `program.eval [.inr (neg x)] = (program.eval [.inr x]).map neg` (`program_eval_neg`), the
  decision `cbrt(x) = −cbrt(−x)` bit for bit. (d) Kernel-decided values: `1 → 1`, `8 → 2`,
  `27 → 3`, `0.125 → 0.5`, `2^-147 → 2^-49` (0x00000004 → 0x27000000); at `2^-149` a finite value,
  recorded; a finite value at the largest finite input (recorded); and the result is exactly
  `±2^k` on each of the 184 inputs `±8^k` (`k` from `−49` to `42`, subnormals included). Module:
  `F32Cbrt/Special.lean`.
- **H5 (bits and the bound on the target; tested).** (a) The compiled Rust function returns, on
  **every one of the 2^32 bit patterns**, a value within 1 ULP of the cube root for finite nonzero
  `x` (checked by an exact integer test, section 7.1), the input itself for `±0`, `±∞` and NaN,
  and the negation of its value at `−x` for every pattern that is not a NaN; the count of patterns
  checked, of those outside the bound (predicted 0), the largest error in ULP and the number of
  results that are the nearest `f32` are recorded. (b) The compiled Rust of `stagesProgram` returns
  the same bits as `program` on every pattern. (c) The compiled Rust has the bits of the Lean vectors
  (NaN compared as NaN), and the Lean vectors equal an independent Python implementation in binary32
  and are within the bound by an exact rational test (section 7.2). (d) The printed WGSL of both
  programs passes `naga` validation. A tested claim at one revision, on one machine; WGSL values are
  not run. Modules: `F32Cbrt/Stages.lean`, `F32Cbrt/Mutants.lean`, `Main.lean`; not Lean:
  `cbrt_cpu.rs`, `check_vectors.py`.
- **H6 (speed; measured, unknown).** The median time per call of `cbrt_f32` (the program),
  `cbrt_stages_f32` (section 3.5), `powf(x, 1.0 / 3.0)` and, for information, Rust's `f32::cbrt`,
  measured in one run by the protocol of section 7.3 and compared as ratios within that run.
  Modules: `F32Cbrt/Stages.lean`, `Main.lean`; not Lean: `bench_cbrt.rs`.

## 6. Predictions made now

- **H3. Prediction (made now):** the proof closes at 1 ULP. The budget of section 3.2 gives at most
  about `0.5` ULP for the last rounding plus about `0.1` ULP for everything before it, so a proof that
  tracks the constant would show about `0.6` ULP; a proven constant above `0.75` ULP misses this
  prediction (it does not refute H3, which is stated at 1 ULP).
- **H5. Prediction (made now):** no pattern outside the bound; the largest measured error is between
  `0.5` and `0.6` ULP; the result is the nearest `f32` for at least 95% of the finite positive inputs
  (#440 reports 88.4% for its program); the result is exact on every `n³` with `1 ≤ n ≤ 255` and on
  every power of eight in range (then `y0` is the exact root, `rho = 0` and `c = 0`); `stagesProgram`
  has the bits of `program` on every pattern. A miss of a measured number is recorded and is not a
  refutation; a pattern outside the bound refutes (section 10).
- **H6. Prediction (made now),** with `T(·)` the median time per call in one run:
  - `T(program)/T(stages)` between `0.55` and `0.9`; **missed** if above `1.0`. Reasoning: both
    share the same core (about 35 operations); the reduction is about 15 operations with a short
    dependency chain against 15 dependent compare-select-multiply stages.
  - `T(program)/T(powf)` between `2.5` and `6`; **missed** if above `8`.
  - `T(stages)/T(powf)` between `4` and `8` (#440: 6.1 and 6.2 with its own core); recorded as a
    comparison, not a criterion.
  No prediction is made in nanoseconds.
- **Line counts. Prediction (made now):** H3's modules together 1000 to 1600 lines (section 11).

## 7. Tests and measurements

### 7.1 The exhaustive Rust check (H5 a, b)

`cbrt_cpu.rs` (hand-written, no crates) links the printed Rust of `program`, `stagesProgram` and
the mutants of section 8, compiled with the pinned `rustc` (`RUSTUP_TOOLCHAIN=1.97.1`, `-O`), and
runs over all 2^32 bit patterns. For a finite nonzero `x` with result `z`, the bound is checked
exactly with integers, independently of any `cbrt` of a library: with `x = ±X·2^a` and
`z = ±Z·2^b` (`X`, `Z` integers), `|z − y| ≤ ulp(y)` for `y^3 = x` holds exactly when `z` and `x`
have the same sign and `(|z| − ulp)^3 ≤ |x| ≤ (|z| + ulp)^3` with the ULP of the binade of `y`
(`y` is in `[2^j, 2^(j+1))` exactly when `8^j ≤ |x| < 8^(j+1)`; all comparisons are of integers
below `2^128` after aligning the exponents, in `u128`). Whether `z` is the nearest `f32` is
decided the same way with the cubes of the two midpoints. The largest error in ULP is reported from
`f64` arithmetic (`(z − y)/ulp(y)` with `y` from Rust's `f64::cbrt`), which is only a report; the
pass or fail is the integer test. For `±0`, `±∞` and NaN, `z` must have the bits of `x`. The check
also compares `z(−x)` with `−z(x)` and the bits of `stagesProgram` with those of `program`.

### 7.2 The vector check (H5 c)

The generator writes Lean vectors (the value of `program` in `rne`, computed by compiled code) on
fixed inputs: `±0`, `±∞`, the NaNs `0x7FC00000`, `0xFFC00000`, `0x7F800001`, `0xFF800001`, the
smallest and largest subnormals and the smallest normal of both signs, the largest finite value of
both signs, `n³` for `1 ≤ n ≤ 255` and their negations, `8^k` for every `k` with `8^k` a positive
`f32` (subnormal ones included), and 4096 bit patterns from a xorshift32 generator with seed
`0x2545F491`. `check_vectors.py` recomputes the program in binary32 from the formula of section 3.2
(every operation rounded once with exact rationals, `fractions`, and the rounding of
`../exp-f32/check_vectors.py`), compares the bits (NaN as NaN), and checks the bound with exact
rational cubes as in 7.1. It reads no Lean code. `cbrt_cpu.rs` compares the compiled Rust with the
same vectors by bits, through `scripts/f32_results.rs`.

### 7.3 The timing protocol (H6)

- **Build.** The printed Rust of `program` and `stagesProgram` as one library crate
  (`rustc --crate-type rlib`), linked into `bench_cbrt.rs` (hand-written, no crates) with
  `--extern`, no `#[inline]`, no LTO; each function called through
  `std::hint::black_box(f as fn(f32) -> f32)` so that it is not inlined. `powf` and `f32::cbrt` are
  written in the benchmark source, each through the same kind of function pointer. Pinned `rustc`
  1.97.1, `-C opt-level=3 -C codegen-units=1`, edition 2021, the default target CPU.
- **Inputs.** 4096 values `(s >> 8) as f32 · 2^-24` from a xorshift32 generator with seed
  `0x2545F491` (`[0, 1)`, the range of the colour models of #440), the same for every variant.
- **Runs.** Each run calls one variant on every input, inputs through `black_box`, outputs stored in
  an array read after the run; time by `std::time::Instant`; time per call = run time / 4096. Three
  warm-up runs per variant, then 31 timed runs per variant, interleaved, in one process. Reported:
  median, minimum, maximum and quartiles.
- **Recorded.** CPU model and core count, operating system and kernel, `rustc -Vv`, flags, revision,
  date, whether the machine was shared; frequency scaling is not controlled and is stated as such.
- The run is by hand, not in CI, recorded once in `records/timing.json`, with the rule
  `!unrecorded` in `tested-claims.txt`; `check.sh` has no time threshold. The timing claims are
  therefore `unknown` (one run by hand, recorded, not repeated by CI), not `tested`:
  `scripts/tested-claims.py:260-263` fails a `tested` claim under `!unrecorded`, and
  `experiments/assumed-ops/AssumedOps/Claims.lean:97` records its times as `.unknown`.

## 8. Controls

Kernel-decided, in `F32Cbrt/Mutants.lean` (each mutant is checked, and differs from `program` on the
stated input, by a kernel evaluation):

- **C1 (series cut after the first term):** `c = s · 0.3333333333333333`. Prediction (made now): outside the
  bound on some inputs (the dropped `2s²/9` is up to about `3·10^-5` relative); differs from
  `program` at an input chosen when the mutant is written, recorded.
- **C2 (output bias off by one):** `bo` with `83` in place of `84` (the result halved). Differs at
  `x = 8`.
- **C3 (pre-scale not compensated):** `bo` without the `− 8`. Differs at `x = 2^-149`.
- **C4 (full-precision `y0`; an ablation, not a must-fail control):** `y0 = yh`, so that `y0³` is
  rounded. Records why the short root is used; Prediction (made now): its largest error measured in
  7.1 is above that of `program`, and some inputs exceed `0.75` ULP.

Tested, in `check.sh`:

- **C5.** C1, C2 and C3, printed and run through the exhaustive check of 7.1, must each fail it;
  Prediction (made now): C2 fails on every finite nonzero input, C3 on exactly the
  `2·(2^23 − 1)` subnormal inputs. C4 is run and its counts are recorded, whatever they are.
- **C6.** The integer bound test of 7.1, run on the results of `program` with the result of
  `x = 1.5` moved by two units in the last place, must fail on exactly that input.
- **C7.** `check_vectors.py` must reject a copy of the Lean vectors with one result moved by one
  unit in the last place.
- **C8.** The identity check of H5 (b) must fail for a copy of `stagesProgram` with one stage
  dropped (the `2^3` stage up).
- **C9.** A copy of the manifest with a wrong count must fail `scripts/tested-claims.py verify`.

## 9. Design and placement

**Two packages**, as `experiments/f32-transcendentals` and `experiments/exp-f32` split `ln`, so that
the program's package does not require mathlib (`docs/placement-policy.md:281`):

- `experiments/f32-cbrt` (library `F32Cbrt`; Lean core and evidentc only), with this document:
  - H1: `F32Cbrt/Program.lean` (section 3.2, `value`, `program_evalWith`, `program_checked`),
    `F32Cbrt/Lower.lean`;
  - H4: `F32Cbrt/Special.lean`;
  - H5 and H6: `F32Cbrt/Stages.lean` (section 3.5), `Main.lean` (the generator: `rust`, `wesl`,
    `vectors`, `manifest`, `cost`, `mutant NAME`), each serving both; H5: `F32Cbrt/Mutants.lean`;
  - every hypothesis of this package: the root `F32Cbrt.lean`;
  - not Lean: `cbrt_cpu.rs` (H5), `check_vectors.py` (H5), `bench_cbrt.rs` (H6), `check.sh`; not
    counted: `Axioms.lean`, `lakefile.toml`.
- `experiments/f32-cbrt-bound` (library `F32CbrtBound`; mathlib v4.19.0 through
  `experiments/binary32-real`, and `experiments/f32-cbrt`), covered by this document, its README
  pointing here:
  - H2: `F32CbrtBound/Reduce.lean`, with copies of `nb`, `nb_parts`, `roundMag_grid`,
    `exactRat_grid` and `mul_nb` (`experiments/exp-f32/ExpF32/LogBound.lean:62-323`), named as
    copies, so that the package does not require `experiments/exp-f32` and imports no more of
    mathlib than `experiments/binary32-real` does (as `experiments/assumed-ops/README.md:193-197`
    copies two lemmas);
  - H3: `F32CbrtBound/Ulp.lean`, `F32CbrtBound/Core.lean`, `F32CbrtBound/Bound.lean`;
  - every hypothesis of this package: the root `F32CbrtBound.lean`;
  - not counted: `Axioms.lean`, `lakefile.toml`.
- Each `check.sh` builds, searches for `native_decide`, runs the shared axiom check (allowed:
  `propext`, `Classical.choice`, `Quot.sound`); the first also generates, runs `cost-check.py`,
  `rustc` and `naga` through `scripts/check-generated.sh`, the checks of 7.1 and 7.2 and the
  controls C5–C9, and the tested claims; the second checks that its theorems are about
  `F32Cbrt.program` itself (by name in the statement).
- **Memory.** Every Lean process of `experiments/f32-cbrt`, and the builds of evident-std and the
  shared library, run under `ulimit -v 4194304` with `MALLOC_ARENA_MAX=2`. The bound package's
  `lake build` is tried under the same bound at Step 0 (imports only; exit code and stderr logged).
  If it fails because threads cannot be created (as `experiments/assumed-ops/README.md:188-192`),
  that package builds without `ulimit -v`, and its cap is the peak resident set size: `check.sh`
  runs `lake build` through `python3 -I` reading `resource.getrusage(RUSAGE_CHILDREN).ru_maxrss` and
  fails above 4194304 KiB. This is decided at Step 0, before any proof, and is not a departure.
  For the bound package, mathlib is not compiled: its build cache is fetched with
  `lake exe cache get` (with the retries of `experiments/exp-f32/check.sh:90-100`), the package
  imports mathlib only through `experiments/binary32-real` (`Mathlib.Tactic`, `Basic.lean:1`) and
  states the cube root by `y^3 = x`, so that no further mathlib module is imported, and the number
  of Lean's worker threads may be lowered, which changes no bound.
- **CI and units.** Each package has its own `ci.json`; the bound package's is
  `{"timeout-minutes":60,"lake-dependencies":["binary32-real","f32-cbrt"],"tools":["mathlib-cache"]}`.
  Each package also has its own unit file under `governance/units/` for the unit proposed below.

**Placement (proposed, not decided).** Assessed by `docs/placement-policy.md`; two units:

- `f32-cbrt/program` (H1, H4: `F32Cbrt.Program`, `F32Cbrt.Lower`, `F32Cbrt.Special`) **proposed
  for `evidentc-core`**, by incubation, as `f32-transcendentals/log` and `exp-total/program` are:
  it would later become `Evidentc/Ir/Cbrt.lean` beside `Evidentc/Ir/Exp.lean`, in its own pull
  request. It is definitions on what the core has after #476. It is not proposed as a small
  addition under `docs/placement-policy.md:41`: no experiment uses a workaround for it (section 2),
  so this experiment is its incubation.
- `f32-cbrt-bound/bound` (H2, H3) **proposed for `model-kernel`**, as `exp-f32/package` holds the
  mathlib bounds of `exp`, `ln` and `sin`: evidentc-core by core.dependency-closure (mathlib,
  `docs/placement-policy.md:58`), shared-math by math.dependency-closure (evidentc,
  `docs/placement-policy.md:35`, `:60`).
- `stagesProgram`, the mutants and the generator are not part of either unit. The timings are
  observations and never change an assessment (`docs/placement-policy.md:171`).

## 10. "Done when" of #440, as this experiment reads them

1. "`FWord` (or `Expr`) can read the bits of an `f32` variable, lowered to `f32::to_bits` and
   `bitcast<u32>`, with the lowering theorems." This is #476, in the form of an `f32`-valued exponent
   field rather than a `u32` word. It is the premise of section 4, not judged here.
2. "A cube root exists as an `f32` library program with a proven error bound, as `Exp.program` does
   for `exp`." This experiment: the program and its lowerings (H1), its value everywhere (H4), the
   exact reduction (H2) and the bound of 1 ULP (H3); H5 tests the emitted Rust against it on every
   pattern. The item is met when H1–H4 are proven; becoming a *library* program is the separate move
   of section 9.
3. "Optionally, `pow` (and `cbrt`) can be called as an assumed target operation with a stated
   accuracy per target, recorded in the manifest as an assumption." Not this experiment: it belongs
   to the work on assumed target operations. `powf` appears here only as a timing reference (H6),
   with no claim about its accuracy.

## 11. Stopping rule

**Counting convention.** Counted: the physical lines (comments and blank lines included) of the
`.lean` files written for this experiment in both packages, except `Axioms.lean` and
`lakefile.toml`. Copied lemmas are written for this experiment and are counted.

1. Each hypothesis counts only the lines of the modules written for it, as listed in section 9.
2. A hypothesis does not count the modules it imports, whether of this experiment or of any other
   package.
3. The root module of a package (`F32Cbrt.lean`, `F32CbrtBound.lean`) counts toward every
   hypothesis of that package by its own lines only; its imports are not followed.
4. A module serves the hypotheses whose statements or proofs it holds; being imported, or having
   a definition used, does not make it serve the importer. A module that serves two or more
   hypotheses counts in full toward each (`Main.lean` and `F32Cbrt/Stages.lean` toward H5 and H6).
5. A definition goes in the module of the first hypothesis, in the order H1, H4, H2, H3, H5, H6
   (the core package first, since it cannot import the bound package), that uses it. If that rule
   is broken, the case is recorded in `README.md` as a departure, with the count of each
   hypothesis that uses the definition under each reading the case allows (with and without the
   file that holds the definition); the hypothesis is recorded `unknown` if any of those counts
   passes its cap.
6. Lines are counted and logged in `README.md` when each module is first written, before the next
   module is started, not after the build.

No reading is chosen by the size of its count. A case that this convention does not cover, or
that it allows more than one reading of, is recorded in `README.md` as a departure, with the count
under each reading the case
allows, and the hypothesis is recorded `unknown` if any of those counts passes its cap.

**Size from the `ln` work** (counted with `wc -l` at 191a3b8; none of these files changed up to 048ae1c):

| Part of `ln` (and of the other precedents) | Lines |
|---|---|
| `F32Transcendentals/Log.lean` (program, value) | 196 |
| `F32Transcendentals/LogKernel.lean` (lowerings) | 62 |
| `ExpF32/LogBound.lean` (the bound) | 1391 |
| of which the exponent (`nb` to `per_e`, `:60-575`) | about 515 |
| of which series, mantissa and reconstruction (`:576-1391`) | about 815 |
| `binary32-real` used by it, imported, not counted: `Basic.lean`, `Full.lean`, `Convert.lean`, `Exp.lean` | 430, 419, 199, 712 |
| `sin`/`cos`: `SinCos.lean`, `SinCosBound.lean` | 273, 1482 |
| `exp`: `Evidentc/Ir/Exp.lean`, `Binary32Real/Exp.lean` | 238, 712 |
| `exp-total`: `Program.lean`, `Lower.lean`, `Total.lean`, `Mutants.lean`, `Main.lean` | 252, 51, 338, 98, 146 |
| `log_cpu.rs`, `check_log_vectors.py` | 155, 145 |

Reasoning, per hypothesis:

- **H1.** `Log.lean` + `LogKernel.lean` = 258 lines for 27 declarations; `exp-total`'s program and
  lowering 303. This program has about 30 declarations and a larger `value`: guide 320.
- **H4.** `exp-total`'s `Total.lean` (338) proves totality and special values of a guarded program;
  guide 300.
- **H2.** The exponent part of `LogBound.lean` is about 515 lines, of which the copied lemmas are
  about 260 (`:62-323`); the seven levels and their kernel decision are replaced by one kernel
  decision over `E` and the statement: guide 300.
- **H3.** The rest of `LogBound.lean` (about 815 lines) covers one rounding chain of a series and a
  reconstruction. Here: the cubic on `[1, 8]` (about 200, no counterpart in `ln`, which needs no
  start value), three Newton steps with roundings (about 350; `s_err` and `p_err`,
  `LogBound.lean:659-919`, are about 260 for comparison), the short root and the series (about 200,
  `log_series` and `lm_real` are about 130), the ULP lemma (about 200, new), the assembly with sign,
  scale and pre-scale (about 250, `log_f32_error` is about 100 with `reduce` doing the exponent):
  guide 1200 to 1400, close to `LogBound.lean` itself and to `SinCosBound.lean` (1482).
- **H5, H6.** `exp-total`'s generator and mutants 244; here also `Stages.lean` (about 100):
  guide 450 for H5, 350 for H6.

**Caps** (each includes its package root's own lines). Lean: H1 450; H4 450; H2 450; H3 2100
(1.5 times `LogBound.lean`'s 1391); H5 650 (`Stages.lean`, `Mutants.lean`, `Main.lean`); H6 450
(`Stages.lean`, `Main.lean`). Guide about 2700 Lean lines in all; **package cap** 4000 Lean lines
over both packages, which binds the whole: the hypothesis caps are not meant to be reached together.
Non-Lean: `cbrt_cpu.rs` 350 lines (`log_cpu.rs` 155, plus the integer test, the identity and the
mutants), `check_vectors.py` 300, `bench_cbrt.rs` 250. **Memory:** Every Lean process of
`experiments/f32-cbrt`, and the builds of evident-std and the shared library, run under
`ulimit -v 4194304` with `MALLOC_ARENA_MAX=2`. The bound package's `lake build` is tried under the
same bound at Step 0 (imports only; exit code and stderr logged). If it fails because threads cannot
be created (as `experiments/assumed-ops/README.md:188-192`), that package builds without
`ulimit -v`, and its cap is the peak resident set size: `check.sh` runs `lake build` through
`python3 -I` reading `resource.getrusage(RUSAGE_CHILDREN).ru_maxrss` and fails above 4194304 KiB.
This is decided at Step 0, before any proof, and is not a departure. A process that needs more
memory than the bound that applies to it (section 9) is a cap too.

**At a cap.** Work on that hypothesis stops at once; its statement stays as written and is recorded
`unknown`; what is proven or tested of it is reported. A hypothesis that depends on it (H3 on H2;
H2, H3 and H4 on H1; H5 on H1 and on H3 for its bound; H6 on H5's generator) is stated with the
unknown one as an explicit premise, or recorded `unknown` with it. At the package cap, the remaining
hypotheses are recorded "not done". Neither a cap nor the counting reading is changed after the
work starts or after any result is seen, no memory bound is
lifted beyond the choice made at Step 0, and the bound of 1 ULP is never widened to pass a test or
to close a proof; a proof that closes only at a larger constant records that constant, and H3 stays `unknown`.

## 12. What would refute

- **H1:** no proof of a statement as written, or a lowering theorem that needs new reasoning about
  `FExpr` (recorded as a deviation from the expectation, not a refutation).
- **H2:** a finite nonzero `x` on which `m` is outside `[1, 8)`, not `|x|·2^(−3q)`, or the scale is
  not `2^q`; found by a failed proof and then a kernel evaluation of that input, recorded.
- **H3:** a finite nonzero `x` on which the program's value is more than 1 ULP from the cube root
  (from H5 or a kernel evaluation); or no proof at 1 ULP (H3 `unknown`, not refuted). A pattern of
  H5 outside the bound refutes the proof's link to the program, Rust's arithmetic or the checker, and
  is reported with the input.
- **H4:** a bit pattern on which the program has no value, a special value other than the input, or a
  non-NaN `x` where `−x` does not give the negated value.
- **H5:** one pattern outside the bound, one special value or negation that differs, one pattern on
  which `stagesProgram` and `program` differ, one vector on which Rust, Lean and Python differ
  outside NaN payloads, or WGSL that `naga` rejects.
- **H6:** the prediction is missed as stated in section 6; a miss is recorded, not hidden, and no
  variant or input is changed to pass. The timing claims stay `unknown`.
- **A control not detected** (C1–C3 not failing, C6–C9 not failing): the check it controls is too
  weak, and the corresponding claim is not made until it is fixed.

## 13. What is not checked

- WGSL values on any implementation (no GPU run); WGSL's freedoms to flush subnormals, ignore the
  sign of zero, round either way and reassociate (`docs/transcendentals.md:18`), under which neither
  the exactness of the reduction and of `rho` nor the bound is claimed; no tolerance between CPU and
  GPU is derived.
- The accuracy of Rust's `powf` and `f32::cbrt` (timing references only; Rust leaves their precision
  unspecified, `docs/transcendentals.md:20`).
- Correct rounding: the bound is 1 ULP; the nearest-`f32` count is measured on one machine.
- Directed rounding, `f16`, vector types, and the cube root of anything but one `f32` argument.
- The cost model's figures (`cost.json` is the static count of the emitted code, not a time).
- Any other platform than the one recorded.

## 14. Claims and status (planned)

| Claim | Planned status | Basis |
|---|---|---|
| `program` and `stagesProgram` are checked (H1) | proven | kernel-decided |
| value over every interface; Rust and WGSL ASTs return it; no WGSL const arithmetic (H1) | proven | Lean theorems from the existing lowering theorems |
| the reduction is exact on every finite nonzero `x` (H2) | proven | Lean theorems with mathlib; kernel decision over `E` |
| within 1 ULP of the real cube root on every finite nonzero `x`, and within `2·u` relative (H3) | proven | Lean theorems with mathlib, standard axioms only |
| a value on every bit pattern; `±0`, `±∞`, NaN returned unchanged; odd symmetry; exact on the 184 inputs `±8^k` (H4) | proven | Lean core proofs and kernel decisions |
| the emitted Rust within the bound, specials and symmetry on all 2^32 patterns (H5 a) | tested | `cbrt_cpu.rs`, integer test, one machine |
| `stagesProgram` has the bits of `program` on all 2^32 patterns (H5 b) | tested | `cbrt_cpu.rs` |
| Rust, Lean vectors and Python agree; vectors within the bound (H5 c) | tested | `cbrt_cpu.rs`, `check_vectors.py` |
| WGSL valid (H5 d) | tested | `naga` |
| largest error in ULP, nearest-`f32` count (H5) | tested | reported by `cbrt_cpu.rs`, not a requirement |
| times of section 7.3 (H6) | unknown | one run by hand, recorded in `records/timing.json`, not repeated by CI |
| controls C1–C4 differ from `program` | proven | kernel-decided |
| controls C5–C9 | tested | `check.sh` |
| the AST semantics and printers match rustc and WGSL implementations; Rust `f32` is binary32 RNE | assumed | as elsewhere in the repository |
| WGSL values on a real implementation; a GPU tolerance; accuracy of `powf` and `f32::cbrt` | not claimed | |

`scripts/tested-claims.py` checks that each tested claim states what the check observed.

## 15. Records

- `README.md`: the coefficients of section 3.4 and how they were fitted; Step 0's outcome; the line
  counts per module, logged as each module is first written (section 11); the results against each
  hypothesis and prediction; every departure.
- `records/build.json` in each package: one run of its `check.sh`'s build from a state with no build
  output, under the memory bound (wall time, peak resident set size and its method, exit code,
  toolchain, CPU, date, revision). `check.sh` writes its own measurements to `out/`, which is not
  tracked.
- `out/tested-claims.json` (not tracked), verified by `scripts/tested-claims.py` against the
  manifest: counts of the exhaustive run, of the vectors, of the controls.
- `records/timing.json`: the run of section 7.3, every variant's 31 times, the summary statistics,
  the machine and toolchain, the ratios of section 6 and the evaluation of their predictions. Its
  claims are `unknown`.
