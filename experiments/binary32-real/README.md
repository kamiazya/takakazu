# binary32-real

The Lean package `Binary32Real`: IEEE 754 binary32 with round-to-nearest-even, as the shared library defines it on bit patterns (`Evidentc.Binary32`, Lean core only), read over ℝ, and the error bounds of f32 expressions composed from it.

A model whose generated f32 code needs a proven error bound requires this package instead of proving rounding lemmas of its own. It depends on mathlib and on the shared evidentc library. evidentc and evident-std depend on neither mathlib nor this package, so models without floating point error bounds stay light; `check.sh` checks this.

## Modules

| Module | Contents |
|---|---|
| `Binary32Real/Basic.lean` | `toReal`, the unit roundoff `u = 2^-24`, and the standard model on the normal range: if the exact result `t` of `+`, `-`, `*`, `/` or a decimal literal has `2^-126 ≤ \|t\| < 2^127` (`InRange`), the result is finite, nonzero and `t·(1+δ)` with `\|δ\| ≤ u` (`ofRat_rel`, `add_rel`, `sub_rel`, `mul_rel`, `div_rel`, `ofDecimal_rel`); an integer literal below `2^24` is exact (`ofRat_exact`, `ofDecimal_exact`); negation flips the sign of the real value (`toReal_neg`). |
| `Binary32Real/Full.lean` | The standard model with underflow over every finite result: if `\|t\| < 2^128 − 2^103` (`overflowThreshold`), the result is finite and `t·(1+δ) + η` with `\|δ\| ≤ u` and `\|η\| ≤ 2^-150`, where `η = 0` for a normal `t` (the top binade `[2^127, 2^128)` included) and `δ = 0` for a subnormal or zero `t` (`Rounded`, `ofRat_err`, `add_err`, `sub_err`, `mul_err`, `div_err`, `ofDecimal_err`; `Rounded.rel`, `Rounded.abs_of_lt`, `Rounded.abs_sub_le`). |
| `Binary32Real/Sqrt.lean` | The standard model for square root: for every finite `x > 0`, `Evidentc.Binary32.sqrt x` is finite, positive and `√x·(1+δ)` with `\|δ\| ≤ u` (`sqrt_rel`); `√x` lies in `[2^-74.5, 2^64)`, so no range condition is needed. The theorem bounds the error; that the bits are those of IEEE 754 squareRoot with round-to-nearest-even is tested, not proven (`Evidentc/Target/Binary32.lean`). Every finite value has fewer than `2^277` units (`units_lt`). |
| `Binary32Real/Convert.lean` | The operations that round nothing, over ℝ: an exact operation (`Binary32.mulExact`, `Binary32.addExact`, `Binary32.subExact`, decidable by the kernel on concrete operands) gives its exact result (`mul_exact`, `add_exact`, `sub_exact`, from `ofRat_exactRat`); for a finite `x ≥ +0`, `Binary32.trunc x` and `Binary32.toU32 x` are `⌊x⌋` (`trunc_of_pos`, `toU32_of_pos`, `floor_units`, `toReal_ofRat_nat`); the word `n << 23` with `1 ≤ n ≤ 254` is a normal number, read by `Binary32.ofBits` as `2^n / 2^127` (`ofBits_shift`). |
| `Binary32Real/Exp.lean` | The error bound of the IR's exponential function `Evidentc.Ir.Exp.program` against mathlib's `Real.exp`: for every finite `x` with `\|x\| ≤ 87`, it returns a finite `z` with `\|z − e^x\| ≤ 6·u·e^x` (`exp_f32_error`). The parts: the reduction gives an integer `kᵢ` in `[1, 253]` with `\|x − (kᵢ − 127)·ln 2\| ≤ 0.3466` (`reduce`, with `Real.log_two_near_10`); for each of the 253 values of `kᵢ` the kernel decides that `k = trunc(t) − 127` and `k·ln2Hi` are exact (`per_k_all`, `per_k`); the reduced argument is within `5.5·10^-8` of `x − k·ln 2` (`reduced`); one step of Horner's form adds the rounding of a product and a sum (`horner_step`), seven steps give `1.43·10^-7` (`poly`); the polynomial with the binary32 coefficients is within `6.1·10^-9` of `e^r` (`approx`, from `Real.exp_bound`); the scaling `2^k` is exact and the last product normal. |
| `Binary32Real/Expr.lean` | f32 expressions over named inputs (`Expr`: inputs, decimal literals, `*`, `/`), their allowed-results semantics (`Expr.Allowed`: each operation occurrence may return any result an arithmetic allows), per-operation error models (`ErrorModel`, `AllowedOps.Within`; `rneAllowed_within` for round-to-nearest-even), and the composition of their bounds into an interval `[L, H]` for the ratio of the computed value to the real value (`Expr.bounds`, `Expr.allowed_rel`), under a side condition that keeps every intermediate value in range (`Expr.Safe`). Shared subexpressions: `Expr.AllowedLet` is `let n = d; e`, where `d` returns one allowed result that every use of `n` reads; its results are results of the inlined expression `e.subst n d` (`Expr.AllowedLet.subst`), so bounds proven for the inlined expression hold for the shared one, and over a binary32 interface the two have the same value (`Expr.evalF32_subst`, `Expr.evalReal_subst`). |
| `Binary32Real/Ir.lean` | The translation from the shared IR's f32 expressions (`Evidentc.Ir.FExpr`: variables, decimal literals, `*`, `/`, and powers as their tree of `*`; `+`, `-`, square roots and conversions have none) to `Expr` (`Expr.ofIr`), and of a program's declarations and result (`ofIrProgram`). A value of the IR expression is the value of its translation on inputs that agree with the IR's f32 environment (`Expr.ofIr_evalWith`); for `fn(param: f32) -> f32 { let n = d; r }`, the program's value is that of the translated `r` with `n` read as the one value of the translated `d` (`ofIrProgram_evalWith_let`). A model can state that its hand-written `Expr` is the translation of the IR program it emits, by `decide`. |
| `Binary32Real/Recip.lean` | The change in the error when the shared library's rewrite `Evidentc.Ir.F32Program.rewriteDivRecip` replaces `x / c` (a literal `c` with `2^-126 ≤ c < 2^126`) by `x * rne(1/c)` (`Evidentc.Binary32.recip`). For finite `x` and `2^-126 ≤ \|c\| ≤ 2^126`, with `q = x / c` exact: `rne(1/c)` is `1/c·(1+δ)`, `\|δ\| ≤ u` (`recip_rel`); if `2^-126 ≤ \|q\| < 2^127`, `x * rne(1/c)` is finite and `q·(1+δ)` with `\|δ\| ≤ 2u + u^2`, where `x / c` has `u` (`mul_recip_rel`); if `\|q\|·(1+u)` is below the overflow threshold, `\|x * rne(1/c) − q\| ≤ (2u + u^2)·\|q\| + 2^-150`, subnormal and zero results included (`mul_recip_err`); and `\|x * rne(1/c) − rne(x/c)\| ≤ (3u + u^2)·\|q\|` on the normal range (`mul_recip_sub_div`). For expressions: `recipAllowed`, which answers each division either way, meets `recipModel` (`u` for literals and `*`, `2u + u^2` for `/`; `recipAllowed_within`), and the rewritten IR expression's value, and that of the rewritten program of one `f32` parameter, is a result that it allows of the original's translation (`Expr.ofIr_divRecip_allowed`, `rewriteDivRecip_allowed`), so `Expr.allowed_rel` composes the bound with `recipModel`. `2u + u^2` is a relative bound, not in units in the last place, and not claimed to be the least. |
| `Binary32Real/Interval.lean` | The side condition from bounds on the inputs: interval arithmetic on positive values (`Expr.ival`) and the range conditions on those intervals (`Expr.SafeOn`), which are inequalities between numbers that `norm_num` closes for a concrete model. `Expr.safeOn_spec` proves that they imply `Expr.Safe` on the whole input box; `Expr.allowed_error_on` and `Expr.rne_error_on` give the error bound `\|z − r\| ≤ max (H − 1) (1 − L) · r`. |
| `Binary32Real/Example/IdealGas.lean` | A small model with two inputs, the density of air `p · M / (R · T)` on `1000 ≤ p ≤ 10^6` Pa and `100 ≤ T ≤ 1000` K: its side condition by `norm_num` alone (`gas_safeOn`), a control box on which it fails (`gas_not_safeOn_wide`), and its f32 error bound, below `5.0001·u` (`gas_f32_error`). |
| `Binary32Real/Example/RecipDiv.lean` | The unit conversion `x / 1000` on `1 ≤ x ≤ 10^6` as an IR program: in binary32 with round-to-nearest-even within `u` relative (`perMille_f32_error`), and after `rewriteDivRecip`, which writes `x * 0.001`, every value within `2u + u^2` relative (`perMille_rewritten_error`); a control at `x = 0x3FFA005C`, where `x * rne(1/1000)` has a relative error above `u` (about `1.79·u`), so the bound `u` does not carry over (`perMille_rewritten_exceeds_u`). |

## Using it in a model

1. Require the package in the experiment's `lakefile.toml` as a path dependency, and name it in the experiment's `ci.json`, so that CI caches its build with the experiment's:

   ```toml
   [[require]]
   name = "binary32_real"
   path = "../binary32-real"
   ```

   ```json
   { "lake-dependencies": ["binary32-real"], "tools": ["naga-cli", "mathlib-cache"] }
   ```

2. Write the lowered f32 expression as a `Binary32Real.Expr`, or translate the experiment's own expression type into it, proving that the f32 reading and the real reading are unchanged (as `experiments/derive-rayleigh` does with `FExpr.toExpr`).
3. Give the input box as intervals and close `Expr.SafeOn` with `norm_num [Expr.SafeOn, Expr.ival, Expr.bounds, litExact, InRange, rneModel, u, abs_of_pos]` and the expression's definition.
4. Apply `Expr.rne_error_on` (binary32 with round-to-nearest-even) or `Expr.allowed_error_on` (any arithmetic that meets an error model), and bound `max (H − 1) (1 − L)` by `norm_num`.

## Scope

What the composition (`Expr.allowed_rel` and the interval side condition) covers, and what it leaves out:

- **Covered:** products, quotients and decimal literals; every intermediate result normal and below `2^127`; positive inputs and literals for the interval side condition; any arithmetic that meets a relative error model on that range (binary32 with round-to-nearest-even, and over-approximations of looser ones such as WGSL's).
- **Subnormal results:** covered for single operations, with an absolute error term of at most `2^-150` (`Binary32Real.Full`). Out of scope for the composition: a subnormal intermediate result has no relative bound, and composing its absolute error through later operations needs an error term that the interval of ratios does not track. `Expr.Safe` requires every intermediate value to be at least `2^-126`.
- **The top binade `[2^127, 2^128 − 2^103)`:** covered for single operations, with the relative bound (`Binary32Real.Full`). Out of scope for the composition, whose range ends at `2^127`; the gap is one binade.
- **Overflow** (a result of magnitude at least `2^128 − 2^103`, which rounds to `±∞`): out of scope; no relative or absolute bound holds.
- **Square root:** covered for single operations (`sqrt_rel`), not composed: `Expr` has no square root, so an expression with one has no translation (`Expr.ofIr` gives none).
- **Truncation, conversion to `u32` and bit cast:** covered as exact operations on the values that a model proves its arguments to have (`Binary32Real.Convert`), not composed: `Expr` has none of them. The error bound of `exp` (`Binary32Real.Exp`) is proven for that one program, with its own chain of absolute bounds, not through `Expr`.
- **Addition and subtraction:** covered for single operations (`add_rel`, `sub_rel`, `add_err`, `sub_err`), not composed: `x − y`, or `x + y` with operands of different signs, may cancel, so no relative interval for the result follows from intervals for its operands.
- **Inputs of either sign, zero, infinite or NaN inputs:** out of scope for the interval side condition (`Expr.SafeOn` needs positive input intervals) and for the composition (`Expr.allowed_rel` needs finite inputs).
- **Inputs are taken as exact:** a bound is against the real reading at the real values of the f32 inputs.
- **Division by a constant rewritten as a multiplication by its rounded reciprocal** (`Evidentc.Ir.F32Program.rewriteDivRecip`): covered for single operations (`mul_recip_rel`, `mul_recip_err`) and composed through `recipModel`, which bounds each quotient by `2u + u^2` instead of `u`, for programs of one `f32` parameter without declarations (`rewriteDivRecip_allowed`). Not covered: WGSL, whose literal conversion and multiplication may round either way; a model of WGSL bounds the rewritten program as written.
- **Shared subexpressions:** covered through inlining (`Expr.AllowedLet.subst`): the bound is the one of the inlined expression, where each occurrence of the shared subexpression rounds on its own. The analysis does not use the fact that all uses see one rounding. That can lose precision: in `d / d` one shared rounding cancels, while the inlined expression has two independent ones. When every use multiplies, as in a power `d^k`, it appears to lose nothing, since `(1+δ)^k` has the same extremes as `k` independent factors `1+δᵢ`; that is an observation, not a theorem here.

## Searched before writing

As AGENTS.md asks, mathlib v4.19.0, Lean core and Batteries were searched before defining anything new; each module records what it searched for. In short: mathlib has no unit roundoff, no standard model and no IEEE 754 or subnormal model (`Mathlib/Data/FP/Basic.lean` has unsafe operations only); its interval multiplication (`NonemptyInterval` in `Mathlib/Algebra/Order/Interval/Basic.lean`) needs an ordered monoid with monotone multiplication, which ℝ is not; and it has no graded monad. Substitution into `Expr` (`Expr.subst`) is defined on this package's own syntax; the environment update is mathlib's `Function.update`. The names follow Higham, *Accuracy and Stability of Numerical Algorithms*, § 2.1–§ 2.2.

## Reproduce

Requires Lean 4.19.0 and mathlib v4.19.0 (pinned in `lake-manifest.json`). `bash check.sh` runs these steps and exits nonzero, naming the failed step, on the first failure. CI runs it on every pull request (the `check (binary32-real)` job of `.github/workflows/experiments.yml`).

```sh
(cd ../../std && lake build)    # evident-std on its own (Lean core only)
(cd ../.. && lake build)        # the shared evidentc library on its own (no mathlib)
lake exe cache get
lake build                      # checks the proofs, the example model included
lake env lean Axioms.lean       # only propext, Classical.choice and Quot.sound
```
