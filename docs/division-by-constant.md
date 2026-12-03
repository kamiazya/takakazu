# Division by a constant as multiplication by its reciprocal

A division `x / c` by a literal constant `c` can be computed as a multiplication `x * r` by a literal `r` of its reciprocal, which is cheaper on both targets. The `f32` IR of evidentc gives every operation the meaning of IEEE 754 binary32 with round-to-nearest-even (`Evidentc.Binary32.rne`), so the two forms are compared in that semantics, and a rewrite is applied only with a proven statement of what it changes. This document records the two cases, and what WGSL promises for each form.

## Sources

The WGSL specification was read for this document, and the descriptions below are paraphrases, not quotations: W3C Candidate Recommendation Draft of 28 November 2026, <https://www.w3.org/TR/2026/CRD-WGSL-20261128/>. Sections used: § 3.5.2 Numeric Literals, § 6.2.1 Abstract Numeric Types, § 15.7.2 Differences from IEEE-754, § 15.7.3 Floating Point Rounding and Overflow, § 15.7.4 Floating Point Accuracy and § 15.7.4.1 Accuracy of Concrete Floating Point Expressions (the accuracy table), § 15.7.5 Reassociation and Fusion, § 15.7.6 Floating Point Conversion.

## The two rewrites

- **`c` a power of two whose reciprocal literal is exact** (`Evidentc.Ir.F32Program.rewriteDivPow2`, `Evidentc/Ir/F32Rewrite.lean`). Then `x / c` and `x * r` round the same real number once, and give the same bits in round-to-nearest-even for every `x` (`Evidentc.Binary32.div_eq_mul_of_isReciprocal`). The rewrite keeps every bit and is applied with the other exact rewrites.
- **Any other `c` with `2^-126 ≤ c < 2^126`** (`Evidentc.Ir.F32Program.rewriteDivRecip`, `Evidentc/Ir/F32DivRecip.lean`). The literal `r` denotes `rne(1/c)`, the reciprocal rounded once, so `x * r` rounds twice where `x / c` rounds once, and the bits differ on some arguments. The rewrite is opt-in and separate from the exact ones. It records every division it replaces, with its divisor, its reciprocal and its change of the error, and it is proven to compute each replaced division as `x * rne(1/c)` (`Evidentc.Ir.F32Program.rewriteDivRecip_eval`). Over ℝ (`experiments/binary32-real`, `Binary32Real/Recip.lean`), with `q = x / c` and `u = 2^-24`: on the normal range `2^-126 ≤ |q| < 2^127`, `x * rne(1/c)` is within `2u + u^2` relative of `q`, where `x / c` is within `u` (`Binary32Real.mul_recip_rel`); below overflow, subnormal results included, the error is at most `(2u + u^2)·|q| + 2^-150` (`Binary32Real.mul_recip_err`). A model's error budget covers the rewritten program when it is proven with the error model `Binary32Real.recipModel`, which bounds each quotient by `2u + u^2`: for a program with any parameters whose declarations and result translate to `Binary32Real.Expr` (variables, literals, `*`, `/` and powers), through the expression with the declarations inlined (`Binary32Real.rewriteDivRecip_allowed_decls`), and for each expression (`Binary32Real.Expr.ofIr_divRecip_allowed`). No generator applies the rewrite yet. a budget proven with `u` for each quotient does not, and an example shows that the error can exceed `u` (`Binary32Real.Example.perMille_rewritten_exceeds_u`).

## What WGSL promises for each form

WGSL fixes no rounding mode: a "correctly rounded" result is the exact result when it is an `f32` value, and otherwise one of the two `f32` values next to it, either one (§ 15.7.2, § 15.7.4).

| Form | WGSL `f32` |
|---|---|
| `x / c` | Within 2.5 ULP of `x / c`, for `\|c\|` in `[2^-126, 2^126]`; undefined outside that range (§ 15.7.4, § 15.7.4.1). |
| `x * r` | Correctly rounded: `x · r` or one of its two neighbours (§ 15.7.4.1). |
| The literal `r`, without suffix | An `AbstractFloat` (§ 6.2.1), whose decimal value keeps 20 significant digits (§ 3.5.2), converted to `f32` where it meets an `f32` operand: its value if that is an `f32` value, and otherwise one of the two `f32` values next to it, either one (§ 15.7.6). |

In both forms a subnormal input or result may be flushed to zero (§ 15.7.2), an overflow or infinity at run time gives an indeterminate value (§ 15.7.2, § 15.7.3), and the expression around it may be reassociated or fused (§ 15.7.5).

For a power of two, `r` is an `f32` value and the literal is exact, so WGSL gets `r` itself, and `x * r` is the exact quotient or one of its neighbours, within 1 ULP, among the results that `x / c` may give: the rewrite can only narrow them (an argument by hand, not a Lean theorem). For any other `c`, `rne(1/c)` is not the exact reciprocal and its literal is usually not exact, so WGSL may convert it to the neighbour of `rne(1/c)`, and the product rounds again in either direction; nothing relates the results that WGSL allows for `x * r` to those it allows for `x / c`. The bounds over ℝ above are for round-to-nearest-even and do not carry over to WGSL: a WGSL error budget bounds the rewritten program as it is written, a product by a literal, under its own model of WGSL (as `wgslAllowed` in `experiments/derive-rayleigh` does for that model).
