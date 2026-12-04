# Polynomials in Horner's form

A polynomial `c₀ + c₁·x + c₂·x² + ... + cₙ·xⁿ` written as a sum of terms costs up to `n(n+1)/2` multiplications; Horner's form, `c₀ + x·(c₁ + x·(c₂ + ... + x·cₙ))`, costs at most `n` multiplications and `n` additions. Lowering may write a polynomial in Horner's form only where the change keeps the properties that the manifest claims. This document records when that holds for each number type of the IR.

## `u32`: exact

Wrapping `+` and `*` of `u32` are the operations of the integers modulo `2^32`, a commutative ring, so expanding a polynomial, collecting its terms and evaluating it in Horner's form gives the same value on every argument. evidentc applies it with the other exact rewrites of `u32` programs (`Evidentc/Ir/Horner.lean`, `Evidentc/Ir/Rewrite.lean`):

- **The shape.** A subexpression built from one variable `x`, literals, `+` and `*`, and nothing else. Its coefficients are computed in `BitVec 32` (`Evidentc.Ir.Expr.polyIn`), the zero coefficients of highest degree dropped. Other variables, or any other operation, end the shape; the polynomial operands of other operations are rewritten on their own.
- **The form.** `x * (...) + c₀`, with the variable on the left of every product and the literal on the right of every sum, as the check of the IR requires (`Evidentc.Ir.hornerExpr`). Zero terms and factors `1` are left out.
- **The proof.** The rewritten expression has the value of the original in every environment, including where it has none (`Evidentc.Ir.Expr.eval_horner`); the rewritten program returns what the original returns on every list of arguments (`Evidentc.Ir.ArrayProgram.rewrite_eval`, `Evidentc.Ir.Program.rewrite_eval`), and the checked lowerings carry this to Rust and WGSL (`Evidentc.Ir.ArrayProgram.rewrite_toRust?_eval` and its siblings).
- **When it is applied.** A subexpression is rewritten when its Horner form has no more multiplications and no more additions, and fewer in all. The program is then kept in Horner's form only when, after shared subexpressions are computed once, its lowered Rust and WGSL functions count no operation of any kind more often than those of the program without Horner's form, and some kind less often, in the static cost measure (`Evidentc.Ir.ArrayProgram.shareHorner`, `Evidentc.Cost`). Sharing can already compute the powers of `x` once, and Horner's form removes them, so a form with fewer operations in one expression can give a program with more (the program `[x³ + x², x²]` in the checks of `Evidentc/Ir/Rewrite.lean`).
- **The record.** The member `rewrites` of the manifest gives, for each function, the number of subexpressions written in Horner's form (`horner`), present only where it is not `0`.

## `f32`: not applied

In binary32 `+` and `*` round, and are neither associative nor distributive, so Horner's form computes another value from the same coefficients. The two forms are not compared bit for bit but by their error bounds, and a rewrite that changes the rounding is applied only with a proven statement of that change (as for division by a constant, [division-by-constant.md](division-by-constant.md)). Such a statement does not exist for Horner's form, and evidentc does not rewrite `f32` polynomials.

What it would need is an error model that composes additions. The interval analysis of `experiments/binary32-real` (`Binary32Real.Expr`) composes products, quotients and literals by relative error; it has no `+` or `-`, because a sum of terms of different signs can cancel, and then no relative bound of the result follows from relative bounds of the terms. Two ways to obtain one:

- **Absolute error bounds**, computed from bounds on `x` and on each partial result, as the bound of `exp` does for its own polynomial, which it writes in Horner's form from the start (`Binary32Real.horner_step`: each step `c + r·q` adds the rounding of one product and one sum to the error of `q`). A general rewrite would need this for any polynomial and argument range, for both forms, so that the bound of the rewritten form can be compared with the error budget of the model.
- **A relative bound under a side condition** that excludes cancellation, for example that every term `cᵢ·xⁱ` has the same sign on the argument range.

With either, the rewrite would be opt-in and separate from the exact ones, record each rewritten polynomial with its change of the error, and the model's error budget would have to be proven for the rewritten form.

<!-- Selection check: a change to this file selects no experiment. -->
