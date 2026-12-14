# iterative-refinement

Iterative refinement of a 2×2 linear system with `f32` entries, where every accepted answer carries a proven error bound: the matrix is factored once in binary32, each correction is solved in binary32, and the residual `b - A x` is computed exactly. An answer is accepted only when an exact test on the residual and on the matrix proves `|x_i - x*_i| ≤ tol` for the exact real solution `x*`. Otherwise the outcome says why no answer was produced: the budget ran out, the iteration stopped making progress, the binary32 factorization failed, or the input was invalid.

Mixed-precision refinement factors a matrix in a cheap precision and recovers accuracy by correcting with residuals computed in a more expensive one; LAPACK's `DSGESV` does this with single and double precision, and falls back to a double precision solve when refinement does not converge. Here the decision whether to stop is itself made with an exact computation, so that "accepted" means "proven within tolerance" for every input bit pattern, whatever the binary32 arithmetic did. Convergence is not proven; it is measured.

The Lean package `IterativeRefinement` has its definitions in `IterativeRefinement/Defs.lean` (Lean core and the shared evidentc library only, so the vector generator compiles without mathlib) and its proofs in `IterativeRefinement/Proof/` (mathlib and `experiments/binary32-real`, which reads bit patterns as real numbers).

## Design

### The acceptance test

Every finite binary32 value is an integer number of units of `2^-149` (`Evidentc.Binary32.signedUnits`). On those integers, exactly:

- the residual `r = b - A x`, times `2^298`;
- `det A = a11 a22 - a12 a21`, times `2^298`;
- `M = max(|a22| + |a12|, |a21| + |a11|)`, times `2^149`: the largest absolute row sum of `adj(A)`, so that `‖A⁻¹‖∞ = M / |det A|`.

`x` is accepted when

```
‖r‖∞ · M ≤ tol · |det A|.
```

By Cramer's rule, `det A · (x - x*) = adj(A) · (A x - b)`, so `|det A| · |x_i - x*_i| ≤ (row sum i of |adj(A)|) · ‖r‖∞ ≤ M · ‖r‖∞ ≤ tol · |det A|` (`cramer_err`, `accepts_sound`). The test is sufficient, not necessary: it accepts every exact solution (`accepts_of_solution`), but for an ill-conditioned matrix it may reject the nearest binary32 vector to `x*`, since the bound `‖A⁻¹‖∞ ‖r‖∞` is then much larger than the error.

### The refinement

`refine budget A b tol`:

1. **Invalid input.** If an entry or `tol` is not finite, `tol < 0`, or `det A = 0` (exactly), the outcome is `invalid`.
2. **Factorization.** Gaussian elimination with partial pivoting in binary32, rounded to nearest: the pivot row is the one with the larger `|a_i1|`, `l = q1 / p1` and `u22 = q2 - l · p2`. With pivoting and valid input, `p1 ≠ 0` and `|l| ≤ 1`. If `u22` is zero or not finite (it rounded to zero, or overflowed), the outcome is `factorizationFailed`; the matrix is nonsingular (step 1). This is not a test of the condition number: the well-conditioned `[[3e38, 3e38], [-3e38, 3e38]]` gets it because `u22` overflows, while ill-conditioned matrices usually pass the factorization and end as `notConverging` or `budgetExhausted`. The condition number is not detected.
3. **Steps.** From `x = (0, 0)`, repeat: compute the exact residual `r`; if `x` passes the test, `accepted`; if `‖r‖∞` did not decrease since the previous iterate, `notConverging`; if `budget` inner solves have run, `budgetExhausted`; otherwise round `r` to binary32, solve `L U d = P r` by forward and back substitution in binary32, and set `x := x + d` in binary32 (if that is not finite, `notConverging`).

The first step solves for `b` itself, so the first iterate is the plain binary32 solve, and `refine 1` is the one-solve baseline with the exact test added. At most `budget` inner solves and `budget + 1` exact residuals run; `refine` is structural recursion on the budget, so it terminates by construction.

| Outcome | When (proven) |
|---|---|
| `accepted` | the test holds at the returned `x`, so `|x_i - x*_i| ≤ tol` |
| `budgetExhausted` | `budget` inner solves ran; the returned `x` fails the test |
| `notConverging` | the exact residual norm did not decrease, or an iterate overflowed; the returned `x` fails the test |
| `factorizationFailed` | valid input whose binary32 second pivot `u22` is zero or not finite |
| `invalid` | an entry or `tol` is not finite, `tol < 0`, or `det A = 0` |

`notConverging` covers both an iteration that diverges and one that has reached the accuracy binary32 iterates can attain while the test still fails: in either case another step would not help. It also occurs when the solution is outside the binary32 range, so that an iterate overflows (the third example of `outcomes_reached`).

### Escalation

`solveOrExact` returns the refined `x` when it is accepted, `invalid` for invalid input, and otherwise escalates to the exact solution `(n1 / d, n2 / d)` by Cramer's rule in exact integers (`exactSolution`), a rational result. This is the fallback that `DSGESV` takes in double precision; here it is exact.

### The Rust prototype

`prototype/iterative_refinement.rs` is written by hand and tested, not generated. The binary32 part is plain `f32` code. The exact part holds integers as sign and magnitude with sixteen 64-bit limbs (a residual is below `2^556` units, the two sides of the test below `2^835`), and counts the limb operations it performs (a multiplication counts the products of significant limbs), so that the work of the exact part can be measured. `round_res` rounds an exact residual to `f32` with the same rule as the model's `ofRat`.

## Theorems

| Theorem | Statement |
|---|---|
| `IterativeRefinement.cramer_err` | over ℝ: if `A y = b`, `det A ≠ 0`, both residual components of `x` are at most `ρ`, and `max(|a22| + |a12|, |a21| + |a11|) · ρ ≤ t · |det A|`, then `|x_i - y_i| ≤ t` |
| `IterativeRefinement.residual_eq`, `detU_eq`, `invNormU_eq` | the integers of the test are the real residual, determinant and row sums of `adj(A)` scaled by `2^298`, `2^298`, `2^149` |
| `IterativeRefinement.accepts_sound` | if `det A ≠ 0` and `accepts s tol x1 x2`, then `|x_i - y_i| ≤ |tol|` for every real solution `y` |
| `IterativeRefinement.exactSolution_spec` | when `det A ≠ 0`, `(n1 / d, n2 / d)` solves the system, and every real solution equals it |
| `IterativeRefinement.accepts_of_solution` | an `x` that solves the system exactly passes the test for every tolerance |
| `IterativeRefinement.loop_spec` | the loop returns `accepted`, `budgetExhausted` or `notConverging`; `accepted` exactly when the test holds at the returned `x`; `budgetExhausted` only after all inner solves; at most `fuel` inner solves; finite iterates |
| `IterativeRefinement.refine_sound` | for every budget and input bit pattern, an accepted result has valid input, a finite `x`, and `|x_i - y_i| ≤ tol` for every real solution `y` |
| `IterativeRefinement.refine_invalid_iff`, `refine_factorizationFailed_iff` | when each of `invalid` and `factorizationFailed` is returned (the table above) |
| `IterativeRefinement.refine_unmet`, `refine_steps_le` | `budgetExhausted` only after `budget` inner solves; for `budgetExhausted` and `notConverging` the input is valid and the returned `x` fails the test; at most `budget` inner solves |
| `IterativeRefinement.solveOrExact_sound` | the escalated answer is a refined `x` within `tol`, the exact solution with `d ≠ 0`, or `invalid` exactly for invalid input |
| `IterativeRefinement.residualF32_not_sound` | negative control: the test with the residual evaluated in binary32 accepts `x = (0x3EAAAAAB, 0)` for `A = diag(3, 1)`, `b = (1, 0)`, `tol = 2^-30`; its error `2^-25 / 3` exceeds `tol` (the binary32 residual is `0`) |
| `IterativeRefinement.residualOnly_not_sound` | negative control: the test `‖r‖∞ ≤ tol` (exact, without `‖A⁻¹‖∞`) accepts `x = (2, 0)` for `A = [[1, 1], [1, 1 + 2^-20]]`, `b = (2, 2 + 2^-20)`, `tol = 2^-10`; its error is `1` |
| `IterativeRefinement.err_gt`, `ctl_bits` | an integer inequality, decided by the kernel, that proves an error above `tol`; the bits of the controls |
| `IterativeRefinement.ctl_model_bits`, `outcomes_reached` | the model rejects both control iterates (`notConverging` on the first system, `accepted` with `x = (1, 1)` on the second, budget 8); every outcome is reached on some input |

`check.sh` prints the axioms of these theorems: `propext`, `Classical.choice` and `Quot.sound` only. The concrete statements are decided by the kernel (`decide +kernel`), not by `native_decide`.

## Claims

The manifest (`lake exe generate manifest`) lists the claims with their status:

| Claim | Status | Evidence |
|---|---|---|
| `acceptance_test_sound` | proven | `accepts_sound`, `cramer_err` and the scaling lemmas |
| `exact_solution` | proven | `exactSolution_spec` |
| `accepted_results_sound` | proven | `refine_sound`, `loop_spec` |
| `exact_solutions_accepted` | proven | `accepts_of_solution` |
| `outcomes_distinguished` | proven | `refine_invalid_iff`, `refine_factorizationFailed_iff`, `refine_unmet`, `loop_spec` |
| `termination_budget` | proven | `refine_steps_le` (termination by construction, not convergence) |
| `escalation` | proven | `solveOrExact_sound` |
| `negative_controls` | proven | the controls above |
| `convergence` | unknown | not proven; measured below |
| `reference_vectors` | tested | the compiled Lean model on systems on the edges, diagonally dominant, uniform and with nearly dependent rows |
| `prototype_matches_reference` | tested | the Rust prototype gives every outcome, number of inner solves and bit of `x` of the vectors |
| `prototype_random_sound` | tested | on pseudo-random systems generated in Rust, every accepted `x` is within `tol` of the exact solution, checked separately |
| `prototype_mutants` | tested | nine mutated prototypes each fail, among them one that evaluates the residual in binary64 instead of exactly |
| `cost_comparison` | tested | outcomes per family, and the work of each run (`cost.json`) |
| `host_arithmetic` | assumed | the host's `f32` arithmetic rounds to nearest without flushing subnormals, and is not contracted to fused multiply-add |
| `prototype_proven` | unknown | no theorem is about the Rust code |
| `not_covered` | unknown | see below |

Each tested claim states its counts, and `check.sh` verifies them against what it observed (`tested-claims.txt`).

## Compared with fixed precision

Measured, not proven: `cost.json` is written by `vectors_cpu.rs` from the prototype and compared with the committed copy by `check.sh` (the tables below copy its counts by hand and are not themselves checked); the outcomes of the vector families are also computed by the Lean model and stated in the manifest. Two baselines: one binary32 solve (`refine 1`: the same factorization and solve, then the exact test), and the always-exact solve (Cramer's rule in exact integers, a rational result). The count of the always-exact solve does not include rounding its rational result to `f32`, which would need a division of wide integers.

Outcomes, with the budget 8 and with the budget 1:

| Systems | Count | `tol` | Accepted (8) | Not converging (8) | Factorization failed | Invalid | Accepted (1) |
|---|---|---|---|---|---|---|---|
| diagonally dominant (`2 ± u` on the diagonal) | 1000 | `2^-23` | 999 | 1 | 0 | 0 | 972 |
| uniform entries in `[-1, 1)` | 1000 | `2^-20` | 980 | 20 | 0 | 0 | 963 |
| rows `2^-k` apart, `k ∈ [4, 10]` | 500 | `2^-10` | 498 | 2 | 0 | 0 | 493 |
| rows `2^-k` apart, `k ∈ [11, 17]` | 500 | `2^-10` | 376 | 124 | 0 | 0 | 273 |
| rows `2^-k` apart, `k ∈ [18, 24]` | 500 | `2^-10` | 24 | 453 | 14 | 9 | 2 |
| pseudo-random, generated in Rust | 65536 | `max\|x_i\| · 2^-t`, `t ∈ [8, 24]` | 16699 | 43103 | 296 | 5438 | 15257 |

In every family `b = A x` was computed in `f32` for a known `x`, so the exact solution is close to `x`. With the budget 8 no run exhausted its budget: each either passed the test or stopped making progress within a few steps. Work, with the budget 8 and 1, and of the always-exact baseline:

| Systems | Inner solves (8) | Exact residuals (8) | Limb products (8) | Limb products (1) | Limb products, always exact |
|---|---|---|---|---|---|
| diagonally dominant | 1028 | 2028 | 105708 | 104000 | 54000 |
| rows `2^-k` apart, `k ∈ [11, 17]` | 858 | 1358 | 80610 | 56982 | 27000 |
| pseudo-random | 128359 | 188161 | 10936056 | 6626921 | 3202379 |

What these counts show, on these inputs:

- On well-conditioned systems one binary32 solve already passes the test for most systems; refinement raises the accepted answers from 972 to 999 (diagonally dominant) and from 963 to 980 (uniform), for 1028 and 1046 inner solves instead of 1000.
- As the rows become nearly dependent (built so that the condition number grows about like `2^k`; it is not computed), the binary32 solve fails the test more often, and refinement recovers part of the difference (273 to 376 for `k ∈ [11, 17]`). For `k ∈ [18, 24]` the test is mostly not met (24 of 500 accepted): the exact residual stops decreasing first, and the outcome is `notConverging`. The bound `‖A⁻¹‖∞ ‖r‖∞` grows with the condition number while the residual of binary32 iterates cannot shrink below the spacing of the iterates, which is the likely reason; that is not measured separately. A few matrices have a second pivot that rounds to zero in binary32 (`factorizationFailed`) or exactly singular after rounding (`invalid`). These are detected outcomes, not silent failures.
- For a 2×2 system the always-exact solve needs fewer limb products than the exact residuals of the refinement: the exact part of the refinement is not cheaper here. The design pays off only where the exact (or high-precision) solve costs more than a few residuals, as for larger `n`, where elimination is `O(n³)` and a residual `O(n²)`; that is not measured.

These are counts of operations, not times, and depend on the input distributions.

## CPU and GPU feasibility

This is discussion only; no GPU code is written. The loop needs no dynamic iteration: with a fixed budget it unrolls into `budget` copies of the step, each guarded by a "not yet done" flag, so a kernel is straight-line code with predication, which the current IR can express for the `f32` part (the factorization is 3 operations, a step is 6 operations, 2 conversions and 2 additions). The exact part is the obstacle: a residual needs integers of about 560 bits and the test about 840, which on a GPU would be emulated with 32-bit limbs (WGSL has no 64-bit integers or `f64` in its core). A cheaper residual (binary64, or a compensated `f32` residual with error-free transformations) would need its own proof that the test remains sound, which is not attempted. WGSL may flush subnormals to zero (WGSL § 15.7.2): that changes the iterates, but not the soundness of an exact test, which does not depend on how the iterates were computed.

## Not proven

- **Convergence.** That the iterates converge, how fast, and for which condition numbers a tolerance is reached are measured only. Classical analyses (below) prove such results under assumptions on the condition number and the precisions; none is proven or claimed here.
- **Larger systems.** The test uses the exact `‖A⁻¹‖∞` of a 2×2 matrix through its adjugate. For `n × n` a cheap certified bound (for example from diagonal dominance) would replace it; not attempted.
- **Other precisions.** binary16 or bfloat16 for the factorization, binary64 instead of exact residuals.
- **Tightness.** The test is sufficient, not necessary; a componentwise or sharper bound is not attempted.
- **The Rust code.** It is tested against the model, not proven; the `f32` arithmetic of the host is assumed (only the iterates depend on it).
- **Running time.** No benchmark is made.

## Related work

- LAPACK, `DSGESV` (https://www.netlib.org/lapack/explore-html/): LU factorization in single precision, refinement with residuals in double precision, and a fallback to a double precision factorization when the refinement does not reach its stopping criterion within a fixed number of iterations. The structure here follows it; its stopping criterion is a backward error test, not a proven forward error bound, and no property of it is claimed.
- N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM, 2002, chapter 12 (Iterative Refinement): forward and backward error analysis of refinement with residuals in the working or in extra precision. Its bounds are not reused.
- C. B. Moler, "Iterative refinement in floating point", *Journal of the ACM* 14(2), 1967.
- E. Carson and N. J. Higham, "Accelerating the solution of linear systems by iterative refinement in three precisions", *SIAM Journal on Scientific Computing* 40(2), 2018: separate precisions for the factorization, the working iterate and the residual.
- In this repository: `experiments/binary32-real` (bit patterns read over ℝ), `experiments/exact-sum` (exact accumulation of binary32 values in units of `2^-149`), `experiments/adaptive-predicates` (a binary32 stage escalating to an exact one within a budget), and `experiments/runtime-interval` (enclosures computed at run time).

## Running

```
bash experiments/iterative-refinement/check.sh
```

`check.sh` fetches the mathlib build cache, builds the definitions and the generator under a bound of 3 GiB of resident memory and the proofs under 6 GiB (`scripts/lean-mem.py`, as `experiments/runtime-interval`), and needs `rustc` 1.97.1 for the tested claims (`RUSTUP_TOOLCHAIN=1.97.1`).
