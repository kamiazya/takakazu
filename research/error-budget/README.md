# Error budgets for composed computations: the smallest rules that hold

This is research code; no library imports it. A precision requirement is stated on a final result. The question is when it can be turned into conditions on the intermediate steps, and where the simple rules stop holding.

- `ErrBudget.lean` covers absolute error over exact rationals.
- `Ulp.lean` covers ULP errors in a toy binary format with a 3-bit significand and subnormals, enumerated exhaustively.

Both use Lean core only. Compile and test them from the repository root:

```bash
lake env lean research/error-budget/ErrBudget.lean
lake env lean research/error-budget/Ulp.lean
python3 -I research/error-budget/mutate.py "$PWD"   # 20 mutations of the definitions, each must fail
```

`prereg.md` holds the predictions made before any code, followed by a dated list of deviations.

## Absolute error (`ErrBudget.lean`)

`Near xt x e` means |xt − x| ≤ e. One rounding step is "within δ of the exact operation on the approximations". This keeps the propagated error apart from the rounding error.

| operation | forward bound | budget (backward) | range needed | why errors do not simply add |
|---|---|---|---|---|
| x + y | `add_fwd`: ex + ey | `add_budget_iff` (exact, worst case) | none | they do add here; a single pair can cancel (`add_cancel_lucky`) |
| x − y | `sub_fwd`: ex + ey | `sub_budget_iff` | none for absolute error; relative error is unbounded under cancellation (`sub_relative_unbounded`) | ex − ey is not a bound |
| c · x | `cmul_fwd`: \|c\| · ex | `cmul_budget_iff` | none | `cmul_naive_fails` |
| x · y | `mul_fwd`: X·ey + Y·ex + ex·ey | `mul_budget_iff`, attained at a corner | \|x\| ≤ X, \|y\| ≤ Y (`mul_needs_range`) | the cross term ex·ey (`mul_cross_term_needed`) |
| x / y | `div_fwd`: (ex·m + X·ey) / (m(m − ey)) | `div_budget_iff`; attained (`div_attained`, `div_witness_hyps`) | 0 < m ≤ \|y\| and ey < m; at ey = m it is unbounded (`div_needs_margin`) | the first-order bound fails (`div_first_order_fails`) |
| f ∘ g | `comp_fwd`, `comp_round`: L·ex + δ; `comp_two` | `comp_budget` is sufficient, not necessary (`comp_budget_not_necessary`) | the Lipschitz range must contain x ± ex (`comp_needs_range_of_approx`); x² is Lipschitz only on a bounded range (`sq_not_lipschitz`, `sq_lipOn`) | `comp_naive_fails` |

**An exact step** (`add_then_scale`, `exact_step_still_propagates`) adds no rounding error. The input error still passes through it, and the bound is attained.

**Overflow of an intermediate value.** `mul_no_overflow` needs its bound on the approximations, (X + ex)(Y + ey) ≤ M, not on the exact values. `intermediate_overflow` shows (50 · 10) / 10 coming out wrong under M = 100, although the inputs and the result are in range.

## ULP errors do not add (`Ulp.lean`)

Each statement below is checked by the kernel with `decide`:

| theorem | expression | steps | result |
|---|---|---|---|
| `cancel_4ulp` | fl(fl(4 + ½) − 4) = 0 | round-to-nearest, ties to even, each within ½ ULP | 4 ULP from the exact ½ |
| `binade_faithful` | 3/16 · 3/2, then · 7/4 | faithful, every product normal | 17/8 ULP from the exact 63/128, above 1 + 1 |
| `binade_3ulp` | | the first step is within 1 ULP but not faithful | 3 ULP |

Converting between absolute and ULP bounds needs a magnitude bound on the range:

- `abs_to_ulp` needs a lower bound L on |x| in the normal range.
- `ulp_to_abs` needs an upper bound H on |x|.
- `same_abs_different_ulp` shows one absolute error being a different number of ULP at different magnitudes.

The exhaustive maxima are `#guard`s, evaluated by the compiler, not proofs checked by the kernel:

| case | maximum |
|---|---|
| cancellation | 7 ULP |
| two products, round-to-nearest | 7 ULP |
| the same, every value normal | 7/8 ULP |
| faithful steps, every product normal | 19/8 ULP |
| steps only within 1 ULP | 121/8 ULP |
| the same, every value normal | 3 ULP |

## Limits

- **The toy format.** Every ULP figure is about the toy format and does not carry over to binary32. The format has no signed zero and no NaN. Overflow is a clamp, or excluded by `inRange`; it is never ±∞.
- **The rounding term.** `δ` is an absolute constant. Real floating-point rounding is relative to the magnitude of the result, so a floating-point step first needs a range bound on its result to fix `δ`. Nothing here derives `δ`.
- **Relative error** is covered only by `sub_relative_unbounded`.
- **Out of scope:** a general error-analysis framework, and theorems about arbitrary floating-point programs.

52 theorems are reported by `#print axioms`. 48 use propext, Classical.choice and Quot.sound; 2 use propext and Quot.sound; 2 use none. No file uses `sorry` or native evaluation.
