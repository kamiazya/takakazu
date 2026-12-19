# Pre-registration: error budgets for small expressions (2026-12-19)

Written before any Lean file of this study. Deviations are appended at the end, dated; nothing
above the deviation log is rewritten.

## Model

* Exact values are `Rat` (Lean core, no Mathlib). `ab q` is the absolute value, defined locally.
* `Near xt x e := ab (xt - x) ≤ e`: `xt` approximates `x` within absolute error `e`.
* A range is a hypothesis on the exact value (`ab x ≤ X`, `m ≤ ab y`, `lo ≤ x ≤ hi`).
* One rounding step: the computed value is `Near r (op xt yt) δ`, i.e. within `δ` of the exact
  operation applied to the approximations. Propagated error and rounding error are separate terms.
* ULP questions use a toy binary format with a 3-bit significand, in integer units of `2^-12`
  so that every value of the study is an exact integer and `decide` / `#guard` can evaluate it.

## Expected results, per operation

| op | forward (expected) | backward (expected) | range needed | naive-addition counterexample |
|---|---|---|---|---|
| add | `ex + ey` | `ex + ey ≤ eout` sufficient; necessary in the worst case (iff over all approximations) | none | none: addition is the one case where errors add exactly |
| sub | `ex + ey` (not `ex - ey`) | same as add | none for absolute; relative error unbounded under cancellation | `ex - ey` is not a bound; relative output error unbounded with relative input error 1/1000 |
| c * x | `ab c * ex` | `ab c * ex ≤ eout` iff | none | `ex` alone is not a bound when `ab c > 1` |
| x * y | `X*ey + Y*ex + ex*ey` with `ab x ≤ X`, `ab y ≤ Y` | the same expression `≤ eout`; iff when the range is the box | bounds on both magnitudes | dropping `ex*ey` fails at `x=y=1, ex=ey=1`; no bound independent of magnitude exists |
| x / y | `(ex*m + X*ey) / (m*(m-ey))` with `ab x ≤ X`, `m ≤ ab y`, `ey < m` | the same `≤ eout`; attained at `x=X, y=m` | `0 < m ≤ ab y`, `ey < m` | the first-order bound `ex/m + X*ey/m^2` is exceeded; with `ey ≥ m` the error is unbounded |
| f ∘ g | `L * ex` for `f` `L`-Lipschitz on a range containing both `x` and `xt`; with rounding `L*ex + δ` | `L*ex + δ ≤ eout` sufficient, not necessary (L is an upper bound) | the range must contain the approximation, not only the exact value | a steep function (`x*x`) has no global constant; a function Lipschitz on `[0,1]` with a jump outside fails at `xt` just outside |

## Questions 5-7

5. Exact sub-step: a step with `δ = 0` contributes no rounding term but its input error still
   propagates; expected theorem: two-step bound with `δ₁ = 0` keeps `ab c * (ex + ey)`, attained.
6. Cancellation: expected theorem `∀ K, ∃` inputs with relative input error ≤ 1/1000 and
   relative output error > K. Overflow: a clamp at `M`; expected precondition
   `(X + ex) * (Y + ey) ≤ M` excludes it; expected counterexample: `(50 * 10) / 10` with `M = 100`
   gives 10, though inputs, exact intermediate-free result and output are all within `M`.
7. ULP: expected counterexample via cancellation, `fl(fl(4 + 1/2) - 4)` under round-to-nearest-even
   (each step within 1/2 ULP) is `0`, exact `1/2`, i.e. 4 ULP. Expected second counterexample by
   exhaustive enumeration: `fl(fl(a*b)*c)` exceeds the sum of per-step ULP bounds through the
   binade wobble (RN: > 1 ULP; any-choice-within-1-ULP: > 2 ULP). Expected conversion rule:
   absolute `e` gives `n` ULP when `8 * e ≤ n * L` and the exact value satisfies `ab x ≥ L ≥ 1/4`
   (normal range); ULP to absolute needs an upper bound `H`.

## How each is established

Forward and backward rules: Lean theorems, `#print axioms` (expected: `propext`,
`Classical.choice`, `Quot.sound` at most; no `sorryAx`). Counterexamples: Lean theorems on concrete
values (kernel-checked by `decide` where integers, `grind` where rationals). Exhaustive ULP
enumeration: `#guard` (evaluated by the compiler, a test over the whole finite domain, not a
kernel proof). Mutations: at least six edits, each must make a theorem fail or a `#guard` fail.

## Deviation log

### 2026-12-19, after the runs

1. `decide` does not reduce `Rat` comparisons in the kernel (`Rat.instDecidableLt` gets stuck),
   so rational counterexamples are proved with `unfold`/`split`/`grind` instead. Integer (ULP)
   counterexamples are `decide` as planned.
2. Refuted expectation: `fl(fl(a*b)*c)` under round-to-nearest-even with every exact and
   intermediate value normal does NOT exceed 1 ULP in this toy format; the enumerated maximum is
   7/8 ULP. The pre-registered "> 1 ULP" guard failed and was replaced by the pinned value. The
   binade counterexample to "ULPs add" appears instead (a) with steps that are only within 1 ULP
   (max 3 ULP, all normal, kernel-checked witness `binade_3ulp`), and (b) under RN when an
   intermediate is subnormal (max 7 ULP).
3. `div_needs_margin` uses `ey = m` (the boundary itself), not `ey > m`.
4. Mutation results: 13 mutations, all fail to compile. A compile failure shows the proof no
   longer goes through; that the mutated statement is false is shown separately only where a
   counterexample theorem exists (M1, M2, M3, M5, M6, M7, M11, M12, M13). M4, M8, M9, M10 are
   proof-failure kills only.

### 2026-12-19, after independent review (F1-F7)

5. Ties-to-even was not checked by anything (ties-to-odd survived). Added `rn (a+b) = 16384` to
   `cancel_4ulp` and a `#guard` on seven ties (both signs, the binade boundaries 1/2 and 4).
6. `binade_3ulp`'s first step is within 1 ULP but not faithful (it moves the representable 1/4).
   Added `binade_faithful` (3/16 * 3/2 * 7/4: 17/8 ULP, kernel-checked; input 3/16 is subnormal,
   every product normal) and an exhaustive pin: faithful two-step maximum, all products normal,
   is 19/8 ULP (agrees with the reviewer's independent model).
7. Limits written into both headers: toy figures do not carry over to binary32; no signed zero,
   no NaN; overflow is a clamp (ErrBudget) or excluded by `inRange` (Ulp), never `±∞`; `δ` is
   absolute, so a floating-point step needs a range bound on its result first; relative error
   only in `sub_relative_unbounded`.
8. Definition mutations that survived: clamp's negative branch (now `clamp_both_sides`), `maxFin`
   (now pinned as the largest format value, with `rn 61440 = 65536` showing `rn` does not
   saturate), and `okMul`'s second-product range check, which did not change any pinned maximum
   because this `rn` does not saturate. Kept, and pinned by a count of the cases it excludes (228).
9. Division now has an iff (`div_budget_iff`) and `div_witness_hyps`; `comp_budget_not_necessary`
   states its approximation `xt = 1` of `x = 0`.
10. mutate.py takes the Lean root from its argument or `LEAN_ROOT`; 20 mutations, 20 fail.
