# affine-forms

Affine forms with shared noise symbols: an enclosure that remembers which quantities are the same. An interval forgets it: for `x ∈ [4, 6]`, interval arithmetic gives `x - x ∈ [-2, 2]`, because the two operands are treated as unrelated. An affine form writes `x = 5 + ε₀` with an unknown `ε₀ ∈ [-1, 1]`, and `x - x` is the zero form. The model, its soundness and the comparison with intervals are Lean theorems over exact integer scalars; a realization with a fixed number of symbols is emitted as Rust and WESL and the Rust is tested against the model.

## Design

### Forms and valuations

A form `x̂ = c0 + Σ cᵢ · εᵢ` is a centre and a list of integer coefficients, indexed by the number of the noise symbol (`AffineForms.Form`; a missing entry is `0`). Symbols are shared by number: two forms with a coefficient at index `i` depend on the same unknown.

The scalars are integers. A common scale (`2^f`, as in a fixed-point format) is an interpretation that the linear operations do not see; the product of two forms of scale `s` has scale `s²`. No operation rounds.

A noise symbol takes rational values. Lean core has no rational type with order lemmas, so a valuation is a function `e : Nat → Int` with a common denominator `d > 0`: symbol `i` has the value `e i / d`, and `Bounded e d` says `|e i| ≤ d` for every `i`. `Form.num x e d` is the numerator of the value of `x` over `d`. Every statement about rationals is written with the denominators multiplied out.

### Operations

| Operation | Result | New symbol |
|---|---|---|
| `add`, `sub`, `neg`, `smul k` | coefficient-wise; exact under every valuation | none |
| `mul n x y` | `x0·y0 + Σ (x0·yᵢ + y0·xᵢ) εᵢ + rad x · rad y · εₙ` | `n`, which must be fresh |
| `toInterval` | `[c0 - rad, c0 + rad]` with `rad = Σ |cᵢ|` | |

The product of the two noise parts, `(Σ xᵢ εᵢ)(Σ yᵢ εᵢ)`, is not affine. `mul` replaces it by a new symbol whose coefficient `rad x · rad y` bounds it. The caller supplies the number `n` of the new symbol; it is fresh when neither operand has a coefficient at an index `≥ n`, and the result then has `n + 1` coefficients, so `n + 1` is the next fresh number.

### What soundness means

For the exact operations, the value of the result is the sum, difference, negation or multiple of the values of the operands under every valuation, bounded or not (`add_sound` and its siblings).

For the product (`mul_sound`): if `n` is fresh, then for every bounded valuation `(e, d)` there is a bounded valuation `(e', d')` that gives each symbol below `n` the same rational (`Agree n`), and under which the value of `mul n x y` is the product of the values of `x` and `y` under `(e, d)`. The new valuation is constructed in the proof: the new symbol takes the value `Lx · Ly / (d² · rad x · rad y)`, where `Lx` and `Ly` are the noise parts, and keeps the old valuation when a radius is `0`. Bounded valuations exist (`e = 0`, `d = 1`), so the statement is not vacuous. `num_agree` says that a form whose symbols are below `n` has the same value under two valuations that agree below `n`: the forms computed before the product stay related to it, which is what keeps the correlations.

`mul_enclosure` is the consequence with no valuation in its conclusion: the interval of `mul n x y` contains the product of the values of `x` and `y` under every bounded valuation. `toInterval_attained` shows that the interval of a form is the exact range of the form; any overestimation comes from the remainder symbols, not from the conversion.

### The interval baseline

`AffineForms.IntIval` is an interval with integer endpoints and exact operations, the product from the four corners, with rational members; its operations are proven sound. `experiments/runtime-interval` has intervals of binary32 values with outward rounding; its endpoints are bit patterns and its package requires mathlib, so the comparison uses this exact baseline instead, which isolates the loss of correlation from rounding.

## Comparison

Each row is one evaluation, stated as a theorem and decided by the kernel. Width is `hi - lo`.

| Expression | Inputs | Interval evaluation | Affine evaluation | Exact range | Symbols | Theorems |
|---|---|---|---|---|---|---|
| `x - x` | `x ∈ [4, 6]` | `[-2, 2]`, width 4 | `[0, 0]`, width 0 | `[0, 0]` | 1 | `cancel_interval`, `cancel_affine` |
| `x · (10 - x)` | `x ∈ [4, 6]` | `[16, 36]`, width 20 | `[24, 26]`, width 2 | `[24, 25]`, width 1 | 2 | `quad_interval`, `quad_affine`, `quad_range` |
| `x · y` | `x, y ∈ [0, 2]`, independent | `[0, 4]`, width 4 | `[-2, 4]`, width 6 | `[0, 4]` | 3 | `indep_interval`, `indep_affine` |
| `x · x` | `x ∈ [0, 2]` | `[0, 4]`, width 4 | `[-2, 4]`, width 6 | `[0, 4]` | 2 | `indep_interval` (the interval product is the same computation as for independent factors), `square_affine` |
| `x · x · x` | `x ∈ [0, 2]` | `[0, 8]`, width 8 | `[-6, 8]`, width 14 | `[0, 8]` | 3 | `cube_interval`, `cube_affine` |

The exact ranges of the last three rows are not theorems here (the interval product of non-negative factors is its exact range by monotonicity, which is not stated in Lean).

**Cancellation, in general.** For every form, `x̂ - x̂` has the interval `[0, 0]` (`sub_self_zero`); for every interval, `I - I` has twice the width of `I` (`IntIval.sub_self_width`).

**The nonlinear example.** `x̂ = 5 + ε₀` and `10 - x̂ = 5 - ε₀`. The linear terms of the product cancel, `5 · (-ε₀) + 5 · ε₀ = 0`, and the remainder is `1 · 1 · ε₁`: the form `25 + ε₁`. `quad_enclosure` composes the soundness theorems for this expression: every rational of `[4, 6]` has its value in `[24, 26]`.

**Affine forms are not always tighter (a negative result).** The claim "the affine evaluation is never wider than the interval evaluation" is refuted by the last three rows. The remainder symbol is symmetric about `0` and forgets the sign of the product of the noise parts: for `x ∈ [0, 2]` the square is `1 + 2ε₀ + ε₁`, where `ε₁` stands for `ε₀²`, which is never negative. An implementation that wants the better of the two can keep both enclosures and intersect them; that is not defined here.

## Resource costs

Static counts, not timings (`cost.json`, committed and compared with the generator by `check.sh`):

- **Symbols.** Each product adds one noise symbol (`mul_length`); sums and differences add none (`add_length`, `sub_length`). The column Symbols above is computed from the model. An expression with `k` products of forms over `m` input symbols needs `m + k` symbols. This count is read off `mul_length` informally; it is not a theorem about expressions, since no expression evaluator is defined.
- **Operations.** Every operation visits each coefficient. For the emitted Rust with `N = 4` symbols, one call evaluates:

| Function | `i32` operations per call | Interval counterpart |
|---|---|---|
| `add`, `sub`, `neg`, `scale` | `N + 1 = 5` | 2 |
| `rad` | `N` magnitudes, `N` sums | |
| `to_interval` | `rad`, 1 sum, 1 difference | 0 |
| `mul` | `2N + 2 = 10` products, `3N + 1 = 13` sums, `2N = 8` magnitudes | 4 products, 6 comparisons |

The interval counterparts are counted from the definitions of `IntIval`, by hand. The static counts of the Rust functions are checked against a count of the operations in the emitted text; the per-call counts follow by the trip count and are not measured. Nothing is timed, and nothing is said about compiler optimisation.

With a fixed `N`, an expression with more products than free symbols does not fit. Merging symbols to make room (replacing several symbols by one whose coefficient is the sum of their magnitudes) is the usual answer; it is not defined here.

## Rounding

The scalars are exact, so no operation rounds and the theorems say nothing about finite precision. A realization in `f32`, or in fixed point with a rounded rescaling after each product, computes each coefficient with an error, and the form it returns encloses the exact result only if a bound on those errors is added to a noise symbol: a new symbol per operation, or one accumulated symbol, at the cost of the correlations of the rounding errors. Neither is defined or proven here (claim `rounding`). The emitted code avoids the question by using integers, on a domain where they do not wrap.

## Taylor models (a separate extension)

A Taylor model is a polynomial in the input variables plus an interval that contains the rest. An affine form is the degree-1 case with one restriction: each remainder is a symbol with a symmetric range. Taylor models add two things:

- **Higher-degree terms are kept.** With `x = 5 + t`, `x · (10 - x) = 25 - t²` is a degree-2 polynomial with no remainder at all.
- **The remainder is an interval that need not be symmetric.** Kept at degree 1, the same function is `25 + [-1, 0]`, since `-t² ∈ [-1, 0]`, with the range `[24, 25]`, the exact one; the affine form gives `[24, 26]`.

The price is the number of coefficients, which grows with the degree and the number of variables (`C(n + k, k)` for degree `k` in `n` variables), a product that multiplies polynomials and bounds the truncated terms, and a range bound of a polynomial, which is itself an enclosure problem.

Formalized here, as a minimum (`AffineForms/Taylor.lean`): a first-order model in one variable, `TM1`, with its sum and its range proven sound (`TM1.add_sound`, `TM1.range_sound`); the embedding of an affine form, with symbol 0 as the variable and the other symbols in the remainder (`TM1.ofForm_sound`); and the model `25 + [-1, 0]` of the example, written by hand and proven to represent the function (`quad_tm`, `quad_tm_range`, `quad_range`).

Not formalized: a product rule that derives the remainder, degree 2 and higher, several variables, and any measurement of cost against affine forms (claim `taylor_models`).

## Relation to composing error bounds in types

A type system that carries a rounding-error bound as a grade (as in Numerical Fuzz, a graded monad with sensitivity types) composes bounds: the grade of `g ∘ f` follows from the grades of `f` and `g`. A grade that is one number composes like an interval: it cannot express that two errors are the same quantity and cancel.

An affine form is a candidate for a grade that can. What this experiment contributes to that question:

- **A soundness statement of the right shape.** `mul_sound` and `num_agree` say what composition needs: results are related through a shared valuation, extended at each nonlinear step. A typing rule would have to thread the symbol context (which symbols exist, which is fresh), so the grade is a vector over a context, not a number.
- **A cost.** The grade grows by one symbol per nonlinear operation. A type of fixed size needs symbols merged, which gives up some correlations.
- **A caution.** Affine forms are not uniformly tighter than intervals (the refuted claim above), so replacing an interval grade by an affine one can make some bounds worse; the two can be combined.

Nothing here changes the IR or its types, and no decision about grades is made here.

## Emitted code

`lake exe generate rust` and `generate wesl` print a realization with `N = 4` symbols and `i32` coefficients: `add`, `sub`, `neg`, `scale`, `rad`, `to_interval` and `mul(fresh, x, y)`. The text is written in the generator (`Main.lean`), not printed from a target AST of evidentc, whose IR has `u32` words and no arrays inside structures; so the agreement with the model is tested, not proven.

- **Rust.** Tested against the model on the lines of `generate vectors`, and by a sampled test of the enclosure: at every valuation in `{-1, 0, 1}` of the used symbols, the product of the values is within `to_interval(mul(..))`. Six mutated copies (the remainder dropped, the sign of `sub`, the interval from the centre alone, `rad` without magnitudes, a cross term, the remainder at the next symbol) must each fail.
- **WESL.** Validated by naga as WGSL. Its values are not tested: nothing runs it, and no GPU run was made.
- **Range.** The `i32` operations wrap. `generate vectors` checks that every integer of its lines fits an `i32` (inputs of magnitude at most 4096); no bound on the results is proven, and outside the range the result is not an enclosure.

## Claims

The manifest (`lake exe generate manifest`) lists each claim with its status and evidence; the tested ones are verified against what `check.sh` observed (`tested-claims.txt`).

| Claim | Status | Evidence |
|---|---|---|
| `linear_operations_exact` | proven | `add_sound`, `sub_sound`, `neg_sound`, `smul_sound`, `const_sound`, `sym_sound` |
| `multiplication_sound` | proven | `mul_sound`, `num_agree` |
| `interval_of_form` | proven | `toInterval_sound`, `toInterval_attained`, `mul_enclosure` |
| `interval_baseline_sound` | proven | `IntIval.add_sound`, `IntIval.neg_sound`, `IntIval.sub_sound`, `IntIval.mul_sound` |
| `cancellation` | proven | `sub_self_zero`, `IntIval.sub_self_width`, `cancel_affine`, `cancel_interval` |
| `nonlinear_example` | proven (one instance) | `quad_form`, `quad_affine`, `quad_interval`, `quad_enclosure`, `quad_range`, `quad_range_attained` |
| `affine_never_wider` | refuted | `indep_affine`, `indep_interval`, `square_form`, `square_affine`, `cube_affine`, `cube_interval` |
| `symbol_growth` | proven | `mul_length`, `add_length`, `sub_length`, `cube_symbols` |
| `negative_controls` | proven | `mulNoRem_not_sound`, `stale_symbol_not_sound`, `centre_only_not_sound` |
| `taylor_first_order` | proven | `TM1.add_sound`, `TM1.range_sound`, `TM1.ofForm_sound`, `quad_tm`, `quad_tm_range` |
| `rust_output_parses`, `wesl_output_validates` | tested | rustc and naga in `check.sh` |
| `cpu_matches_vectors`, `cpu_enclosure_sampled`, `cpu_mutants` | tested | `vectors_cpu.rs` in `check.sh` |
| `cost_static` | tested | operation count of the emitted Rust text in `check.sh` |
| `rust_semantics_faithful` | assumed | the documentation of the `i32` wrapping methods |
| `range_i32`, `wesl_values`, `rounding`, `expression_evaluator`, `taylor_models` | unknown | none |

`check.sh` prints the axioms of the theorems: `propext`, `Classical.choice` and `Quot.sound` only. The instances and the negative controls are decided by the kernel (`decide`), not by `native_decide`.

**Negative controls of the model.** Without the remainder, `ε₀ · ε₀` gets the interval `[0, 0]`, which misses the value `1` (`mulNoRem_not_sound`). With the remainder at a symbol that is not fresh, `x · x - x` is the zero form for `x = ε₀`, which misses the value `2` at `ε₀ = -1` (`stale_symbol_not_sound`): the freshness hypothesis of `mul_sound` is needed. The interval `[c0, c0]` misses the values of the form (`centre_only_not_sound`).

## Not proven

- **Rounding.** No finite-precision realization is defined; the theorems are about exact integers (claim `rounding`).
- **Whole expressions.** There is no evaluator that allocates fresh symbols with a counter, and no theorem that the result of an arbitrary expression encloses its exact value. `mul_sound` and `num_agree` are the steps; `quad_enclosure` composes them for one expression by hand (claim `expression_evaluator`).
- **Tightness.** No general statement compares the widths of affine and interval evaluations; the table is five instances, and the converse of the hoped-for inequality holds in three of them. The exact ranges of the last three rows are not stated in Lean.
- **Other operations.** Division, square root, the square as its own operation (with the remainder `[0, r²]` recentred), and the merging of symbols.
- **The emitted code.** Its agreement with the model (tested on vectors, for Rust only), the values of the WESL, the absence of wrapping for given inputs (claim `range_i32`), and the per-call operation counts (derived, not measured).
- **Taylor models** beyond the first-order sum, range and embedding (claim `taylor_models`).
- **Behaviour outside the stated preconditions.** The Rust test does not tell apart variants that agree when the new symbol is fresh (for example a remainder that overwrites the coefficient where the emitted code adds to it), nor wrapping from saturating addition, because the vectors stay within the preconditions and the `i32` range. An index `fresh >= 4` is a precondition of the emitted `mul`, not a checked error.
- **Timings and memory.** Not measured.

## Searched before writing

Mathlib was not searched: the package depends on Lean core and evidentc only, so a mathlib definition of intervals or rationals could not be used here, and a replacement by mathlib's definitions is left open. Lean core v4.19.0 for a rational type with order lemmas (none; `Std.Internal.Rat` is internal and has no lemmas), for interval or affine arithmetic (none), and for a ring-normalizing tactic (none in core; the polynomial identities are closed with distributivity and `ac_rfl`). The repository for `interval`, `affine`, `noise` and `enclosure` in `Evidentc/`, `std/` and the experiments: `experiments/runtime-interval` (binary32 intervals with outward rounding, not usable without mathlib) and `experiments/fixed-point` (the convention of multiplying denominators out, followed here; its rounding lemmas are not needed because nothing here rounds).

## Running

```
bash experiments/affine-forms/check.sh
```

`check.sh` builds evident-std, evidentc and this package (Lean core only, every Lean process under a bound of 3 GiB of resident memory, `scripts/lean-mem.py`), prints the axioms, generates `out/` (Rust, WESL, vectors, manifest, cost), checks the emitted files with rustc and naga, runs `vectors_cpu.rs` and the mutants, counts the operations of the emitted Rust against `cost.json`, and verifies the tested claims. It needs the rustc pinned in CI (`RUSTUP_TOOLCHAIN=1.97.1`) and naga-cli 30.0.2.
