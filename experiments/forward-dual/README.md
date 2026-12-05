# forward-dual

Forward-mode differentiation with dual numbers: a numeric realization that carries a
derivative as well as a value. The experiment defines dual-number semantics for a small
expression language, proves that the tangent it computes is the derivative, generates Rust and
WESL functions for two examples, and keeps three things apart that are easy to merge:

1. the **mathematical derivative**, which the dual evaluation computes in exact arithmetic
   (proven, over the real numbers, against mathlib's `HasDerivAt`);
2. the **numerical error** of the same computation in binary32, where the value and the tangent
   each round on their own (no bound proven; exactness refuted by concrete inputs);
3. the **nondifferentiable cases**, where there is no derivative to compute: a kink (the
   absolute value at 0) and a zero denominator.

## The model

`ForwardDual/Defs.lean` (Lean core and the shared evidentc library, no mathlib):

- `Expr`: expressions in one variable with natural-number constants, `+`, `-`, `*` and `/`.
- `Arith α`: the five operations on a carrier `α`, with no laws. `Expr.eval A x e` is the value
  of `e` at `x`. The same expression is evaluated over a field (in the proofs), over binary32
  values behind an interface (`Arith.ofOps`), and over expressions of evidentc's IR
  (`Arith.fexpr`, which builds an expression instead of computing a number).
- `Dual α`: a value and a tangent. `Arith.dual A` is the arithmetic of dual numbers over `A`:

  | operation | value | tangent |
  | --- | --- | --- |
  | constant `n` | `n` | `0` |
  | `a + b`, `a - b` | `a.val ± b.val` | `a.tan ± b.tan` |
  | `a * b` | `a.val * b.val` | `a.tan * b.val + a.val * b.tan` |
  | `a / b` | `a.val / b.val` | `(a.tan * b.val - a.val * b.tan) / (b.val * b.val)` |

  The dual evaluation of `e` at the point `x` with tangent seed `dx` is
  `e.eval A.dual ⟨x, dx⟩`.
- `Expr.D`: the symbolic derivative, by recursion on the expression. It does not mention dual
  numbers, so that "the tangent equals `D e`" is a statement about two definitions.
- `valueProgram e` and `tangentProgram e`: the `f32` programs of the IR (`Ir.F32Program`) whose
  results are the two components of the dual evaluation over `Arith.fexpr` at the dual number
  of the parameters `x` and `dx`. Nothing is simplified: `0. * x` and `+ 0.` are emitted where
  the rules produce them, so that the emitted code is the dual-number computation, operation by
  operation.

The proofs that need real analysis are in `ForwardDual/Proof/` and use mathlib (v4.19.0). The
generator imports the definitions only and compiles no mathlib code.

Searched before defining: this repository's `Evidentc/` and `experiments/` for dual numbers,
derivatives and tangents (none; `Ir.FExpr`, its semantics, checks and lowerings are reused as
they are), and mathlib for dual numbers (`DualNumber`, `Mathlib/Algebra/DualNumber.lean`: an
algebra over a commutative ring, without division, which cannot be instantiated at binary32 or
at IR expressions, where no ring laws hold) and for the derivative (`HasDerivAt`, `deriv`,
`HasDerivAt.add`, `.sub`, `.mul`, `.div`, `hasDerivAt_abs_pos`, `hasDerivAt_abs_neg`,
`not_differentiableAt_abs_zero`, `differentiableAt_inv_iff`: all used).

## The generated code

Two examples: `poly` is `x * x * x - 2 * x + 1`, and `ratio` is `x / (x * x - 1)`, with poles
at `1` and `-1`. `lake exe generate rust` prints, from the Rust ASTs of evidentc's lowering:

```rust
pub fn poly_value(x: f32) -> f32 {
    ((((x) * (x)) * (x)) - ((2.) * (x))) + (1.)
}

pub fn poly_tangent(x: f32, dx: f32) -> f32 {
    ((((((dx) * (x)) + ((x) * (dx))) * (x)) + (((x) * (x)) * (dx))) - (((0.) * (x)) + ((2.) * (dx)))) + (0.)
}

pub fn ratio_value(x: f32) -> f32 {
    (x) / (((x) * (x)) - (1.))
}

pub fn ratio_tangent(x: f32, dx: f32) -> f32 {
    (((dx) * (((x) * (x)) - (1.))) - ((x) * ((((dx) * (x)) + ((x) * (dx))) - (0.)))) / ((((x) * (x)) - (1.)) * (((x) * (x)) - (1.)))
}
```

`lake exe generate wesl` prints the same four functions in WGSL syntax. The pair
`(NAME_value(x), NAME_tangent(x, dx))` is the dual number of the result; with `dx = 1` the
tangent is the derivative. The tangent function recomputes the subexpressions of the value: the
IR function returns one `f32`, and sharing between the two is not attempted.

## Claims

The manifest (`lake exe generate manifest`) lists the claims below, and its member
`guarantees` records the value and the derivative separately: for each, the claim proven in
exact arithmetic, the binary32 claim that is refuted, and the binary32 error bound that is
unknown.

### Mathematical derivative (exact arithmetic)

| claim | status | evidence |
| --- | --- | --- |
| Value: in every arithmetic, the value component of the dual evaluation at `(x, dx)` is the plain evaluation at `x` | proven | `ForwardDual.Expr.eval_dual_val`, `ForwardDual.dual_val_eq` |
| Forward mode: in every field, the dual evaluation of `e` at `(x, t)` is `(e(x), t · (D e)(x))` | proven | `ForwardDual.eval_dual_field` |
| `D e` is the analytic derivative: over ℝ, where every denominator of `e` is nonzero at `x` (`Expr.DefinedAt`), `HasDerivAt (fun y => e(y)) ((D e)(x)) x` | proven | `ForwardDual.hasDerivAt_eval` |
| Hence the tangent of the dual evaluation at `(x, 1)` is the derivative, and at `(x, dx)` it is `dx * deriv (fun y => e(y)) x` | proven | `ForwardDual.dual_tan_hasDerivAt`, `ForwardDual.dual_tan_eq_deriv` |

The hypothesis `Expr.DefinedAt` is satisfiable: `poly` meets it at every real `x`
(`ForwardDual.poly_definedAt`) and `ratio` exactly at `x ≠ 1`, `x ≠ -1`
(`ForwardDual.ratio_definedAt_iff`). `eval_dual_field` has no hypothesis: it is an identity
between two recursions and also holds at a pole, where neither side is a derivative.

### Nondifferentiable cases

| claim | status | evidence |
| --- | --- | --- |
| Kink: a dual rule for `\|·\|` (tangent `sign(a) · a'`, any number `s` in place of the sign at 0) returns the derivative at every `x ≠ 0` | proven | `ForwardDual.absRule_hasDerivAt` |
| Kink: at 0, for every `s`, the tangent the rule returns is not a derivative of `\|·\|` (none exists) | proven | `ForwardDual.absRule_zero_not_derivative`, from mathlib's `not_differentiableAt_abs_zero` |
| Pole: `1 / x` does not meet the side condition at 0, is not differentiable there (with mathlib's `a / 0 = 0`), and the dual evaluation over ℝ still returns the dual number `(0, 0)` | proven | `ForwardDual.recip_not_definedAt_zero`, `ForwardDual.recip_not_differentiableAt_zero`, `ForwardDual.recip_dual_zero` |
| Pole in binary32: `ratio_value(1)` is `+∞` and `ratio_tangent(1, 1)` is `-∞` in the binary32 model | proven | `ForwardDual.ratio_pole_binary32` |

The absolute value is not part of `Expr`; the subset contains only operations that are
differentiable wherever they are defined, and the kink is treated as a separate rule to show
what a dual rule returns where no derivative exists.

### The generated code is the dual evaluation in binary32

| claim | status | evidence |
| --- | --- | --- |
| For every `e`, `valueProgram e` returns on `x` the plain evaluation of `e`, and `tangentProgram e` on `(x, dx)` the tangent of the dual evaluation at `(x, dx)`, over every binary32 interface (`Binary32Ops`) | proven | `ForwardDual.valueProgram_evalWith`, `ForwardDual.tangentProgram_evalWith` |
| The four programs pass `Ir.F32Program.checked` | proven | `ForwardDual.programs_checked` |
| The Rust and WGSL ASTs of a checked program return what the program returns | proven | `ForwardDual.rust_evalF32`, `ForwardDual.wgsl_evalF32`, from `Evidentc.Ir.F32Program.toRust?_eval` and `toWgsl?_eval` |
| Composed: the Rust and WGSL ASTs of the four emitted functions return, over every binary32 interface and on every argument, the plain evaluation at `x` (value functions) and the tangent of the dual evaluation at `(x, dx)` (tangent functions) | proven | `ForwardDual.programs_emitted`, with `ForwardDual.programs_emitted_members` |
| rustc evaluates the emitted `f32` operations as binary32 with round to nearest, ties to even, as written | assumed | Rust reference |
| The printers print the ASTs faithfully | assumed | none (rustc and naga accept the files; the compiled Rust is tested) |
| The values the WGSL functions compute on a WGSL implementation, GPU or driver | not proven, not tested | no assumption is made that an implementation's `f32` operations behave as a `Binary32Ops` instance (WGSL fixes no rounding mode, allows reassociation and gives `x / y` 2.5 ULP), and no GPU run was made |

### Numerical error in binary32: value and tangent separately

| claim | status | evidence |
| --- | --- | --- |
| Value: `poly_value` returns the exact value or the binary32 value nearest to it | refuted | `ForwardDual.poly_value_rounded_at_259`: at `x = 259` the exact value is 17373462 and the result `0x4B848C8C` is neither; at the same point `poly_tangent(259, 1)` is the exact derivative 201241 |
| Derivative: `ratio_tangent` returns the exact derivative or the binary32 value nearest to it | refuted | `ForwardDual.ratio_tangent_rounded_at_66`: at `x = 66` the exact derivative is -4357/18966025 and the result `0xB970E2C3` is neither; at the same point `ratio_value(66)` is the binary32 value nearest to 66/4355 |
| A bound on the error of the value component | not proven | none |
| A bound on the error of the tangent component | not proven | none |

The two refutations are decided by the kernel on `Evidentc.Binary32.rne` (`decide +kernel`),
with the exact value and derivative from the theorems over ℝ. They show that neither guarantee
follows from the other: at one input the tangent is exact and the value is not correctly
rounded, at another the value is correctly rounded and the tangent is not.

### Tests

| claim | status | evidence |
| --- | --- | --- |
| The emitted Rust compiles without warnings | tested | `check.sh`: rustc on `generate rust` |
| The emitted WESL validates as WGSL | tested | `check.sh`: naga on `generate wesl` |
| The compiled Rust returns the bits of the binary32 model on the input pairs of `generate vectors`, a NaN compared as a NaN (bit equality up to NaN, `scripts/f32_results.rs`; both of the 2 NaN results have other bits than the model's NaN) | tested | `vectors_cpu.rs`, rustc 1.97.1 on x86_64 Linux |
| Six mutated copies of the emitted Rust (a sign in the product rule, a dropped term of the product rule, the sign of the quotient rule, the denominator of the quotient rule not squared, a constant's tangent, a constant of the value) each fail the vectors | tested | `check.sh` |

The numbers of inputs and mismatches are in the manifest, which `check.sh` verifies against
what it observes (`tested-claims.txt`).

## Not proven

- **Any error bound in binary32**, for the value or for the tangent. The link between the
  emitted code and the derivative is: emitted code = dual evaluation in binary32 (proven),
  dual evaluation over ℝ = derivative (proven), and the distance between the two evaluations is
  not bounded. A bound would need a rounding-error analysis of each operation of the dual
  rules over ℝ (a model of binary32 over the real numbers), including the cancellation in
  `x * x - 1` near the poles.
- **Non-finite results near a pole.** `ratio_pole_binary32` is one input. That the emitted
  functions return a non-finite result at every input where the binary32 denominator is zero,
  or how large the error is close to a pole, is not shown.
- **Agreement of the compiled Rust with the model** beyond the tested vectors, and the bits of
  a NaN.
- **WGSL values.** The WGSL functions are validated by naga and never executed here, and
  nothing is assumed about the `f32` operations of a WGSL implementation; the manifest records
  this as the claim `wgsl_values` of status unknown.
- **The sign of zero in the tests.** The test vectors hardly distinguish `+0` from `-0`: a
  mutated `ratio_tangent` with `- (0.)` replaced by `+ (0.)` is expected to pass them, since
  the two differ only when the term before it is `-0` (expected from the arithmetic; the mutant
  was not run). The theorems are about every bit of
  the result; the tests of the compiled Rust are weaker than that at signed zeros.
- **Other nondifferentiable operations**: `min`, `max`, branches, and a kink composed with other
  operations. Only the absolute value at its own argument is treated.
- **Outside the subset**: several variables and gradients, powers, square roots and
  transcendental functions, higher derivatives, reverse mode, and sharing of common
  subexpressions between the value and the tangent.
- **Generality of the derivative theorem beyond ℝ**: `hasDerivAt_eval` is stated for the real
  numbers only. `eval_dual_field` holds in every field, where `D e` is the formal derivative.

## Cost

`cost.json` is the static cost of the emitted functions (`Evidentc.Cost`), not a benchmark.
Per call: `poly_value` 3 products, 1 sum, 1 difference; `poly_tangent` 7 products, 4 sums, 1
difference; `ratio_value` 1 product, 1 difference, 1 quotient; `ratio_tangent` 8 products, 1
sum, 5 differences, 1 quotient.

## Reproduce

```sh
bash experiments/forward-dual/check.sh
```

Needs Lean (the toolchain of `lean-toolchain`), the mathlib build cache (`lake exe cache get`,
run by the script), rustc 1.97.1 and naga-cli 30.0.2. Generated files go to `out/`, which is
not committed:

```sh
cd experiments/forward-dual
lake exe generate rust      # the four Rust functions
lake exe generate wesl      # the four WESL functions
lake exe generate vectors   # v x dx poly_value poly_tangent ratio_value ratio_tangent (bit patterns)
lake exe generate manifest  # guarantees, cost and claims
```
