# ntt-convolution

Exact convolution through a number-theoretic transform: the direct transform over the residues modulo `m` with a principal root of unity, its inverse, the convolution theorem, and the conditions under which the result is the convolution of integers and not only its residue. The 8-point transform, inverse transform and cyclic convolution modulo `65521` are written as programs of the evidentc IR over `u32` words, proven to return the model's values for every input in range, and emitted as Rust and WESL. The arithmetic of residues is that of `experiments/modular-arithmetic`; the proofs use Lean core, evidentc and that experiment only.

Everything computed is an integer: no floating point occurs, so there is no rounding error to bound. What takes its place is a range condition, stated below.

Nothing here is a cryptographic primitive, and no cryptographic property is claimed: the functions are not constant time, and side channels are not considered.

## Design

**Model.** Sequences are functions on the natural numbers, read on the indices below the length `n`; residues modulo `m` are natural numbers reduced with `%`, the numbers of the residues `Fin m` of `experiments/modular-arithmetic` (`ntt_val`). The definitions are home-made (see "Searched before writing"):

| Definition | Meaning |
|---|---|
| `ntt m n w x k` | `Σ_{j<n} w^(j*k) * x j`, modulo `m`: the direct (quadratic) transform |
| `intt m n winv ninv X k` | `ninv * ntt m n winv X k`, modulo `m` |
| `cconv n a b k` | the cyclic convolution over the integers: `Σ a i * b j` over `i, j < n` with `(i + j) % n = k` |
| `lconv n a b k` | the linear convolution: `Σ a i * b j` over `i, j < n` with `i + j = k` |

**Admissible parameters.** `Admissible m n w ninv` holds when, modulo `m`: `w^n = 1`; `Σ_{i<n} w^(i*e) = 0` for every `0 < e < n` (`w` is a principal `n`-th root of unity); and `n * ninv = 1`. The modulus need not be prime, and no field is assumed: these three conditions are what the proofs use, they are decidable, and for an instance they are checked by evaluation. They imply that `w` has order exactly `n` (`Admissible.order`). `w^n = 1` with `w ≠ 1` is not enough when the residues are not a field: see the control with the modulus `15`. That a principal root exists for a given modulus and length is not proven; the root is a parameter.

**Inverse and convolution.** For admissible parameters of every length and modulus, with `winv = w^(n-1)` modulo `m`: the inverse transform of the transform of `x` is `x k mod m` on every index `k < n` (`intt_ntt`); the transform of the cyclic convolution is the pointwise product of the transforms (`ntt_cconv`, the convolution theorem, which needs `w^n = 1` only); so the inverse transform of the pointwise product is the cyclic convolution modulo `m` (`intt_mul_ntt`).

**From residues to integers.** The transform returns the residue of each coefficient. It is the coefficient itself when the coefficient is below `m`: for sequences bounded by `A` and `B`, every coefficient of the cyclic convolution is at most `n * (A * B)` (`cconv_le`), so `n * (A * B) < m` suffices (`conv_exact`, under the hypotheses of `intt_mul_ntt`). The inputs are natural numbers; signed coefficients and reconstruction from several moduli are not covered.

**Cyclic and linear.** The cyclic convolution wraps the products with `i + j ≥ n` around. It equals the linear convolution when all of those products are zero (`cconv_eq_lconv`), in particular for sequences that are zero from the indices `la` and `lb` on with `la + lb ≤ n + 1` (`cconv_eq_lconv_of_padded`): two sequences of four terms padded to eight, or five and four.

**Programs.** For the length 8 and a modulus `m ≤ 2^16`, three straight-line programs:

| Program | Arguments | Result |
|---|---|---|
| `ntt8` | eight residues | their transform |
| `intt8` | eight residues | their inverse transform |
| `conv8` | two sequences of eight residues | their cyclic convolution modulo `m`: both transforms, eight pointwise products, the inverse transform |

Each output word is one row of a matrix of constants times the inputs: the sum of the eight products `(x_j * c_j) % m`, then `% m`. The constants are `w^(j*k) % m`, and `ninv * winv^(j*k) % m` for the inverse, computed by the generator. The product is the one-product multiplication of `experiments/modular-arithmetic` (`mulSmallE`, proven by `ModularArithmetic.mulSmallW_toNat` for `m ≤ 2^16`): a product of two numbers below `2^16` does not wrap in a `u32`, and neither does a sum of eight numbers below `m` (`dotW_toNat`). So no 64-bit intermediate is needed, which the IR and WGSL do not have. This is the direct transform: no butterfly network is generated, and the products by the constant `1` are not removed.

**Instance, and why this modulus.** `m = 65521`, `w = 7669`, `winv = 57490`, `ninv = 57331` (`instance_accepts`, decided by the kernel). `65521` is the modulus `M1` of `experiments/modular-arithmetic` (`modulus_eq`). It has no divisor from `2` to `255` and is below `256^2` (`modulus_no_small_divisor`), so it is prime, though no theorem uses that; `65520 = 2^4 * 4095`, so 8 divides `65520`. (It is also the largest prime below `2^16`; that is a remark, not proven here.) The powers of `7669` from the first to the eighth are `7669, 41224, 8031, 65520, 57852, 24297, 57490, 1` (`root_order`). The usual transform prime `998244353` was not taken: it is above `2^16`, where the one-product multiplication is wrong (control `one_product_wrong_998244353`), and the proven alternative of `experiments/modular-arithmetic`, double-and-add, is a loop of 32 iterations for each of the 200 products of `conv8`. The price of the small modulus is the small range of exact integer results: `8 * (A * B) < 65521`, for instance all sixteen arguments at most `90`.

**Rejecting parameters.** `Accepts m w winv ninv` is the decidable condition of the theorems about the programs: admissible for the length 8, `winv = w^7` modulo `m`, and `0 < m ≤ 2^16`. `kernels?` returns the three programs exactly for accepted parameters (`kernels?_eq_some_iff`), and the generator prints what `kernels?` returns for the instance (`kernels_instance`). The arguments of the emitted functions are not checked: a word that is not below the modulus is not rejected, and the result is then some other word (control `word_out_of_range`).

The first result of the emitted `ntt8`, and the pointwise products of `conv8`:

```rust
(x0.wrapping_mul(1u32) % 65521u32).wrapping_add(x1.wrapping_mul(1u32) % 65521u32) /* ... x7 */ % 65521u32
```

```rust
let fc0 = fa0.wrapping_mul(fb0) % 65521u32;
```

## Theorems

In `NttConvolution/`; `lake env lean Axioms.lean` lists 49 names, 47 of this package and 2 of `ModularArithmetic` that the proofs rely on. Each depends on axioms among `propext`, `Classical.choice` and `Quot.sound` only, which check.sh checks (`scripts/check-axioms.py`).

| Theorem | Statement |
|---|---|
| `Admissible.order` | for admissible parameters: `w^n % m = 1`, and `w^e % m ≠ 1` for `0 < e < n` |
| `Admissible.ortho_ne`, `Admissible.ortho_eq` | `Σ_{i<n} w^(i*e) % m` is `0` when `e % n ≠ 0`, and `n % m` when `e % n = 0` |
| `intt_ntt` | admissible, `winv % m = w^(n-1) % m`, `k < n`: `intt m n winv ninv (ntt m n w x) k = x k % m` |
| `ntt_cconv` | `w^n % m = 1`, `0 < n`: `ntt m n w (cconv n a b) k = ntt m n w a k * ntt m n w b k % m` |
| `intt_mul_ntt` | admissible, `winv % m = w^(n-1) % m`, `k < n`: `intt m n winv ninv (fun i => ntt m n w a i * ntt m n w b i % m) k = cconv n a b k % m` |
| `cconv_eq` | `k < n`: `cconv n a b k = Σ_{i<n} a i * b ((k + n - i) % n)` |
| `cconv_le`, `conv_exact` | `a i ≤ A`, `b j ≤ B` below `n`, `k < n`: `cconv n a b k ≤ n * (A * B)`; with `n * (A * B) < m`, admissible parameters and `winv % m = w^(n-1) % m`, the left side of `intt_mul_ntt` is `cconv n a b k` |
| `cconv_eq_lconv`, `cconv_eq_lconv_of_padded` | `cconv n a b k = lconv n a b k` when `a i * b j = 0` for all `i, j < n` with `n ≤ i + j`; in particular when `a` is zero from `la`, `b` from `lb`, and `la + lb ≤ n + 1` |
| `fwdProg_ntt`, `invProg_intt` | `0 < m ≤ 2^16`, eight words below `m`: `ntt8` returns the words of `ntt m 8 w`, and `intt8` those of `intt m 8 winv ninv`, of their numbers |
| `inv_fwd` | accepted parameters, eight words below `m`: `intt8` on the result of `ntt8` returns the eight words |
| `convProg_cconv`, `convProg_exact` | accepted parameters, sixteen words below `m`: `conv8` returns the words of `cconv 8 a b k % m`; with bounds `A`, `B` and `8 * (A * B) < m`, the words of `cconv 8 a b k` |
| `kernels?_eq_some_iff`, `kernels_instance` | `kernels? m w winv ninv = some fns ↔ Accepts m w winv ninv ∧ fns = kernelFns m w winv ninv`; the instance is accepted |
| `instance_accepts`, `root_order`, `modulus_no_small_divisor` | the instance is accepted; the eight powers of `7669`; `65521` has no divisor from `2` to `255` and is below `256^2` (so it is prime; no theorem uses that) |
| `programs_checked`, `rust_eval`, `wgsl_eval`, `wgsl_noConstArith` | the three emitted programs pass `Ir.ArrayProgram.checked`; the Rust and the WGSL AST of a checked program return what the program returns on every argument list |

## Negative controls

Decided by the kernel on concrete inputs (`NttConvolution.Controls`, `decide +kernel`); every control states the values it evaluates to:

| Hypothesis dropped | What happens |
|---|---|
| a principal root: `w = 41224 = 7669^2`, of order 4 | `41224^8 = 1` modulo `65521`, but `Σ_{i<8} 41224^(4i) = 8`; not admissible; the inverse transform of the transform of `(0, 1, 0, 0, 0, 0, 0, 0)` is `(0, 1, 0, 0, 0, 1, 0, 0)` (`root_of_order_four`) |
| a principal root, composite modulus: `m = 15`, `n = 2`, `w = 4`, `ninv = 8` | `4^2 = 1` and `2 * 8 = 1` modulo `15`, but `1 + 4 = 5`; not admissible; the inverse transform of the transform of `(0, 1)` is `(10, 1)` (`composite_modulus`) |
| accepted parameters | `kernels?` returns no program for the root `41224`, for the inverse of the root `57491`, and for the inverse of the length `57332`. For the modulus `998244353` with `w = 372528824`, `winv = 509520358`, `ninv = 873463809`, the parameters are admissible for the length 8 and `winv = w^7`, so only `m ≤ 2^16` fails, and `kernels?` returns no program (`rejected`) |
| the bound `8 * (A * B) < m` | all sixteen arguments `90`: every coefficient is `64800 < 65521` and `conv8` returns it; all `91`: every coefficient is `66248`, and `conv8` returns `727 = 66248 - 65521` (`bound_sharp`): `90` is the largest constant argument within the bound |
| enough padding | five ones and three zeros in both sequences (`5 + 5 > 9`): the cyclic convolution is `(2, 2, 3, 4, 5, 4, 3, 2)`, the linear one `(1, 2, 3, 4, 5, 4, 3, 2)`; five ones and four ones: both `(1, 2, 3, 4, 4, 3, 2, 1)` (`padding_insufficient`) |
| arguments below the modulus | `ntt8` on `(0, 2^32 - 1, 0, ..., 0)` returns `(224, 58077, 24522, 57715, 226, 7894, 41449, 8256)`; the transform of the residue `224` in that position is `(224, 14310, 61236, 29877, 65297, 51211, 4285, 35644)` (`word_out_of_range`) |
| a modulus up to `2^16` for the one-product multiplication | `(a * b) % 998244353` with the `u32` product returns `0` for `a = b = 998244352`; the product of the residues is `1` (`one_product_wrong_998244353`) |

Each control is a single input: it shows that a hypothesis is used, not how often it matters.

check.sh adds ten mutants of the emitted Rust, each a change inside one function, and requires that the vectors of that function fail and those of every other function pass: `ntt8` (a constant of the matrix; the modulus of a product; the final reduction of the last result dropped), `intt8` (a constant of the matrix; the final reduction of the last result dropped) and `conv8` (a constant of the transform of `a`; a constant of the transform of `b`; the modulus of a pointwise product; a constant of the inverse transform; a pointwise product replaced by a sum). The vectors detect all ten; no mutant is left to a theorem or an argument.

The vectors are also compared with an oracle that shares nothing with the generator (`check_vectors.py`, Python integers): the transforms with `pow`, and the convolution as the plain double loop over `a[i] * b[j]`, cyclic and, for padded sequences, linear. Two copies of the vectors with one result changed must make the oracle fail and report exactly the changed line.

## Cost

Counted, not timed. `cost.json` is the static count of `u32` operations in the emitted functions (`Evidentc.Cost`), checked against the generator by check.sh:

| Function | Operations per call |
|---|---|
| `ntt8`, `intt8` | 64 products, 72 `%`, 56 sums |
| `conv8` | 200 products, 224 `%`, 168 sums |

A cyclic convolution of eight residues computed directly needs 64 products. So at this length, and without butterflies, going through the transform does not reduce the number of operations: what this experiment establishes is the exactness of the route, not a saving. No timing was made on a CPU or a GPU, and no comparison with a floating-point transform (claim `speed_unmeasured`).

## Claims

The manifest (`lake exe generate manifest`) lists each claim with its status and evidence; the tested ones are verified against what check.sh observed (`tested-claims.txt`).

| Claim | Status |
|---|---|
| `admissible_parameters`, `inverse_exact`, `convolution_theorem` | proven |
| `integer_convolution_exact`, `padding_gives_linear_convolution` | proven |
| `kernels_exact`, `instance_parameters`, `negative_controls` | proven |
| `rust_lowering_exact`, `wgsl_lowering_exact` | proven |
| `definitions_home_made`, `rust_semantics_faithful`, `wgsl_semantics_faithful`, `printers_faithful_rust`, `printers_faithful_wesl` | assumed |
| `rust_output_parses`, `wesl_output_validates`, `oracle_matches_vectors`, `cpu_matches_vectors`, `cpu_mutants` | tested (check.sh) |
| `fast_transform_unproven`, `reconstruction_beyond_one_modulus`, `speed_unmeasured`, `gpu_values_unknown`, `not_covered` | unknown |

## Assumptions on the platform

The proofs end at the Rust and WGSL ASTs of evidentc. That rustc and WGSL implement the emitted subset as those ASTs do (`u32` wrapping sums and products, `%` by a non-zero literal, `let`, and an array of eight `u32` results), and that the printers print the ASTs, are assumptions (claims `rust_semantics_faithful`, `wgsl_semantics_faithful`, `printers_faithful_rust`, `printers_faithful_wesl`). The compiled Rust is tested against the vectors of the IR's semantics; the WGSL is validated by naga and not run.

## Not proven

- A fast transform: no butterfly (radix-2) network is defined, proven equal to the direct transform, or emitted (`fast_transform_unproven`).
- Integer results of `65521` or more: reconstruction from several transform moduli by the Chinese remainder theorem, and signed (symmetric) coefficients (`reconstruction_beyond_one_modulus`). `experiments/modular-arithmetic` proves the reconstruction for two coprime moduli, but its second modulus `65519` has no root of unity of order 8, and no second transform modulus is instantiated here.
- That the home-made definitions are the transform and the convolutions of the literature, against an existing formal definition (`definitions_home_made`). `cconv_eq` gives the usual form of the cyclic convolution, and the Python oracle is written independently.
- That a principal root exists for a given modulus and length; the root, its inverse and the inverse of the length are parameters, checked by evaluation.
- Generated code for lengths other than 8. The theorems of the model hold for every length; the programs and their proofs are for 8.
- A modulus above `2^16`, such as `998244353`.
- The negacyclic convolution (modulo `X^n + 1`), and correlation.
- Arguments that are not below the modulus: they are not rejected, and the result is not specified (`word_out_of_range` shows one).
- Any speed: no timing on a CPU or a GPU, no comparison with a floating-point FFT, and no GPU run of the emitted WGSL.
- The assumptions above on rustc, WGSL and the printers.
- Any cryptographic property. The functions are not constant time.

## Searched before writing

In this repository (all experiments, their `Controls` files, and evidentc): no transform over residues, no root of unity and no convolution. `experiments/modular-arithmetic` has the residues (`Residue m`, `reduce`), the one-product multiplication for `m ≤ 2^16` (`mulSmallE`, `mulSmallW`, `mulSmallW_toNat`), `mod_of_ge_of_lt`, and the instance modulus `65521`; all are used here, and no residue arithmetic is redefined. Its double-and-add product and its Chinese remainder reconstruction are not used (see "Not proven"). `experiments/dct-lifting` has the real cosine transform and integer lifting, emitted as `Ir.ArrayProgram`s of eight words, which is how the kernels here are emitted; its transform shares no definition with this one. `Evidentc/Ir/U64.lean` (a `u64` as two `u32` words) is not used, since no program here forms a wide product.

Lean core v4.19.0: `Nat.mul_mod`, `Nat.add_mod`, `Nat.mod_mul_mod`, `Nat.mul_mod_mod`, `Nat.pow_add`, `Nat.pow_mul`, `Nat.decidableBallLT` and the `BitVec.toNat_*` lemmas, used. Core has no sum over a range with lemmas for exchanging two sums, and no `Nat.pow_mod`, so `sum` (with `sum_comm`, `sum_ite_eq`, `mul_sum`, `sum_mul`, named after mathlib's `Finset` lemmas) and `pow_mod` are written here. mathlib (v4.19.0) has `Finset.sum`, `Nat.pow_mod`, `pow_eq_pow_mod` (the statement of `pow_mod_period` in a monoid), `IsPrimitiveRoot`, `ZMod n`, and the discrete Fourier transform `ZMod.dft` of functions on `ZMod N` with values in a complex vector space (`Mathlib/Analysis/Fourier/ZMod.lean`); no transform with values in `ZMod p` and no convolution theorem for it was found there. This package does not depend on mathlib, and its statements are the ones that such definitions would replace.

## Running

```
bash experiments/ntt-convolution/check.sh
```
