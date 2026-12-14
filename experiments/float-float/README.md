# float-float

Float-float (double-binary32) arithmetic: a value is a pair `(hi, lo)` of binary32 values that denotes the exact sum `hi + lo`, so that about 48 significant bits are carried with `f32` operations only. This experiment defines addition and multiplication on the bit-level binary32 model of the shared library (`Evidentc.Binary32`, round-to-nearest-even with gradual underflow), proves that each returns a normalized pair within a stated relative error of the exact result, shows on concrete inputs what breaks the invariant or the bound, generates Rust and WESL from the shared IR, and tests the generated code on the CPU and on a CPU Vulkan driver. It builds on `experiments/two-sum` (the error-free transformations) and `experiments/binary32-real` (bit patterns read over ℝ).

## Design

**Value and invariant.** `FloatFloat.value h l` is `hi + lo` in units of `2^-149`. A pair is normalized (`FloatFloat.Normalized`) when both parts are finite, `fl(hi + lo)` is finite and `fl(hi + lo) = hi` (the same signed value; zero signs are not compared). Then `|lo| ≤ u · |hi|` with `u = 2^-24` (`FloatFloat.normalized_lo`), and `hi` is the binary32 value nearest to the pair. The invariant is stated with `Binary32.add` so that the kernel can decide it on concrete pairs.

**Addition** (`FloatFloat.add`; Joldes, Muller and Popescu 2017, Algorithm 6, "accurate" double-word addition): `(sh, sl) = TwoSum(xh, yh)`, `(th, tl) = TwoSum(xl, yl)`, `c = sl + th`, `(vh, vl) = TwoSum(sh, c)`, `w = tl + vl`, `(zh, zl) = TwoSum(vh, w)`. 26 operations (10 `+`, 16 `−`). The published algorithm uses FastTwoSum for the two renormalizations; here they use TwoSum, which needs no ordering of the operands, so the proof does not have to establish `|c| ≤ |sh|` near cancellation, at a cost of 6 more operations. The sloppy addition, which adds the low parts with one rounding, is cheaper and has no relative bound under cancellation; it is defined only as a negative control (`addSloppy`).

**Multiplication** (`FloatFloat.mulWith`; Algorithm 10 of the same paper with TwoSum in place of FastTwoSum): `ch = fl(xh · yh)` and its exact error `cl1` from TwoProd, `cl2 = fl(fl(xh · yl) + fl(xl · yh))`, `cl3 = cl1 + cl2`, `(zh, zl) = TwoSum(ch, cl3)`; `xl · yl` is dropped. `mulWith` takes the TwoProd error term as a parameter:

- `mulFma`: TwoProd with the fused multiply-add `TwoSum.fma` of `experiments/two-sum` (2 operations for TwoProd). Proven, but model only: the shared IR has no fused multiply-add, so no code is generated for it. `vectors_cpu.rs` writes it with `f32::mul_add` and tests it against the model.
- `mulDekker`: TwoProd without fma, Dekker 1971 with Veltkamp's splitting by `4097 = 2^12 + 1` (17 operations). This is what the generated `ff_mul_hi`, `ff_mul_lo` compute (27 operations each). Its bound is proven under the premise that Dekker's error term is exact (`mulDekker_error_of_exact`), and without that premise when also `|xh|, |yh| ≤ 2^115` (`mulDekker_error`), where `TwoSum.dekker_exact` of `experiments/two-sum` proves the premise. The extra bound is needed: the splitting computes `4097 · xh`, which overflows once `|xh|` exceeds about `2^116` (`2^128 / 4097`), so with `|xh| ≈ 2^117` and `yh = 1` the inputs meet `|xh · yh| ≤ 2^120` and Dekker's error term is not finite (`TwoSum.split_overflow_breaks`). The tested domain of `cpu_bounds_random` (`|xh|, |yh| < 2^115`, `|p| < 2^126`, together with the hypotheses of `mulFma_error`, so `2^-100 ≤ |xh · yh| ≤ 2^120`) lies inside the proven range.

**Division and square root** are not defined. Unlike `+` and `·`, the division `fl(a / b)` has no error-free transformation with `+`, `−`, `·` alone; the usual double-word division (in the same paper) takes a binary32 quotient, computes the remainder with TwoProd and corrects it, and its relative bound needs an error analysis of that correction that is not done here. The shared IR has neither a division nor an fma. Left as not covered rather than stated with a weaker claim.

## Theorems

All in `FloatFloat/`, about `Evidentc.Binary32.rne`; `lake env lean Axioms.lean` prints only `propext`, `Classical.choice` and `Quot.sound` for each of the 35 listed names.

| Theorem | Statement (normalized operands `x = (xh, xl)`, `y = (yh, yl)`; real values `x = xh + xl`) |
|---|---|
| `add_error` | if `\|xh\| + \|yh\| ≤ 2^125`, then `add x y` is normalized and `\|z − (x + y)\| ≤ 2^-45 · \|x + y\|` |
| `mulFma_error` | if `2^-100 ≤ \|xh · yh\| ≤ 2^120`, then `mulFma x y` is normalized and `\|z − x · y\| ≤ 2^-44 · \|x · y\|` |
| `mulWith_error` | the same for any TwoProd error term `e` with `e` finite and `fl(xh · yh) + e = xh · yh` |
| `mulDekker_error_of_exact` | the same for `mulDekker`, under that premise for Dekker's error term |
| `mulDekker_error` | if `2^-100 ≤ \|xh · yh\| ≤ 2^120` and `\|xh\|, \|yh\| ≤ 2^115`, then `mulDekker x y`, the generated product, is normalized and `\|z − x · y\| ≤ 2^-44 · \|x · y\|`; the premise is `TwoSum.dekker_exact` of `experiments/two-sum` |
| `twoSum_round` | TwoSum of finite `a`, `b` with `\|a\| + \|b\| ≤ 2^126` gives finite parts, an exact sum, a normalized pair and a rounded sum (`RoundedSum`: relative error `≤ u`, exact or the summands' grid) |
| `rn_rel`, `rn_exact_or` | the rounding error of `TwoSum.rn` is at most `2^-24 · \|z\|`, with gradual underflow (no absolute term) |
| `addHiRust_evalF32`, … , `mulLoWgsl_evalF32` (8) | the Rust and WGSL ASTs of the checked lowerings return the IR program's value over every binary32 interface |

The constants are not the least known: `2^-45 = 8u²` and `2^-44 = 16u²`, against `3u² + 13u³` for the original addition, and smaller constants for the products, in the literature. The ranges keep every intermediate below overflow and, for the product, the error of `xh · yh` above the subnormal range (`exponent_condition`, the hypothesis of `TwoSum.twoProd_exact`); the sum needs no lower bound, since with gradual underflow a rounded sum of grid values has relative error at most `u` and an exact error term.

## What breaks the invariant or the bound

The kernel decides each (`decide +kernel`, `FloatFloat/Proof/Controls.lean`); `FloatFloat.add` and `mulDekker` are exact on these inputs.

| Theorem | Changed | Input | Effect |
|---|---|---|---|
| `sloppy_breaks` | low parts added with one rounding | `(1, 2^-30) + (−1, 2^-60)` | relative error about `2^-30` |
| `naive_breaks` | no renormalization: `(xh + yh, xl + yl)` | `(2, 2^-23) + (−1, 2^-25)` | `(1, 5 · 2^-25)`, not normalized |
| `reassoc_breaks` | TwoSum after `(a + b) − b ↦ a`, which WGSL allows | `(2^-30, 0) + (1, 0)` | the low part `2^-30` is lost |
| `unfused_breaks` | TwoProd by an unfused `a · b − p` | `(1 + 2^-12, 0)²` | the error `2^-24` is lost, the bound `2^-44` missed |
| `beyond_binary64` | — | `(1, 0) + (2^-60, 0)` | exactly `1 + 2^-60`, which binary64 rounds to `1` |
| `binary64_not_reached`, `no_pair` | — | `(1, 2^-24) + (2^-52, 0)` | no normalized pair has the value `1 + 2^-24 + 2^-52`, which is a binary64 value, so the float-float sum is inexact where the binary64 sum is exact |

So float-float is **not** IEEE 754 binary64 in either direction: it represents some values that binary64 cannot (a wide gap between `hi` and `lo`) and misses some that binary64 has (53 bits that do not split into two 24-bit parts with a normalized sign pattern); its exponent range is that of binary32, and it has fewer significant bits than binary64's 53 on most values.

## Claims

`lake exe generate manifest` lists the 22 claims with their status and evidence; `scripts/tested-claims.py` checks the tested ones against `tested-claims.txt`, the CPU log and the GPU record.

| Claim | Status | Scope and evidence |
|---|---|---|
| `add_error_bound` | proven | `add_error` |
| `mul_fma_error_bound` | proven | `mulFma_error`; model only (the IR has no fma) |
| `mul_dekker_conditional` | proven | `mulDekker_error_of_exact`; the premise that Dekker's TwoProd is exact is proven where `\|xh\|, \|yh\| ≤ 2^115` (`dekker_two_prod_proven`) |
| `dekker_two_prod_proven` | proven | `mulDekker_error`, from `TwoSum.dekker_exact`: the bound of the generated product without a premise, for `\|xh\|, \|yh\| ≤ 2^115` |
| `add_controls`, `mul_controls`, `not_binary64` | proven | the table above |
| `rust_ast_denotes_program`, `wgsl_ast_denotes_program` | proven | the eight `*_evalF32` theorems; `wgsl_noConstArith` |
| `rust_f32_is_ieee_binary32` | assumed | the Rust reference; rustc does not reassociate or contract `f32` without fast-math flags |
| `wgsl_f32_is_ieee_binary32` | unknown | not assumed: WGSL allows either rounding direction per operation, flushing subnormals, reassociation and fusion (§ 15.7) |
| `rust_output_parses`, `wesl_output_validates` | tested | rustc 1.97.1 with `-Dwarnings`; naga-cli 30.0.2 |
| `cpu_matches_reference` | tested | `vectors_cpu.rs` (rustc 1.97.1 `-O`, x86_64 Linux): 20484 inputs of `generate vectors`, 0 mismatched words under bit equality up to NaN (`scripts/f32_results.rs`; 9178 of the 9614 NaN words have other bits than the model's NaN, so plain bit equality does not hold); also `f32::mul_add` against `mulFma` |
| `cpu_bounds_random` | tested | 4194304 pseudo-random inputs, bounds checked in 640-bit integer arithmetic: sum 4129697 inputs with the hypotheses, product with `mul_add` 3189515, Dekker product 3140069 (in the domain of `dekker_two_prod_tested` of `experiments/two-sum`), 0 failures |
| `cpu_controls_random` | tested | the sloppy addition misses the bound on 165866 inputs, the naive one is not normalized on 854499 |
| `cpu_mutants` | tested | each of 8 mutated copies of the emitted Rust fails the vectors |
| `cpu_throughput_measured` | tested | the comparison below |
| `gpu_bounds_lavapipe` | refuted | see "GPU" |
| `gpu_guard_lavapipe` | tested | see "GPU" |
| `gpu_values_other_platforms`, `not_covered` | unknown | see "Not proven" |

## Assumptions on the platform

- **Rounding and evaluation order.** The proofs are about round-to-nearest-even, each operation rounded once, in the order written. Reassociation breaks the sum (`reassoc_breaks`) and so does an unfused fma, or a fused one where the code expects two roundings.
- **FMA.** The generated code does not use fma; `mulFma` is proven in the model and tested in Rust through `f32::mul_add`, which is a fused operation (on x86_64 without the `fma` target feature, a library call). WGSL has `fma`, but its accuracy is inherited from `e1 * e2 + e3`, so it need not be fused, and a WGSL TwoProd by `fma` is not assumed exact.
- **Subnormals.** The proofs use gradual underflow (the rounding has no absolute error term). With subnormal results flushed to zero, TwoSum is not exact (`ftz_breaks` of `experiments/two-sum`) and the bounds do not follow; nothing is claimed for FTZ, which WGSL allows.
- **Driver.** Nothing is assumed about WGSL drivers. The GPU result below is a test of one driver.

## GPU

`experiments/gpu-conformance/run-float-float.sh` (run by hand, not in CI) runs the four WGSL functions on Mesa lavapipe (`mesa-vulkan-drivers` 25.2.8-0ubuntu0.24.04.5, adapter "llvmpipe (LLVM 20.1.2, 256 bits)", wgpu 30.0.2, x86_64 Linux), compares each word with the generated Rust and checks the bounds on the GPU's results, on the 20484 vector inputs and 4194304 random inputs. The record is `experiments/gpu-conformance/records/float-float.json` (run of 2026-12-05). Words are compared under bit equality up to NaN (`scripts/f32_results.rs`).

| Variant | Sum: bound fails | Product: bound fails | Low part zeroed (sum, product) |
|---|---|---|---|
| emitted WGSL | 3681887 of 4149785 | 3155203 of 3155267 | 4147948, 3155227 |
| every `let` through a bitcast round trip | 3681887 of 4149785 | 3155203 of 3155267 | 4147948, 3155227 |
| every `let` through `bitcast<f32>(bitcast<u32>(x) ^ g)`, `g` read from a buffer holding 0 | 0 | 0 | 0, 0 (0 differing words in all four outputs; 32 of the 1038196 NaN results have other bits than the CPU's) |

On the emitted WGSL the high part of the product matches the CPU on every input (up to NaN: 17 of its 502534 NaN results have other bits than the CPU's), and the low parts are mostly zero, which is what TwoSum after `(a + b) − b ↦ a` gives; the same failure is recorded for the error terms of `experiments/two-sum` (`gpu_sum_relation_lavapipe`). A likely cause, not confirmed (the compiled shader was not inspected), is the inexact algebraic rule `(('~fadd', ('fneg', a), ('fadd', a, b)), b)` of Mesa's NIR optimizer; WGSL allows it (§ 15.7.5). A bitcast round trip does not stop it; an XOR with a word the compiler cannot know does. The guard is a workaround tested on one driver, not a guarantee: WGSL still allows the rewrites, and a compiler that learns `g = 0` may apply them. It adds two operations per `let` (74 in the four functions); its cost is not measured. On this driver version only: a copy that XORs with the constant `0u` fails the bounds as the unguarded WGSL does (recorded), so the zero must be a run-time value; and a reviewer observed by hand, not recorded, that removing the guard from the 8 `let`s named `*ap` still gave 0 failures, so 74 is an upper bound on the places it needs, not a minimum. A negative control (the guarded copy with `c = sl − th`) fails the sum's bound on both input sets, so the check can fail.

## Operation counts and measured cost

`cost.json` (`Evidentc.Cost`, checked against the generator by `check.sh`) counts the emitted functions:

| Function | `f32.add` | `f32.sub` | `f32.mul` | Total |
|---|---|---|---|---|
| `ff_add_hi` | 9 | 12 | 0 | 21 |
| `ff_add_lo` | 10 | 16 | 0 | 26 |
| `ff_mul_hi` | 6 | 7 | 9 | 22 |
| `ff_mul_lo` | 7 | 11 | 9 | 27 |

against 1 operation for a native `f32` `+` or `·`. Each function recomputes the prefix it shares with its pair; the counts are of the emitted code, not of what a compiler or driver makes of it.

`vectors_cpu.rs` measures, in one run (rustc 1.97.1 `-O`, x86_64 Linux, the fastest of 50 repetitions over 65536 pseudo-random values with magnitudes below `2^20`), the sum and the dot product computed in `f32`, `f64`, float-float and exactly (a 640-bit integer accumulator). Sample output; times vary between runs and machines and are not checked:

| | `f32` | `f64` | float-float | exact |
|---|---|---|---|---|
| sum: relative error | 2.353e-6 | 2.669e-15 | 3.280e-14 | 0 |
| sum: ns per value | 0.56 | 0.56 | 11.07 (19.9×) | 19.25 (34.6×) |
| dot: relative error | 2.698e-7 | 5.713e-15 | 1.065e-13 | 0 |
| dot: ns per value | 0.54 | 0.63 | 12.12 (22.4×) | 83.39 (154.2×) |

On these inputs float-float is 10⁶ to 10⁸ times more accurate than `f32` and an order of magnitude less accurate than `f64`, as 48 against 53 bits suggests; where `f64` is available in hardware it is faster and more accurate. The case for float-float is a platform without `f64`, such as core WGSL. The exact accumulator is within a factor of 2 of float-float for the sum and 7 for the dot product here; it is not vectorized, and neither is float-float.

## Double-double

Double-double (pairs of binary64, about 106 bits; Bailey's QD library, Dekker 1971) is the same construction one level up, and the algorithms and constants carry over with `u = 2^-53`. It is not built here: the binary32 model of the shared library is the only one with proofs, and core WGSL has no `f64` (the `f64` type needs the `shader-f64` extension, which many GPUs and WebGPU implementations do not offer). The hazards are the same: a compiler that reassociates or contracts breaks it, and FTZ breaks TwoSum. On CPUs with a hardware fma, TwoProd costs 2 operations instead of 17, which makes double-double multiplication much cheaper than the Dekker product generated here.

## Not proven

- **The generated product with a large high part**: `mulDekker_error` needs `|xh|, |yh| ≤ 2^115` besides the range of `mulFma_error`, because `4097 · xh` can overflow above it (`TwoSum.split_overflow_breaks` in `experiments/two-sum`); for `2^115 < |xh|` with `|xh · yh| ≤ 2^120` the bound of the generated code is not proven.
- **Tighter constants**: the literature's bounds (Joldes, Muller and Popescu 2017; `3u² + 13u³` for the sum) are not proven; `8u²` and `16u²` are.
- **Ranges**: inputs with `|xh| + |yh| > 2^125`, products with `|xh · yh|` above `2^120` or below `2^-100`: not covered.
- **Division and square root**: not defined (see "Design").
- **Other roundings, FTZ, reassociation**: nothing is claimed; each breaks the relations on a known input.
- **WGSL**: no theorem is about values computed by a WGSL driver; the GPU results are tests of one driver, and the guard's effect is a test.
- **Double-double**: discussed only.

## Related work

- T. J. Dekker, "A floating-point technique for extending the available precision", *Numerische Mathematik* 18, 1971: double-length addition and multiplication, the splitting and TwoProd.
- M. Joldes, J.-M. Muller and V. Popescu, "Tight and rigorous error bounds for basic building blocks of double-word arithmetic", *ACM Transactions on Mathematical Software* 44(2), 2017: Algorithms 6 and 10 and their bounds; the algorithms here follow them with TwoSum for the renormalizations.
- D. H. Bailey, QD and DD libraries (https://www.davidhbailey.com/dhbsoftware/): double-double and quad-double arithmetic on binary64.
- G. Da Graça and D. Defour, "Implementation of float-float operators on graphics hardware", 2006: float-float on GPUs, and the effect of their arithmetic on it.
- In this repository: `experiments/two-sum` (TwoSum, FastTwoSum, TwoProd and their controls), `experiments/binary32-real`, `experiments/exact-sum` (exact accumulation).

## Searched before writing

Lean core v4.19.0, Batteries and mathlib v4.19.0 have no floating point model with rounding error lemmas or double-word arithmetic. The grid and the error-free transformations come from `experiments/two-sum`, the reading of bits over ℝ and the error of a single rounded operation from `experiments/binary32-real`. Flocq (Coq) proves error-free transformations for generic formats; no formal proof of double-word addition or multiplication bounds was reused.

## Running

```
bash experiments/float-float/check.sh
```

`check.sh` fetches the mathlib build cache, builds the definitions, the negative controls and the generator under a bound of 3 GiB of resident memory and the proofs under 6 GiB (`scripts/lean-mem.py`), checks the axioms, emits `out/float_float.rs`, `out/float_float.wesl`, `out/vectors.txt`, `out/manifest.json` and `out/cost.json`, checks them (rustc, naga, the cost file), runs `vectors_cpu.rs` and the 8 mutants, and verifies the tested claims. It needs rustc 1.97.1 (`RUSTUP_TOOLCHAIN=1.97.1`; the tested claims name the version) and naga-cli 30.0.2. The GPU run, by hand, after `check.sh`: `bash experiments/gpu-conformance/run-float-float.sh` (see `experiments/gpu-conformance/README.md`).
