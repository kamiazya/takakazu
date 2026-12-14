# limb-float

The product of two binary64 numbers computed with `u32` words only, for a target that has no 64-bit floating-point type and no 64-bit integer, proven to be the correctly rounded product of a format model on a stated domain. One operation (multiplication), one format (binary64), one rounding direction (to nearest, ties to even), and a restricted domain: both operands normal, their exact product at least `2^-1022` in magnitude, and the rounded product finite. The function is emitted as Rust and WESL from the evidentc IR. The proofs use Lean core, evidentc, `experiments/binary-format` and `experiments/exact-rational` (no mathlib), and are about `Nat` and `BitVec`; no statement mentions a real number.

## Design

**Specification.** The specification is not written in this package. It is the model of `experiments/binary-format`, which is stated once for every binary format, at its instance `BinaryFormat.binary64`: `BinaryFormat.decode` reads a bit pattern as a value (a NaN, an infinity, or a sign, a significand and an exponent), `BinaryFormat.mul` is the exact product rounded once by `BinaryFormat.round`, and `BinaryFormat.encode` is the bit pattern of a value. A 64-bit pattern is `BitVec 64`; its value is `LimbFloat.dec x = BinaryFormat.decode binary64 x.toNat`.

**Interpretation of the words.** A bit pattern is two `u32` words, its upper half and its lower half (`Evidentc.Ir.U64.hi`, `Evidentc.Ir.U64.lo`). The upper word holds the sign (bit 31), the exponent field (bits 20 to 30) and the upper 20 bits of the fraction field; the lower word holds the lower 32 bits of the fraction field. `mulBits a b` is `mulWords` on the halves of `a` and `b`, put together again.

**Algorithm** (`LimbFloat.mulWords`):

1. *Significands.* Each significand, the fraction field with its implicit leading bit, is two words: `(hi & 0xFFFFF) + 0x100000` and `lo`.
2. *Exact product.* The two significands are multiplied into four words by `ExactRational.mul2Words` of `experiments/exact-rational`, reused with its proof (`ExactRational.toNat_mul2Words`). The product `P` of two numbers from `2^52` to `2^53 - 1` has 105 or 106 bits.
3. *Normalization.* `n = w3 >> 9` is bit 105 of `P`. When it is `0`, the four words are shifted left by one bit, so that the leading bit is bit 105 in both cases (`roundWords`).
4. *Rounding.* The quotient by `2^53` is the upper 53 bits, in two words. The bit below it is the half; the sticky word is `1` when a lower bit is set. The quotient is increased by one when the half bit is set and either the sticky word is `1` or the quotient is odd: to nearest, ties to even (`roundNorm`).
5. *Packing.* The upper result word is the sum of the exponent `ea + eb + n - 1024` at bit 20, the upper word of the rounded significand, and the sign at bit 31. The leading bit of the significand (bit 20 of its upper word) adds one to the exponent, and a significand that rounds up to `2^53` adds two and leaves a zero fraction, which is the same value one binade higher: that case has no code of its own (`pack_val`).

By construction (read from the definitions, not a theorem), every step is a wrapping `+` or `*` of `u32`, a shift by a constant below 32, a mask, or a selection on `== 0` or on `<`; there is no branch, no loop and no value wider than 32 bits. The upper word of a product of two words comes from the products of their 16-bit halves (`Evidentc.Ir.U64.mulHi`).

**Domain** (`LimbFloat.InDomain a b`, decidable on the fields): both exponent fields are from 1 to 2046; `ea + eb + n ≥ 1024`; and `ea + eb + n + c ≤ 3069`, where `c` is `1` when the significand rounds up to `2^53`. `inDomain_iff` states it on the model: both operands are normal numbers, their exact product is at least `2^-1022` in magnitude (the smallest positive normal number), and the model's product is finite.

**Exceptional cases.** The model defines the product for every pair of bit patterns: zeros, subnormal numbers, infinities, the NaN, underflow to a subnormal number or to zero, and overflow. The function does not compute any of them, does not reject them, and returns no word that says whether the operands were in the domain. What it returns there is pinned on examples (see Negative controls). The exception flags of IEEE 754 are in neither the model nor the function.

The rounding part of the emitted WESL (`lake exe generate wesl`; `w0` to `w3` are the words of `P`, lower first):

```wgsl
    let nb = w3 >> 9u;
    let m0 = select(w0, w0 << 1u, nb == 0u);
    let m1 = select(w1, (w1 << 1u) + (w0 >> 31u), nb == 0u);
    let m2 = select(w2, (w2 << 1u) + (w1 >> 31u), nb == 0u);
    let m3 = select(w3, (w3 << 1u) + (w2 >> 31u), nb == 0u);
    let qlo = (m1 >> 21u) + (m2 << 11u);
    let qhi = (m2 >> 21u) + (m3 << 11u);
    let st = select(1u, select(1u, 0u, (m1 & 1048575u) == 0u), m0 == 0u);
    let inc = select(select(1u, qlo & 1u, st == 0u), 0u, ((m1 >> 20u) & 1u) == 0u);
    let rlo = qlo + inc;
    let rhi = qhi + select(0u, 1u, rlo < inc);
    let ex = ((((a_hi >> 20u) & 2047u) + ((b_hi >> 20u) & 2047u)) + nb) + 4294966272u;
    return array<u32, 2>(((ex << 20u) + rhi) + (((a_hi >> 31u) + (b_hi >> 31u)) << 31u), rlo);
```

## Theorems

All in `LimbFloat/`; `lake env lean Axioms.lean` lists 63 names (53 of this package and 10 of the packages it relies on), and `check.sh` accepts the 63 reports only if none depends on an axiom outside `propext`, `Classical.choice` and `Quot.sound` (so none on `Lean.ofReduceBool`).

| Theorem | Statement |
|---|---|
| `mulBits_agrees` | for all `a`, `b` with `InDomain a b`: `(mulBits a b).toNat = encode binary64 (mul binary64 .nearestEven (dec a) (dec b))` |
| `dec_mulBits`, `mulBits_isNormal` | on the domain, the value of the result in the model is the model's product, and the result is a normal bit pattern |
| `inDomain_iff` | `InDomain a b` if and only if both operands are normal, their exact product is at least `2^52` units of `2^-1074`, and the model's product is a finite value |
| `atLeastMinNormal_iff` | for normal operands, the exact product is at least `2^-1022` if and only if `1024 ≤ ea + eb + n` |
| `mul_inDomain` | on the domain, the model's product is the finite value with the sign the exclusive or of the signs, the significand `rounded P` (written `2^52` when it is `2^53`) and the exponent `ea + eb + n + c - 1024` |
| `round_product`, `mul_normal` | the model's rounding of `P · 2^k` units for `2^104 ≤ P < 2^106` and a product of at least `2^52` units, in closed form: an infinity when the exponent field would exceed 2046, else the value above |
| `rneNat_eq_up`, `rounded_bounds`, `carryOut_of_topBit` | the rounding rule of the words (`rneNat`) is the model's rule `Mode.up` at `nearestEven`; the rounded significand is from `2^52` to `2^53`; a product of 106 bits, which is at most `(2^53 - 1)^2`, never rounds up to `2^53` |
| `mulBits_toNat` | with no floating-point model: for `1024 ≤ ea + eb + n + c ≤ 3069`, the 64 bits are the sum of the sign bits modulo 2, the exponent field `ea + eb + n + c - 1023` and the rounded significand without its leading bit |
| `roundNorm_val`, `roundWords_val` | the two words of the rounding hold the quotient of `P` by `2^(52 + n)` rounded to nearest with ties to even, and `n` is `1` exactly when `P ≥ 2^105` |
| `mulProg_eval` | the IR program returns the two words of `mulWords` on every list of four argument words |
| `mulProg_checked`, `targets_eval` | the program passes the IR check, so its Rust and WGSL ASTs return what it returns on every list of arguments, and the WGSL AST has no arithmetic on const-expressions |
| `targets_agree` | end to end: for `InDomain a b`, the Rust AST and the WGSL AST on the halves of `a` and `b` return the same two words, which joined are the encoding of the model's product |

`mulBits_agrees` is an equality of bit patterns. `targets_agree` composes it with `mulProg_eval` and `targets_eval`, for the ASTs that are printed: on operands in the domain, the Rust AST and the WGSL AST, called on the two halves of each operand, return the same two words, and these two words joined are the encoding of the model's product.

Relied on from other packages: `ExactRational.toNat_mul2Words` (the four limbs are the product), `Evidentc.Ir.U64.toNat_mulHi` and `Evidentc.Ir.U64.eval_mulHiExpr` (the upper word of a product of two words), `BinaryFormat.decode_encode` and `BinaryFormat.mul_canonical` (a value of the format comes back from its encoding), `BinaryFormat.Mode.up_mul_right` and `BinaryFormat.ilog2_eq`, and the lowering theorems `Evidentc.Ir.ArrayProgram.toRust?_eval`, `Evidentc.Ir.ArrayProgram.toWgsl?_eval` and `Evidentc.Ir.ArrayProgram.toWgsl?_noConstArith`.

## Faithful emulation and approximate expansions

Two ways to get more precision than a target's `f32` are in this repository, and they make different kinds of statement.

| | Emulation on limbs (this experiment) | Floating-point expansion (`experiments/float-float`) |
|---|---|---|
| A value | the bit pattern of a binary64 number, in two `u32` words | a pair of binary32 values that denotes their exact sum |
| Precision and range | 53 bits, exponents of binary64 | about 48 bits, exponents of binary32 (its README) |
| Statement | an equality: the result is the one correctly rounded product of the format (`mulBits_agrees`) | an inequality: a relative error bound on the result, which is not a rounding to a format (its `mulDekker_error`, `add_error`) |
| What it needs of the target | wrapping `u32` arithmetic, shifts and comparisons | binary32 `+`, `-`, `*` rounded to nearest-even, with no contraction, no reassociation and no flush to zero (its README) |
| Emitted operations for one product | 239 `u32` operations and selections (`cost.json`) | 22 and 27 `f32` operations for the two parts (its README) |
| Coverage | one operation on a restricted domain | addition and multiplication on stated ranges |

A result of the emulation can be compared bit for bit with a binary64 product computed elsewhere, as `vectors_cpu.rs` does with Rust's `f64`; a result of an expansion cannot, because it is not a value of an IEEE format. The emulation uses no floating-point operation of the target, so the accuracy that a target leaves to the implementation for floating-point operations does not enter; this is a statement about the emitted code, and no GPU run was made.

## Cost and target constraints

`cost.json` (`Evidentc.Cost`, checked against the generator by `check.sh`) is a static count of the emitted function, the same for Rust and WGSL, not a benchmark:

| `u32.and` | `u32.shl` | `u32.shr` | `u32.add` | `u32.mul` | `u32.eq` | `u32.lt` | `select` | Total |
|---|---|---|---|---|---|---|---|---|
| 7 | 40 | 83 | 49 | 32 | 8 | 6 | 14 | 239 |

against one operation for a native `f64` product. Most of the multiplications and shifts are the four upper words of products of two words, each built from 16-bit halves because the IR and WGSL have no multiplication that returns the upper word. The expression trees repeat shared subexpressions, as in `experiments/exact-rational`; a rewrite that computes them once is not applied here. Running time is not measured.

| | Rust | WGSL |
|---|---|---|
| Types of the emitted function | `u32` only; no `f64`, no `u64` | `u32` only; core WGSL has neither a 64-bit integer nor, without an extension, a 64-bit float (a reading of the specification, not a claim of the manifest) |
| Control flow | none: `if` expressions with two values | none: `select` |
| Result | `[u32; 2]`, the upper and the lower word | `array<u32, 2>` |
| Checked | compiled by rustc; run against the vectors and against `f64` | validated by naga; not run |

Where a hardware `f64` exists, it is faster by orders of magnitude and covers every case; the case for the emulation is a target without one.

## Negative controls

`LimbFloat.Controls`, decided by the kernel (`decide +kernel`), pins the 64 bits that `mulBits` returns on fixed operands:

- `in_domain`: 19 products in the domain, each with the bits of the result, which are the model's. Among them, for a product of the significands of 105 bits and of 106 bits each: a tie with an even quotient (rounded down), a tie with an odd quotient (rounded up), half a unit plus bits in the lowest word only, half a unit plus bits in bits 32 to 51 only, a remainder just below half, and a rounding up that carries from a lower word `0xFFFFFFFF` into the upper word; and a product of 105 bits whose significand rounds up to `2^53`.
- `in_domain_kinds`: the cases 7 to 19 of `in_domain` are what the list above says, stated on the product of the significands: whether it has 106 bits, the parity of the truncated quotient, whether the lower word of the quotient is `0xFFFFFFFF`, the half bit, and whether the lowest word and bits 32 to 51 below the half bit are zero; and the last case has `carryOut = 1`.
- `outside_domain_differs`: outside the domain the result is in general not the model's product.

  | Operands | `mulBits` | Model |
  |---|---|---|
  | `0 · 1.5` | `0x0008000000000000` (a subnormal pattern) | `0` |
  | smallest subnormal `· 2` | `0x0010000000000001` | `0x0000000000000002` |
  | `∞ · 1.5` | `0x7FF8000000000000` (the bits of a NaN) | `∞` |
  | `∞ · 0` | `0x4000000000000000` | a NaN |
  | largest finite `· 2` | `0x7FFFFFFFFFFFFFFF` | `∞` (overflow) |
  | `2^-1022 · 0.5` | `0` | `2^-1023` (underflow to a subnormal number) |
  | `(1 - 2^-53) · 2^-1022` | the largest subnormal number | the smallest normal number |

- `outside_domain_agrees`: the domain is sufficient, not necessary. `0 · 1`, `∞ · 1`, the quiet NaN times `1`, and one product below `2^-1022` whose significand rounds up to `2^53` give the model's bits.

`check.sh` adds controls on the tests: a copy of the vectors in which the tie of line 7 is rounded up must fail `check_vectors.py` with exactly one mismatch of each of its two comparisons, both at line 7; a copy with one more line whose operands are outside the domain must be rejected at that line; nine mutated copies of the emitted Rust must each fail `vectors_cpu.rs` on the vectors, each with at least the number of mismatches observed when the check was written (4931, 934, 2, 2, 776, 1982, 5, 4931 and 2389, in the order below); the committed cost with one count changed must fail the cost check; and the manifest with one count changed must fail the verification of the tested claims.

The nine mutants: no implicit leading bit of one significand; a product of 105 bits shifted without the bit that moves from the second into the third word; the sticky word without the lowest word; the sticky word without bits 32 to 51; ties rounded up; no rounding up at all; no carry from the lower into the upper word of the rounded significand; an exponent constant one too large; and the sign of one operand only. Every one is detected by the vectors. Three differ from the function on a fraction of the operands too small for the pseudo-random families, and are detected by operands constructed for them: the sticky word without the lowest word on 2 vectors, the sticky word without bits 32 to 51 on 2, and the missing word carry on 5 (`cpu_mutants`; `check.sh` records the counts). There is no mutant of the case of a significand that rounds up to `2^53`, which has no code of its own; `pack_val` is the argument that the addition handles it, and the last case of `in_domain` and the vectors exercise it.

## Claims

`lake exe generate manifest` lists every claim with its status, evidence and scope.

| Status | Claims |
|---|---|
| proven | `agreement_on_domain`, `domain_on_model`, `model_product_closed_form`, `word_algorithm`, `program_exact`, `lowering_exact_rust`, `lowering_exact_wesl`, `outside_domain_not_rejected` |
| tested | `program_matches_model` (the compiled Lean program against the compiled model), `reference_matches_python` (the vectors against Python's `fractions.Fraction` and Python's `float`), `rust_output_parses`, `wesl_output_validates`, `cpu_matches_reference` (the compiled Rust against the vectors and against Rust's `f64`), `cpu_mutants` |
| assumed | `u32_steps_by_construction` (read from the definitions, not a theorem), `model_is_binary64`, `lean_runtime_assumed`, `rust_semantics_faithful`, `wgsl_semantics_faithful`, `printers_faithful_rust`, `printers_faithful_wesl` |
| unknown | `exceptional_cases`, `other_operations`, `time_and_gpu_rust`, `time_and_gpu_wesl` |

The vectors are 4931 pairs of operands in the domain: the 19 cases of `Controls.inDomainCases`, every pair of 16 edge numbers that is in the domain, and the pairs in the domain among 6000 pseudo-random candidates in six families in turn (uniform fields; fraction fields of few bits; ties with a product of 105 bits; ties with a product of 106 bits; exponent fields around the lower boundary of the domain; and around the upper boundary). `vectors_cpu.rs` also compares the compiled Rust with `f64::from_bits(a) * f64::from_bits(b)` on 1048576 pairs in the domain from the same six families. It prints, and `check.sh` requires as minimums, how many of the operands are of the kinds that the comparisons rely on: among the vectors 1519 ties, 5 roundings up with a carry out of a lower word `0xFFFFFFFF`, 3 significands that round up to `2^53`, 368 results in the smallest normal binade and 358 in the largest finite binade; among the pairs compared with `f64` 337084 ties, 75273 and 75226 results in those two binades, and no word carry and no significand that rounds up to `2^53`, so these two kinds are compared with a platform's binary64 multiplication on the vectors only (by `check_vectors.py`, with Python's `float`).

## Reference comparisons

- **The model** (`experiments/binary-format`): proven, for all operands of the domain.
- **Python's `fractions.Fraction`** (`check_vectors.py`): the exact product of the two rationals, rounded with integer arithmetic. It shares no code with the Lean definitions and decides the domain itself.
- **Python's `float` and Rust's `f64`**: the binary64 multiplication of the C compiler, of rustc and of the processor that run the check. A comparison with one platform's arithmetic, by test.
- **Berkeley SoftFloat** (https://www.jhauser.us/arithmetic/SoftFloat.html), the reference implementation of IEEE arithmetic on integers, was not run or read for this experiment, and no code of it is used. A comparison of the emitted function with its `f64_mul`, which also covers the exceptional cases and the flags, is not made.

## Assumptions on the platform

- **The model is binary64.** That `BinaryFormat.mul` at `BinaryFormat.binary64` is the multiplication of IEEE 754 binary64 is the claim of `experiments/binary-format`, where the model is home-made, proven equal to the shared library's binary32 model at binary32 only, and tested against Rust's `f64` at binary64. This package adds the two tests above and no proof (`model_is_binary64`).
- **Lean runtime.** The theorems are about the definitions as the Lean kernel reads them. The vectors come from the same definitions compiled by Lean to native code, with `Nat` of any size from the runtime (GMP) for the model.
- **Rust and WGSL.** That the evaluators of the Rust and WGSL ASTs agree with rustc and with the WGSL specification on the emitted subset, and that the printers print those ASTs, is assumed (`rust_semantics_faithful`, `wgsl_semantics_faithful`, `printers_faithful_rust`, `printers_faithful_wesl`). The emitted WGSL is validated by naga and not run on a GPU.
- **Python.** `check_vectors.py` trusts Python's `int`, `fractions.Fraction` and, for its second comparison, `float` and `struct`.

## Not proven

- **Operands outside the domain.** Zeros, subnormal numbers, infinities and NaNs as operands, results that underflow (to a subnormal number or to zero) and results that overflow are not computed and not rejected; the function returns the words of `Controls.outside_domain_differs` there and nothing that reports it. `InDomain` is a hypothesis of the theorems, decidable in Lean, and is not emitted as code: a caller must establish it by other means. It is sufficient for agreement and not necessary (`Controls.outside_domain_agrees`); the set of all operands on which the function agrees with the model is not characterized.
- **Exception flags.** Invalid, overflow, underflow and inexact are in neither the model nor the function.
- **Other rounding directions.** Only round to nearest, ties to even. The model has the three directed directions; the function and `round_product` do not.
- **Other operations.** Addition, subtraction, division, square root, fused multiply-add, comparisons and conversions on limbs. Their proofs are not expected to be of the same size: addition needs alignment shifts by amounts that depend on the data, cancellation and renormalization by a count of leading zeros; division needs a quotient of significands with a remainder; all need the subnormal range to be closed under the operation.
- **Other formats, and a generic construction.** The words, the shifts and the constants are written for binary64. A format wider than binary64 needs a product of more limbs than the four of `ExactRational.mul2Words`, a model instance that `experiments/binary-format` does not name, and shift amounts that are parameters. Whether one proof can be stated over the format, as the model is, is not explored.
- **The model against IEEE 754.** See `model_is_binary64` above: the agreement is with a model, and the model's conformance is tested, not proven.
- **`rneNat` against `experiments/fixed-point`.** `rneNat` is, by reading, the rule of `FixedPoint.divRound` at `nearestEven` on natural numbers. This package does not depend on that experiment and no theorem relates the two; `rneNat_eq_up` relates `rneNat` to the model's rule instead.
- **Subnormal operands are read as normal.** `mulBits_toNat` does not need the operands to be normal, because the function adds the implicit leading bit whatever the exponent field is. For an exponent field `0` that is not the value of the bit pattern.
- **Cost and time.** `cost.json` counts the emitted operations; running time on a CPU or a GPU is not measured, and no claim about performance is made.
- **Values on a GPU.** No GPU run was made. No claim of IEEE 754 conformance of any target is made.
- **Integration.** A 64-bit floating-point type of the shared IR lowered to this function, or a public package, is not proposed here.

## Searched before writing

- `experiments/binary-format`: the model generic in the format, with `binary64` as an instance. Used as the specification; nothing of it is rewritten. Its `Mode.up` is the rounding rule that `rneNat` is proven equal to.
- `experiments/exact-rational`: `mul2Words` and `mul2Prog`, the product of two numbers of two limbs as four limbs with its proof and its IR program. Reused: the declarations and the result expressions of `mul2Prog` are part of `mulProg`.
- The shared evidentc library: `Evidentc.Ir.U64` (the halves of a `BitVec 64`, the upper word of a product of two words, the carry of a sum) is reused. Its `Pair.mul` is the product modulo `2^64`, not the full product, so it is not what the significands need. `Evidentc.Binary32` is a model of binary32 on bit patterns; it has no other format and is not used.
- `experiments/float-float`, `experiments/two-sum`: more precision from pairs of binary32 values, with error bounds; compared with in the section above, not reused. `experiments/conversions` (integers to binary32) and `experiments/fixed-point` (`divRound`, the rounded integer quotient) have no multiplication of a format on limbs.
- No experiment and no module of evidentc computes a floating-point operation of a format on integer limbs. Lean core's `Float` is opaque (no theorem about its operations). Batteries and mathlib were not searched again: the header of `Evidentc/Target/Binary32.lean` and the README of `experiments/binary-format` record that neither has a rounding model with an encoding, and this package relies on that record.

## Running

```
bash experiments/limb-float/check.sh
```

`check.sh` builds evident-std, evidentc and this package with the two experiments it requires (no mathlib, every Lean process under a bound of 3 GiB of resident memory, `scripts/lean-mem.py`), prints the axioms, generates `out/` (Rust, WESL, vectors, manifest, cost), compares the vectors with Python, checks the emitted files with rustc and naga, runs `vectors_cpu.rs` and the mutants, and verifies the tested claims. It needs the pinned rustc (`RUSTUP_TOOLCHAIN=1.97.1`), naga-cli 30.0.2 and python3. `out/` and `.lake/` are build output and are not committed.
