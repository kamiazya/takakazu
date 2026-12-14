# exact-rational

Integers of any size and rationals in lowest terms as executable definitions over `u32` limbs, with exact addition, multiplication and division proven against fractions of `Int` and `Nat`, and two instances with a fixed number of limbs emitted as Rust and WESL from the evidentc IR. The proofs use Lean core and evidentc only (no mathlib).

An exact interpretation of an `f32` expression says what number the expression means; it does not compute that number. Here the numbers themselves are data and the operations run: a sum, a product or a quotient of two rationals is the rational, with no rounding and no overflow, at the price of storage that grows with the values.

## Design

**Natural numbers** (`ExactRational.Limbs`). A number is a list of `u32` limbs, least significant first (`Limbs.toNat`). The operations are the schoolbook ones. By construction (read from the definitions, not a theorem), every step on limbs is one that a `u32` target has: wrapping `+`, `-` and `*`, `<` and `==`, a shift and a mask; the one exception is the bound on the steps of `Limbs.gcd`, a `Nat` of any size. The carry of a limb sum is the comparison `x + y < x` (`Evidentc.Ir.U64.carry`), and the upper word of a product of two limbs is built from the products of their 16-bit halves (`Evidentc.Ir.U64.mulHi`); both come from the shared library with their proofs. Division is one bit of the dividend at a time, and the greatest common divisor is Euclid's algorithm on that division. `Limbs.norm` drops the zero limbs at the upper end; `add`, `sub`, `mul`, `div` and `gcd` are defined as the `norm` of their raw results, and accept lists that are not normalized.

**Integers** (`ZInt`). A sign and a magnitude. The canonical form has a normalized magnitude and no negative zero.

**The mathematical model** (`Frac`). A fraction is a numerator in `Int` and a denominator in `Nat`. Two fractions are the same rational (`Frac.Eqv`) when they are equal with the denominators multiplied out, and a fraction is normal when its denominator is positive and coprime to its numerator. Every fraction with a positive denominator has exactly one normal fraction of the same rational, `Frac.reduce` of it. The operations are the textbook formulas:

| | Formula | Condition |
|---|---|---|
| `Frac.add` | `a/b + c/d = (a·d + c·b) / (b·d)` | `b, d > 0` |
| `Frac.mul` | `a/b · c/d = (a·c) / (b·d)` | `b, d > 0` |
| `Frac.div` | `(a/b) / (c/d) = (a·d·sign c) / (b·|c|)` | `b, d > 0` and `c ≠ 0` |

The quotient has a positive denominator if and only if `c ≠ 0` (`Frac.div_den_pos`).

**Rationals** (`Q`). An integer numerator and a list of limbs as denominator. `Q.add`, `Q.mul` and `Q.div` compute the formulas with the limb operations and reduce with the limb `gcd` and division. `Q.div` returns an `Option`: `none` if and only if the numerator of the divisor is zero. The results are in lowest terms and canonical, so equal rationals that these operations return are equal data.

The conditions on denominators are hypotheses of the theorems, not checks of the code: a value of `Q` carries no proof that its denominator is not zero, and no operation rejects such a value (see Negative controls).

**Instances with a fixed number of limbs** (`ExactRational.Fixed`). A target without a heap cannot run recursions over lists of any length; it can run an instance for a fixed number of limbs, written out. Two are given as programs of the `u32` IR that return an array of words: `add4`, the sum of two numbers of 4 limbs as 5 limbs, and `mul2`, the product of two numbers of 2 limbs as 4 limbs. The emitted WESL of `add4`:

```wgsl
fn add4(a0: u32, a1: u32, a2: u32, a3: u32, b0: u32, b1: u32, b2: u32, b3: u32) -> array<u32, 5> {
    let c1 = select(0u, 1u, (a0 + b0) < a0);
    let u1 = select(0u, 1u, (a1 + b1) < a1);
    let c2 = u1 + select(0u, 1u, ((a1 + b1) + c1) < (a1 + b1));
    let u2 = select(0u, 1u, (a2 + b2) < a2);
    let c3 = u2 + select(0u, 1u, ((a2 + b2) + c2) < (a2 + b2));
    let u3 = select(0u, 1u, (a3 + b3) < a3);
    let c4 = u3 + select(0u, 1u, ((a3 + b3) + c3) < (a3 + b3));
    return array<u32, 5>(a0 + b0, (a1 + b1) + c1, (a2 + b2) + c2, (a3 + b3) + c3, c4);
}
```

## Theorems

All in `ExactRational/`; `lake env lean Axioms.lean` lists 122 names, and `check.sh` accepts the 122 reports only if none depends on an axiom outside `propext`, `Classical.choice` and `Quot.sound` (so none on `Lean.ofReduceBool`). The statements hold for all lists, of any lengths.

| Theorem | Statement |
|---|---|
| `Limbs.toNat_add`, `Limbs.toNat_mul` | the number of `add a b` is the sum, and the number of `mul a b` the product, of the numbers of `a` and `b` |
| `Limbs.toNat_sub` | for `toNat b ≤ toNat a`, the number of `sub a b` is the difference |
| `Limbs.lt_iff` | `lt a b = true` if and only if `toNat a < toNat b` |
| `Limbs.toNat_divMod`, `Limbs.toNat_div` | for `0 < toNat d`, `divMod a d` is the quotient and the remainder of `Nat` |
| `Limbs.toNat_gcd` | the number of `gcd a b` is `Nat.gcd` of the numbers, with no condition |
| `Limbs.toNat_norm`, `Limbs.norm_eq_of_toNat_eq`, `Limbs.norm_norm` | `norm` keeps the number, and two lists of the same number have the same `norm` |
| `ZInt.toInt_add`, `ZInt.toInt_mul` | the integer sum and product denote the sum and the product in `Int` |
| `ZInt.add_canonical`, `ZInt.mul_canonical`, `ZInt.eq_of_toInt_eq` | the integer sum and product are canonical, and canonical integers of the same `Int` are equal data |
| `Frac.reduce_normal`, `Frac.reduce_eqv`, `Frac.eq_of_eqv`, `Frac.eq_reduce` | for a positive denominator, `reduce p` is normal and the same rational as `p`; normal fractions of the same rational are equal; so a normal fraction of the rational of `p` is `reduce p` |
| `Frac.Eqv.refl`, `Frac.Eqv.symm`, `Frac.Eqv.trans`, `Frac.add_congr`, `Frac.mul_congr` | `Eqv` is reflexive and symmetric, and transitive through a fraction with a positive denominator; equivalent operands give equivalent sums and products |
| `Frac.add_same_den`, `Frac.mul_int`, `Frac.mul_den_eqv` | `a/d + b/d` is the same rational as `(a + b)/d`; `a/1 · b/1 = (a·b)/1`; `(n/d) · (d/1)` is the same rational as `n/1` |
| `Frac.div_den_pos`, `Frac.div_mul_eqv` | for a dividend with a positive denominator, the quotient has a positive denominator if and only if the numerator of the divisor is not zero; for such a divisor, the quotient times the divisor is the dividend as a rational |
| `Q.toFrac_add`, `Q.toFrac_mul` | for operands with denominators that are not zero: `(Q.add a b).toFrac = (a.toFrac.add b.toFrac).reduce`, and the same for `mul`, as equalities of numerator and denominator |
| `Q.add_normal`, `Q.mul_normal`, `Q.add_canonical`, `Q.mul_canonical` | those results are normal; the results are canonical for all operands |
| `Q.div_eq_none_iff`, `Q.div_isSome` | `Q.div a b = none` if and only if `b.toFrac.num = 0`, for all operands |
| `Q.div_spec` | for a dividend with a denominator that is not zero, a result `some r` has `b.toFrac.num ≠ 0`, `r.toFrac = (a.toFrac.div b.toFrac).reduce`, and `r` is normal and canonical, with the bounds on its limbs |
| `Q.eq_of_toFrac_eq` | canonical rationals of the same fraction are equal data |
| `add4_eval`, `toNat_add4Words`, `add4_carry` | on every 8 words, `add4` returns `Limbs.addC` of the two lists of 4 limbs: 5 limbs whose number is the sum, the fifth being the sum divided by `2^128` |
| `mul2_eval`, `toNat_mul2Words`, `norm_mul2Words` | on every 4 words, `mul2` returns 4 limbs whose number is the product, and whose `norm` is `Limbs.mul` of the two lists |
| `programs_checked`, `targets_eval` | both programs pass the IR check, and their Rust and WGSL ASTs return what the programs return on every list of arguments (from `Evidentc.Ir.ArrayProgram.toRust?_eval`, `toWgsl?_eval` and `toWgsl?_noConstArith`) |

The limb bounds are in the next section.

## Resource growth

Exactness is paid for in storage. The theorems bound the number of limbs of one result by the lengths of the operand lists as given:

| Operation | Bound on the limbs of the result | Theorem |
|---|---|---|
| `Limbs.add a b` | `max(len a, len b) + 1` | `Limbs.add_length_le` |
| `Limbs.mul a b` | `len a + len b` | `Limbs.mul_length_le` |
| `Limbs.sub a b` | `len a` | `Limbs.sub_length_le` |
| `Limbs.div a d`, `d ≠ 0` | `len a` | `Limbs.div_length_le` |
| `Q.add a b`, denominators not zero: denominator | `len a.den + len b.den` | `Q.add_den_length_le` |
| `Q.add a b`, denominators not zero: numerator | `max(len a.num + len b.den, len b.num + len a.den) + 1` | `Q.add_num_length_le` |
| `Q.mul a b`, denominators not zero | `len a.num + len b.num`, and `len a.den + len b.den` | `Q.mul_num_length_le`, `Q.mul_den_length_le` |
| `Q.div a b = some r`, denominator of `a` not zero | `len a.num + len b.den`, and `len a.den + len b.num` | `Q.div_spec` |

A number of `k` limbs is below `2^(32k)` (`Limbs.toNat_lt`), and a normalized list of `k ≥ 1` limbs denotes at least `2^(32(k-1))` (`Limbs.le_toNat_norm`), so the length of a normalized list is the size of the number. The rows of `Q` assume operands whose denominators are not zero (for `Q.div`, the dividend's; with a divisor whose numerator is zero there is no result). Which example reaches which bound: `(2^32 - 1) + 1` has 2 limbs and `(2^64 - 1)^2` has 4, the bounds of `Limbs.add` and `Limbs.mul` (`Controls.length_bounds_reached`); `1/(2^64 - 1) + 1/(2^64 - 2)`, where the denominators share no factor, has a denominator of `2 + 2 = 4` limbs, the bound of the denominator, while its numerator has 3 limbs, one below its bound of `max(1 + 2, 1 + 2) + 1 = 4` (`Controls.growth_reached`); `(2^32 - 1)/(2^32 - 2) + (2^32 - 1)/(2^32 - 3)`, of one limb each, has a numerator of `max(1 + 1, 1 + 1) + 1 = 3` limbs, the bound of the numerator, and a denominator of `1 + 1 = 2`, the bound of the denominator (`Controls.add_num_bound_reached`). No example is given that reaches the bounds of `Q.mul` or `Q.div`.

These are bounds for one operation. In a chain of operations the denominators can multiply at every step, so the limbs can double at every step; reduction to lowest terms removes common factors and nothing else. Nothing is proven about the limbs of intermediate values, about the number of limb operations, or about time. The division used here is the slowest correct one: one comparison and at most one subtraction of full length for each bit of the dividend. `cost.json` is a static count of the operations of the two emitted functions only (`Evidentc.Cost`); it is not a benchmark.

## Target capabilities

| | Lean (compiled) | Rust | WGSL |
|---|---|---|---|
| Numbers of any size (`Limbs`, `ZInt`, `Q`) | runs: lists on the runtime's heap | not generated; would need growable storage (an allocator) | not possible in a function: no growable storage and no recursion |
| A fixed number of limbs | runs | `add4`, `mul2` generated | `add4`, `mul2` generated |
| 64-bit intermediate values | not used | not used | none exist; a carry is `x + y < x` and the upper word of a product comes from 16-bit halves |
| Overflow | none | `add4` returns the carry as a fifth limb; `mul2` cannot overflow | the same |

A fixed number of limbs brings a bound on the values back: `add4` reports a sum of 129 bits in its fifth limb and a caller has to decide what to do with it. Division, the greatest common divisor, subtraction, comparison and reduction have no program with a fixed number of limbs here, so no rational operation is generated for any target. The statements about WGSL in this table other than the two generated functions are a reading of the WGSL specification, not a claim of the manifest.

## Negative controls

`ExactRational.Controls`, decided by the kernel (`decide +kernel`), gives the value that each operation returns where a hypothesis of a theorem is dropped:

- `sub_wraps`: `sub [0] [1]` denotes `2^32 - 1`. Subtraction of a larger number wraps and is not rejected.
- `limb_div_by_zero`: `div [5] []` is `[2^32 - 1]` and the remainder is `[5]`. Division by zero is not rejected, and does not follow `Nat`, where `5 / 0 = 0`.
- `zero_den_not_rejected`: with `1/0` as an operand, `reduce`, `Q.add` and `Q.mul` return `1/0`; `Q.div` of `1/2` by `1/0` returns `0/1`, and `Q.div` of `1/0` by `1/2` returns `1/0`.
- `model_div_zero`: in the model, `(1/2) / (0/1)` is `0/0`.
- `div_zero`: `Q.div` by `0/1` and by the zero `-[0, 0]/7`, which is negative and not normalized, is `none`; `(1/2) / (-1/2)` is `-1/1`, the sign moved to the numerator.
- `sum_to_zero`: `1/2 + (-1/2)` is the canonical zero in both orders, not a negative zero.
- `second_carry_needed`: `[2^32 - 1, 0] + [1, 2^32 - 1]` is `[0, 0, 1]`, where the carry out of the second limb comes only from adding the carry in.

`check.sh` adds controls on the tests: a result that is not reduced (`1/2 + 1/2` written as `2/2`), a negative zero, a zero limb at the upper end, `none` for a quotient that exists, a value for a quotient by zero, and a wrong limb of a sum must each fail `check_vectors.py` with exactly one mismatch; seven mutated copies of the emitted Rust must each fail `vectors_cpu.rs` on the vectors of the changed function only; the committed cost with one count changed must fail the cost check; and the manifest with one count changed must fail the verification of the tested claims.

## Claims

`lake exe generate manifest` lists every claim with its status, evidence and scope.

| Status | Claims |
|---|---|
| proven | `limb_arithmetic_exact`, `canonical_representation`, `integers_exact`, `model_normal_form`, `rational_add_mul_exact`, `rational_div_nonzero`, `growth_bounds`, `fixed_limb_programs`, `lowering_exact_rust`, `lowering_exact_wesl` |
| tested | `programs_match_model`, `rational_matches_model` (the compiled Lean against the model), `reference_matches_python` (the vectors against Python's `int` and `fractions.Fraction`), `rust_output_parses`, `wesl_output_validates`, `cpu_matches_reference` (the compiled Rust against the vectors and a `u128` reference), `cpu_mutants` |
| assumed | `limb_steps_by_construction` (read from the definitions, not a theorem), `lean_runtime_assumed`, `rust_semantics_faithful`, `wgsl_semantics_faithful`, `printers_faithful_rust`, `printers_faithful_wesl` |
| unknown | `rational_target_code`, `time_and_memory_cost`, `gpu_values`, `other_operations` |

The vectors of the fixed-limb programs are, for `add4` and for `mul2` each, every pair of 10 edge numbers and 2000 pseudo-random lists of words in two families in turn (uniform words; words of which about half are `0`, `1`, `2^32 - 2` or `2^32 - 1`). The vectors of the rational operations are each of the three operations on every pair of 14 edge rationals (among them a negative zero, a zero of two zero limbs and fractions that are not reduced), on 400 pseudo-random pairs in four families in turn (one limb; two limbs; operands with common factors; small magnitudes in two limbs with the upper limb zero, where numerators are often zero), and on 8 pseudo-random pairs of four limbs. Every denominator of an operand is not zero. A test over these inputs says nothing about other inputs; the theorems do.

## Assumptions on the platform

- **Lean runtime.** The theorems are about the definitions as the Lean kernel reads them. The vectors come from the same definitions compiled by Lean to native code: lists are reference-counted cells on the runtime's heap, and `Nat` and `Int` of any size come from the runtime (GMP). The generator uses those for the inputs, for the bound on the steps of `Limbs.gcd`, and for the model of the rational vectors. That the compiled code computes what the definitions denote is assumed; `check_vectors.py` compares its output with an independent computation in Python.
- **Rust and WGSL.** That the evaluators of the Rust and WGSL ASTs agree with rustc and with the WGSL specification on the emitted subset, and that the printers print those ASTs, is assumed (`rust_semantics_faithful`, `wgsl_semantics_faithful`, `printers_faithful_rust`, `printers_faithful_wesl`). The emitted WGSL is validated by naga and not run on a GPU.
- **Python.** `check_vectors.py` trusts Python's `int` and `fractions.Fraction`.

## Not proven

- **The model is home-made.** `Frac`, `Frac.Eqv`, `Frac.reduce` and the formulas of `Frac.add`, `Frac.mul` and `Frac.div` are written in this package. They follow `Rat` of Batteries and mathlib by reading; this package depends on neither, and no theorem relates the two. Every theorem about `Q` is relative to these formulas, so a wrong formula in the model would not be caught by them. Proven about the model: `Frac.Eqv` is reflexive, symmetric, and transitive through a positive denominator (`Frac.Eqv.refl`, `Frac.Eqv.symm`, `Frac.Eqv.trans`); `Frac.add` and `Frac.mul` respect it (`Frac.add_congr`, `Frac.mul_congr`); `a/d + b/d` is `(a + b)/d` (`Frac.add_same_den`); `a/1 · b/1 = (a·b)/1` (`Frac.mul_int`); `(n/d) · (d/1)` is `n/1` (`Frac.mul_den_eqv`); the quotient times the divisor is the dividend (`Frac.div_mul_eqv`); and the normal form is unique (`Frac.eq_reduce`). Not proven: that `Frac.div` respects `Frac.Eqv`; the laws of a field (associativity, commutativity, distributivity, identities, inverses); that the proven properties determine the operations. Outside the theorems, the formulas are checked only on examples: the instances of `ExactRational.Controls` and the comparison of the vectors with Python's `fractions.Fraction`.
- **Denominators that are zero are not rejected.** `Q` carries no proof that a denominator is not zero or that a fraction is in lowest terms. The theorems of `Q.add` and `Q.mul` assume denominators that are not zero, and `Q.div_spec` assumes one for the dividend; with a denominator `0` the operations return the values of `Controls.zero_den_not_rejected`. For a divisor with the denominator `0`, `Q.div_spec` still holds, about a model that means nothing there: `Frac.Eqv` relates every fraction to `0/0`.
- **Limb operations outside their conditions.** `Limbs.sub` wraps when the subtrahend is larger, and `Limbs.divMod` by zero returns a quotient of all ones, not the `0` of `Nat`; neither is rejected.
- **Operands need not be canonical, and equality of such data is not equality of numbers.** `[1]` and `[1, 0]` denote the same number and are different lists; only results of the operations, and values built with `norm` and `ZInt.mk'`, are canonical.
- **The loop of the greatest common divisor.** `Limbs.gcd` bounds its steps by the number of its second operand plus one, a `Nat` and not a list of limbs, so that the definition is a structural recursion. `Limbs.toNat_gcd` proves the result with that bound. That the loop `while b ≠ 0`, which a target would run, returns the same list is not proven.
- **Cost.** The number of limb operations, time and memory of any operation on lists; the growth of the limbs over a chain of operations; faster algorithms (division by limbs, Karatsuba multiplication, binary gcd).
- **Target code for rationals.** No Rust or WGSL is generated for `Limbs`, `ZInt` or `Q`. The fixed instances are `add4` and `mul2` only: no subtraction, comparison, division, greatest common divisor or reduction with a fixed number of limbs, and no other number of limbs. The 4 limbs that `mul2` returns are not normalized.
- **Other operations.** Subtraction, negation, comparison, absolute value, powers and inverses of rationals; subtraction, negation, comparison and division of `ZInt`; conversions between rationals and binary32, fixed-point or decimal values; parsing and printing of numerals.
- **Integration.** Integers or rationals as a type of the shared IR, as a public package or for every target are not proposed here.
- **Values on a GPU.** No GPU run was made.

## Searched before writing

- The shared evidentc library: `Evidentc.Ir.U64` has the carry of a `u32` sum and the upper word of a `u32` product over `BitVec 32`, with their IR expressions and proofs, and 64-bit values as pairs of words; all are reused. It has no value of more than 64 bits.
- The other experiments: fixed-width words only (`fixed-point`, `overflow-policy`, `conversions`, `decimal`, `modular-arithmetic`).
- Lean core v4.19.0: `Nat` and `Int` of any size are implemented by the runtime, which is what the lists of limbs are compared with, not a model of limbs. `Nat.gcd` and its lemmas (`Nat.gcd_mul_left`, `Nat.gcd_rec`, `Nat.dvd_gcd`) are used. A structure `Rat` exists only as `Std.Internal.Rat`, an internal module; it is not used.
- Batteries and mathlib: `Rat` (`num : Int`, `den : Nat`, `den ≠ 0`, coprime) with `Rat.normalize`, `Rat.add_def`, `Rat.mul_def` and `Rat.div_def` is the model that `Frac` follows; neither library is a dependency of this package. The names `Frac.reduce`, `Frac.Normal` and `Frac.Eqv` are local, and a later package that depends on mathlib can state the identification with `Rat`.

## Running

```
bash experiments/exact-rational/check.sh
```

`check.sh` builds evident-std, evidentc and this package (Lean core only, every Lean process under a bound of 3 GiB of resident memory, `scripts/lean-mem.py`), prints the axioms, generates `out/` (Rust, WESL, both sets of vectors, manifest, cost), compares the vectors with Python, checks the emitted files with rustc and naga, runs `vectors_cpu.rs` and the mutants, and verifies the tested claims. It needs the pinned rustc (`RUSTUP_TOOLCHAIN=1.97.1`), naga-cli 30.0.2 and python3. `out/` and `.lake/` are build output and are not committed.
