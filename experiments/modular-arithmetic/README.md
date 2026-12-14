# modular-arithmetic

Arithmetic on residues modulo `m`, kept apart from the wrapping of machine words: a type of residues indexed by the modulus, the sum, difference, negation, product and power of residues as programs over `u32` words that are proven to return the residue of the integer result for every input in range, and the Chinese remainder reconstruction for two coprime moduli with its coprimality and range hypotheses stated. The programs are written in the evidentc IR and emitted as Rust and WESL; the proofs use Lean core and evidentc only.

Nothing here is a cryptographic primitive, and no cryptographic property is claimed: the functions are not constant time, and side channels are not considered.

## Design

**Residues.** `Residue m` is `Fin m` of Lean core: a natural number below `m`, with `+`, `-` and `*` the integer results reduced modulo `m`, and `Residue.neg`. The modulus is an index of the type, so residues of different moduli do not mix. `reduce m` maps a natural number to its residue and carries `+` and `*` over (`reduce_add`, `reduce_mul`): a computation with `+` and `*` on residues returns the residue of the integer result, however large the integers in between. A `u32` word only stores the number of a residue (`word`, for `m ≤ 2^32`); no operation on residues is defined as "the `u32` operation".

**Machine wrapping is one modulus.** The `u32` sum and product are the integer results reduced modulo `2^32` (`wrap_add`, `wrap_mul`). Reducing modulo `m` after wrapping gives the residue of every integer exactly when `m` divides `2^32` (`reduce_wrapped_iff`). That statement is about every integer `x`. On operands that are residues (below `m`) the question is only whether the integer result reaches `2^32`: the sum of two residues does for some operands exactly when `m > 2^31`, and the product when `m > 2^16`. Below those bounds "compute in `u32`, then `% m`" is the operation on residues, and the one-product `mul_m` for `m ≤ 2^16` is exactly that form; above them it is a different function, and the negative controls below give residues where it is wrong.

**Which programs, and why these.** The IR has `u32` `+`, `-` and `*` modulo `2^32`, `%`, comparisons with `select`, and constant-bound loops; it has no 64-bit type and no upper half of a product, and WGSL has no `u64`. The set is chosen so that every selected value equals the integer result; the only sums that wrap are the two's complement subtractions described below the table, which wrap on purpose:

| Program | Modulus | Form |
|---|---|---|
| `add_m`, `sub_m`, `neg_m` | every `0 < m < 2^32` | compare, then add or subtract: the sum is `a + b` only where `a < m - b`, and `a - (m - b)` elsewhere |
| `mul_m` (one product) | every `0 < m ≤ 2^16` | `(a * b) % m`; the product is below `2^32` |
| `mul_m` (double-and-add) | every `0 < m < 2^32` | a loop of 32 iterations over the bits of `b`: `r = r + x` modulo `m` where the bit is set, `x = x + x` modulo `m`; no product is formed |
| `pow_m` | every `1 < m ≤ 2^16` | square-and-multiply, a loop of 32 iterations over the bits of the exponent |
| `crt_reconstruct`, `crt_mul` | `m1 * u mod m2 = 1`, `u < m2 ≤ 2^16`, `m1 * m2 ≤ 2^32` (and `m1 ≤ 2^16` for `crt_mul`) | Garner's formula `r1 + m1 * (((r2 - r1) * u) mod m2)` |

A subtraction `x - y` with `y ≤ x` is written `x + (~y + 1)` with the wrapping sum and proven equal to the integer difference (`toNat_add_compl`); `m - y` is `~y + (m + 1)` (`toNat_compl_add`). The wrapping `-` of the IR is not used: its check needs a first operand that reads a variable, which the constant `m` of `m - y` is not, and both differences are proven in the complement form. A `select` evaluates both of its values, so the value that is not chosen may wrap; it is discarded, and the theorems are about the chosen one. The theorems of `add_m`, `sub_m`, `neg_m` and the one-product `mul_m` are stated for all residues of every `m < 2^32` (or `m ≤ 2^16`); for `m = 0` there is no residue (`Fin 0` is empty) and they hold vacuously. A one-product multiplication for moduli above `2^16` (Montgomery or Barrett reduction, or a 64-bit product in two words through `Evidentc.Ir.U64`) is not provided: the double-and-add form covers every modulus with one proof, at the cost given below.

**The ladder.** Double-and-add and square-and-multiply are one program, `ladderProg op init`, over an operation `op`, and one invariant, `iterW_spec`: for an operation that computes `opN` on numbers below `m` with `opN (f i % m) (f j % m) = f (i + j) % m`, after `k` iterations the variables hold `f (y % 2^k) % m`, `f (2^k) % m` and `y / 2^k`. With `f j = a * j` and the sum modulo `m` it is the product; with `f j = a ^ j` and the product modulo `m` it is the power.

**Chinese remainder.** For `Nat.gcd m1 m2 = 1`, two numbers below `m1 * m2` with the same residues are equal (`crt_unique`). The reconstruction takes an inverse `u` of `m1` modulo `m2` as a parameter, with `m1 * u % m2 = 1` as the hypothesis (which implies that the moduli are coprime, `gcd_eq_one_of_inverse`); it returns `x` on the residues of every `x < m1 * m2` (`garner_reconstruct`) and `x mod (m1 * m2)` on the residues of any `x` (`garner_mod`). That an inverse exists for all coprime moduli is not proven here.

**Instance.** `p = 4294967291 = 2^32 - 5` for `add_p`, `sub_p`, `neg_p`, `mul_p`; `m1 = 65521`, `m2 = 65519`, `u = 32760` and `m1 * m2 = 4292870399` for `mul_m1`, `mul_m2`, `pow_m1`, `crt_reconstruct` and `crt_mul` (`instance_moduli`, decided by the kernel). No proof uses the primality of a modulus. The emitted `crt_mul` returns `a * b mod 4292870399` for every two words, where the `u32` product returns `a * b mod 2^32`:

```rust
pub fn crt_mul(a: u32, b: u32) -> u32 {
    let r1 = (a % 65521u32).wrapping_mul(b % 65521u32) % 65521u32;
    let r2 = (a % 65519u32).wrapping_mul(b % 65519u32) % 65519u32;
    let s = r1 % 65519u32;
    let d = if r2 < s { r2.wrapping_add((s ^ 4294967295u32).wrapping_add(65520u32)) } else { r2.wrapping_add((s ^ 4294967295u32).wrapping_add(1u32)) };
    let t = d.wrapping_mul(32760u32) % 65519u32;
    t.wrapping_mul(65521u32).wrapping_add(r1)
}
```

## Theorems

All in `ModularArithmetic/`; `lake env lean Axioms.lean` lists 55 names: 54 depend on axioms among `propext`, `Classical.choice` and `Quot.sound` only (the negative controls decided by `decide +kernel` on `propext` and `Quot.sound`), and one, `instance_moduli`, depends on no axiom.

| Theorem | Statement |
|---|---|
| `reduce_add`, `reduce_mul` | `reduce m (x + y) = reduce m x + reduce m y`, and the same for `*` |
| `reduce_wrapped_iff` | `(∀ x, x % 2^32 % m = x % m) ↔ m ∣ 2^32` |
| `addProg_eval`, `subProg_eval`, `negProg_eval` | for `m < 2^32` and residues `x`, `y`: `(addProg m).eval [word x, word y] = some (word (x + y))`, and the same for `-` and `neg` |
| `mulSmallProg_eval` | for `m ≤ 2^16`: `(mulSmallProg m).eval [word x, word y] = some (word (x * y))` |
| `mulLadderProg_eval`, `mulLadderProg_toNat` | for `m < 2^32`: `(mulLadderProg m).eval [word x, word y] = some (word (x * y))`; for `0 < m`, every word `a` below `m` and every word `b`, the result is `a * b % m` |
| `powSmallProg_toNat` | for `1 < m ≤ 2^16`, every word `a` below `m` and every word `e`: the result is `a ^ e % m` |
| `crt_unique` | `gcd m1 m2 = 1`, `x, y < m1 * m2`, `x % m1 = y % m1`, `x % m2 = y % m2` imply `x = y` |
| `garner_reconstruct`, `garner_mod` | with `m1 * u % m2 = 1` and `0 < m1, m2`: `garner m1 m2 u (x % m1) (x % m2) = x` for `x < m1 * m2`, and `= x % (m1 * m2)` for every `x` |
| `crtReconstructProg_eval` | with `m1 * u % m2 = 1`, `u < m2 ≤ 2^16`, `m1 * m2 ≤ 2^32` and `x < m1 * m2`: the program on the words of `x % m1` and `x % m2` returns the word of `x` |
| `crtMulProg_eval`, `crtMul_instance` | with `m1, m2 ≤ 2^16` too: `(crtMulProg m1 m2 u).eval [a, b] = some (BitVec.ofNat 32 (a.toNat * b.toNat % (m1 * m2)))` for every two words |
| `Poly.reduce_evalNat`, `Poly.garner_evalRes` | for every expression `e` of `+` and `*` over two inputs and constants: `reduce m (e.evalNat x y) = e.evalRes m (reduce m x) (reduce m y)`; with `m1 * u % m2 = 1` and `e.evalNat x y < m1 * m2`, `garner` of the values of `e` in the two channels is `e.evalNat x y` |
| `programs_checked`, `rust_eval`, `wgsl_eval`, `wgsl_noConstArith` | the nine emitted programs pass `Ir.Program.checked`; the Rust and the WGSL AST of a checked program return what the program returns on every argument list |

## Negative controls

Decided by the kernel on concrete inputs (`ModularArithmetic.Controls`, `decide +kernel`):

| Mistake | What happens |
|---|---|
| reduce the wrapped sum, `(a + b) % p` | for `a = b = p - 1` it returns `4294967284`; the sum of the residues is `p - 2`, which `add_p` returns (`naive_add_wrong`) |
| reduce the wrapped product, `(a * b) % m`, for `m = 65537` | for `a = b = 65536` it returns `0`; the product of the residues is `1`, which double-and-add returns (`naive_mul_wrong_65537`), so the bound `m ≤ 2^16` of the one-product form cannot be raised by one |
| the same for `p` | for `a = b = p - 1` it returns `36`; the product is `1` (`naive_mul_wrong_p`) |
| moduli that are not coprime | `0` and `12` are below `6 * 4` and have the same residues modulo `6` and `4` (`noncoprime_collide`) |
| a number outside the range | on the residues of `4292870399 + 5`, `crt_reconstruct` returns `5` (`out_of_range_reduced`) |
| a wrong inverse, `32761` | the residues of `65521` reconstruct `196563` (`wrong_inverse`) |

None of `p`, `65537` and `4292870399` divides `2^32` (`moduli_not_dvd`). Each control is a single input: it shows that a hypothesis is used, not how often it matters.

check.sh adds fourteen mutants of the emitted Rust, each a change inside one function, and requires that the vectors of that function fail and those of every other function pass: `add_p` (the constant of the sum), `sub_p` (the comparison), `neg_p` (the constant), `mul_p` (the number of iterations; the shift of the ladder; `<` changed to `<=` in the sum, which differs only for a second operand at or above `p`), `mul_m1` and `mul_m2` (the modulus), `pow_m1` (the number of iterations), `crt_reconstruct` (the inverse; the multiplier; the reduction `r1 % 65519` dropped, which differs only on the residues `(65520, 0)` of `2146467959`) and `crt_mul` (the modulus of a residue channel; the reduction dropped).

## Parallel realization and conversion cost

What is proven is about values (claim `channels_independent`, `ModularArithmetic.Chain`). For every expression of `+` and `*` over two inputs and constants, the residue of its integer value is its value computed on residues, where every operation reads residues of one modulus only (`Poly.reduce_evalNat`): no carry or other value passes between the residue channels. Evaluating the expression in the two channels and reconstructing once at the end returns the integer value whenever it is below `m1 * m2` (`Poly.garner_evalRes`), and its residue modulo `m1 * m2` otherwise (`Poly.garner_evalRes_mod`). So a chain of `+` and `*` can run each channel as its own element-wise kernel, convert in at the start and out at the end. These theorems are about natural numbers and `Fin m`: no IR program is generated from such an expression, and the only emitted program that composes channels and a reconstruction is `crt_mul`, one product.

What it costs is counted, not timed. `cost.json` is the static count of `u32` operations in the emitted functions (`Evidentc.Cost`; both values of a `select` are counted), checked against the generator by check.sh:

| Step | Operations per call |
|---|---|
| convert a word into two channels | 2 `%` |
| one product in a channel (`mul_m1`) | 1 product, 1 `%` |
| reconstruct (`crt_reconstruct`) | 2 products, 2 `%`, 5 sums, 2 xor, 1 comparison, 1 select |
| `crt_mul` in all | 4 products, 8 `%`, 5 sums, 2 xor, 1 comparison, 1 select |
| `add_p` | 5 sums, 3 xor, 1 comparison, 1 select |
| `mul_p` (32 iterations, no product, no `%`) | 320 sums, 192 xor, 96 comparisons, 96 selects, 32 and, 32 shifts |
| `pow_m1` (32 iterations) | 64 products, 64 `%`, 32 comparisons, 32 selects, 32 and, 32 shifts |

Reading the counts: conversion and reconstruction together are 2 products and 6 `%` around one product per channel, so the channel form pays for itself only over a chain of operations between conversions, not for a single product; and the double-and-add product is two orders of magnitude more operations than a one-product form, the price of covering every modulus without a 64-bit intermediate. No timing was made on a CPU or a GPU, and the WGSL was not run (claims `parallel_speed_unmeasured`, `gpu_values_unknown`): whether the channel form is faster than a wide multiplication on any machine is unknown.

## Claims

The manifest (`lake exe generate manifest`) lists each claim with its status and evidence; the tested ones are verified against what check.sh observed (`tested-claims.txt`).

| Claim | Status |
|---|---|
| `residue_semantics`, `wrapping_is_modulus_2_32` | proven |
| `add_sub_neg_exact`, `mul_small_exact`, `mul_ladder_exact`, `pow_small_exact` | proven |
| `crt_reconstruction`, `crt_kernels_exact`, `channels_independent`, `negative_controls` | proven |
| `rust_lowering_exact`, `wgsl_lowering_exact` | proven |
| `rust_semantics_faithful`, `wgsl_semantics_faithful`, `printers_faithful_rust`, `printers_faithful_wesl` | assumed |
| `rust_output_parses`, `wesl_output_validates`, `cpu_matches_vectors`, `cpu_matches_reference`, `cpu_mutants` | tested (check.sh) |
| `inverse_exists_for_coprime`, `parallel_speed_unmeasured`, `gpu_values_unknown`, `not_covered` | unknown |

## Assumptions on the platform

The proofs end at the Rust and WGSL ASTs of evidentc. That rustc and WGSL implement the emitted subset as those ASTs do (`u32` wrapping sums and products, `%` by a non-zero literal, `^`, `&`, `>>` by a literal, comparisons, `if` and `select`, and a `for` loop of 32 iterations), and that the printers print the ASTs, are assumptions (claims `rust_semantics_faithful`, `wgsl_semantics_faithful`, `printers_faithful_rust`, `printers_faithful_wesl`). The compiled Rust is tested against the vectors of the IR's semantics and against a reference in 64-bit arithmetic; the WGSL is validated by naga and not run.

## Not proven

- That an inverse exists for every pair of coprime moduli, and a program that computes one (`inverse_exists_for_coprime`); modular inverse and division of residues, and Fermat's little theorem.
- A one-product multiplication for moduli above `2^16`: Montgomery or Barrett reduction, or a 64-bit product in two `u32` words.
- A generated program for a chain of `+` and `*` in residue channels: `Poly.garner_evalRes` is about the model, and only the single product `crt_mul` is emitted and proven as a program.
- More than two moduli, and reconstruction of numbers beyond one `u32` word.
- Signed (symmetric) residues, and the primality of any modulus (none is used).
- Any speed: no timing on a CPU or a GPU, and no GPU run of the emitted WGSL.
- Arguments outside the stated ranges (a word that is not below the modulus): the result is not specified.
- The assumptions above on rustc, WGSL and the printers.
- Any cryptographic property. The functions are not constant time.

## Searched before writing

Lean core v4.19.0: `Fin n` with `+`, `-` and `*` modulo `n` (`Init/Data/Fin/Basic.lean`, `Init/Data/Fin/Lemmas.lean`: `Fin.val_add`, `Fin.coe_sub`, `Fin.val_mul`), used as the type of residues; `Nat.gcd` and `Nat.gcd_mul_right_right_of_gcd_eq_one` (`Init/Data/Nat/Gcd.lean`), used for Euclid's lemma; `Nat.mod_pow_succ`, `Nat.mod_mul_right_mod`, `Nat.and_two_pow_sub_one_eq_mod` and the `BitVec.toNat_*` lemmas. Core has neither `Nat.Coprime` nor a Chinese remainder theorem, so coprimality is written `Nat.gcd m1 m2 = 1` and `crt_unique` is proven here. mathlib has `ZMod n`, `Nat.ModEq`, `Nat.chineseRemainder` and `ZMod.chineseRemainder`; this package does not depend on mathlib, and its statements are the ones those would replace. In this repository: `Evidentc/Ir/U64.lean` (a `u64` as two `u32` words, with `mulHi` for the upper word of a product; not used, since no program here forms a wide product), `Evidentc/Ir/Loop.lean` (`Stmt.exec_loop_succ`, used for the ladder), `experiments/overflow-policy` (wrapping, saturating and checked sums of one word: policies for a result that does not fit, where a residue operation has no overflow) and `experiments/conversions` and `experiments/exact-sum` (no residue arithmetic).

## Running

```
bash experiments/modular-arithmetic/check.sh
```

`check.sh` builds evident-std, evidentc and this package (Lean core only, every Lean process under a bound of 3 GiB of resident memory, `scripts/lean-mem.py`), prints the axioms, generates `out/` (Rust, WESL, vectors, manifest, cost), checks the emitted files with rustc and naga, runs `vectors_cpu.rs` and the mutants, and verifies the tested claims. It needs the pinned rustc (`RUSTUP_TOOLCHAIN=1.97.1`) and naga-cli 30.0.2. `out/` and `.lake/` are build output and are not committed.
