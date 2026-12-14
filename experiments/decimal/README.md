# decimal

Decimal values: a specification of decimal fixed-point arithmetic (scale, rounding and overflow) and of finite decimal floating point, with a proven subset of the arithmetic and of the conversions under explicit representability bounds, and four decimal fixed-point operations on an `i32` word emitted as Rust and WESL from the evidentc IR. The proofs use Lean core, evidentc, `experiments/fixed-point` and `experiments/overflow-policy` only; they are about `Int` and `Nat`, with the powers of ten multiplied out.

Nothing here is evidence of compliance with any financial, accounting, tax or regulatory standard, or of fitness for monetary computation.

## Why decimal

A binary fixed-point or floating-point value is a dyadic rational `m / 2^k`. For every `a` that `5` does not divide, `a / 10` is none of them: `10 · m ≠ a · 2^k` for every integer `m` and every `k` (`not_dyadic`), so `0.1`, `0.2` and `0.3` have no exact binary representation of any width (`tenth_not_dyadic`), and no binary32 word has such a magnitude (`binary32_no_tenth`). In the binary32 model of the evidentc library the literal `0.1` is the word `0x3DCCCCCD`, above `1/10`; the rounded sum `0.1 + 0.2` happens to be the word of the literal `0.3`, and the rounded sums `0.3 + 0.4` and `0.1 + 0.6` are not the word of the literal `0.7` (`binary32_tenth`). A decimal value of scale 1 holds the tenths as the integers `1`, `2`, `3`, and those sums are exact (`tenths_exact`). Nothing is stated about binary64.

## Design

**Decimal fixed-point** (`Decimal.Fixed`). A format has a width `w` and a scale `s`. A value is an integer `n` with `-2^(w-1) ≤ n ≤ 2^(w-1) - 1`, which denotes `n / 10^s`. The scale belongs to the format, not to the value.

- *Overflow* is explicit. Every operation returns `Option Int`: the specified result when it is in the range and `none` exactly when it is not (`Format.checked_none_iff`, `Format.checked_some_iff`). Nothing wraps or saturates. The range and the checked policy are those of `experiments/fixed-point` for a signed word with no fractional bits.
- *Rounding* happens in two operations only, and each takes its mode as an argument (`floor`, `trunc`, `nearestEven`, the modes of `FixedPoint.divRound`): `mul` rounds the exact product, which has the scale `2s`, back to the scale `s`; `rescale` to a smaller scale rounds the quotient by a power of ten.
- `add`, `sub`, `rescale` to a larger scale, `ofInt`, and the conversions from and to digit lists (`ofNumeral`, `toNumeral`; a numeral is a sign and a list of digits, least significant first) do not round: they are exact or fail.

**Finite decimal floating point** (`Decimal.Float`). A number is a coefficient `c` and an exponent `e`, and denotes `c · 10^e`. A format has a precision `p` (`|c| < 10^p`) and an exponent range. One value has several representations (`1 · 10^0 = 10 · 10^-1`), its cohort; equality of values is `DFloat.Equiv`, decidable and an equivalence relation, and finer than structural equality (`DFloat.cohort_not_eq`). The sum aligned to the smaller exponent is exact, and the sum in a format is that number or `none` (`Ctx.add`); `roundTo p` rounds a coefficient of any length to `p` digits, to nearest with ties to even, and `Ctx.round` and `Ctx.mul` fail when the exponent leaves the range. There are no infinities, NaNs, signed zeros, subnormal numbers or bit encodings. This part is a model with theorems; no code is generated from it.

**The two compared.**

| | Decimal fixed-point | Finite decimal floating point |
|---|---|---|
| Value | `n / 10^s`, `s` fixed by the format | `c · 10^e`, `e` stored with the value |
| Representations of one value | one | several (a cohort); equality needs alignment |
| Sum | integer sum; exact or `none` (`Format.add_exact`, `Format.add_none_iff`) | alignment to the smaller exponent, then the same (`DFloat.addExact_scaled`, `Ctx.add_none_iff`); it can fail where another member of the cohort would fit |
| Product | exact product divided by `10^s`, one rounding, error at most half of `10^-s` with nearest-even (`Format.mul_some`) | exact product rounded to `p` digits, error at most half a unit in the last place of the result (`Ctx.mul_some`) |
| Representability bound | `-2^(w-1) ≤ n ≤ 2^(w-1) - 1`: an absolute range, a fixed absolute resolution | `|c| < 10^p`, `emin ≤ e ≤ emax`: a fixed number of digits, a relative resolution |
| Stored as | one integer word | a coefficient and an exponent |
| Emitted here | four operations on an `i32` | nothing |

**Programs** (`Decimal.Kernel`). The stored word is an `i32`, held as its two's complement bits in a `u32`, and the formats are `dec2 = ⟨32, 2⟩` (hundredths, from `-21474836.48` to `21474836.47`) and `dec4 = ⟨32, 4⟩`. A checked result is two words `[value, ok]`: `[v, 1]` for a value and `[0, 0]` for an overflow. The IR has `u32` operations only and WGSL has no 64-bit integer, so nothing uses one.

| Function | What it computes |
|---|---|
| `dec2_add` | `Format.add`: the checked `i32` sum of `experiments/overflow-policy`, unchanged |
| `dec2_mul` | `Format.mul` with `nearestEven`: the product of the magnitudes in two `u32` words (`Evidentc.Ir.U64.mulHiExpr`), divided by `100` by long division in base `2^16` (four `u32` divisions), rounded from the remainder, checked against the sign's half of the range, and signed |
| `dec4_to_dec2` | `Format.rescale 4 dec2` with `nearestEven`: one `u32` division of the magnitude; it cannot fail |
| `dec2_to_dec4` | `Format.rescale 2 dec4`: the wrapping product by `100`, accepted when the magnitude is at most `21474836` |

Rounding the magnitude to nearest-even and then applying the sign is nearest-even on the signed product, since that rounding is symmetric (`divRound_nearestEven_neg`). The emitted `dec4_to_dec2`:

```rust
pub fn dec4_to_dec2(x: u32) -> [u32; 2] {
    let m = (x ^ (x >> 31u32).wrapping_mul(4294967295u32)).wrapping_add(x >> 31u32);
    let q = m / 100u32;
    let r = m % 100u32;
    let n = q.wrapping_add(if 100u32 < r.wrapping_add(r) { 1u32 } else { if r.wrapping_add(r) == 100u32 { q & 1u32 } else { 0u32 } });
    [(n ^ (x >> 31u32).wrapping_mul(4294967295u32)).wrapping_add(x >> 31u32), 1u32]
}
```

## Theorems

All in `Decimal/`; `lake env lean Axioms.lean` lists 72 names: 61 depend on axioms among `propext`, `Classical.choice` and `Quot.sound` only, and 11 depend on no axiom (among them the concrete instances of `Decimal.Examples`, decided by `decide +kernel`). None depends on `Lean.ofReduceBool`.

| Theorem | Statement |
|---|---|
| `not_dyadic`, `tenth_not_dyadic`, `binary32_no_tenth` | for `a % 5 ≠ 0`, every integer `m` and every `k`: `10 · m ≠ a · 2^k`; in particular for `a = 1, 2, 3`, and for the magnitude of every binary32 word in units of `2^-149` |
| `Format.checked_none_iff`, `Format.checked_some_iff` | `checked n = none ↔ ¬InRange n`, and `checked n = some v ↔ InRange n ∧ v = n` |
| `Format.add_exact`, `Format.add_none_iff`, `Format.add_some` (and `sub_`) | `add a b = some (a + b)` when `a + b` is in the range, `none` exactly otherwise; a result is the true sum |
| `Format.mul_some` | a product `q` is `divRound m (a · b) 10^s`, in the range, with `2 · |a · b - q · 10^s| ≤ h · 10^s` (`h = 1` for `nearestEven`, `2` for `floor` and `trunc`), for all operands |
| `Format.mul_of_bound`, `Format.mul_none_iff` | if `-2^(w-1) · 10^s ≤ a · b ≤ (2^(w-1) - 1) · 10^s` the product is a value, with every mode; it is `none` exactly when the rounded product is outside the range |
| `Format.mul_exact`, `Format.mul_tie_even` | when `10^s` divides `a · b`, `q · 10^s = a · b`; on a tie, `nearestEven` returns an even `q` |
| `Format.rescale_up`, `Format.rescale_up_none_iff` | to a larger scale: `v · 10^s = n · 10^s'`, and `none` exactly when `n · 10^(s' - s)` is outside the range |
| `Format.rescale_down`, `Format.rescale_down_total` | to a smaller scale, with `d = 10^(s - s')`: `2 · |n - v · d| ≤ h · d`; it never fails on a value in the range of the target |
| `Format.ofInt_some`, `Format.ofInt_none_iff` | the conversion from an integer `i` is `i · 10^s`, `none` exactly when that is outside the range |
| `ofDigits_digits`, `Format.ofNumeral_toNumeral`, `Format.ofNumeral_exact` | reading the digits of `n` gives `n`; reading the numeral of a value of the format gives the value; every numeral of `k` digits with `10^k ≤ 2^(w-1)` (`k = 9` for `w = 32`) is read exactly |
| `DFloat.equiv_iff`, `equiv_refl`, `equiv_symm`, `equiv_trans`, `equiv_same_exp`, `equiv_cohort` | equality of values is an equivalence relation, the same at every common exponent, equality of coefficients at equal exponents, and holds between `c · 10^k` at `e` and `c` at `e + k` |
| `DFloat.addExact_scaled`, `Ctx.add_some`, `Ctx.add_none_iff`, `Ctx.add_aligned` | the aligned sum has the value of the sum; the sum in a format is a number of the format with that value, and `none` exactly when its coefficient has more than `p` digits |
| `DFloat.roundTo_spec`, `Ctx.round_some`, `Ctx.mul_some` | for `p ≥ 1`, the rounded `z` has `|z.coeff| < 10^p`, an exponent not below the input's, and `2 · |x.coeff - z.coeff · 10^(z.exp - x.exp)| ≤ 10^(z.exp - x.exp)` |
| `Ctx.round_none_iff` | `C.round x = none` exactly when the exponent of `roundTo C.prec x` is below `emin` or above `emax` |
| `decAdd_eval`, `decAdd_targets` | `dec2_add` returns the words of `Format.add` on every pair of words, and so do its Rust and WGSL ASTs |
| `programs_checked`, `targets_eval` | the four programs pass the IR check, and the Rust and WGSL ASTs of each return what the program returns on every argument list |
| `programs_known` | on 24 argument pairs and 20 arguments, `dec2_mul`, `dec4_to_dec2` and `dec2_to_dec4` return what the model specifies (a statement about those arguments only) |

`Decimal.Examples` fixes concrete instances by `decide +kernel`: the ends of the range for the sum and the product, ties of the product and of the rescaling with each mode (`0.05 · 0.10` rounds to `0.00` and `0.15 · 0.10` to `0.02` with `nearestEven`; `floor` and `trunc` give other values, so the modes are distinguishable), conversions from digits, and seven-digit decimal floating point (`0.1 + 0.2 = 0.3`, a sum that needs eight digits fails, ties round to even, a carry out of `9999999`, an exponent overflow).

## Negative controls

check.sh mutates the emitted Rust seven times and requires that `vectors_cpu.rs` fail on the vectors each time: `dec2_mul` rounding ties up instead of to even, never rounding up, without the range check of the low word, and without the check of the high word; `dec4_to_dec2` rounding ties up; `dec2_to_dec4` with the scale factor `10`, and with a bound that is one too large. The requirement checker must report `mul_rescale_programs_all_arguments` as unmet when it is required proven, and a manifest with a changed count must fail the verification of the tested claims.

## Target feasibility

Decimal fixed-point in an `i32` fits both targets with `u32` operations only. `cost.json` is the static count of operations in the emitted functions (`Evidentc.Cost`; both values of a `select` are counted), checked against the generator by check.sh; the counts are the same for Rust and WGSL:

| Function | Operations per call |
|---|---|
| `dec2_add` | 5 sums, 4 xor, 2 and, 2 shifts, 2 comparisons, 2 selects |
| `dec2_mul` | 10 products, 4 divisions, 4 remainders, 13 sums, 43 shifts, 5 or, 4 xor, 1 and, 6 comparisons, 6 selects |
| `dec4_to_dec2` | 1 division, 1 remainder, 2 products, 5 sums, 4 shifts, 2 xor, 1 and, 2 comparisons, 2 selects |
| `dec2_to_dec4` | 2 products, 1 sum, 2 shifts, 1 xor, 2 comparisons, 2 selects |

The sum costs what a checked `i32` sum costs. The product is the expensive operation: without a 64-bit type, the 64-bit product takes ten `u32` products and its division by `10^s` four `u32` divisions, and that form needs `10^s ≤ 2^16`, a scale of at most 4. An `i64` word would need a 128-bit product in four `u32` words on WGSL and is not attempted. Decimal floating point adds an exponent, alignment and digit counting to every operation; no program is written for it, so its cost on either target is not known. The counts are not timings: no timing was made on a CPU or a GPU, and the WGSL was validated by naga, not run.

## Claims

The manifest (`lake exe generate manifest`) lists each claim with its status and evidence; the tested ones are verified against what check.sh observed (`tested-claims.txt`).

| Claim | Status |
|---|---|
| `tenth_not_dyadic` | proven |
| `fixed_overflow_explicit`, `fixed_add_sub_exact`, `fixed_mul_rounded`, `fixed_rescale`, `fixed_conversions` | proven |
| `float_cohorts`, `float_add_exact`, `float_round` | proven |
| `add_program_proven`, `lowering_exact_rust`, `lowering_exact_wesl`, `programs_known_arguments` | proven |
| `programs_match_model`, `reference_matches_python`, `cpu_matches_reference`, `cpu_mutants`, `rust_output_parses`, `wesl_output_validates` | tested (check.sh) |
| `signed_bits_assumed_rust`, `signed_bits_assumed_wesl`, `rust_semantics_faithful`, `wgsl_semantics_faithful`, `printers_faithful_rust`, `printers_faithful_wesl` | assumed |
| `mul_rescale_programs_all_arguments`, `gpu_values`, `decimal_floating_point_code`, `other_operations`, `financial_compliance` | unknown |

What is tested: the IR programs against the model on the vectors (every pair, or every value, of 38 edge values, and 4096 pseudo-random pairs in four families: uniform words, products around the overflow bound, ties, small magnitudes); the vectors against Python's `decimal` module, which shares no code with the Lean model; and the compiled Rust against the vectors and against a reference written with `i32::checked_add` and `i128` arithmetic on `2^24` pseudo-random pairs. These are finitely many inputs and say nothing about the others.

## Assumptions on the platform

The proofs end at the Rust and WGSL ASTs of evidentc. That rustc and WGSL implement the emitted subset as those ASTs do, that the printers print the ASTs, and that an `i32` passes to and from the functions as its two's complement bits (`as` in Rust, `bitcast` in WGSL) are assumptions (claims `rust_semantics_faithful`, `wgsl_semantics_faithful`, `printers_faithful_rust`, `printers_faithful_wesl`, `signed_bits_assumed_rust`, `signed_bits_assumed_wesl`).

## Not proven

- That `dec2_mul`, `dec4_to_dec2` and `dec2_to_dec4` return what `Format.mul` and `Format.rescale` specify on every argument (`mul_rescale_programs_all_arguments`): the long division in base `2^16`, the rounding of the magnitude and the range check are tested and decided on known arguments only. Only `dec2_add` is proven as a program.
- Any code for decimal floating point: `DFloat` and `Ctx` are a model. The encodings of IEEE 754-2008 decimal32, decimal64 and decimal128, their special values, flags and the rest of their arithmetic are neither implemented nor modelled. A canonical member of a cohort is not defined, and that `roundTo` drops the least possible number of digits is not proven.
- Normalization in `Ctx.round` and `Ctx.mul`: they fail on a representation whose exponent is outside the range even when another member of its cohort would fit. With seven digits, `⟨1000000, emin - 1⟩` rounds to `none`, although `⟨100000, emin⟩` has the same value and is a number of the format.
- That the "digits" of a numeral are digits: `Format.ofNumeral` does not reject an entry of ten or more (`[15]` denotes `15`). Only `Format.ofNumeral_exact` assumes digits below ten.
- A meaning for the width `0`: the bounds are written with `w - 1` on natural numbers, so the width `0` has the range `[-1, 0]` of the width `1`. "For every width" in the theorems includes that width, which is not a word.
- Which side of the exact result `floor` and `trunc` return, as theorems of this package: `Format.mul_some` and `Format.rescale_down` bound both by one unit and do not tell them apart. `FixedPoint.divRound_floor_spec` and `FixedPoint.divRound_trunc_spec` of `experiments/fixed-point` do, for the quotient that `mul` and `rescale` are defined by.
- That `Evidentc.Binary32.units` is the magnitude of a binary32 word: `binary32_no_tenth` is `not_dyadic` at `k = 149` applied to it, and relies on that definition of the evidentc library.
- Division, remainder, square root and comparison of decimal values; subtraction, the directed roundings and rescalings between other scales as code (they are in the model); words other than `i32`; saturating or wrapping decimal arithmetic; half-up and half-down rounding; conversions between decimal and binary32.
- Parsing and printing of strings: a numeral is a sign and a digit list; characters, the decimal point, leading zeros and malformed input are not modelled.
- Statements about rationals as such: every bound is stated on integers with the powers of ten multiplied out.
- Anything about binary64.
- Any speed, and the values that the WGSL computes on a GPU (`gpu_values`): no GPU run was made.
- The assumptions above on rustc, WGSL, the printers and the casts.
- Compliance with any financial, accounting, tax or regulatory standard (`financial_compliance`). The rounding rules, scales and overflow behaviour that such a use requires are not assessed.

## Searched before writing

Lean core v4.19.0: `Nat.toDigits` (`Init/Data/Repr.lean`) returns characters and has no lemma that relates it to the number, so `digits` and `ofDigits` are defined here; `Std.Internal.Rat` has no lemmas, so bounds are stated on integers. mathlib has `Nat.digits` and `Nat.ofDigits` (`Mathlib/Data/Nat/Digits.lean`), the same functions for the base `10`; this package does not depend on mathlib, and its definitions are the ones those would replace. No decimal fixed-point or decimal floating-point type was found in Lean core. In this repository: `experiments/fixed-point` (`FixedPoint.divRound` for a general positive divisor with its error theorems, and the range and checked policy of a signed word; reused, not redefined), `experiments/overflow-policy` (the checked `i32` sum as an IR program with its proof and the lowering of two-word results; reused), `Evidentc/Ir/U64.lean` (the upper word of a `u32` product; reused) and `Evidentc/Target/Binary32.lean` (the binary32 model of `binary32_tenth`).

## Running

```
bash experiments/decimal/check.sh
```

`check.sh` builds evident-std, evidentc and this package with the two experiments it requires (no mathlib, every Lean process under a bound of 3 GiB of resident memory, `scripts/lean-mem.py`), prints the axioms, generates `out/` (Rust, WESL, vectors, manifest, cost), compares the vectors with Python's `decimal` module, checks the emitted files with rustc and naga, runs `vectors_cpu.rs` and the mutants, and verifies the tested claims. It needs the pinned rustc (`RUSTUP_TOOLCHAIN=1.97.1`) and naga-cli 30.0.2. `out/` and `.lake/` are build output and are not committed.
