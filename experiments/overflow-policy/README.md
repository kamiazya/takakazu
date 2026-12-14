# overflow-policy

Define what a 32-bit sum means when its exact value leaves the type, under four policies, for unsigned (`u32`) and signed (`i32`) operands and for the conversions between them; write each policy as a program of the `u32` IR of the evidentc library; prove that the program computes the policy on every argument; and generate Rust and WESL functions from it through the library's checked lowerings.

| Policy | `u32` sum | `i32` sum | Result |
|---|---|---|---|
| wrapping | `(a + b) mod 2^32` | `(a + b)` reduced into `[-2^31, 2^31)` modulo `2^32` (`Int.bmod`) | one word |
| saturating | `min(a + b, 2^32 - 1)` | `a + b` clamped to `[-2^31, 2^31 - 1]` | one word |
| checked | `a + b` if it is below `2^32`, none otherwise | `a + b` if it is in `[-2^31, 2^31 - 1]`, none otherwise | `[value, ok]`: `[v, 1]` or `[0, 0]` |
| widening | `a + b` exactly, a `u64` | `a + b` exactly, an `i64` | `[lo, hi]`, least significant word first |

The policies are defined on the exact values, in `ℕ` and `ℤ` (`OverflowPolicy/Policy.lean`), with no reference to bits or to a target. All four agree with the exact sum wherever it is in the range (`U32.policies_of_lt`, `I32.policies_of_inRange`) and differ only outside it. The checked sums fail exactly where Lean core's SMT-LIB overflow predicates `BitVec.uaddOverflow` and `BitVec.saddOverflow` hold (`U32.checkedAdd_toNat`, `I32.checkedAdd_toInt`).

## The signed/unsigned boundary

A 32-bit word is read as `u32` by `BitVec.toNat` and as `i32` by `BitVec.toInt` (two's complement). Both targets keep an `i32` in the same 32 bits, so the generated functions take and return `u32` words, and an `i32` crosses the interface as its bits (`x as u32` in Rust, `bitcast<u32>(x)` in WGSL). A conversion between the two types has the same four policies:

| Policy | `u32` to `i32` | `i32` to `u32` |
|---|---|---|
| wrapping | the same bits: `Int.bmod` of the value (`U32.toI32Wrapping_toNat`, from Lean core's `BitVec.toInt_eq_toNat_bmod`) | the same bits: the value modulo `2^32` (`I32.toU32Wrapping_toInt`) |
| saturating | `min(x, 2^31 - 1)`: `select(x < 0x80000000, x, 0x7FFFFFFF)` | `max(x, 0)`: `select(x < 0x80000000, x, 0)` |
| checked | none for `x ≥ 2^31` | none for `x < 0` |
| widening | the value as an `i64` | the value as an `i64` |

Both checked conversions accept exactly the words whose top bit is clear and keep the word (`U32.toI32Checked_eq`, `I32.toU32Checked_eq`), so one function, `sign_cast_checked`, is both (`signCastChecked_toI32`, `signCastChecked_toU32`). The wrapping conversion needs no code. The widening conversions are defined but not lowered.

## The existing IR is the wrapping policy

The IR (`Evidentc/Ir.lean`) has one sum, `Ir.Expr.add`, whose value is the sum modulo `2^32` (`ir_add_wrapping`), and which the lowerings print as `wrapping_add` in Rust and `+` on `u32` in WGSL. On the bits of two `i32` values it is also their wrapping `i32` sum (`u32WrappingAdd_i32`, from `BitVec.toInt_add`). The IR has no saturating, checked or widening operation, no signed type and no optional value; WGSL has no saturating or checked integer built-in and no 64-bit integer. This experiment does not add any to the IR: each policy is an IR expression built from the wrapping sum, comparisons and `select` (`OverflowPolicy/Lower.lean` for `u32`, `OverflowPolicy/Signed.lean` for `i32` and the conversions), so the IR, its check (`Ir.Program.checked`), its lowerings and their theorems stay as they are, and the theorems of the lowerings carry the proofs to Rust and WGSL.

- The `u32` sum `s = x + y` wraps exactly when `s < x` (`add_lt_self_iff`). Saturating: `select(s < x, 0xFFFFFFFF, s)`; checked: `[select(s < x, 0, s), select(s < x, 0, 1)]`; widening: `[s, select(s < x, 1, 0)]`, the carry as the upper word.
- The `i32` sum overflows exactly when both operands have the same sign and the sum the other one (Lean core's `BitVec.saddOverflow_eq`), which is the top bit of `(x ^ s) & (y ^ s)` (`msb_overflow`, `signedOverflow_eval`). On overflow the saturating sum is `(x >> 31) + 0x7FFFFFFF`, which is `0x7FFFFFFF` for a non-negative `x` and `0x80000000` (`-2^31`) for a negative one. The widening sum's upper word is `(x >> 31) * 0xFFFFFFFF + (y >> 31) * 0xFFFFFFFF + carry`, the sign extensions plus the unsigned carry, so that `hi.toInt * 2^32 + lo.toNat` is the exact sum (`i32Widening_eval`).

The theorems of the expressions hold on every environment in which the operand expressions have values (`saturating_eval`, `checked_eval`, `widening_eval`, `i32Saturating_eval`, `i32Checked_eval`, `i32Widening_eval`), so they compose with any operand, not only with parameters.

## Checks removed by a proof

`upper e` (`Lower.lean`) is a bound on the value of `e` read off its syntax: a literal bounds itself, `a & b` is bounded by either operand, `a >> k` by the bound of `a` divided by `2^k`, a `select` by the larger of its values, and every other expression by `2^32 - 1`. `upper_eval` proves the bound sound on every environment. Where the bounds of the two operands sum below `2^32` (`fits`), the sum never wraps, and the lowerings drop the comparison: saturating becomes the plain sum, checked `[x + y, 1]`, widening `[x + y, 0]`. Each lowering has one theorem for both of its forms, so the removal is proven, not trusted; and a bound that does not follow from the syntax is not used. For plain parameters the check is kept (`u32_check_kept`); for the low bytes `a & 255` and `b & 255` it is removed (`byte_check_removed`), and the checked sum of two bytes is never none (`byte_checked_never_fails`). `byte_saturating_add` is the `u8` saturating sum `min(a + b, 255)` of the low bytes, which the tile-pattern experiment writes by hand as `select(s < 256, s, 255)`: here it is the saturating `u32` sum, its check removed by `fits`, then clamped at 255; `byte_saturating_add_full` is the same function with the check kept, and both are proven equal to `min(a + b, 255)` (`byteSaturatingAdd_eval`, `byteSaturatingAddFull_eval`). From `generate wesl`:

```wgsl
fn byte_saturating_add(a: u32, b: u32) -> u32 {
    return select(255u, (a & 255u) + (b & 255u), ((a & 255u) + (b & 255u)) < 256u);
}

fn byte_saturating_add_full(a: u32, b: u32) -> u32 {
    return select(255u, select((a & 255u) + (b & 255u), 4294967295u, ((a & 255u) + (b & 255u)) < (a & 255u)), select((a & 255u) + (b & 255u), 4294967295u, ((a & 255u) + (b & 255u)) < (a & 255u)) < 256u);
}

fn byte_checked_add(a: u32, b: u32) -> array<u32, 2> {
    return array<u32, 2>((a & 255u) + (b & 255u), 1u);
}
```

The analysis is local to one expression, like `Ir.Expr.below32` and `Ir.Expr.nonZero`: a bound held by a variable, a loop invariant or a precondition of the caller is not seen. No range analysis of this IR exists in Lean core (searched: `Init/Data/BitVec`, `Init/Data/Nat`, `Init/Omega`), and this experiment does not depend on mathlib.

## The functions

`generate rust` and `generate wesl` print 13 functions, each from an IR program with the parameters `a` and `b` (or `x`) and an empty body (`OverflowPolicy/Programs.lean`; their theorems and Rust and WGSL ASTs in `OverflowPolicy/Kernel.lean`): `u32_wrapping_add`, `u32_saturating_add`, `u32_checked_add`, `u32_widening_add`, `i32_saturating_add`, `i32_checked_add`, `i32_widening_add`, `u32_to_i32_saturating`, `i32_to_u32_saturating`, `sign_cast_checked`, `byte_checked_add`, `byte_saturating_add` and `byte_saturating_add_full`. Two of them in Rust and WGSL:

```rust
pub fn u32_checked_add(a: u32, b: u32) -> [u32; 2] {
    [if a.wrapping_add(b) < a { 0u32 } else { a.wrapping_add(b) }, if a.wrapping_add(b) < a { 0u32 } else { 1u32 }]
}

pub fn i32_saturating_add(a: u32, b: u32) -> u32 {
    if (((a ^ a.wrapping_add(b)) & (b ^ a.wrapping_add(b))) >> 31u32) == 0u32 { a.wrapping_add(b) } else { (a >> 31u32).wrapping_add(2147483647u32) }
}
```

```wgsl
fn u32_checked_add(a: u32, b: u32) -> array<u32, 2> {
    return array<u32, 2>(select(a + b, 0u, (a + b) < a), select(1u, 0u, (a + b) < a));
}

fn i32_saturating_add(a: u32, b: u32) -> u32 {
    return select((a >> 31u) + 2147483647u, a + b, (((a ^ (a + b)) & (b ^ (a + b))) >> 31u) == 0u);
}
```

A checked failure: `u32_checked_add(0xFFFFFFFF, 1)` returns `[0, 0]`, where the wrapping sum is `0`, the saturating sum `0xFFFFFFFF` and the widening sum `[0, 1]` (`u32_checked_fails`); `i32_checked_add` fails on `i32::MAX + 1` and on `i32::MIN + (-1)`, and `sign_cast_checked` on `0x80000000` and on `-1` (`i32_checked_fails`, `cast_checked_fails`, by `decide`). The Rust test (`vectors_cpu.rs`) decodes `[0, 0]` to `None` and compares with the standard library's `checked_add`, which returns `None` on the same arguments.

The sums are written as expression trees, so `a + b` is printed at each use; the static cost (`cost.json`, `Evidentc.Cost`) counts each. Per call, in both targets: wrapping 1 `+`; `u32` saturating 2 `+`, 1 comparison and 1 `select`; `u32` checked 3 `+`, 2 comparisons and 2 `select`s; `u32` widening 2 `+`, 1 comparison and 1 `select`; `i32` saturating 4 `+`, 2 xor, 1 and, 2 shifts, 1 comparison and 1 `select`; `i32` checked 5 `+`, 4 xor, 2 and, 2 shifts, 2 comparisons and 2 `select`s. With the check removed, the byte sum costs 2 `+`, 4 and, 1 comparison and 1 `select` (`byte_saturating_add`) against 4 `+`, 10 and, 3 comparisons and 3 `select`s with it kept (`byte_saturating_add_full`), and `byte_checked_add` 1 `+` and 2 and. Rust's own `saturating_add` and `checked_add` are not used, so their cost is not measured; that is a static count, not a benchmark.

## What is proven, tested and assumed

| Claim | Status | Evidence |
|---|---|---|
| The policies agree with the exact sum in range; checked fails exactly on `uaddOverflow`/`saddOverflow` | proven | `U32.policies_of_lt`, `I32.policies_of_inRange`, `U32.checkedAdd_toNat`, `I32.checkedAdd_toInt` |
| The boundary: bit casts are the wrapping conversions, the checked conversions accept the words below `2^31` | proven | `U32.toI32Wrapping_toNat`, `I32.toU32Wrapping_toInt`, `U32.toI32Checked_eq`, `I32.toU32Checked_eq` |
| `Ir.Expr.add` is the wrapping policy, for `u32` and for the bits of `i32` | proven | `ir_add_wrapping`, `u32WrappingAdd_i32` |
| The expressions compute the policies on every environment | proven | `saturating_eval`, `checked_eval`, `widening_eval`, `i32Saturating_eval`, `i32Checked_eval`, `i32Widening_eval`, `toI32Saturating_eval`, `toU32Saturating_eval`, `castChecked_toI32`, `castChecked_toU32` |
| Each of the 13 programs passes the IR check and returns its policy on every argument | proven | `programs_checked` (`decide` on the checks of the expressions, after `prog2_checked` and its siblings reduce the check of a program to them), `u32CheckedAdd_eval` and the other `*_eval` theorems of `Kernel.lean` |
| `upper` is sound, and the lowerings without the check compute the same policy where `fits` holds | proven | `upper_eval`, `fits_sum`, `u32_check_kept`, `byte_check_removed`, `byte_checked_never_fails` |
| A checked failure returns `[0, 0]` | proven | `u32_checked_fails`, `i32_checked_fails`, `cast_checked_fails` (`decide`) |
| The Rust and WGSL ASTs return what the programs return; for `u32_checked_add` and `i32_saturating_add`, their policy | proven | `rust_eval`, `rustArray_eval`, `wgsl_eval`, `wgslArray_eval` (from `Evidentc.Ir.Program.toRust?_eval` and its siblings), `u32CheckedAdd_targets`, `i32SaturatingAdd_targets` |
| The AST semantics agree with rustc and WGSL on the emitted subset; `as` and `bitcast` keep the bits of an `i32` | assumed | Rust reference, WGSL specification (manifest claims `rust_semantics_faithful`, `wgsl_semantics_faithful`, `signed_bits_assumed`) |
| The printers print the ASTs | assumed | not proven; rustc and naga accept the output |
| The compiled Rust equals the vectors and the standard library's `wrapping_add`, `saturating_add`, `checked_add`, `u64`/`i64` sums, `try_from` and `u8::saturating_add` | tested | `vectors_cpu.rs`: 55250 vectors and 2^24 argument pairs |
| On Mesa lavapipe, the WGSL functions equal the Rust functions on every result word | tested | `experiments/gpu-conformance/run-overflow-policy.sh`, record `records/overflow-policy.json` (claim `cpu_gpu_agreement`) |
| The WGSL functions on other drivers or GPU hardware | unknown | not tested |
| Other operations (subtraction, multiplication, shifts, division), other widths, widening conversions in code, and a policy chosen per operation inside a larger model | unknown | not defined or lowered here (claim `other_operations`) |

None of the proofs uses `bv_decide`, so none trusts the Lean compiler through `Lean.ofReduceBool`; `check.sh` fails if one does. The proofs reduce words to natural numbers (`toNat`, `toInt`) and close the arithmetic with `omega`. The modules are split, and the identifier rule of the check (`Target.validName`, which compares a name with every keyword of both targets) is decided once per parameter name, so that every Lean process of the build stays within the bound of 3 GiB of resident memory that `check.sh` sets.

## Checks

`bash experiments/overflow-policy/check.sh` builds the proofs with every Lean process limited to 3 GiB of resident memory (`scripts/lean-mem.py`, which stops the command as soon as one of its processes is over the bound). As a negative control, three mutated programs must each pass the IR check and be refuted on known arguments by evaluation in the kernel: the checked `u32` sum with its check dropped without a bound (`[a + b, 1]`), the saturating `i32` sum with the unsigned test `a + b < a` in place of the signed one, and the checked sum that the lowering `checkedWith` builds with the bound test of `fits` written with `<=` in place of `<` (operands `a & 0xFFFFFFFF` and `b & 1`, whose bounds sum to `2^32`: the mutated test removes the comparison, which `fits` keeps). It prints the axioms of the theorems, generates the Rust, the WESL, the vectors and the manifest, compares the static cost with `cost.json`, compiles the Rust with rustc and validates the WESL with naga (`scripts/check-generated.sh`), checks the vectors against a Python implementation of the policies (`check_vectors.py`, which also requires the vectors to include a failing and a passing argument of each checked function, both saturation bounds and each upper word of the widening sums, and no failure of `byte_checked_add`), runs the compiled Rust functions on the vectors and against the standard library on 2^24 pseudo-random argument pairs (`vectors_cpu.rs`), and verifies the tested claims of the manifest (`tested-claims.txt`).

The vectors (`generate vectors`, lines `name args = results`) are, for each function, every pair (or every value) of 14 edge values (the ends of the `u32`, `i32` and byte ranges and their neighbours), then 4096 arguments from a SplitMix64 sequence; `generate vectors` fails unless each program returns its policy, computed from the definitions of `Policy.lean`.

The GPU run is by hand: `bash experiments/gpu-conformance/run-overflow-policy.sh` (after this check, which leaves the generated files in `out/`) calls the 13 WGSL functions from one compute entry on Mesa lavapipe and compares every result word with the Rust functions, with two negative controls (see the README of `experiments/gpu-conformance`). Its record is `experiments/gpu-conformance/records/overflow-policy.json`, which the claim `cpu_gpu_agreement` names and `check.sh` verifies.

The claims about the generated code, each with its status, evidence and scope, are in the manifest (`lake exe generate manifest`); `check.sh` verifies the tested ones against what it and the GPU record observed.
