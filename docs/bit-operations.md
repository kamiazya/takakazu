# Bitwise operations and bit counts in the IR

The `u32` IR of evidentc (`Evidentc/Ir.lean`) has the bitwise operations xor, and, or and complement, shifts and rotation by a constant, and shifts by an amount that the check proves below 32 (`Ir.Expr.below32`). With them a program can extract and set bit fields, test flags, keep a small set in one word, and compare the four bytes of a word at once (SWAR, SIMD within a register; `experiments/swar-byte-eq`). This document records which bit operations the IR provides, and decides whether it also provides a population count and a count of trailing zeros.

## Sources

Both were read for this document, and the descriptions below are paraphrases, not quotations.

- **WGSL:** W3C Candidate Recommendation Draft of 28 November 2026, <https://www.w3.org/TR/2026/CRD-WGSL-20261128/>. Sections used: § 8.10 Bit Expressions, § 8.19 Expression Grammar Summary (`bitwise_expression`), § 14.4.4 Internal Layout of Values, § 17.5.14 `countOneBits`, § 17.5.15 `countTrailingZeros` and § 17.5.30 `firstTrailingBit`.
- **Rust:** the Rust reference of Rust 1.97.1, Arithmetic and Logical Binary Operators and Negation operators, and the documentation of the primitive type `u32` in the standard library of Rust 1.97.1, <https://doc.rust-lang.org/1.97.1/std/primitive.u32.html>: the methods `count_ones` and `trailing_zeros`.

## And, or and complement

Both targets define the three operations on every pair of `u32` values, with the meaning of `BitVec 32`: `a & b`, `a | b` in both, and the complement `!a` in Rust and `~a` in WGSL (§ 8.10). None of them can overflow, so WGSL gives them a value on constant operands too, and the IR puts no condition on their operands (`Ir.Expr.checked`). WGSL's grammar does not let `^`, `&` and `|` be mixed without parentheses (§ 8.19); the printers put parentheses around every operand that is itself a binary operation.

The IR has `Expr.and`, `Expr.or` and `Expr.not`, evaluated as `&&&`, `|||` and `~~~` of `BitVec 32`. `&` and `|` are lowered to the same operator in Rust and WGSL. The complement is lowered to `a ^ 0xFFFFFFFF` in both, which is the complement for every `a` (`Evidentc.Ir.not_eq_xor_allOnes`, from `BitVec.xor_allOnes` of Lean core): the target ASTs then need no unary operator, and the lowering theorems of the existing `^` cover it. `Ir.Program.toRust_eval` and `Ir.Program.toWgsl_eval` hold for every checked program with these operations, and constant folding (`Evidentc/Ir/Rewrite.lean`) folds them.

A word of an `array<u32>` in a buffer holds the bytes at its offsets `4k` to `4k + 3` in little-endian order (§ 14.4.4): byte `i` of the word is bits `8i` to `8i + 7`. A model of bytes packed in words, such as the SWAR byte comparison, states its byte order in those terms (`SwarByteEq.byteOf`, `SwarByteEq.byteOf_pack`).

## Population count and count of trailing zeros

Counting characters or set bits needs a population count: the number of bytes of a word that equal a given byte is the population count of the mask that `byte_eq_mask` returns. Walking the set bits of a mask needs the count of trailing zeros: the index of the first match is the count of trailing zeros of that mask.

What the targets promise:

| Function | Rust | WGSL |
|---|---|---|
| population count | `x.count_ones()`: the number of ones in the binary representation of `x` (`u32`; `0` for `0`, `32` for `u32::MAX`) | `countOneBits(x)`: the number of 1 bits in the representation of `x` (§ 17.5.14) |
| count of trailing zeros | `x.trailing_zeros()`: the number of trailing zeros in the binary representation of `x` (`u32`; the documentation's example gives `32` for `0`) | `countTrailingZeros(x)`: the number of consecutive 0 bits starting from the least significant bit of `x` (§ 17.5.15), which is `32` for `0` by that definition |

Both targets define both functions on every `u32` value, with one result and no rounding or precision note, and the results agree with each other, including at `0`.

### Decision

Both are needed. The IR does not have them yet; it will provide them as operations of its own, added with the first model that uses them (below), lowered to the targets' functions above (way (a) of [transcendentals.md](transcendentals.md): a platform function whose specification states what it computes). The reasons:

1. **The meaning is exact on both targets.** Unlike `exp` or `sin`, these functions are specified as exact integer results on every input, so a lowering to them needs no tolerance and no domain condition, only the assumed claim that a compiler and a driver implement the specification, as for `^` and `+`.
2. **The IR can say it precisely.** The semantics of each is a function of `BitVec 32` with a value everywhere: the number of set bits, and the number of trailing zero bits (`32` for `0`). A lowering proof needs nothing beyond the target semantics stating the same function.
3. **A program built from other operations costs more and proves less directly.** A population count written with shifts, masks and `+` takes many operations per word (the IR has no subtraction, so the usual SWAR form also needs complements), and a count of trailing zeros can then be written as the population count of `!x & (x - 1)` (a standard identity, not proven here). Each such program would need its own equivalence proof, and it hides from drivers an operation that GPUs and CPUs commonly provide as one instruction (not checked here for any particular hardware).

The operations are added together with the first model that counts or walks bits, so that each comes with a model that uses it, its lowering proofs, and a GPU conformance run, as `and`, `or` and the complement came with the SWAR byte comparison. Until then, a model that needs them is not modelled.

Not decided here: the count of leading zeros (`leading_zeros`, `countLeadingZeros`) and the position of the first set bit (`firstTrailingBit`, which WGSL defines as `0xFFFFFFFF` for `0`, unlike the count of trailing zeros); they are judged on the same grounds when a model needs them.
