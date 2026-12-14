# swar-byte-eq

Generate, from a Lean model, a function that finds which bytes of a packed `u32` word equal a given byte, as Rust and WESL functions:

```rust
pub fn byte_eq_mask(w: u32, c: u32) -> u32
```

```wgsl
fn byte_eq_mask(w: u32, c: u32) -> u32
```

The word `w` holds four bytes in little-endian order: byte `i` is bits `8i` to `8i + 7`. That is the order in which a `u32` of an `array<u32>` in a WGSL buffer holds the bytes at its offsets `4k` to `4k + 3` (§ 14.4.4 Internal Layout of Values of the WGSL specification, W3C Candidate Recommendation Draft, 28 November 2026). Bit `i` of the result (`i` from 0 to 3) is set exactly when byte `i` equals the low byte of `c`; bits 4 to 31 are zero. The same shape finds a zero byte (the end of a C string) and, with other constants, classifies the bytes of a word.

## The program

The function compares the four bytes at once, within one word (SWAR, SIMD within a register), with the bitwise and, or and complement of the IR of the evidentc library (`Evidentc/Ir.lean`; which bit operations the IR has, and why, is in [docs/bit-operations.md](../../docs/bit-operations.md)):

1. `t = w ^ ((c & 0xFF) * 0x01010101)`: a byte of `t` is zero exactly where the byte of `w` equals the byte.
2. `m = !(((t & 0x7F7F7F7F) + 0x7F7F7F7F) | t | 0x7F7F7F7F)`: the high bit of a byte of `m` is set exactly where that byte of `t` is zero. The low seven bits of a byte, plus `0x7F`, are at most `0xFE`, so no carry crosses into the next byte, and no byte gives a false positive (unlike the shorter test `(t - 0x01010101) & !t & 0x80808080`, whose borrow marks a byte `0x01` above a zero byte).
3. The four high bits, bits 7, 15, 23 and 31 of `m`, are moved to bits 0 to 3.

The lowerings print it as follows (from `generate rust` and `generate wesl`, the doc comments left out). The complement becomes `^ 4294967295` in both targets (`Evidentc.Ir.not_eq_xor_allOnes`):

```rust
pub fn byte_eq_mask(w: u32, c: u32) -> u32 {
    let t = w ^ (c & 255u32).wrapping_mul(16843009u32);
    let m = (((t & 2139062143u32).wrapping_add(2139062143u32) | t) | 2139062143u32) ^ 4294967295u32;
    (((m >> 7u32) & 1u32) | ((m >> 14u32) & 2u32)) | (((m >> 21u32) & 4u32) | ((m >> 28u32) & 8u32))
}
```

```wgsl
fn byte_eq_mask(w: u32, c: u32) -> u32 {
    let t = w ^ ((c & 255u) * 16843009u);
    let m = ((((t & 2139062143u) + 2139062143u) | t) | 2139062143u) ^ 4294967295u;
    return (((m >> 7u) & 1u) | ((m >> 14u) & 2u)) | (((m >> 21u) & 4u) | ((m >> 28u) & 8u));
}
```

The static cost of each (`cost.json`, `Evidentc.Cost`): 2 xor, 6 and, 5 or, 4 shifts, 1 `+` and 1 `*`.

## Reference and equivalence

The reference (`SwarByteEq/Model.lean`) compares one byte at a time: `byteOf w i` is byte `i` of `w`, and `matchMask w c : BitVec 4` has bit `i` set exactly when `byteOf w i = c`.

| Theorem | Statement |
|---|---|
| `getLsbD_matchMask` | bit `i` of `matchMask w c`, for `i < 4`, is `byteOf w i == c` |
| `byteOf_pack` | byte `i` of `pack b0 b1 b2 b3` is `bi`: the bytes are in little-endian order |
| `reference_vectors` | known values, by evaluation in the kernel (`decide`) |
| `program_checked` | the program passes `Evidentc.Ir.Program.checked` (`decide`) |
| `program_eval` | the program returns `matchMask w (c.setWidth 8)`, zero-extended to 32 bits, on every pair of words `w`, `c` (`bv_decide`) |
| `byteEqRust_eval`, `byteEqWgsl_eval` | the Rust and WGSL ASTs return the same (from `program_eval` and the lowering theorems `Evidentc.Ir.Program.toRust?_eval`, `toWgsl?_eval`) |
| `byteEqWgsl_noConstArith` | no `+` or `*` of the WGSL function is a const-expression |

`program_eval` uses `bv_decide`, so it, `byteEqRust_eval` and `byteEqWgsl_eval` trust the Lean compiler through the axiom `Lean.ofReduceBool`. The other theorems, and the lowering theorems of the library, do not; `check.sh` fails if any other theorem depends on that axiom.

Not proven: that the AST semantics agree with rustc and with WGSL implementations on this subset (the list with each assumption is in `Evidentc/Target/Rust.lean` and `Evidentc/Target/Wgsl.lean`), that the printers print text that parses back to the same AST, and that a WGSL buffer holds the bytes of a `u32` in little-endian order (assumed from § 14.4.4; the proofs are about words and do not depend on it).

## Checks

`bash experiments/swar-byte-eq/check.sh` builds the proofs with every Lean process limited to 3 GiB of resident memory (`scripts/lean-mem.py`, which stops the command as soon as one of its processes is over the bound). As a negative control of the `bv_decide` proof, the same statement about the program with the mask `0x7F7F7F7F` of step 2 removed (`t + 0x7F7F7F7F`) must fail with a counterexample. It prints the axioms of the theorems, generates the Rust, the WESL, the vectors and the manifest, compares the static cost with `cost.json`, compiles the Rust with rustc and validates the WESL with naga (`scripts/check-generated.sh`), checks the vectors against a Python implementation that compares one byte at a time (`check_vectors.py`, which also requires every 4-bit mask to occur for every byte value), runs the compiled Rust function on the vectors and against a native byte-by-byte implementation on 2^24 pseudo-random pairs (`vectors_cpu.rs`), and verifies the tested claims of the manifest (`tested-claims.txt`).

The vectors (`generate vectors`, lines `w c mask`) are 10 known values and edge cases, then, for each of the 256 byte values and each of the 16 masks, a word whose bytes equal the byte where the mask has a bit and differ from it by `0x01`, `0x80`, `0xFF` or `0x7F` elsewhere, with varying upper bits in `c`.

The GPU run is by hand: `bash experiments/gpu-conformance/run-byte-eq.sh` (after this check, which leaves the generated files in `out/`) runs the WESL function on Mesa lavapipe and compares every output word with the Rust function, with two negative controls (see the README of `experiments/gpu-conformance`). Its record is `experiments/gpu-conformance/records/byte-eq.json`, which the claims `cpu_gpu_agreement_rust` and `cpu_gpu_agreement_wesl` name and `check.sh` verifies.

The claims about the generated code, each with its status, evidence and scope, are in the manifest (`lake exe generate manifest`); `check.sh` verifies the tested ones against what it and the GPU record observed.
