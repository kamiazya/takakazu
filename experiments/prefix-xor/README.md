# prefix-xor

Generate, from a Lean model, the prefix XOR of a bit mask with an incoming state bit, on one `u32` word and on a `u64` mask held as two `u32` words, as Rust and WESL functions:

```rust
pub fn prefix_xor(q: u32, s: u32) -> [u32; 2]
pub fn prefix_xor_u64(q_hi: u32, q_lo: u32, s: u32) -> [u32; 3]
```

```wgsl
fn prefix_xor(q: u32, s: u32) -> array<u32, 2>
fn prefix_xor_u64(q_hi: u32, q_lo: u32, s: u32) -> array<u32, 3>
```

Bit `i` of the mask is the parity of bits `0` to `i` of `q`, xor the incoming state, which is set exactly when `s` is not zero. The functions return the mask (for `prefix_xor_u64`, its upper and then its lower half) and the outgoing state, the word `0` or `1`, so the outgoing word of one call can be passed as `s` to the next. A byte-parallel scanner uses this to tell, from a mask of the positions of a marker such as a quote, which positions lie inside a region that the marker opens and closes.

## The program

On one word, five shift-and-xor steps compute the parity of every prefix: after the steps with the shifts `1` to `d`, bit `i` holds the xor of the `2d` bits of `q` up to `i`, and after the shift by `16` it holds the xor of all bits from `0` to `i`. A set incoming state inverts the whole mask, written with `select`, and the outgoing state is bit 31 of the mask. `prefix_xor_u64` runs the same steps on the lower word, passes its outgoing state `c` to the upper word, and runs them on the upper word. Only xor, shifts by a constant, the complement and `select` of the IR of the evidentc library are used (`Evidentc/Ir.lean`).

The lowerings print it as follows (from `generate rust` and `generate wesl`, the doc comments and `prefix_xor_u64` left out). The complement becomes `^ 4294967295` in both targets (`Evidentc.Ir.not_eq_xor_allOnes`):

```rust
pub fn prefix_xor(q: u32, s: u32) -> [u32; 2] {
    let x1 = q ^ (q << 1u32);
    let x2 = x1 ^ (x1 << 2u32);
    let x3 = x2 ^ (x2 << 4u32);
    let x4 = x3 ^ (x3 << 8u32);
    let x5 = x4 ^ (x4 << 16u32);
    let m = if s == 0u32 { x5 } else { x5 ^ 4294967295u32 };
    [m, m >> 31u32]
}
```

```wgsl
fn prefix_xor(q: u32, s: u32) -> array<u32, 2> {
    let x1 = q ^ (q << 1u);
    let x2 = x1 ^ (x1 << 2u);
    let x3 = x2 ^ (x2 << 4u);
    let x4 = x3 ^ (x3 << 8u);
    let x5 = x4 ^ (x4 << 16u);
    let m = select(x5 ^ 4294967295u, x5, s == 0u);
    return array<u32, 2>(m, m >> 31u);
}
```

The static cost of each (`cost.json`, `Evidentc.Cost`): `prefix_xor` has 6 xor (the complement included), 5 shifts left, 1 shift right, 1 comparison and 1 `select`; `prefix_xor_u64` twice as many of each.

## Reference and equivalence

The reference (`PrefixXor/Reference.lean`, Lean core only) is a loop over the bits for every width `n`: `scan q s k` sets bit `k` of the mask to the running state xor bit `k` of `q`, which becomes the state, and `prefixXor q s` runs it over all `n` bits and returns the mask and the outgoing state. `parity q s k` is the parity of bits `0` to `k - 1` of `q`, xor `s`.

| Theorem | Statement |
|---|---|
| `getLsbD_prefixXor` (from `getLsbD_scan`, `scan_snd`) | bit `i < n` of the mask of `prefixXor q s` is `parity q s (i + 1)`, and the outgoing state is `parity q s n` |
| `parity_eq_xor` | `parity q s k = s ^^ parity q false k`: a set incoming state inverts every bit |
| `prefixXor_append` (from `parity_append_lo`, `parity_append_hi`) | for all widths, `prefixXor (hi ++ lo) s` is the mask of `prefixXor hi c` above the mask of `prefixXor lo s`, with the outgoing state of `hi`, where `c` is the outgoing state of `lo` |
| `reference_vectors` | known values, by evaluation in the kernel (`decide`) |
| `getLsbD_step`, `getLsbD_spread` | the five shift-and-xor steps give bit `i` of a word the parity of bits `0` to `i` |
| `mask_eq`, `mask_ushiftRight` | with the inversion on `s != 0`, the mask is that of `prefixXor q (s != 0)`, and its top bit, shifted down, is the outgoing state as `0` or `1` |
| `program_checked`, `program64_checked` | both programs pass `Evidentc.Ir.ArrayProgram.checked` (`decide`) |
| `program_eval` | `program` returns the mask and the outgoing state of `prefixXor q (s != 0)` on every pair of words |
| `program64_eval` | `program64` returns the halves of the mask and the outgoing state of `prefixXor q (s != 0)` for the 64-bit mask `q`, on the halves of every `q` and every `s` (from `prefixXor_append`) |
| `program_chain` | if `program` returns `[m₁, c₁]` on `[lo, s]` and `[m₂, c₂]` on `[hi, c₁]`, then `prefixXor (hi ++ lo) (s != 0) = (m₂ ++ m₁, c₂ != 0)` |
| `prefixXorRust_eval`, `prefixXor64Rust_eval`, `prefixXorRust_chain`, and the same for WGSL | the Rust and WGSL ASTs return the same, and chain the same (from the lowering theorems `Evidentc.Ir.ArrayProgram.toRust?_eval`, `toWgsl?_eval`) |
| `prefixXorWgsl_noConstArith` | no `+` or `*` of the WGSL functions is a const-expression |

The composition, `prefixXor_append`, is what a scan split into words, blocks, threads or workgroups relies on: each part scanned from the outgoing state of the part below it gives the mask of one scan over the whole. It is proven for the reference at all widths and, for two words, for the program and both ASTs (`program_chain`, `prefixXorRust_chain`, `prefixXorWgsl_chain`). A scan across GPU invocations or workgroups, which needs the states of the parts before each one, is not generated or tested here.

No proof uses `bv_decide`; `check.sh` fails if any theorem depends on `Lean.ofReduceBool`.

Not proven: that the AST semantics agree with rustc and with WGSL implementations on this subset (the list with each assumption is in `Evidentc/Target/Rust.lean` and `Evidentc/Target/Wgsl.lean`), and that the printers print text that parses back to the same AST. A realization by carry-less multiplication (`clmul(q, all ones)`) is not generated or checked here.

## Checks

`bash experiments/prefix-xor/check.sh` builds the proofs with every Lean process limited to 3 GiB of resident memory (`scripts/lean-mem.py`, which stops the command as soon as one of its processes is over the bound). As a negative control of the statement, `decide` must refute it for the program with the last shift changed from `16` to `15` on the input `(1, 0)`, and must fail to refute it for the program itself. It prints the axioms of the theorems, generates the Rust, the WESL, the vectors and the manifest, compares the static cost with `cost.json`, compiles the Rust with rustc and validates the WESL with naga (`scripts/check-generated.sh`), checks the vectors against a Python implementation that walks the bits one at a time (`check_vectors.py`, which also requires every mask of one bit from the states `0` and `1`, state words `0`, `1` and others, and both outgoing states at both widths), runs the compiled Rust functions on the vectors, against a native bit-by-bit implementation on 2^24 pseudo-random inputs, and `prefix_xor` chained over 8 words against the native implementation over 256 bits on 2^16 blocks (`vectors_cpu.rs`), and verifies the tested claims of the manifest (`tested-claims.txt`).

The vectors (`generate vectors`, lines `q_hi q_lo s m_hi m_lo c m32 c32`: the 64-bit result, then the 32-bit result on `q_lo`) are 12 edge masks with 4 state words, every mask of one bit from the states `0` and `1`, and 2000 masks from a xorshift32 sequence.

The GPU run is by hand: `bash experiments/gpu-conformance/run-prefix-xor.sh` (after this check, which leaves the generated files in `out/`) runs both WESL functions on Mesa lavapipe, a Vulkan driver that runs on the CPU, and compares every output word with the Rust functions, with two negative controls (see the README of `experiments/gpu-conformance`). Its record is `experiments/gpu-conformance/records/prefix-xor.json`, which the claims `cpu_gpu_agreement_rust` and `cpu_gpu_agreement_wesl` name and `check.sh` verifies. No GPU hardware or other driver is tested.

The claims about the generated code, each with its status, evidence and scope, are in the manifest (`lake exe generate manifest`); `check.sh` verifies the tested ones against what it and the GPU record observed.
