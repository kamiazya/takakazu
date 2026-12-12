# splitmix64

Generate one step of SplitMix64 from a Lean model, as Rust and WESL functions over `u32` words, with each 64-bit value written as two `u32` words.

```rust
pub fn splitmix64_next(s_hi: u32, s_lo: u32) -> [u32; 4]
```

```wgsl
fn splitmix64_next(s_hi: u32, s_lo: u32) -> array<u32, 4>
```

The arguments are the upper and lower halves of the 64-bit state; the result is `[x_hi, x_lo, z_hi, z_lo]`, the halves of the next state `x` and of the output `z`. SplitMix64 is the fixed-increment version of the generator of Java 8's `SplittableRandom` (Steele, Lea and Flood, "Fast splittable pseudorandom number generators", OOPSLA 2014). The reference C code by Sebastiano Vigna (<https://prng.di.unimi.it/splitmix.c>, public domain) is, on `uint64_t`:

```c
uint64_t next() {
	uint64_t z = (x += 0x9e3779b97f4a7c15);
	z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9;
	z = (z ^ (z >> 27)) * 0x94d049bb133111eb;
	return z ^ (z >> 31);
}
```

## u64 as pairs of u32 words

WGSL has no 64-bit integer type, and the IR of the evidentc library has none either. A `u64` value is a modelling pattern: the program keeps it in two `u32` variables, `<name>_hi` and `<name>_lo`, and computes with the pair expressions of `Evidentc/Ir/U64.lean`, which are ordinary IR expressions, each proven to compute the `BitVec 64` operation:

| Operation | Pair expression | Theorem |
|---|---|---|
| `a + b` modulo `2^64` | `lo = a.lo + b.lo`; `hi = a.hi + b.hi + carry`, where `carry` is `1` if `lo < a.lo`, a `select` | `Pair.eval_add`, `add_append` |
| `a * b` modulo `2^64` | `lo = a.lo * b.lo`; `hi = mulHi(a.lo, b.lo) + a.hi * b.lo + a.lo * b.hi`, where `mulHi` is the upper word of the 64-bit product, from the four products of 16-bit halves (WGSL has no 32 × 32 → 64 product); a constant has constant halves | `Pair.eval_mul`, `mul_append`, `toNat_mulHi` |
| `a ^ b` | the xor of the halves | `Pair.eval_xor` (`BitVec.xor_append` of Lean core) |
| `a >> k`, `a << k`, `k < 64` | below 32, the halves exchange `k` bits; from 32, one half moves to the other | `Pair.eval_shr`, `Pair.eval_shl`, `ushiftRight_append_of_lt`, `ushiftRight_append_of_ge`, `shiftLeft_append_of_lt`, `shiftLeft_append_of_ge` |
| upper and lower halves | the two expressions | `Pair.eval_hi`, `Pair.eval_lo`, `hi_append`, `lo_append`, `hi_append_lo` |

All of them are in the namespace `Evidentc.Ir.U64`. Why this is a pattern and not a type of the IR is written in the module: a type would need a new lowering to pairs for WGSL anyway, with its own proof; native `u64` in Rust would make the CPU and the GPU compute through different operations, each with its own proof and target semantics; with pairs in both, the existing lowering theorems cover both functions, which are printed from one program. The price is the number of `u32` operations, which the static cost records (`cost.json`): 14 `u32` products for the two 64-bit products of the step, 7 each, after the proven rewrite `Evidentc.Ir.ArrayProgram.rewrite` computes once the two 16-bit partial products that each product has twice as written (18 without it). What the rewrite shared is the member `rewrites` of the manifest, which `scripts/rewrites-check.py` compares with the declarations `cse_N` of the emitted code.

The program (`Splitmix64/Model.lean`, `nextProgram`) declares the pairs `x = s + gamma`, `a = x ^ (x >> 30)`, `b = a * m1`, `c = b ^ (b >> 27)` and `d = c * m2`, and returns `x` and `d ^ (d >> 31)`. After the rewrite, which declares `cse_N` for the expressions that occur more than once (the 16-bit halves of `a_lo` and `c_lo`, the partial products that `mulHi` has twice, and the lower sum of the increment), the lowerings print it as follows (from `generate rust` and `generate wesl`, the doc comments left out):

```rust
pub fn splitmix64_next(s_hi: u32, s_lo: u32) -> [u32; 4] {
    let cse_6 = s_lo.wrapping_add(2135587861u32);
    let x_hi = s_hi.wrapping_add(2654435769u32).wrapping_add(if cse_6 < s_lo { 1u32 } else { 0u32 });
    let x_lo = cse_6;
    let a_hi = x_hi ^ (x_hi >> 30u32);
    let a_lo = x_lo ^ ((x_lo >> 30u32) ^ (x_hi << 2u32));
    let cse_2 = (a_lo << 16u32) >> 16u32;
    let cse_0 = cse_2.wrapping_mul(7396u32);
    let cse_7 = a_lo >> 16u32;
    let cse_3 = cse_7.wrapping_mul(58809u32);
    let b_hi = cse_7.wrapping_mul(7396u32).wrapping_add(cse_0 >> 16u32).wrapping_add(cse_3 >> 16u32).wrapping_add((cse_2.wrapping_mul(58809u32) >> 16u32).wrapping_add((cse_0 << 16u32) >> 16u32).wrapping_add((cse_3 << 16u32) >> 16u32) >> 16u32).wrapping_add(a_hi.wrapping_mul(484763065u32)).wrapping_add(a_lo.wrapping_mul(3210233709u32));
    let b_lo = a_lo.wrapping_mul(484763065u32);
    let c_hi = b_hi ^ (b_hi >> 27u32);
    let c_lo = b_lo ^ ((b_lo >> 27u32) ^ (b_hi << 5u32));
    let cse_4 = (c_lo << 16u32) >> 16u32;
    let cse_1 = cse_4.wrapping_mul(4913u32);
    let cse_8 = c_lo >> 16u32;
    let cse_5 = cse_8.wrapping_mul(4587u32);
    let d_hi = cse_8.wrapping_mul(4913u32).wrapping_add(cse_1 >> 16u32).wrapping_add(cse_5 >> 16u32).wrapping_add((cse_4.wrapping_mul(4587u32) >> 16u32).wrapping_add((cse_1 << 16u32) >> 16u32).wrapping_add((cse_5 << 16u32) >> 16u32) >> 16u32).wrapping_add(c_hi.wrapping_mul(321982955u32)).wrapping_add(c_lo.wrapping_mul(2496678331u32));
    let d_lo = c_lo.wrapping_mul(321982955u32);
    [x_hi, x_lo, d_hi ^ (d_hi >> 31u32), d_lo ^ ((d_lo >> 31u32) ^ (d_hi << 1u32))]
}
```

```wgsl
fn splitmix64_next(s_hi: u32, s_lo: u32) -> array<u32, 4> {
    let cse_6 = s_lo + 2135587861u;
    let x_hi = (s_hi + 2654435769u) + select(0u, 1u, cse_6 < s_lo);
    let x_lo = cse_6;
    let a_hi = x_hi ^ (x_hi >> 30u);
    let a_lo = x_lo ^ ((x_lo >> 30u) ^ (x_hi << 2u));
    let cse_2 = (a_lo << 16u) >> 16u;
    let cse_0 = cse_2 * 7396u;
    let cse_7 = a_lo >> 16u;
    let cse_3 = cse_7 * 58809u;
    let b_hi = (((((cse_7 * 7396u) + (cse_0 >> 16u)) + (cse_3 >> 16u)) + (((((cse_2 * 58809u) >> 16u) + ((cse_0 << 16u) >> 16u)) + ((cse_3 << 16u) >> 16u)) >> 16u)) + (a_hi * 484763065u)) + (a_lo * 3210233709u);
    let b_lo = a_lo * 484763065u;
    let c_hi = b_hi ^ (b_hi >> 27u);
    let c_lo = b_lo ^ ((b_lo >> 27u) ^ (b_hi << 5u));
    let cse_4 = (c_lo << 16u) >> 16u;
    let cse_1 = cse_4 * 4913u;
    let cse_8 = c_lo >> 16u;
    let cse_5 = cse_8 * 4587u;
    let d_hi = (((((cse_8 * 4913u) + (cse_1 >> 16u)) + (cse_5 >> 16u)) + (((((cse_4 * 4587u) >> 16u) + ((cse_1 << 16u) >> 16u)) + ((cse_5 << 16u) >> 16u)) >> 16u)) + (c_hi * 321982955u)) + (c_lo * 2496678331u);
    let d_lo = c_lo * 321982955u;
    return array<u32, 4>(x_hi, x_lo, d_hi ^ (d_hi >> 31u), d_lo ^ ((d_lo >> 31u) ^ (d_hi << 1u)));
}
```

## Reference and equivalence

The reference (`Splitmix64/Model.lean`) is `next()` of the C code, transcribed on `BitVec 64`: `next x` returns the next state and the output. `reference_vectors` checks known values by evaluation in the kernel (`decide`): five outputs from the state `1234567`, three from `0` and two from `2^64 - 1`. These values come from the Python implementation in `check_vectors.py`, written from the C code; the C code itself is not run here.

| Theorem | Statement |
|---|---|
| `nextProgram_eval` | the program returns the halves of the next state and of the output on the halves of every state (from the theorems of `Evidentc.Ir.U64`) |
| `nextRust_eval`, `nextWgsl_eval` | the Rust and WGSL ASTs return the same (from `Evidentc.Ir.ArrayProgram.rewrite_toRust?_eval`, `rewrite_toWgsl?_eval`: the rewritten program returns what `nextProgram` returns, `rewrite_eval`, and the lowerings `toRust_eval`, `toWgsl_eval`) |
| `nextRewritten_checked`, `nextRewritten_eval` | the rewritten program, named `nextRewritten := nextProgram.rewrite.1`, is checked and returns what `nextProgram` returns (from `rewrite_checked` and `rewrite_eval`, with `nextProgram_checked` decided on the program before the rewrite) |
| `nextWgsl_noConstArith` | no `+` or `*` of the WGSL function is a const-expression |

No proof uses `bv_decide`, so none trusts the compiler through `Lean.ofReduceBool`.

Not proven: that the AST semantics agree with rustc and with WGSL implementations on this subset (the list with each assumption is in `Evidentc/Target/Rust.lean` and `Evidentc/Target/Wgsl.lean`), that the printers print text that parses back to the same AST, and that the reference is the author's generator (it is transcribed by hand; `check_vectors.py` and the native `u64` function of `vectors_cpu.rs` are transcriptions of the same lines, which would share a misreading of them).

## Checks

`bash experiments/splitmix64/check.sh` builds the proofs with every Lean process limited to 3 GiB of resident memory (`scripts/lean-mem.py`, which stops the command as soon as one of its processes is over the bound), and elaborates `Splitmix64/Kernel.lean` again under that bound so that a cached build does not skip it. The program has 18 `u32` products before the rewrite, and the theorems about `nextRewritten` are checked without the kernel evaluating the rewrite: `Evidentc.Ir.ArrayProgram.rewrite` returns a pair whose first component is the constant `rewritten` applied to the program, which a name unfolds to. As a negative control, `decide +kernel` on `nextRewritten.checked`, which does evaluate the rewrite, must exceed the same bound and be stopped by it (exit code 3 and the line of `lean-mem.py`). It then prints the axioms of the theorems (and fails if one uses `Lean.ofReduceBool`), generates `out/splitmix64.rs`, `out/splitmix64.wesl` and `out/vectors.txt` (17 known values and edge cases, among them states around the carry of the increment, and 1000 states of xorshift32-spread words; a row is the halves of a state, of the next state and of the output), compares the static cost with the committed `cost.json` and the rewrites that the manifest records with the declarations of the emitted code (`scripts/rewrites-check.py`, with its negative controls), compiles the Rust with rustc and validates the WESL with naga through `scripts/check-generated.sh` (each also with a shift by 32 that must be rejected), checks the known values and the Lean reference vectors against the Python implementation, and runs the compiled Rust function on the known values, the reference vectors, and 2^25 states against a native `u64` implementation (a SplitMix64 sequence from 0, and states whose lower half is near `0x80b583eb`, from which the lower sum of the increment wraps). Last, it verifies the tested claims of the manifest against what it observed and against the committed record of the GPU run.

The GPU run is by hand: `bash experiments/gpu-conformance/run-splitmix64.sh` runs the WESL function on Mesa lavapipe and compares every output word with the Rust function, with two negative controls (see the README of `experiments/gpu-conformance`).
