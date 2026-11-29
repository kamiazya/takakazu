# integer-prng

Generate one step of the xorshift32 pseudo-random number generator from a Lean model. Then check that the generated Rust (CPU) and WESL (GPU) code produce exactly the same bits as the model.

Integer arithmetic has exact semantics. So, unlike in a floating-point model, the model, the generated code and the GPU results can be compared bit for bit. The model's properties are proven. The agreement of the generated code with the model is tested on stated seeds and platforms.

```lean
-- What the model author writes: a list of 32-bit operations.
def xorshift32 : List Op := [.xorShl 13, .xorShr 17, .xorShl 5]

-- Proven with bv_decide over all 2^64 pairs of states.
theorem step_injective (a b : BitVec 32) (h : step a = step b) : a = b
```

Generated Rust:

```rust
pub fn xorshift32_step(state: u32) -> u32 {
    let mut x = state;
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    x
}
```

Generated WESL:

```wgsl
fn xorshift32_step(state: u32) -> u32 {
    var x = state;
    x = x ^ (x << 13u);
    x = x ^ (x >> 17u);
    x = x ^ (x << 5u);
    return x;
}
```

## Claims

| Claim | Status | Evidence |
|---|---|---|
| The step is injective on 32-bit states | proven | `step_injective` (bv_decide; trusts the `Lean.ofReduceBool` axiom) |
| Zero maps to zero; a nonzero state never becomes zero | proven | `step_zero`, `step_ne_zero` |
| Rust and WGSL `u32` shift and xor match `BitVec 32` | assumed | target language rules |
| From seed 1, the period is exactly 2³² − 1 | tested | `period_cpu.rs`, iterating every state on the CPU |
| CPU output equals the Lean reference | tested | 1024 outputs from seeds 1, 42 and 0xdeadbeef |
| GPU output equals the Lean reference | tested | same seeds, on WebGPU with SwiftShader and with an AMD RDNA 2 GPU via Vulkan |

## Reproduce

Requires Lean 4.19.0 (no mathlib), Rust, Python 3, Node.js, and Chrome with WebGPU.

```sh
lake build                       # checks the proofs; takes seconds, no mathlib
lake env lean Axioms.lean
mkdir -p out
lake exe generate rust > out/xorshift32.rs
lake exe generate wesl > out/xorshift32.wesl
lake exe generate manifest > out/manifest.json

# CPU against the Lean reference
rustc --edition=2021 -O sequence_cpu.rs -o out/sequence_cpu
for s in 1 42 3735928559; do
  lake exe generate reference $s 1024 > out/ref_$s.txt
  ./out/sequence_cpu $s 1024 | cmp - out/ref_$s.txt
done

# Full period from seed 1 (about 8 seconds)
rustc --edition=2021 -O period_cpu.rs -o out/period_cpu && ./out/period_cpu

# GPU against the Lean reference
npm install puppeteer-core
python3 make_gpu_page.py
node run_gpu.mjs "file://$PWD/out/gpu.html" "--enable-features=Vulkan" > out/gpu_raw.txt
python3 compare_gpu.py out/gpu_raw.txt
```
