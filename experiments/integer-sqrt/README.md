# integer-sqrt

The integer square root of a `u32`, `isqrt n = ⌊√n⌋`, as a fixed-iteration program of the shared IR, proven to return the `r` with `r² ≤ n < (r + 1)²` on every input, `u32::MAX` included, without an intermediate overflow; and a small kernel that uses it, the variance of a 7×7 window of bytes followed by a clamped gain `min(c, ⌊g · √((v + k) / k) / d⌋)`, proven to compute a stated integer quantity on a stated input range on which nothing wraps. The IR programs and their Rust and WGSL ASTs are proven to compute the model (the printed text, rustc and naga are not); the printed Rust is tested against vectors from the Lean model. Everything is Lean core and the shared evidentc library; no mathlib, and no real numbers: a statement about `√` is written over the natural numbers with the square root multiplied out.

## Design

**Model** (`IntegerSqrt.Model`). `isqrt n` is the `r` with `r · r ≤ n < (r + 1) · (r + 1)` (`isqrt_spec`), unique (`isqrt_unique`) and monotone (`isqrt_mono`). It is `Evidentc.Binary32.natSqrt`, which the shared library already defines and specifies for its binary32 square root; nothing is defined again. The specification is over `Nat`, so `(r + 1)²` has no width: for `n ≥ 65535²` it is `2^32`, which a `u32` cannot hold, and no code computes it.

**Realization** (`IntegerSqrt.Program`). The digit recurrence: one result bit per step, from bit 15 down to bit 0; the candidate `t = r + bit` replaces `r` when `t² ≤ n`. There is no division, no branch and no data-dependent iteration count:

```rust
pub fn isqrt_u32(n: u32) -> u32 {
    let mut r = 0u32;
    let mut bit = 32768u32;
    for _k in 0..16u32 {
        let t = r.wrapping_add(bit);
        r = if n < t.wrapping_mul(t) { r } else { t };
        bit = bit >> 1u32;
    }
    r
}
```

```wgsl
fn isqrt_u32(n: u32) -> u32 {
    var r = 0u;
    var bit = 32768u;
    for (var _k = 0u; _k < 16u; _k++) {
        let t = r + bit;
        r = select(t, r, n < (t * t));
        bit = bit >> 1u;
    }
    return r;
}
```

The classic failure points do not arise by construction. There is no initial guess and no convergence argument (16 steps, each fixing one bit). The only product is `t · t` with `t ≤ 65535`, at most `4294836225 < 2^32`, so the wrapping operations never wrap (`wordIter_inv`). `(r + 1)²` is avoided, not widened.

A Newton iteration was the alternative. It needs a `u32` division per step, whose divisor the IR's check must prove non-zero from the syntax (`Ir.Expr.nonZero`: a non-zero literal, or a guard `if d == 0 { 1 } else { d }`), an initial guess with a proof, and a proof of the number of steps. The recurrence needs none of these and was chosen; Newton is not attempted.

**Composite kernel** (`IntegerSqrt.Gain`, `IntegerSqrt.Kernel`). For `N` samples with sum `S` and sum of squares `Q`, the population variance is `V = (N · Q - S²) / N²`. The model, for every `c` and every `N`, `k`, `d > 0`:

```
variance = (N · Q - S²) / N²                     rounded down: v = ⌊V⌋
gainRoot k d g v = isqrt (g² · (v + k) / (k · d²))
gain c k d g v   = min c (gainRoot k d g v)
```

`gainRoot k d g v` is **exactly** `⌊g · √((v + k) / k) / d⌋`: by `gainRoot_spec` it is the `r` with

```
r² · (k · d²) ≤ g² · (v + k) < (r + 1)² · (k · d²)
```

which is `r ≤ g · √((v + k) / k) / d < r + 1` with the square root and the denominators multiplied out, and `gainRoot_unique` shows that this determines it. No scale factor is needed: the inner integer division loses nothing, since `⌊√x⌋ = ⌊√⌊x⌋⌋`. What the kernel does round is the variance, before the gain. Against the exact variance `V`, `gain_brackets` gives a two-sided bound: with `R = ⌊g · √((V + k) / k) / d⌋`,

```
gain c k d g ⌊V⌋  ≤  min c R  ≤  gain c k d g (⌊V⌋ + 1)
```

so the kernel's result is the gain at the rounded variance, at most the gain at the exact variance, and the two differ only where the gain steps between `⌊V⌋` and `⌊V⌋ + 1`. The gain is monotone in `v` (`gain_mono`) and in `g` (`gain_mono_gain`).

The instance is a 7×7 window (`N = 49`) of bytes with `k = 29`, `c = 8`, `d = 16`, as an indexed IR program over one array of 51 words: the samples in words 0 to 48, the gain factor `g` in word 49, the result in word 50.

```rust
pub fn window_gain(state: &mut [u32; 51]) {
    let mut s = 0u32;
    let mut q = 0u32;
    for i in 0..49u32 {
        let x = state[i as usize];
        s = s.wrapping_add(x);
        q = q.wrapping_add(x.wrapping_mul(x));
    }
    let g = state[49];
    let m = q.wrapping_mul(49u32).wrapping_add((s.wrapping_mul(s) ^ 4294967295u32).wrapping_add(1u32));
    let n = g.wrapping_mul(g).wrapping_mul((m / 2401u32).wrapping_add(29u32)) / 7424u32;
    let mut r = 0u32;
    let mut bit = 32768u32;
    for _k in 0..16u32 {
        let t = r.wrapping_add(bit);
        r = if n < t.wrapping_mul(t) { r } else { t };
        bit = bit >> 1u32;
    }
    state[50] = if r < 8u32 { r } else { 8u32 };
}
```

**Input range** (`window_range`, `gainProgram_run`): every sample at most `255` and `g ≤ 256`. Then `S ≤ 12495`, `Q ≤ 3186225`, `49 · Q < 2^32`, `S² ≤ 49 · Q` (the Cauchy–Schwarz inequality `sum_sq_le`, so the wrapping subtraction `49 · q + (!(s²) + 1)` does not borrow), `v ≤ 65025` and `g² · (v + 29) < 2^32`. On that range the program stores `gain 8 29 16 g v` and changes no other word. The two divisions are by the non-zero literals `2401` and `7424`; the IR admits a division only when its check proves the divisor non-zero, and under that check the `/` of Rust and of WGSL are the integer quotient (in WGSL a division by a zero that is not a constant returns the dividend, and by a constant zero is a shader-creation error, neither of which the lowering can produce).

## Theorems

| Theorem | Statement |
|---|---|
| `isqrt_spec`, `isqrt_unique` | `isqrt n` is the unique `r` with `r · r ≤ n < (r + 1) · (r + 1)` |
| `isqrtBits_spec`, `isqrtBits_eq`, `isqrtBits_u32` | from `r² ≤ n < (r + 2^k)²`, `k` steps of the recurrence end at the root; 16 steps from `0` for every `n < 2^32` |
| `wordIter_inv` | on `u32` words, after `m ≤ 16` iterations the bit is `2^(15 - m)`, the partial root leaves room for the remaining bits, and nothing has wrapped |
| `isqrtProgram_eval` | `isqrtProgram.eval [n] = some (BitVec.ofNat 32 (isqrt n.toNat))` for every `n : BitVec 32` |
| `isqrtProgram_spec` | the result `r` has `r.toNat * r.toNat ≤ n.toNat < (r.toNat + 1) * (r.toNat + 1)` and `r.toNat ≤ 65535` |
| `sum_sq_le` | `(Σ f j)² ≤ n · Σ (f j)²` |
| `variance_spec` | `variance f N` is `(N · Q - S²) / N²` rounded down |
| `gainRoot_spec`, `gainRoot_unique` | `gainRoot k d g v` is the unique `r` with `r² · (k · d²) ≤ g² · (v + k) < (r + 1)² · (k · d²)` |
| `gain_mono`, `gain_mono_gain`, `gain_le` | the gain is monotone in `v` and in `g`, and at most `c` |
| `gain_brackets` | the gain at `⌊V⌋` is at most the gain at the exact `V`, which is at most the gain at `⌊V⌋ + 1` |
| `window_range` | the bounds of the instance on its input range |
| `gainProgram_run` | on an array of 51 words with samples at most `255` and factor at most `256`, `gainProgram.run a = some (a.set 50 (BitVec.ofNat 32 (windowGain (samples a) (samples a 49))))` |
| `isqrtRust_eval`, `isqrtWgsl_eval`, `gainRust_run`, `gainWgsl_run` | the Rust and WGSL ASTs compute the same, the WGSL one for every outcome of an out-of-bounds access |

Every theorem depends on `propext`, `Classical.choice` and `Quot.sound` at most (`Axioms.lean`; check.sh rejects any other axiom, `native_decide` and `sorry`).

## Negative controls

Decided by Lean's kernel on concrete inputs (`IntegerSqrt.Controls`, `decide +kernel`):

- **The floating-point shortcut** `floor(sqrt(f32(n)))`, in the binary32 model with round-to-nearest-even of the shared library (`Evidentc.Binary32.rne`), returns `4097` for `n = 16785408 = 4097² - 1`, whose root is `4096` (`float_shortcut_wrong_exact`). This `n` is a binary32 value, so the conversion is exact; the error is the rounding of the square root alone, `√n = 4097 - 1.22 · 10^-4` being nearer to `4097` than to its binary32 predecessor. For `n = 2^32 - 1` it returns `65536`, whose root is `65535` (`float_shortcut_wrong_max`): the conversion rounds `n` up to `2^32`.
- **One iteration too few**: the program with 15 iterations returns `0` for `n = 1` and `65534` for `n = 2^32 - 1` (`too_few_iterations`); the recurrence with 15 result bits returns `32767` for `n = 2^30` (`too_few_bits`).
- **Outside the input range**: with the factor `65536` on a window of 24 samples `0` and 25 samples `255`, `g · g` wraps to `0` and `window_gain` stores `0`, where the model's gain is `8` (`gain_out_of_range`).

Tested on a CPU (`vectors_cpu.rs`): the shortcut computed with `f32::sqrt` equals the model's value on every vector and is wrong on the count of inputs that the manifest states; twelve mutated copies of the emitted Rust each fail the vectors. The vectors hold the boundaries of the root (`0` to `1024`, `k² - 1`, `k²` and `k² + 1`, the powers of two, `2^32 - 1`) and, for the gain, windows whose variance is next to a step of the gain, without which the mutant of the variance divisor (`2400` for `2401`) survived.

## Claims

The manifest (`lake exe generate manifest`) lists each claim with its status and evidence; the tested ones are verified against what check.sh observed (`tested-claims.txt`).

| Claim | Status |
|---|---|
| `isqrt_model`, `digit_recurrence`, `isqrt_u32_exact` | proven |
| `variance_gain_model`, `kernel_computes_gain` | proven |
| `rust_lowering_exact`, `wgsl_lowering_exact`, `negative_controls` | proven |
| `binary32_model_assumed`, `rust_semantics_faithful`, `wgsl_semantics_faithful`, `printers_faithful_rust`, `printers_faithful_wesl` | assumed |
| `rust_output_parses`, `wesl_output_validates`, `cpu_matches_vectors`, `float_shortcut_cpu`, `cpu_mutants` | tested (check.sh) |
| `gain_factor_bound`, `gpu_values`, `not_covered` | unknown |

## Not proven

- The largest gain factor for which `window_gain` does not wrap (`gain_factor_bound`). `g ≤ 256` follows from the bound `v ≤ 65025`; the variance of 49 bytes is in fact at most `255² / 4`, so `v ≤ 16256` (the window of 24 samples `0` and 25 samples `255` reaches `16249`), which would admit `g ≤ 513`, and that is not proven.
- The gain at the exact variance. The kernel rounds the variance down first; `gain_brackets` bounds the difference and does not remove it.
- Any value computed on a GPU (`gpu_values`): no GPU run was made. naga validates the emitted WESL, which says nothing about values.
- Other widths (`u64`, or a `u32` root of a `u64` radicand), a Newton iteration, a root rounded to nearest, and fewer iterations for a radicand known to be small (`window_gain` runs all 16).
- Other windows and constants as programs: the model is stated for every `c` and every `N`, `k`, `d > 0`; the IR program and its range are the instance.
- That the binary32 model's square root is the correctly rounded one (argued in `Evidentc/Target/Binary32.lean`, tested here against one CPU on the vectors).
- Inputs outside the range: the kernel then wraps and its result is not specified.
- The assumptions on rustc, WGSL and the printers.

## Searched before writing

Lean core v4.19.0 (`Init`, `Std`) for an integer square root: none (a search for `sqrt` finds the opaque `Float.sqrt` and `Float32.sqrt`). Batteries has `Nat.sqrt` and mathlib proves its lemmas, as the documentation of `Evidentc.Binary32.natSqrt` records; a package without mathlib cannot use them, and no copy of mathlib was consulted for this experiment. The shared library has `Evidentc.Binary32.natSqrt` with `natSqrt_spec`, reused as the model. The other experiments: `vector-length` and `binary32-real` are about the binary32 square root, and none defines an integer one. For the sums: core has `List.sum` but no Cauchy–Schwarz inequality (a search of `Init` and `Std` for `Cauchy` and for a sum of squares finds none; mathlib's versions were not looked up); `sumTo` and `sum_sq_le` are written here, over an index function. For the IR: `Evidentc/Ir.lean` (`Stmt.loop`, `select`, `div` with `Expr.nonZero`), `Evidentc/Ir/Loop.lean` (`loopIter`, `forRange_succ`), `Evidentc/Ir/Indexed.lean` and `Evidentc/Ir/IndexedLower.lean` (the indexed program and its checked lowerings), and the proofs of `experiments/heat-grid` and `experiments/fixed-point` for the shape of a loop invariant and of a kernel theorem.

## Running

```
bash experiments/integer-sqrt/check.sh
```

`check.sh` builds evident-std, evidentc and this package (Lean core only, every Lean process under a bound of 3 GiB of resident memory, `scripts/lean-mem.py`), prints the axioms, generates `out/` (Rust, WESL, vectors, manifest, cost), checks the emitted files with rustc and naga, runs `vectors_cpu.rs` and the mutants, and verifies the tested claims. It needs the rustc pinned in CI (`RUSTUP_TOOLCHAIN=1.97.1`) and naga-cli 30.0.2.
