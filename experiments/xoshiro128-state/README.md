# xoshiro128-state

Generate the state update of the xoshiro128++ and xoshiro128** generators from a Lean model, as Rust and WESL functions, in two forms: a function that returns the next state, and a function that updates a state in place.

```rust
pub fn xoshiro128_next(s0: u32, s1: u32, s2: u32, s3: u32) -> [u32; 4]
pub fn xoshiro128_advance(state: &mut [u32; 4])
```

```wgsl
fn xoshiro128_next(s0: u32, s1: u32, s2: u32, s3: u32) -> array<u32, 4>
fn xoshiro128_advance(state: ptr<function, array<u32, 4>>)
```

xoshiro128++ and xoshiro128** (Blackman and Vigna, "Scrambled linear pseudorandom number generators", ACM Transactions on Mathematical Software 47(4), 2021) have a state of four `u32` words `s[0..3]` with the same linear update, which this model is (the output functions are the experiment `xoshiro128-output`). In the authors' C code, with `rotl(x, k) = (x << k) | (x >> (32 - k))`:

```c
const uint32_t t = s[1] << 9;
s[2] ^= s[0];
s[3] ^= s[1];
s[1] ^= s[2];
s[0] ^= s[3];
s[2] ^= t;
s[3] = rotl(s[3], 11);
```

## Several result words

The update is one straight-line program of the IR of the shared evidentc library with several result words (`Evidentc.Ir.ArrayProgram`, in `Evidentc/Ir.lean`): its parameters are the four words of the state, its body copies them into four variables and updates them as the C code does, and its results are the four variables. Each word of the next state is computed once. Without several result words, each word would need a program of its own, which recomputes the words it shares with the others, and the code that calls the four programs and stores the new state would be outside any proof.

The lowerings print it as follows (from `generate rust` and `generate wesl`, the doc comments left out):

```rust
pub fn xoshiro128_next(s0: u32, s1: u32, s2: u32, s3: u32) -> [u32; 4] {
    let mut a0 = s0;
    let mut a1 = s1;
    let mut a2 = s2;
    let mut a3 = s3;
    a2 = a2 ^ a0;
    a3 = a3 ^ a1;
    a1 = a1 ^ a2;
    a0 = a0 ^ a3;
    a2 = a2 ^ (s1 << 9u32);
    a3 = a3.rotate_left(11u32);
    [a0, a1, a2, a3]
}

pub fn xoshiro128_advance(state: &mut [u32; 4]) {
    let s0 = state[0];
    let s1 = state[1];
    let s2 = state[2];
    let s3 = state[3];
    let mut a0 = s0;
    let mut a1 = s1;
    let mut a2 = s2;
    let mut a3 = s3;
    a2 = a2 ^ a0;
    a3 = a3 ^ a1;
    a1 = a1 ^ a2;
    a0 = a0 ^ a3;
    a2 = a2 ^ (s1 << 9u32);
    a3 = a3.rotate_left(11u32);
    *state = [a0, a1, a2, a3];
}
```

```wgsl
fn xoshiro128_next(s0: u32, s1: u32, s2: u32, s3: u32) -> array<u32, 4> {
    var a0 = s0;
    var a1 = s1;
    var a2 = s2;
    var a3 = s3;
    a2 = a2 ^ a0;
    a3 = a3 ^ a1;
    a1 = a1 ^ a2;
    a0 = a0 ^ a3;
    a2 = a2 ^ (s1 << 9u);
    a3 = (a3 << 11u) ^ (a3 >> 21u);
    return array<u32, 4>(a0, a1, a2, a3);
}

fn xoshiro128_advance(state: ptr<function, array<u32, 4>>) {
    let s0 = (*state)[0u];
    let s1 = (*state)[1u];
    let s2 = (*state)[2u];
    let s3 = (*state)[3u];
    var a0 = s0;
    var a1 = s1;
    var a2 = s2;
    var a3 = s3;
    a2 = a2 ^ a0;
    a3 = a3 ^ a1;
    a1 = a1 ^ a2;
    a0 = a0 ^ a3;
    a2 = a2 ^ (s1 << 9u);
    a3 = (a3 << 11u) ^ (a3 >> 21u);
    *state = array<u32, 4>(a0, a1, a2, a3);
}
```

`s1 << 9` reads the parameter, the word before the update, which is `t` of the C code. The words are returned as a fixed-size array because it is the one type for several words that both targets have without a declaration of its own (a WGSL structure is a module-scope declaration, and a Rust tuple has no WGSL counterpart), and because it is also the type of the state in the in-place form. A caller in WGSL keeps the state in a function-scope `var s: array<u32, 4>` and calls `xoshiro128_advance(&s)`.

## Reference and equivalence

The reference (`Xoshiro128State/Model.lean`) is the update of the authors' C code, transcribed line by line on a `State` of four `BitVec 32` words: `next`. `reference_vectors` checks three known values by evaluation in the kernel (`decide`): `{1, 2, 3, 4}` becomes `{7, 0, 0x402, 0x3000}`, `{0x9e3779b9, 0x7f4a7c15, 0xf39cc060, 0x5ced2a14}` becomes `{0xbd902fb8, 0x12e1c5cc, 0xf95393d9, 0x3ab0091d}`, and the all-ones state becomes `{0xffffffff, 0xffffffff, 0xfffffe00, 0}`.

`nextProgram_eval` proves that the IR program returns the words of `next s` on the words of every state `s`, through `rotateLeft_eq_rotl` (from `BitVec.rotateLeft_def` of Lean core). `Xoshiro128State/Kernel.lean` composes it with the lowering theorems of the evidentc library:

| Theorem | Statement |
|---|---|
| `nextRust_eval`, `nextWgsl_eval` | the Rust and WGSL ASTs of `xoshiro128_next` return the words of `next s` on the words of every state `s` (from `Evidentc.Ir.ArrayProgram.toRust_eval`, `toWgsl_eval`) |
| `advanceRust_run`, `advanceWgsl_run` | the Rust and WGSL ASTs of `xoshiro128_advance`, run on an array that holds the words of `s`, leave in it the words of `next s`: the stored state is the model's next state (from `Evidentc.Ir.ArrayProgram.toRustInPlace_run`, `toWgslInPlace_run`) |
| `nextWgsl_noConstArith`, `advanceWgsl_noConstArith` | no `+` or `*` of the WGSL functions is a const-expression |

No proof uses `bv_decide`, so none trusts the compiler through `Lean.ofReduceBool`.

Not proven: that the AST semantics agree with rustc and with WGSL implementations on this subset (taken from the Rust reference and the WGSL specification, W3C Candidate Recommendation Draft, 28 November 2026: § 6.2.9 Array Types, § 6.2.12 Constructible Types, § 6.5.3 Reference and Pointer Types, § 8.5.3 Array Access Expression, § 8.15 Indirection Expression, § 9.2.1 Simple Assignment, § 14.3 Address Spaces, § 17.1.2.1 array; the list with each assumption is in `Evidentc/Target/Rust.lean` and `Evidentc/Target/Wgsl.lean`), that the printers print text that parses back to the same AST, and that the reference is the authors' generator (it is transcribed by hand; `check_vectors.py` checks it against a Python transcription of the same lines, which would share a misreading of them).

## Checks

`bash experiments/xoshiro128-state/check.sh` builds the proofs, prints their axioms (and fails if one uses `Lean.ofReduceBool`), generates `out/xoshiro128_state.rs`, `out/xoshiro128_state.wesl` and `out/vectors.txt` (10 known values and edge cases and 1000 states of xorshift32-spread words; a row is a state and the next state), compiles the Rust with rustc and validates the WESL with naga through `scripts/check-generated.sh` (each also with a shift by 32 that must be rejected), checks the known values and the Lean reference vectors against the Python implementation in `check_vectors.py`, and runs the compiled Rust functions, both forms, on the known values and the reference vectors. The WESL functions are validated, not run, here; the crate runs them on lavapipe (`experiments/gpu-conformance`). Finally it runs `generate-crate.sh out/crate`, compiles the resulting `src/lib.rs` with rustc and runs its unit test, and checks that `scripts/required-bump` refuses the output with exit code 2, because its manifest has no layer fingerprints.

## Crate

`bash experiments/xoshiro128-state/generate-crate.sh DIR` writes `src/lib.rs` (`generate rust`, then a unit test of the known values), `xoshiro128_state.wgsl` (`generate wesl`) and `manifest.json` (`generate manifest`, the claims) into `DIR`. `experiments/evident-kernels/generate-crate.sh` runs it and moves these files into `crates/evident-kernels/` (`random::xoshiro128_state`); `experiments/evident-kernels/check.sh` fails when the committed crate differs from that output.
