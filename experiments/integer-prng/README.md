# integer-prng

Generate one step of the xorshift32 pseudo-random number generator from a Lean model. Then check that the generated Rust (CPU) and WESL (GPU) code produce exactly the same bits as the model.

Integer arithmetic has exact semantics. So, unlike in a floating-point model, the model, the generated code and the GPU results can be compared bit for bit. The model's properties are proven. The agreement of the generated code with the model is tested on stated seeds and platforms.

```lean
-- What the model author writes: a list of 32-bit operations.
def xorshift32 : List Op := [.xorShl 13, .xorShr 17, .xorShl 5]

-- Proven with bv_decide over all 2^64 pairs of states.
theorem step_injective (a b : BitVec 32) (h : step a = step b) : a = b
```

## From the model to Rust: core IR, Rust AST, printer

The Rust step is not built from text templates. The generator lowers the model in two typed steps and prints only at the end:

1. model to core IR (`IntegerPrng/Ir.lean`): each operation becomes an instruction `x := x ^ (x << k)` or `x := x ^ (x >> k)` on a 32-bit word, with `BitVec 32` semantics;
2. core IR to Rust AST (`IntegerPrng/RustLower.lean`): a function with one `u32` parameter, `let mut x = state;`, one `x ^= x << k;` or `x ^= x >> k;` per instruction, and the tail expression `x`. The lowering `rustStepOf` is checked: it refuses a model with a shift of 32 or more;
3. Rust AST to text: a small printer with one template per construct.

The Rust AST, its semantics and its printer are not specific to this model, so they live in the shared `Evidentc` library at the repository root (`Evidentc/Target/Rust.lean`, namespace `Evidentc.Rust`). This experiment keeps what mentions its model: the core IR (`IntegerPrng/Ir.lean`), the lowering of the IR to the Rust AST and the proofs about both lowerings (`IntegerPrng/RustLower.lean`).

The Rust AST covers exactly the subset the generator emits and has its own semantics on `BitVec 32` (`Evidentc.Rust.FnDef.eval`). It models Rust `u32` arithmetic: `^` is xor, `<<` and `>>` by an amount below 32 are logical shifts, and a shift by 32 or more has no value, because rustc rejects such a constant shift on `u32`. Both lowerings are proven for every operation list, not only for `xorshift32`:

```lean
-- The core IR program has the model's semantics.
theorem Ir.eval_lower (ops : List Op) (x : BitVec 32) :
    (lower ops).eval x = evalOps ops x

-- Whenever the checked lowering succeeds, the Rust AST returns the model's value.
theorem rustStepOf_eval (ops : List Op) (f : FnDef) (hf : rustStepOf ops = .ok f)
    (x : BitVec 32) : f.eval x = some (evalOps ops x)

-- It succeeds exactly when every shift is below 32.
theorem rustStepOf_ok_iff (ops : List Op) :
    (∃ f, rustStepOf ops = .ok f) ↔ ∀ op ∈ ops, op.shift < 32

-- The instance for the published model.
theorem xorshift32Rust_eval (x : BitVec 32) : xorshift32Rust.eval x = some (step x)
```

Two links in this chain are not proven: that the AST semantics agrees with rustc on this subset (taken from the Rust reference), and that the printer prints text that rustc parses back to the same AST. `check.sh` compiles every emitted Rust file with rustc through the shared checker `scripts/check-generated.sh` at the repository root, and the oracle tests below compare the compiled code with the model.

The doc comments and the safe API and host helper around the step are fixed text in the generator.

## From the model to WESL: the same core IR, a WGSL AST, printer

The WESL step is lowered from the same core IR to a WGSL AST (`IntegerPrng/WgslLower.lean`): a function with one `u32` parameter, `var x = state;`, one `x = x ^ (x << ku);` or `x = x ^ (x >> ku);` per instruction, and `return x;`. The checked lowering `wgslStepOf` refuses a model with a shift of 32 or more. The WGSL AST, its semantics and its printer live in the shared library (`Evidentc/Target/Wgsl.lean`, namespace `Evidentc.Wgsl`). The emitted file uses no WESL-only syntax, so the WGSL subset is all it needs.

The WGSL AST semantics (`Evidentc.Wgsl.FnDef.eval`) models WGSL `u32` arithmetic: `^` is xor, `<<` and `>>` by an amount below 32 are logical shifts, and a shift by 32 or more has no value, because WGSL makes a constant shift amount of 32 or more on `u32` a shader-creation error (naga rejects it). As for Rust, the lowering is proven for every operation list:

```lean
-- The WGSL AST of the IR program returns the model's value when every shift is below 32.
theorem Ir.lower_toWgsl_eval (name : String) (ops : List Op) (h : ∀ op ∈ ops, op.shift < 32)
    (x : BitVec 32) : ((Ir.lower ops).toWgsl name).eval x = some (evalOps ops x)

-- Whenever the checked lowering succeeds, the WGSL AST returns the model's value,
theorem wgslStepOf_eval (ops : List Op) (f : FnDef) (hf : wgslStepOf ops = .ok f)
    (x : BitVec 32) : f.eval x = some (evalOps ops x)

-- and it succeeds exactly when every shift is below 32.
theorem wgslStepOf_ok_iff (ops : List Op) :
    (∃ f, wgslStepOf ops = .ok f) ↔ ∀ op ∈ ops, op.shift < 32

-- The instance for the published model.
theorem xorshift32Wgsl_eval (x : BitVec 32) : xorshift32Wgsl.eval x = some (step x)
```

As for Rust, two links are not proven: that the AST semantics agrees with WGSL on this subset (taken from the WGSL specification), and that the printer prints text that a WGSL implementation parses back to the same AST. `check.sh` validates the emitted file with naga, through the same shared checker. The header comments of the WESL file, including its `requires` and `ensures` lines, are fixed text around the printed function.

Generated Rust:

```rust
pub fn xorshift32_step(state: u32) -> u32 {
    let mut x = state;
    x ^= x << 13u32;
    x ^= x >> 17u32;
    x ^= x << 5u32;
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

## Contract: what the API promises

The model's `step` is defined on every 32-bit state. The user-facing API adds a contract: the state must be nonzero, and the result is nonzero. The contract is kept separate from the computational model. It is written in the contract language of evident-std (`std/` at the repository root, namespace `EvidentStd`), which defines what requires and ensures mean, the predicates a contract can name, and the soundness statement `Contract.Sound`: every input that satisfies `requires` gives an output that satisfies `ensures`.

```lean
def stepContract : Contract := ⟨.nonzero, .nonzero⟩

theorem stepContract_sound : stepContract.Sound step
```

`stepContract_sound` follows from `step_ne_zero`, which is proven one operation at a time: a word that `x ^ (x << k)` or `x ^ (x >> k)` with `k > 0` sends to zero equals itself shifted by `k`, hence by `32 * k`, so it is zero (`eq_zero_of_xor_shiftLeft_eq_zero`, `eq_zero_of_xor_ushiftRight_eq_zero`). This proof does not use `bv_decide`, so the theorem behind the `unsafe` block below depends on the axioms `propext` and `Quot.sound` only, and not on `Lean.ofReduceBool` (trust in the Lean compiler), on which `step_injective` depends. `check.sh` fails if any theorem of `Axioms.lean` other than `step_injective` depends on `Lean.ofReduceBool`, if the evidence of a proven claim of the manifest is not a list of theorem names with their namespaces, each with an optional note in parentheses, if it names a theorem that `Axioms.lean` does not report, or if the note of a theorem does not state `trusts the Lean.ofReduceBool axiom` exactly when the theorem depends on it (`check_claim_axioms.py`, whose header gives the grammar). Lean breaks a long axiom report over several lines; the script joins them first, so that every report is read whole.

Because the output promise is proven, the generator emits a Rust API whose types carry it. No runtime check is needed:

```console
$ lake exe generate rust-api
```

```rust
pub fn xorshift32_next(state: NonZeroU32) -> NonZeroU32 {
    let x = xorshift32_step(state.get());
    debug_assert!(x != 0);
    // SAFETY: IntegerPrng.stepContract_sound proves step x != 0 for every x != 0.
    unsafe { NonZeroU32::new_unchecked(x) }
}
```

WGSL has no type that excludes zero, so the requirement `state != 0u` cannot be stated in the shader's types. The generator moves the check to the host: `lake exe generate rust-host` emits a Rust function that is the only intended way to build the GPU seed buffer, and it accepts only `NonZeroU32` seeds.

```rust
/// ... every word of the returned buffer satisfies `state != 0u` by the Rust type system ...
pub fn gpu_seed_buffer(seeds: &[NonZeroU32]) -> Vec<u32> {
    seeds.iter().map(|s| s.get()).collect()
}
```

On the Rust host path, the requirement is therefore enforced by the parameter type, as for `xorshift32_next`. A caller that writes the GPU buffer directly (for example from JavaScript, as the GPU test here does) bypasses this, and for that path the requirement remains an assumption.

## Layer fingerprints: which layer changed

The generated code depends on three layers, and the manifest records a SHA-256 fingerprint of each so that a change can be traced to the layer it came from:

- model: `reprStr` of the operation list `xorshift32`;
- contract: `reprStr` of `stepContract`;
- mapping: everything the generator adds between the model and contract and the output (`mappingText` in `Main.lean`). For the lowerings, which are functions rather than text, it contains their output on a fixed probe operation list with one operation of each kind: the core IR, the Rust AST and the WGSL AST (`reprStr`), and the printed Rust and WGSL functions. It also contains every printer template and token of the shared library's Rust and WGSL printers, which this generator's output depends on, and the remaining fixed text: the Rust doc lines, the safe API and host helper templates, the WESL step template (its header comments), and the Rust type and WESL text of each contract predicate, which the shared library defines (`Evidentc/ContractTarget.lean`). A change to a lowering that shows only on operation lists unlike the probe would not change this fingerprint; the meaning of the lowerings is fixed by the theorems above instead.

`lake exe generate layer NAME` prints the canonical text of a layer and `lake exe generate fingerprints` prints the three digests. SHA-256 and the layer fingerprints come from the shared `Evidentc` library at the repository root (`Evidentc/Sha256.lean`, `Evidentc/Fingerprint.lean`), which implements SHA-256 because Lean 4.19 core has none; this keeps the manifest self-contained. The implementation is checked against FIPS 180-4 test vectors when the library is built, and `check.sh` recomputes every fingerprint from `generate layer` with `sha256sum`. The layer texts themselves, including `mappingText`, are defined by this experiment's `Main.lean`.

Mutation testing uses the fingerprints to check that each mutant alters what it is meant to alter: for every mutant, `lake exe generate mutant-fingerprints I` must give a different model fingerprint and the same contract and mapping fingerprints as the model. The mutant's code and its fingerprints are computed from the same (operation list, contract) pair.

## How the generated code is checked against the model

The Lean model is the reference (oracle). `lake exe generate oracle` evaluates `IntegerPrng.step` in compiled Lean on a list of inputs and writes one `input expected` pair per line, in hex. The inputs are:

- boundary values: 0, 1, 2, 0x7fffffff, 0x80000000, 0xffffffff, and every 2^k and 2^k − 1 for k = 0..31 (64 distinct values);
- 100000 pseudo-random words: the upper 32 bits of splitmix64 outputs from seed 20240601. The generator is written in Lean, is unrelated to xorshift32, and the seed is recorded in the file header.

`oracle_cpu.rs` (no external crates) links the generated Rust API and, for every input in the file, checks:

1. differential: `xorshift32_step(input)` equals the oracle's expected value;
2. property: a nonzero input gives a nonzero output (what `stepContract_sound` proves for the model);
3. API: for a nonzero input, `xorshift32_next` equals the raw step.

It also checks that every required boundary value is in the file and that the line count matches the header. It prints the file name, the file's SHA-256 (cross-checked with `sha256sum` by `check.sh`), the number of inputs and the seed, so the log shows which inputs were tested.

Mutation testing checks that these tests can fail. `lake exe generate mutants` lists 14 altered operation lists (each shift amount +1 and −1, each shift direction flipped, each operation deleted, each pair of adjacent operations swapped), and `lake exe generate mutant I` emits the Rust API for mutant `I`. Each mutant is run through the same tests; `check.sh` fails unless every mutant is detected (exits with a failed check). Detection of these 14 mutants says nothing about other kinds of faults.

These are tests on a finite set of inputs, not a proof that the generated code equals the model. The checks that enumerate all 2^32 states are kept, but only run with `check.sh --exhaustive`.

## Claims

The counts below (inputs, seed, mutants) mirror `out/manifest.json`, which is generated from `Main.lean`. If they ever disagree, the manifest is authoritative; regenerate it and update this table.


| Claim | Status | Evidence |
|---|---|---|
| The step is injective on 32-bit states | proven | `step_injective` (bv_decide; trusts the `Lean.ofReduceBool` axiom) |
| Zero maps to zero; a nonzero state never becomes zero | proven | `step_zero`, `step_ne_zero` (no `bv_decide`; does not use `Lean.ofReduceBool`) |
| The core IR lowered from any operation list has the model's semantics | proven | `Ir.eval_lower` |
| For any operation list with shifts below 32, the Rust AST from the checked lowering returns the model's value on every input; for `xorshift32` it returns `step` | proven | `rustStepOf_eval`, `rustStepOf_ok_iff`, `xorshift32Rust_eval` (semantics `Evidentc.Rust.FnDef.eval`) |
| The Rust AST semantics agrees with rustc on the emitted subset (`u32` xor, shifts by constants below 32, `let mut`, compound assignment) | assumed | Rust reference |
| The printed Rust is the AST the proofs are about | assumed | not proven; rustc compiles every emitted Rust file and rejects the step with a shift amount replaced by 32 (`check.sh`, through `scripts/check-generated.sh`) |
| The emitted WESL is plain WGSL that naga parses and validates | tested | `naga --input-kind wgsl` (naga-cli 30.0.2) in `check.sh`, through `scripts/check-generated.sh`; a copy with a shift by `32u` is rejected |
| For any operation list with shifts below 32, the WGSL AST from the checked lowering returns the model's value on every input; for `xorshift32` it returns `step` | proven | `Ir.lower_toWgsl_eval`, `wgslStepOf_eval`, `wgslStepOf_ok_iff`, `xorshift32Wgsl_eval` (semantics `Evidentc.Wgsl.FnDef.eval`) |
| The WGSL AST semantics agrees with WGSL on the emitted subset (`u32` xor, shifts of a `var` by `u32` literals below 32, `var`, assignment, `return`) | assumed | WGSL specification |
| The printed WESL is the AST the proofs are about | assumed | not proven; naga validates the emitted file (`check.sh`) |
| From seed 1, the period is exactly 2³² − 1 | tested | `period_cpu.rs`, iterating every state on the CPU (`check.sh --exhaustive`) |
| CPU output sequence equals the Lean reference | tested | 1024 outputs from seeds 1, 42 and 0xdeadbeef |
| The generated Rust step equals the Lean model (the oracle) | tested | `oracle_cpu.rs` on 64 boundary inputs and 100000 splitmix64 inputs from seed 20240601; other inputs are not checked by default |
| For a nonzero input, the API output is nonzero | proven | `stepContract_sound`, from `step_ne_zero` (does not use `Lean.ofReduceBool`) |
| The emitted Rust step maps nonzero `u32` to nonzero `u32`, and `xorshift32_next` agrees with the raw step | tested | `oracle_cpu.rs` on the oracle inputs (default); `api_cpu.rs` on all 2³² − 1 nonzero inputs (`check.sh --exhaustive`) |
| The oracle tests detect small changes to the operation list | tested | 14 / 14 mutants detected (shift ±1, direction flipped, operation deleted, adjacent operations swapped) |
| Each mutant changes only the model layer | tested | 14 / 14 mutants: model fingerprint differs, contract and mapping fingerprints equal (SHA-256; equal digests are read as equal texts) |
| Rust callers can pass only nonzero states to `xorshift32_next` and only nonzero seeds to `gpu_seed_buffer` | assumed | the Rust type system (`NonZeroU32` cannot hold 0 outside `unsafe` code); `check.sh` checks that rustc rejects a `&[u32]` argument |
| Callers that write the GPU seed buffer directly pass only nonzero seeds | assumed | nothing: WGSL cannot express `state != 0u`; the GPU test here takes this path with seeds 1, 42 and 0xdeadbeef |
| The generated host helper compiles without warnings and passes seeds through unchanged | tested | `rustc --crate-type lib -Dwarnings` (`scripts/check-generated.sh`); `host_cpu.rs` on seeds 1, 42 and 0xdeadbeef |
| GPU output equals the Lean reference | unknown | `run_gpu.mjs` and `compare_gpu.py` were run once by hand (same seeds, Chrome on WebGPU with SwiftShader and with an AMD RDNA 2 GPU via Vulkan), but no record of that run exists and it has not been reproduced. The emitted step is run on lavapipe by the crate's GPU test (`experiments/gpu-conformance`), a further support of this claim in the crate's manifest |

## The crate files

The generated code is distributed as the module `random::xorshift32` of the Rust crate `crates/evident-kernels/` at the repository root. Unlike `out/`, that crate is committed, so that a release can be attributed to the changes under its path. `bash generate-crate.sh DIR` writes the files of this model into `DIR`; `experiments/evident-kernels/generate-crate.sh` runs it and moves them into the crate (`src/random/xorshift32.rs`, `src/random/xorshift32/host.rs`, `src/shaders/random/xorshift32.wesl` with `public` functions, and `manifests/random/xorshift32.json` with the claims about the WESL module as the crate ships it):

| File | Source |
|---|---|
| `src/lib.rs` | `generate rust-api`, followed by `pub mod host;` |
| `src/host.rs` | `generate rust-host` |
| `xorshift32.wgsl` | `generate wesl` (plain WGSL) |
| `manifest.json` | `generate manifest`, with the claims and the layer fingerprints |

`check.sh` runs `generate-crate.sh out/crate` and compiles `out/crate/src/lib.rs` with its host module. `experiments/evident-kernels/check.sh` regenerates `crates/evident-kernels/` and fails when it differs from the committed crate.

The layer fingerprints in the manifest decide the version bump that a release needs. `scripts/required-bump --version VERSION OLD_DIR NEW_DIR` compares the crate as last released (at version `VERSION`) with the crate now, and prints one word:

| Changed layer | Required bump |
|---|---|
| model | major |
| contract (in either direction) | major |
| mapping, with changed generated code | patch |
| mapping, with identical generated code | none (no release) |

Before 1.0 (`VERSION` 0.y.z), a breaking change is printed as `minor`. When no fingerprint changed but the generated code did, the fingerprints missed a change (for example the `pub mod host;` line, which is not in the mapping layer), and the script exits with code 1 so that the bump is decided by hand. `check.sh` tests it on each row, from version 1.2.3 and 0.4.0, with `out/crate` as the old directory: the model row with mutant 0, the other rows with small edits of the layer texts and the generated files.

## Reproduce

Requires Lean 4.19.0 (no mathlib), Rust with Cargo, naga-cli 30.0.2, `sha256sum`, Python 3, Node.js, and Chrome with WebGPU.

Run the default CPU checks (all steps below except the exhaustive and GPU ones) with `bash check.sh`, in about 10 seconds. `bash check.sh --exhaustive` also runs the two checks over all 2^32 states. The script exits nonzero and names the failed step on the first failure.

CI runs the default checks on every pull request (the `check (integer-prng)` job of `.github/workflows/experiments.yml`); on pushes to `main` that change an experiment or the shared library, and on manual runs, the same job runs `check.sh --exhaustive` instead, which includes the default checks. The claim `period_full` is therefore verified against what `period_cpu.rs` observed (`scripts/tested-claims.py verify`) only in those `--exhaustive` runs; on pull requests `verify` reports it as not checked.

```sh
(cd ../../std && lake build)     # evident-std on its own (Lean core only)
(cd ../.. && lake build)         # the shared evidentc library on its own (no mathlib)
lake build                       # checks the proofs; takes seconds, no mathlib
lake env lean Axioms.lean        # the axioms of the theorems; only step_injective may use Lean.ofReduceBool
mkdir -p out
lake exe generate rust > out/xorshift32.rs
lake exe generate wesl > out/xorshift32.wesl
lake exe generate manifest > out/manifest.json

# The shared checker of emitted code; its self-test shows that it rejects a u32 shift by 32
# in Rust and in WGSL, and fails when rustc or naga is missing
bash ../../scripts/check-generated.sh self-test out/check-generated-self-test

# The emitted WESL must validate as WGSL with naga (cargo install naga-cli --locked --version 30.0.2):
# naga --input-kind wgsl. The second command requires that a copy with a shift by 32u is rejected.
bash ../../scripts/check-generated.sh wgsl out/xorshift32.wesl
bash ../../scripts/check-generated.sh wgsl-shift32 out out/xorshift32.wesl

# Every emitted Rust file must compile as a library without warnings: rustc --edition=2021
# --crate-type lib -Dwarnings, a full build, not --emit=metadata, because rustc's check for
# constant shifts of 32 or more on u32 runs only then. The second command requires that a
# copy with a shift by 32 is rejected.
bash ../../scripts/check-generated.sh rust out out/xorshift32.rs
bash ../../scripts/check-generated.sh rust-shift32 out out/xorshift32.rs

# Layer fingerprints: each must equal the manifest's `layers` entry
lake exe generate fingerprints
for l in model contract mapping; do lake exe generate layer $l | sha256sum; done

# Host helper for the GPU path: must compile without warnings
lake exe generate rust-host > out/xorshift32_host.rs
bash ../../scripts/check-generated.sh rust out out/xorshift32_host.rs   # writes out/libxorshift32_host.rlib
rustc --edition=2021 host_cpu.rs --extern xorshift32_host=out/libxorshift32_host.rlib -o out/host_cpu && ./out/host_cpu
rustc --edition=2021 host_reject_u32.rs --extern xorshift32_host=out/libxorshift32_host.rlib  # must fail (E0308)

# CPU sequence against the Lean reference
rustc --edition=2021 -O sequence_cpu.rs -o out/sequence_cpu
for s in 1 42 3735928559; do
  lake exe generate reference $s 1024 > out/ref_$s.txt
  ./out/sequence_cpu $s 1024 | cmp - out/ref_$s.txt
done

# Differential and property tests against the Lean oracle
lake exe generate rust-api > out/xorshift32_api.rs
lake exe generate oracle > out/oracle.txt          # or: generate oracle SEED COUNT
rustc --edition=2021 -O --crate-type=rlib --crate-name xorshift32_api \
  out/xorshift32_api.rs -o out/libxorshift32_api.rlib
rustc --edition=2021 -O oracle_cpu.rs --extern xorshift32_api=out/libxorshift32_api.rlib -o out/oracle_cpu
./out/oracle_cpu out/oracle.txt

# Mutation testing: each mutant must make oracle_cpu exit with code 1
lake exe generate mutants                          # index and description of each mutant
lake exe generate mutant 0 > out/mutant0.rs        # then build and run as above
lake exe generate mutant-fingerprints 0            # model differs; contract and mapping equal

# The files that experiments/evident-kernels/generate-crate.sh moves into the crate must build
bash generate-crate.sh out/crate
rustc --edition=2021 -Dwarnings --crate-type lib out/crate/src/lib.rs --out-dir out/crate-build

# Exhaustive (check.sh --exhaustive)
rustc --edition=2021 -O api_cpu.rs -o out/api_cpu && ./out/api_cpu        # every nonzero input
rustc --edition=2021 -O period_cpu.rs -o out/period_cpu && ./out/period_cpu  # full period, about 8 seconds

# GPU against the Lean reference
npm install puppeteer-core
python3 make_gpu_page.py
node run_gpu.mjs "file://$PWD/out/gpu.html" "--enable-features=Vulkan --use-angle=vulkan" > out/gpu_raw.txt   # without these flags Chrome may pick SwiftShader
python3 compare_gpu.py out/gpu_raw.txt
```
