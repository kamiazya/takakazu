# generation

Downstream generation conformance: a small reference consumer that uses the takakazu libraries the way a downstream user does, and checks what it generates.

The suite is a Lake package, `generation`, that requires `evidentc` (the repository root) and `evident` (`std/`) by path, so a pull request is tested against its own tree. It holds one reference model, xorshift32 (shifts 13, 17, 5), in the namespace `Reference`:

- `Reference/Model.lean`: the model, a list of xorshift operations on `BitVec 32`, with `step_injective` (`bv_decide`), `step_zero` and `step_ne_zero`;
- `Reference/Contract.lean`: the contract (`nonzero` in, `nonzero` out) and `stepContract_sound`;
- `Reference/Ir.lean`, `Reference/RustLower.lean`, `Reference/WgslLower.lean`: the core IR, and its checked lowerings to the Rust and WGSL ASTs of `Evidentc.Target`, with the theorems that the ASTs denote the model (`rustStepOf_eval`, `wgslStepOf_eval`, `xorshift32Rust_eval`, `xorshift32Wgsl_eval` and the others listed in `Axioms.lean`);
- `Reference/Package.lean`: the WESL package of the crate in the package model of `Evidentc.Wesl`, with `referencePackage_layout`, and the link entry of its module;
- `Reference/Canonical.lean`: the Rust and WGSL ASTs in the canonical form that `printer-check` compares with the parsed text.

The generator `Main.lean` (`lake exe generate`) writes the Rust step and its safe API, the Rust host helper, the WESL step, the test vectors (the model evaluated by compiled Lean on 64 boundary inputs and 1024 splitmix64 inputs), the link entry, and the manifest: its claims (proven, tested, assumed and unknown, each with its evidence and scope), the layer fingerprints (model, contract, mapping) and the static cost.

`generate.sh DIR` writes every generated file of the reference crate into DIR. `expected/` is that crate as committed: the generated files, plus a hand-written `Cargo.toml` (`publish = false`; the feature `xorshift32` for the Rust module, and the opt-in feature `gpu-test`) and its `Cargo.lock`. It pins wesl 0.6.0, naga 30.0.2 and wgpu 30.0.2, with rust-version 1.97.1.

| File of `expected/` | Written from |
| --- | --- |
| `src/random/xorshift32.rs` | `generate rust-api`, then the module `host` with two doctests |
| `src/random/xorshift32/host.rs` | `generate rust-host` |
| `src/shaders/random/xorshift32.wesl` | `generate wesl`, with its function made `public` |
| `src/random/xorshift32/vectors.txt` | `generate oracle` |
| `src/random/xorshift32/link_entry.wesl` | `generate entry` |
| `manifest.json` | `generate manifest`, with the count of `mutants.py --counts` |
| `src/lib.rs`, `src/random.rs`, `src/test_support.rs`, `src/random/xorshift32/tests.rs`, `build.rs` | fixed text in `generate.sh` |

The generated tests (`src/random/xorshift32/tests.rs`) are:

- `rust_matches_lean_vectors` (feature `xorshift32`): the Rust step against `vectors.txt`;
- `wesl_module_links_and_validates` (always): the link entry linked with wesl against the WESL package of the crate, validated with naga;
- `wesl_on_gpu_matches_lean_vectors` (feature `gpu-test`): the WESL step run with wgpu on a Vulkan adapter against `vectors.txt`. Without an adapter it prints `SKIPPED` to standard error and checks nothing;
- `exhaustive_nonzero_and_next` and `exhaustive_period_from_seed_1`: ignored unless asked for, run by `check.sh --exhaustive`;
- the doctests of the module `host`: `gpu_seed_buffer` returns its seeds unchanged, and rustc rejects a `&[u32]` argument (`compile_fail,E0308`).

## Run

```sh
bash tests/generation/check.sh               # every step but the exhaustive one
bash tests/generation/check.sh --exhaustive  # also step 10
```

To update `expected/` after a change to the generator, the model or the libraries:

```sh
bash tests/generation/generate.sh tests/generation/expected
```

Then review the diff and commit it. A change to `Cargo.toml` needs `cargo update -p <crate>` or `cargo metadata` without `--locked` to bring `Cargo.lock` up to date.

## Steps of `check.sh`

`check.sh` prints one `==>` line per step and stops at the first failure with `FAIL: <step>` and a nonzero exit code. Every cargo command runs with `--locked` and `RUSTFLAGS=-Dwarnings`. The copies of `expected/` in steps 8 and 9 build a crate of the same name into the same target directory, so each build of the crate or of a copy starts from `cargo clean -p generation-reference`, and steps 8 and 9 require that cargo compiled the copy.

1. `lake build` (the model, its proofs, the WESL package and the generator), and the axioms of the 17 main theorems in `Axioms.lean`, checked with `scripts/check-axioms.py`: only `step_injective`, proven with `bv_decide`, may depend on `Lean.ofReduceBool`.
2. Drift: `generate.sh` into `out/regen`, with `Cargo.toml` and `Cargo.lock` copied from `expected/`, must equal `expected/` (`diff -r`), the manifest with its fingerprints, claims and cost included. `cargo metadata --locked` fails if a `Cargo.lock` (of `expected/`, `printer-check/` or `link-check/`) is out of date.
3. Fingerprints: for each layer, the SHA-256 of `generate layer NAME` computed with `sha256sum` must equal the fingerprint that Lean prints (`generate fingerprints`) and the one in `expected/manifest.json`; there must be exactly the three layers.
4. naga (`naga --input-kind wgsl`) validates the WESL module with `public` removed, and rejects it with its first shift amount replaced by `32u`.
5. Printer round trip: `printer-check` parses `src/random/xorshift32.rs` with syn and `src/shaders/random/xorshift32.wesl` (with `public` removed) with naga, writes `xorshift32_step` in the canonical form of `Reference.Canonical`, and requires it to equal the AST it was printed from (`generate asts`); the same on the text the printers print for the ASTs alone (`generate printed`). Teeth: that text changed as four broken printers would print it (`<<` and `>>` swapped; `^` printed as `|`; each in Rust and in WGSL) must fail on exactly the function of that language.
6. Link: `link-check` links the link entry of the model with the wesl compiler (default options) against the WESL package of `expected/`, requires as many package functions in the result as the Lean linking model keeps (`// lean-link-keeps: 1`), and naga validates the linked WGSL. Teeth: an entry that imports and calls a name the module does not declare must fail with wesl's message that the module has no such declaration, and an entry that expects a wrong count must fail. wesl 0.6.0 does not resolve an import that the entry does not use, so an unused import of an undeclared name links without an error; the tooth uses the import.
7. `cargo test` of `expected/`, then `cargo hack test --each-feature` and `cargo hack test --all-features`. Each run with the feature `gpu-test` must print the line of the GPU test (`matched N vectors` on an adapter, `SKIPPED` without one); the step prints that line, and requires that the vector test and the `compile_fail` doctest ran.
8. Teeth in copies of `expected/`: with the first shift amount of the Rust step changed from 13 to 12, exactly `rust_matches_lean_vectors` fails; with the link entry importing and calling an undeclared name, exactly `wesl_module_links_and_validates` fails, with the same message of wesl.
9. Mutation testing (`mutants.py`): each mutant of `xorshift32_step` (one operator or one shift amount changed: `^=` by `|=` and `&=`, `<<` and `>>` swapped, a shift amount n by n - 1 and n + 1) must fail `rust_matches_lean_vectors`. The script prints the numbers of mutants and of detected mutants, and `check.sh` requires both to equal `MUTANTS` (15), so a list that silently shrinks fails. The manifest states the same count, from `mutants.py --counts`, and the drift check compares it.
10. With `--exhaustive`, in release mode (`cargo test --release -- --ignored`): every nonzero u32 is mapped to a nonzero u32 by the Rust step and `xorshift32_next` agrees with it, and from seed 1 the step returns to 1 after exactly 2^32 - 1 steps. The tests print both counts.
11. Tested claims: the steps above record what they observe in `out/tested-claims.json` (`scripts/tested-claims.py`): the rustc, naga-cli and host of the run, the crate versions of the three `Cargo.lock` files, the counts of the test vectors (from the header of `vectors.txt`, whose rows must add up to them), the numbers of mutants and of detected mutants, the number of vectors the GPU test matched where an adapter was found, and, with `--exhaustive`, the number of nonzero inputs and the period. `tested-claims.py verify` requires `expected/manifest.json` to state each of them, by the rules of `tested-claims.txt`, which has a rule for every tested claim; the claims checked only with `--exhaustive` are reported as not checked without it. As a negative control, the manifest with the count of detected mutants lowered by one must fail.

## What the steps show and what they do not

The theorems are proofs about the Rust and WGSL ASTs under the semantics of `Evidentc.Rust` and `Evidentc.Wgsl`. That those semantics agree with rustc and with WGSL, and that the printed text is the AST, are assumptions (`rust_semantics_faithful`, `wgsl_semantics_faithful`, `rust_printer_faithful`, `wgsl_printer_faithful` in the manifest). Steps 5 and 7 test them on this one output only: the round trip of one function per language, and the step on 1088 inputs. The exhaustive step covers every nonzero input of the Rust step on the CPU. The values computed by the WESL step on a GPU are not checked unless a Vulkan adapter is present (`gpu_matches_lean` is `unknown` in the manifest).

## Tools

CI needs: the Lean toolchain of `lean-toolchain` (through elan), Rust 1.97.1 or later (the MSRV of wesl 0.6.0), cargo-hack, naga-cli 30.0.2 exactly, python3, sha256sum, GNU sed and diff, and access to crates.io (or a filled cargo cache). The claims of the manifest name the rustc, naga-cli and host of CI (`env` of `.github/workflows/experiments.yml`: rustc 1.97.1, naga-cli 30.0.2, x86_64 Linux); a run with another version fails step 11, which says how to run with CI's (for example `RUSTUP_TOOLCHAIN=1.97.1`). A Vulkan driver is optional: without one the GPU test is skipped, and with one (for example Mesa lavapipe) it runs. Cargo builds go to `$CARGO_TARGET_DIR` if it is set, else to `out/cargo-target`.
