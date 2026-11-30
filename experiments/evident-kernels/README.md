# evident-kernels

Generate one crate, `crates/evident-kernels/`, that holds the kernels of several models, both as Rust modules and as the WESL package `evident_kernels`, and check that package against the WESL package model of the evidentc library (`Evidentc/Wesl/Package.lean`).

## The crate

| Model | Rust module (Cargo feature) | WESL module | Manifest |
|---|---|---|---|
| xorshift32 step, safe API, GPU host helper | `random::xorshift32` (`random`) | `src/shaders/random/xorshift32.wesl` | `manifests/random/xorshift32.json` |
| xorshift32 chip word and state after 32 steps | `random::chip_word` (`random`) | `src/shaders/random/chip_word.wesl` | `manifests/random/chip_word.json` |
| CRC-16/CCITT-FALSE over a magic and an id | `checksum::crc16_ccitt_false` (`checksum`) | `src/shaders/checksum/crc16_ccitt_false.wesl` | `manifests/checksum/crc16_ccitt_false.json` |

A Rust user enables the features of the domains it needs. A shader author adds the package to the `wesl` compiler and imports single items:

```rust
let mut options = wesl::CompileOptions::default();
options.dependencies = vec![&evident_kernels::shaders::PACKAGE];
let wgsl = wesl::Compiler::new(options).compile("shaders/main.wesl")?.to_string();
```

```wgsl
import evident_kernels::random::xorshift32::xorshift32_step;
```

The build script packages `src/shaders` with the `wesl` crate (version `=0.6.0`, MSRV 1.97.1); the package holds every module whatever the features. `shaders::PACKAGE` has the type `StaticPackage` of wesl-core 0.1.0, on which wesl 0.6 depends, so a consumer needs `wesl` 0.6 (tested with 0.6.0); a wesl version that depends on another wesl-core does not accept it.

`bash experiments/evident-kernels/generate-crate.sh` writes every file of the crate except `Cargo.toml` (written by hand) and `Cargo.lock` (kept by cargo; both committed). It runs the generators of the per-model experiments (`experiments/integer-prng`, `experiments/chip-word`, `experiments/crc16`) through their own `generate-crate.sh` and moves their files into place. The Rust modules are copied unchanged. In each WESL module, `fn ` at the start of a line becomes `public fn `, because WESL lets another package import only a `public` declaration. Each manifest is the per-model manifest as the crate ships it (`lake exe generate manifest`; see [Manifests and the assurance report](#manifests-and-the-assurance-report)). The script also writes `src/lib.rs`, `src/random.rs`, `src/checksum.rs` and `build.rs`, and, from the manifests, the assurance report [`ASSURANCE.md`](ASSURANCE.md) in this directory (a second argument writes it elsewhere).

The crate ships tests that a consumer can run with `cargo test`. For each model `<domain>/<model>`, the script writes, in the directory of its Rust module (so that `scripts/required-bump` counts them as files of that model):

- `vectors.txt`, test vectors printed by the model's Lean generator from its reference: `lake exe generate oracle 20240601 1024` of `experiments/integer-prng` (64 boundary inputs and 1024 splitmix64 inputs, with `IntegerPrng.step`), and `lake exe generate vectors` of `experiments/chip-word` and of `experiments/crc16` (1006 rows each). No expected value is written by hand;
- `link_entry.wesl`, the entry `lake exe generate entry <domain>/<model>`;
- `tests.rs`, a `#[cfg(test)]` module declared in `src/lib.rs` with three tests: the Rust functions against `vectors.txt` (with the Cargo feature of the domain); the link of `link_entry.wesl` with `wesl` (`=0.6.0`, a dev-dependency) against `shaders::PACKAGE`, with the linked WGSL validated by `naga` (`=30.0.2`, a dev-dependency, the version that wgpu 30.0.2 uses); and, with the opt-in feature `gpu-test`, each WESL function run as a compute shader with `wgpu` (`=30.0.2`, Vulkan backend only) and compared with `vectors.txt`. When wgpu finds no Vulkan adapter, the GPU test writes a line starting with `evident-kernels gpu-test: SKIPPED` to standard error and checks nothing; when it runs, it writes the adapter and the number of matched vectors. `wgpu` and `pollster` are optional dependencies enabled by `gpu-test`, because a feature cannot enable a dev-dependency.

`src/test_support.rs` holds the helpers of these tests. The vectors are finite samples of the inputs; the tests say nothing about other inputs.

The per-model experiments no longer have crates of their own; their `generate-crate.sh` takes the output directory as a required argument and is run only by this script.

The chip word is a model file of its own, `random/chip_word`, not part of `random/xorshift32`, as in `Evidentc.Wesl.emittedPackage`: it is a separate model with its own reference (`ChipWord.chips`) and claims. Its functions are straight-line programs that repeat the xorshift32 step inline and import nothing. Importing `xorshift32_step` instead would need function calls, which the WGSL AST semantics does not have, so the value theorems of the package model (`Evidentc.Wesl.link_eval`, `Evidentc.Wesl.strip_eval`) would not cover it.

## Manifests and the assurance report

`lake exe generate manifest` turns the manifest of a per-model experiment into the manifest of the crate:

- the claim `wesl_output_validates`, which is about the per-model output without `public`, is replaced by two claims about the module as the crate ships it: `wesl_output_validates` (tested: naga on the module with `public` removed) and `wesl_package_links` (tested: linked with wesl 0.6.0 and validated with naga);
- the claim `gpu_values` of chip-word and crc16 (unknown: the per-model WGSL is validated, not run) is replaced by `gpu_values` (tested: the crate's GPU test on lavapipe, on every row of the model's `vectors.txt`, as run by `experiments/gpu-conformance/run.sh`) and `gpu_values_other_platforms` (unknown: other GPUs, drivers and inputs). For xorshift32, the same GPU test is a further support of `gpu_matches_lean` (tested in a browser by the integer-prng experiment), and `gpu_values_other_platforms` is added;
- the [printer check](#printer-check) is a further support (tested) of `rust_printer_faithful` and `wgsl_printer_faithful`, with the kernels of the module as its scope. The claims themselves, that the printers are faithful on every AST, stay assumed;
- `rust_tests_detect_mutants` and `wesl_tests_detect_mutants` record the [mutation testing](#mutation-testing) of the crate's tests for each kernel of the model, with the counts of the default selection that `mutants.py --counts` prints. The status `tested` rests on `check.sh` (Rust) and `gpu-conformance/run.sh` (WESL), which fail unless every mutant that is not listed as equivalent is detected and every listed one survives; when they pass, the detected mutants are exactly the counted ones less the equivalent ones;
- every claim gets a target (`rust`, `wesl`, or `shared` when it is about neither target alone) and a layer (`model`, `lowering`, `printing`, `linking`, `execution`), from the table `classify` in `Main.lean`. A claim that the table does not list stops the generator.

A claim with a further independent support lists it under `further_supports`; the claim's own status, evidence and scope are its first support, as in `EvidentStd.Assurance.Conclusion`.

`lake exe generate report DIR` reads the manifests under `DIR` (`Evidentc.Report`, with `Lean.Json`) and prints the assurance report: for each kernel, the number of supports of each status for each target and layer, every claim with the statuses of its supports, and, apart, every claim with a refuted support, which meets no requirement (`EvidentStd.Assurance.not_satisfied_of_refuted`). A claim without a target or a layer is an error. The report is committed as [`ASSURANCE.md`](ASSURANCE.md); `check.sh` regenerates it with the crate and fails when it differs, so a change of a status, a support or a claim shows in the diff of the report.

## The package model

`EvidentKernels.kernelsPackage` is `Evidentc.Wesl.emittedPackage` on the WGSL ASTs that the generators print. `EvidentKernels.kernelsPackage_layout` proves that it satisfies the layout rule (`Evidentc.Wesl.Layout`), as an instance of `Evidentc.Wesl.emittedPackage_layout`.

`EvidentKernels.Scan` reads WESL text into the package model. It is a scanner for a subset of WESL, not a parser, and nothing about it is proven. Its `#guard` fixtures check that it reads imports, declarations, visibility and references, and that the layout rule then rejects a wildcard import, an import of a non-public declaration, an entry point, a module-scope `var`, an `override`, an import cycle, a name both declared and imported, a file outside `<domain>/<model>.wesl`, an external import, a qualified reference and conditional translation. Exported names are the `public` declarations. References are approximated as the identifiers that name a declaration or an import of the module, so an unresolved name is left to the WESL and WGSL tools.

## Checks

`bash experiments/evident-kernels/check.sh` (Rust 1.97.1 or later, cargo-hack, naga-cli, network access to crates.io; the evident-kernels workflow runs it without `--exhaustive`). Every cargo command runs with `--locked`, against the committed `Cargo.lock` of the crate and of `link-check/`. It does the following:

- builds the Lean library (the scanner fixtures and `kernelsPackage_layout`) and checks that the layout theorems depend on `propext` and `Quot.sound` only;
- regenerates the crate into `out/crate`, adds the committed `Cargo.toml` and `Cargo.lock`, checks with `cargo metadata --locked` that the lockfile matches, and fails if the result differs from the committed crate (so a change to the generator of any per-model experiment that changes its output fails here until the crate is regenerated), or if the assurance report differs from `ASSURANCE.md`;
- runs `scripts/required-bump` with `out/crate` as the old directory against copies of it, each with one change, and checks the printed bump or exit code (23 cases, from versions 1.2.3, 0.4.0 and 0.0.1): a changed model layer, a changed mapping layer with and without changed code, code changed without a changed fingerprint (exit code 1), an added model (`random/xorshift32_copy`), a removed model (`random/chip_word`, which has no layer fingerprints), a changed file of a model without layer fingerprints (exit code 2: Rust module, WESL module or manifest), and a changed shared file (`src/lib.rs`, exit code 1). A one-model crate (`manifest.json`) against this crate must be refused with exit code 2;
- `lake exe generate layout crates/evident-kernels/src/shaders`: reads the package into the model, runs `checkLayout`, and requires that it equals `kernelsPackage` up to the function bodies and that each module file contains the printed text of its ASTs. Copies of the package with a wildcard import, an entry point or a function without `public` must be rejected;
- validates each WESL module with naga once `public` is removed;
- the [printer check](#printer-check);
- for each module, links the entry `lake exe generate entry <domain>/<model>` with the `wesl` compiler through the crate's `shaders::PACKAGE` (`link-check/`). The entry imports every exported name of the module and calls each one from a compute entry point. The check requires the link to keep as many package functions as `Evidentc.Wesl.Package.link`, and validates the linked WGSL with naga. An entry that imports a name the module does not declare must fail to link;
- `cargo build` and `cargo test` of the crate, and `cargo hack test` with `--each-feature` and with `--all-features`, which run the generated tests (the GPU test only where a Vulkan adapter is found; the evident-kernels workflow has none, so there it prints that it skipped);
- in a copy of the crate, changes the first shift amount of `xorshift32_step` in the Rust module from 13 to 12 and makes the link entry of `checksum/crc16_ccitt_false` import an undeclared name, and requires that exactly the two generated tests that cover them fail. The same check for the GPU test, with a changed WESL constant, is in `experiments/gpu-conformance/run.sh`, which runs on lavapipe;
- mutation testing of the crate's tests on the Rust kernels (`mutants.py rust`, see [Mutation testing](#mutation-testing));
- runs the vector and oracle tests of the per-model experiments, unchanged, against the crate's modules: the xorshift32 reference sequences and oracle, the host helper (including the rejection of `&[u32]`), and the chip-word and CRC-16 reference vectors. With `--exhaustive` it also runs the checks over every nonzero `u32` and the full period from seed 1.

The proofs, the mutation testing of the model-level oracles and the claims of each model are checked by the experiment of that model. In this check the WESL functions are validated and linked, not run on a GPU. That the `wesl` compiler links as `Evidentc.Wesl.Package.link` does is tested only on the number of functions kept for these three entries.

## Printer check

The proofs are about the Rust and WGSL ASTs; the files hold the text that `Evidentc.Rust` and `Evidentc.Wgsl` print from them. The printers are not proven to print text that reads back as the same AST, so `check.sh` checks them on the kernels of the crate:

- `lake exe generate asts` writes each Rust and WGSL AST of the kernels in a canonical form (`EvidentKernels.Canonical`): an S-expression of the function's name, parameters and their types, result type, statements in order, and expression trees (operators, operands and their grouping, literal values). Parentheses are not in the form; they show through the tree they give;
- `printer-check/` (syn `=2.0.119`, naga `=30.0.2`) parses `src/<domain>/<model>.rs` with syn, and `src/shaders/<domain>/<model>.wesl` with `public` removed with naga's WGSL front end and validator, writes the function of the same name in the same form, and requires the two to be equal. For WGSL the form is built from naga's IR, after type inference and constant evaluation: a literal has the type naga gives it, and declarations and statements are put in source order by their spans;
- the same check runs on the text that the printers print for the ASTs alone (`lake exe generate printed`), and, as teeth, on that text changed as three broken printers would print it: the tokens of `<<` and `>>` swapped, parentheses dropped, and the suffix `u` of WGSL literals dropped. Each must fail on exactly the functions that `check.sh` lists. A change that gives the same tree is not a wrong printer for that function and is not detected: Rust and naga group `x ^ x << 13` as `x ^ (x << 13)`, so dropped parentheses are caught only in `crc16_ccitt_false_magic_id`, where they change the grouping of `^`; and naga converts the unsuffixed literal of `x << 13` to `u32`, so the dropped suffix is caught only where it makes a `var` an `i32`.

This tests the printers on these eight functions, as parsed by these versions of syn and naga. It says nothing about other ASTs, and rustc or another WGSL implementation could read the text differently.

## Mutation testing

`mutants.py` checks that the tests the crate ships fail when a generated kernel is wrong. A mutant is a copy of the crate in which one line of one kernel has one operator or one integer constant replaced: `^` by `|` and by `&`, `^=` by `|=` and by `&=`, `<<` by `>>` and `>>` by `<<`, a shift amount n by n − 1 and n + 1 (within 0 to 31), and any other integer constant n by n − 1 and n + 1. The kernels are the four functions of the WESL package and the Rust functions of the same names: `xorshift32_step`, `xorshift32_chip_word`, `xorshift32_state32` and `crc16_ccitt_false_magic_id` (not `xorshift32_next` or the host helper, which are not generated from a kernel AST).

- `mutants.py rust` (run by `check.sh`) mutates the Rust modules and runs `cargo test --features random,checksum` on each copy.
- `mutants.py wesl` (run by `experiments/gpu-conformance/run.sh`, on lavapipe) mutates `src/shaders/<domain>/<model>.wesl` and runs `cargo test --features gpu-test` on each copy, so that the WESL function runs on the Vulkan adapter.

A mutant counts as detected only if the copy compiles, `cargo test` exits with code 101, the vector test of the mutated model (`rust_matches_lean_vectors` or `wesl_on_gpu_matches_lean_vectors`) is among the failed tests, and no test of another model failed. A mutant that does not compile stops the script with an error; it is not counted. The script also requires that the unmutated copy passes (and, for `wesl`, that the GPU test ran all 4 functions and did not skip), and that cargo recompiled the crate for each mutant.

The kernels are unrolled, so most lines repeat (32 rounds in the chip word and state32, 6 bytes in the CRC). By default the script makes every mutant of each distinct line of a kernel at one occurrence of that line, chosen as SHA-256(path, function, line) mod (number of occurrences); this is the run in CI, 144 mutants per target. `--all` makes every mutant at every occurrence (1421 per target); it took about 20 minutes (Rust) and 34 minutes (WESL) on 4 CPU cores and is not run in CI. Both selections are deterministic; `--list` prints them.

### Equivalent mutants

A surviving mutant must be listed in `EQUIVALENT` in `mutants.py`, with a reason, and every listed mutant that is generated must survive. The listed mutants return the same value as the original on every input. The arguments below are by hand; they are not proven in Lean. The WESL lines are the same with `u` after each integer literal and `var` for `let mut`.

| Function | Line (Rust) | Mutant | Occurrence | Why the result is unchanged |
|---|---|---|---|---|
| `xorshift32_chip_word` | `let mut w = 0;` | `0` → `1` | the only one | w is shifted left by 1 thirty-two times before it is returned, so its initial value leaves the 32-bit word |
| `xorshift32_chip_word` | `w = (w << 1) ^ (x >> 31);` | `^` → `\|` | all 32 | bit 0 of `w << 1` is 0 and `x >> 31` is 0 or 1, so the operands share no set bit and a ^ b = a \| b |
| `xorshift32_chip_word` | `w = (w << 1) ^ (x >> 31);` | `<<` → `>>`, `1` → `0`, `1` → `2` | the first | w is 0 in the first round, so every shift of it is 0 |
| `xorshift32_chip_word` | `x = x ^ (x >> 17);` | `^` → `\|`, `17` → `16`, `17` → `18` | the last | after this line the result reads only bit 31 of `x ^ (x << 5)`, that is bits 31 and 26 of this line's value; each mutant changes only bits 0 to 15 of it (`x >> 16` < 2^16) |

The default selection generates the first two rows (one mutant each); the occurrences that it picks for the other two rows are not the equivalent ones.

### Results

Mutation score: detected / (mutants − equivalent). Rust: `RUSTUP_TOOLCHAIN=1.97.1`, x86_64 Linux. WESL: the GPU test on Mesa lavapipe 25.2.8-0ubuntu0.24.04.5 (LLVM 20.1.2), adapter "llvmpipe (LLVM 20.1.2, 256 bits)", wgpu 30.0.2. Crate as of this commit; each count is printed at the end of the script's output (`mutation score`).

Default selection (CI):

| Kernel | Rust: mutants / detected / equivalent | WESL: mutants / detected / equivalent | Score (both) |
|---|---|---|---|
| `xorshift32_step` | 15 / 15 / 0 | 15 / 15 / 0 | 100% |
| `xorshift32_chip_word` | 23 / 21 / 2 | 23 / 21 / 2 | 100% |
| `xorshift32_state32` | 15 / 15 / 0 | 15 / 15 / 0 | 100% |
| `crc16_ccitt_false_magic_id` | 91 / 91 / 0 | 91 / 91 / 0 | 100% |
| total | 144 / 142 / 2 | 144 / 142 / 2 | 100% |

Every occurrence (`--all`, run once, not in CI):

| Kernel | Rust: mutants / detected / equivalent | WESL: mutants / detected / equivalent | Score (both) |
|---|---|---|---|
| `xorshift32_step` | 15 / 15 / 0 | 15 / 15 / 0 | 100% |
| `xorshift32_chip_word` | 705 / 666 / 39 | 705 / 666 / 39 | 100% |
| `xorshift32_state32` | 480 / 480 / 0 | 480 / 480 / 0 | 100% |
| `crc16_ccitt_false_magic_id` | 221 / 221 / 0 | 221 / 221 / 0 | 100% |
| total | 1421 / 1382 / 39 | 1421 / 1382 / 39 | 100% |

What this shows: each of these mutants, if it were the generated code, would be caught by the crate's tests on the test vectors (`vectors.txt`) or is equivalent. It says nothing about other kinds of faults (a deleted or reordered line, a wrong variable, a change to two places at once), and the vectors remain a finite sample of the inputs. The counts of the default selection are also recorded in the manifest of each model, as the claims `rust_tests_detect_mutants` and `wesl_tests_detect_mutants` (see [Manifests and the assurance report](#manifests-and-the-assurance-report)); the counts of `--all` are not, because no check reruns them.

## Record: comparison with the former per-model crates

Before this crate replaced them, the repository had one crate per model: `crates/xorshift32/`, `crates/xorshift32-chip-word/` and `crates/crc16-ccitt-false/` (Rust module, plain WGSL file, manifest and a hand-written `Cargo.toml` each). A script, `compare-legacy.sh`, mapped every file of those crates other than `Cargo.toml` to its place in this crate and failed on any difference it could not explain. Its last run, on a tree with both this crate and the former crates (commit `3fc9c13f793d9f98f4492298835d6b323da1311c` on `main`), passed with exit code 0:

| Former file | File here | Relation |
|---|---|---|
| `xorshift32/src/lib.rs` | `src/random/xorshift32.rs` | same bytes |
| `xorshift32/src/host.rs` | `src/random/xorshift32/host.rs` | same bytes |
| `xorshift32-chip-word/src/lib.rs` | `src/random/chip_word.rs` | same bytes |
| `crc16-ccitt-false/src/lib.rs` | `src/checksum/crc16_ccitt_false.rs` | same bytes |
| `xorshift32/xorshift32.wgsl` | `src/shaders/random/xorshift32.wesl` | `fn ` at the start of a line replaced by `public fn `, nothing else |
| `xorshift32-chip-word/xorshift32_chip_word.wgsl` | `src/shaders/random/chip_word.wesl` | same as above |
| `crc16-ccitt-false/crc16_ccitt_false.wgsl` | `src/shaders/checksum/crc16_ccitt_false.wesl` | same as above |
| `xorshift32/manifest.json` | `manifests/random/xorshift32.json` | equal except the claim lines `wesl_output_validates` (replaced) and `wesl_package_links` (added); one line of each |
| `xorshift32-chip-word/manifest.json` | `manifests/random/chip_word.json` | same as above |
| `crc16-ccitt-false/manifest.json` | `manifests/checksum/crc16_ccitt_false.json` | same as above |

The files of this crate that no former crate had are `Cargo.toml`, `Cargo.lock`, `build.rs`, `src/lib.rs`, `src/random.rs` and `src/checksum.rs`. The comparison covered that one tree only. The former crates and the script remain in the repository history before the commit that removed them.
