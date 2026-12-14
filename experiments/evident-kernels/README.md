# evident-kernels

Generate one crate, `crates/evident-kernels/`, that holds the kernels of several models, both as Rust modules and as the WESL package `evident_kernels`, and check that package against the WESL package model of the evidentc library (`Evidentc/Wesl/Package.lean`).

## The crate

| Model | Rust module (Cargo feature) | WESL module | Manifest |
|---|---|---|---|
| xorshift32 step, safe API, GPU host helper | `random::xorshift32` (`random`) | `src/shaders/random/xorshift32.wesl` | `manifests/random/xorshift32.json` |
| xorshift32 chip word and state after 32 steps | `random::chip_word` (`random`) | `src/shaders/random/chip_word.wesl` | `manifests/random/chip_word.json` |
| xoshiro128++ and xoshiro128** output functions | `random::xoshiro128_output` (`random`) | `src/shaders/random/xoshiro128_output.wesl` | `manifests/random/xoshiro128_output.json` |
| xoshiro128 state update, as a function that returns the next state (`[u32; 4]`, `array<u32, 4>`) and as an update in place (`&mut [u32; 4]`, `ptr<function, array<u32, 4>>`) | `random::xoshiro128_state` (`random`) | `src/shaders/random/xoshiro128_state.wesl` | `manifests/random/xoshiro128_state.json` |
| one try of a uniform integer below a bound, as `arc4random_uniform` rejects and reduces a candidate (`[u32; 2]`, `array<u32, 2>`: the value and whether it is accepted) | `random::bounded_u32` (`random`) | `src/shaders/random/bounded_u32.wesl` | `manifests/random/bounded_u32.json` |
| a repeating 8 × 8 tile of a 64-bit pattern applied to the four bytes of an image word (each byte raised by an amount with saturation at 255 where the pattern bit is 1, lowered with saturation at 0 where it is 0), the same with a mask that selects the channels the pattern changes, and the same masked pattern applied to the bytes of one pixel given by its column and row | `image::tile_pattern` (`image`) | `src/shaders/image/tile_pattern.wesl` | `manifests/image/tile_pattern.json` |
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

`bash experiments/evident-kernels/generate-crate.sh` writes every file of the crate except `Cargo.toml` (written by hand) and `Cargo.lock` (kept by cargo; both committed). It runs the generators of the per-model experiments (`experiments/integer-prng`, `experiments/chip-word`, `experiments/xoshiro128-output`, `experiments/xoshiro128-state`, `experiments/bounded-u32`, `experiments/tile-pattern`, `experiments/crc16`) through their own `generate-crate.sh` and moves their files into place. The Rust modules are copied unchanged. In each WESL module, `fn ` at the start of a line becomes `public fn `, because WESL lets another package import only a `public` declaration. Each manifest is the per-model manifest as the crate ships it (`lake exe generate manifest`; see [Manifests and the assurance report](#manifests-and-the-assurance-report)). The script also writes `src/lib.rs`, `src/random.rs`, `src/checksum.rs`, `src/image.rs` and `build.rs`, and, from the manifests, the assurance report [`ASSURANCE.md`](ASSURANCE.md) in this directory (a second argument writes it elsewhere).

The crate ships tests that a consumer can run with `cargo test`. For each model `<domain>/<model>`, the script writes, in the directory of its Rust module (so that `scripts/required-bump` counts them as files of that model):

- `vectors.txt`, test vectors printed by the model's Lean generator from its reference: `lake exe generate oracle 20240601 1024` of `experiments/integer-prng` (64 boundary inputs and 1024 splitmix64 inputs, with `IntegerPrng.step`), and `lake exe generate vectors` of `experiments/chip-word` and of `experiments/crc16` (1006 rows each) and of `experiments/xoshiro128-output` (1008 rows) and `experiments/xoshiro128-state` (1010 rows, each a state and the four words of the next state) and `experiments/bounded-u32` (1144 rows, each a candidate, a bound, the value and whether it is accepted) and `experiments/tile-pattern` (`vectors.txt`, 4102 rows, the eight arguments of `tile_pattern_word` and its value; `vectors_masked.txt`, `lake exe generate vectors-masked`, 4103 rows, the nine arguments of `tile_pattern_masked_word` and its value; and `vectors_pixel.txt`, `lake exe generate vectors-pixel`, 4103 rows, the eight arguments of `tile_pattern_masked_pixel` and its value). No expected value is written by hand;
- `link_entry.wesl`, the entry `lake exe generate entry <domain>/<model>`;
- `tests.rs`, a `#[cfg(test)]` module declared in `src/lib.rs` with three tests: the Rust functions against `vectors.txt` (with the Cargo feature of the domain; every word of the result is compared, for a function that returns one word, one that returns an array, and one that updates an array in place, which the test fills with the arguments); the link of `link_entry.wesl` with `wesl` (`=0.6.0`, a dev-dependency) against `shaders::PACKAGE`, with the linked WGSL validated by `naga` (`=30.0.2`, a dev-dependency, the version that wgpu 30.0.2 uses); and, with the opt-in feature `gpu-test`, each WESL function run as a compute shader with `wgpu` (`=30.0.2`, Vulkan backend only) and compared with `vectors.txt`: the entry writes every word of the result (for an in-place function, the words left in a function-scope `var` that holds the arguments, whose pointer the entry passes). When wgpu finds no Vulkan adapter, the GPU test writes a line starting with `evident-kernels gpu-test: SKIPPED` to standard error and checks nothing; when it runs, it writes the adapter and the number of matched vectors. `wgpu` and `pollster` are optional dependencies enabled by `gpu-test`, because a feature cannot enable a dev-dependency.

`src/test_support.rs` holds the helpers of these tests. The vectors are finite samples of the inputs; the tests say nothing about other inputs.

The per-model experiments no longer have crates of their own; their `generate-crate.sh` takes the output directory as a required argument and is run only by this script.

The chip word is a model file of its own, `random/chip_word`, not part of `random/xorshift32`, as in `Evidentc.Wesl.emittedPackage`: it is a separate model with its own reference (`ChipWord.chips`) and claims. Its functions repeat the xorshift32 step in a loop of 32 iterations and import nothing. Importing `xorshift32_step` instead would need function calls, which the WGSL AST semantics does not have, so the value theorems of the package model (`Evidentc.Wesl.link_eval`, `Evidentc.Wesl.strip_eval`) would not cover it.

## Manifests and the assurance report

`lake exe generate manifest` turns the manifest of a per-model experiment into the manifest of the crate:

- the claim `wesl_output_validates`, which is about the per-model output without `public`, is replaced by two claims about the module as the crate ships it: `wesl_output_validates` (tested: naga on the module with `public` removed, and the [WGSL grammar check](#wgsl-grammar-check)) and `wesl_package_links` (tested: linked with wesl 0.6.0 and validated with naga);
- the claim `gpu_values` of chip-word, xoshiro128-output, xoshiro128-state, bounded-u32 and crc16 (unknown: the per-model WGSL is validated, not run) is replaced by `gpu_values` (tested: the crate's GPU test on lavapipe, on every row of the model's `vectors.txt`, as run by `experiments/gpu-conformance/run.sh`) and `gpu_values_other_platforms` (unknown: other GPUs, drivers and inputs). For xorshift32, the same GPU test is a further support of `gpu_matches_lean` (unknown in the integer-prng experiment: run once by hand in a browser, not recorded), and `gpu_values_other_platforms` is added. For tile-pattern, it is a further support of `cpu_gpu_agreement_wesl` (tested in that experiment on lavapipe by `run-tile-pattern.sh`) for `tile_pattern_word` on `vectors.txt`, and it replaces `masked_gpu_values` and `pixel_gpu_values` (unknown there: the masked and the pixel WGSL are validated, not run) for `tile_pattern_masked_word` on `vectors_masked.txt` and for `tile_pattern_masked_pixel` on `vectors_pixel.txt`; the model's `gpu_values_other_platforms` (unknown) is replaced by the crate's, about the three functions;
- the [printer check](#printer-check) is a further support (tested) of `rust_printer_faithful` and `wgsl_printer_faithful`, with the kernels of the module as its scope. The claims themselves, that the printers are faithful on every AST, stay assumed;
- `rust_tests_detect_mutants` and `wesl_tests_detect_mutants` record the [mutation testing](#mutation-testing) of the crate's tests for each kernel of the model, with the counts of the default selection that `mutants.py --counts` prints. The status `tested` rests on `check.sh` (Rust) and `gpu-conformance/run.sh` (WESL), which fail unless every mutant that is not listed as equivalent is detected and every listed one survives; when they pass, the detected mutants are exactly the counted ones less the equivalent ones;
- every claim gets a target (`rust`, `wesl`, or `shared` when it is about neither target alone) and a layer (`model`, `lowering`, `printing`, `linking`, `execution`), from the table `places` in `Main.lean`, else from the shared table `Evidentc.Report.place` in `Evidentc/Report.lean`. A claim that neither table lists stops the generator.

Each manifest also has the member `cost` of the per-model manifest, unchanged: the static cost of every kernel printed from an AST (`Evidentc.Cost`), in Rust and in WGSL, with the counts of each kind of operation as written (`static`) and as evaluated by one call (`per_call`, each loop body counted once per iteration), and the loops. It is a static measure of the emitted text, not a benchmark: it shows nothing about compiler or driver optimisation, scheduling, memory, register pressure or GPU occupancy (see the [README](../../README.md#static-cost-) of the repository). The functions written from fixed templates rather than ASTs (the safe API and the GPU host helper of xorshift32) have no cost. Since the manifests are committed and compared with the generators' output, a change of the emitted code that changes a count shows in the diff of the manifest.

A claim with a further independent support lists it under `further_supports`; the claim's own status, evidence and scope are its first support, as in `Evident.Verification.Assurance.Conclusion`.

`lake exe generate report DIR` reads the manifests under `DIR` (`Evidentc.Report`, with `Lean.Json`) and prints the assurance report: for each kernel, the number of supports of each status for each target and layer, every claim with the statuses of its supports, and, apart, every claim with a refuted support, which meets no requirement (`Evident.Verification.Assurance.not_satisfied_of_refuted`). A claim without a target or a layer is an error. The report is committed as [`ASSURANCE.md`](ASSURANCE.md); `check.sh` regenerates it with the crate and fails when it differs, so a change of a status, a support or a claim shows in the diff of the report.

## The package model

`EvidentKernels.kernelsPackage` is `Evidentc.Wesl.emittedPackage` on the WGSL ASTs that the generators print. `EvidentKernels.kernelsPackage_layout` proves that it satisfies the layout rule (`Evidentc.Wesl.Layout`), as an instance of `Evidentc.Wesl.emittedPackage_layout`. Every function of the package model has its WGSL AST (`Evidentc.Wesl.FnBody`): a `u32` function, or, in `random/xoshiro128_state`, a function that returns an array and one that updates an array through a pointer, or, in `random/bounded_u32`, a function that returns an array. So the value theorems of linking (`Evidentc.Wesl.link_eval`, `strip_eval`) cover every function: evaluated by its linked name, a kept function gives the words its AST gives (`Evidentc.Wesl.FnBody.eval`), in the stripped and in the unstripped result. That the AST computes the model's value is proven by the lowering theorems of each experiment (for example `Evidentc.Ir.ArrayProgram.toWgsl_eval` and `toWgslInPlace_run`). The link entry (`EvidentKernels.entry`) calls each function from the shape of its AST (`EvidentKernels.entryCall`): a `u32` function on the first words of the buffer, the array function likewise, and the in-place function on a `var` that holds them.

`EvidentKernels.Scan` reads WESL text into the package model. It is a scanner for a subset of WESL, not a parser, and nothing about it is proven. Its `#guard` fixtures check that it reads imports, declarations, visibility and references, and that the layout rule then rejects a wildcard import, an import of a non-public declaration, an entry point, a module-scope `var`, an `override`, an import cycle, a name both declared and imported, a file outside `<domain>/<model>.wesl`, an external import, a qualified reference and conditional translation. Exported names are the `public` declarations. References are approximated as the identifiers that name a declaration or an import of the module, so an unresolved name is left to the WESL and WGSL tools.

## Checks

`bash experiments/evident-kernels/check.sh` (Rust 1.97.1 or later, cargo-hack, naga-cli, network access to crates.io; the `check (evident-kernels)` job of the experiments workflow runs it without `--exhaustive`). Every cargo command runs with `--locked`, against the committed `Cargo.lock` of the crate and of `link-check/`. It does the following:

- builds the Lean library (the scanner fixtures and `kernelsPackage_layout`) and checks that the layout theorems depend on `propext` and `Quot.sound` only;
- regenerates the crate into `out/crate`, adds the committed `Cargo.toml` and `Cargo.lock`, checks with `cargo metadata --locked` that the lockfile matches, and fails if the result differs from the committed crate (so a change to the generator of any per-model experiment that changes its output fails here until the crate is regenerated), or if the assurance report differs from `ASSURANCE.md`;
- runs `scripts/required-bump` with `out/crate` as the old directory against copies of it, each with one change, and checks the printed bump or exit code (23 cases, from versions 1.2.3, 0.4.0 and 0.0.1): a changed model layer, a changed mapping layer with and without changed code, code changed without a changed fingerprint (exit code 1), an added model (`random/xorshift32_copy`), a removed model (`random/chip_word`, which has no layer fingerprints), a changed file of a model without layer fingerprints (exit code 2: Rust module, WESL module or manifest), and a changed shared file (`src/lib.rs`, exit code 1). A one-model crate (`manifest.json`) against this crate must be refused with exit code 2;
- `lake exe generate layout crates/evident-kernels/src/shaders`: reads the package into the model, runs `checkLayout`, and requires that it equals `kernelsPackage` up to the function bodies and that each module file contains the printed text of its ASTs. Copies of the package with a wildcard import, an entry point or a function without `public` must be rejected;
- validates each WESL module with naga once `public` is removed (the [WGSL grammar check](#wgsl-grammar-check) reads it too, in the printer check);
- the [printer check](#printer-check);
- checks that the member `cost` of each manifest names exactly the Rust and WGSL functions printed from ASTs (`lake exe generate asts`), and, as a negative control, that a copy of the regenerated crate with one count of `manifests/random/xorshift32.json` changed differs from the committed crate;
- for each module, links the entry `lake exe generate entry <domain>/<model>` with the `wesl` compiler through the crate's `shaders::PACKAGE` (`link-check/`). The entry imports every exported name of the module and calls each one from a compute entry point. The check requires the link to keep as many package functions as `Evidentc.Wesl.Package.link`, and validates the linked WGSL with naga. An entry that imports a name the module does not declare must fail to link;
- `cargo build` and `cargo test` of the crate, and `cargo hack test` with `--each-feature` and with `--all-features`, which run the generated tests (the GPU test only where a Vulkan adapter is found; the `check (evident-kernels)` job of the experiments workflow has none, so there it prints that it skipped);
- in a copy of the crate, changes the first shift amount of `xorshift32_step` in the Rust module from 13 to 12 and makes the link entry of `checksum/crc16_ccitt_false` import an undeclared name, and requires that exactly the two generated tests that cover them fail. The same check for the GPU test, with a changed WESL constant, is in `experiments/gpu-conformance/run.sh`, which runs on lavapipe;
- mutation testing of the crate's tests on the Rust kernels (`mutants.py rust`, see [Mutation testing](#mutation-testing));
- runs the vector and oracle tests of the per-model experiments, unchanged, against the crate's modules: the xorshift32 reference sequences and oracle, the host helper (including the rejection of `&[u32]`), and the chip-word, xoshiro128 output, xoshiro128 state update, bounded u32 and CRC-16 reference vectors. With `--exhaustive` it also runs the checks over every nonzero `u32` and the full period from seed 1.

The proofs, the mutation testing of the model-level oracles and the claims of each model are checked by the experiment of that model. In this check the WESL functions are validated and linked, not run on a GPU. That the `wesl` compiler links as `Evidentc.Wesl.Package.link` does is tested only on the number of functions kept for these six entries.

## Printer check

The proofs are about the Rust and WGSL ASTs; the files hold the text that `Evidentc.Rust` and `Evidentc.Wgsl` print from them. The printers are not proven to print text that reads back as the same AST, so `check.sh` checks them on the kernels of the crate:

- `lake exe generate asts` writes each Rust and WGSL AST of the kernels in a canonical form (`EvidentKernels.Canonical`): an S-expression of the function's name, parameters and their types, result type, statements in order (a loop with its bounds and the statements of its body), and expression trees (operators, operands and their grouping, literal values; a Rust `if` and a WGSL `select` with their comparison, the value when it holds and the value otherwise). Parentheses are not in the form; they show through the tree they give;
- `printer-check/` (syn `=2.0.119`, naga `=30.0.2`) parses `src/<domain>/<model>.rs` with syn, and `src/shaders/<domain>/<model>.wesl` with `public` removed with naga's WGSL front end and validator, writes the function of the same name in the same form, and requires the two to be equal. For WGSL the form is built from naga's IR, after type inference and constant evaluation: a literal has the type naga gives it, and declarations and statements are put in source order by their spans; a `let` is a named expression in naga's IR, written as a `let` statement where naga emits it, and a store through a pointer parameter is written as `*p = e`. A `for (var i = 0u; i < Nu; i++)` loop is, in naga's IR, a local variable with a constant initializer inside the loop and a `Loop` that starts with `if i < Nu {} else { break; }` and whose continuing block stores `i + 1u`; printer-check writes exactly that shape as the loop, and rejects any other loop. A Rust `for i in 0..Nu32` is read from syn as a loop over a half-open range;
- `lake exe generate wgsl-grammar` reads the same WGSL files with the productions of the WGSL grammar (the [WGSL grammar check](#wgsl-grammar-check)), writes each function in the same form, with the type that the suffix of a literal gives it (`13u` is `(lit u32 13)`, `13` is `(lit abstract_int 13)`), and requires it to equal the AST;
- the same checks run on the text that the printers print for the ASTs alone (`lake exe generate printed`), and, as teeth, on that text changed as nine broken printers (eight in Rust, which has no literal suffix) would print it: the tokens of `<<` and `>>` swapped; parentheses dropped; the tokens `+` and `*` swapped in WGSL, and the methods `wrapping_add` and `wrapping_mul` in Rust; the two values of every WGSL `select` (its first two arguments) and of every Rust `if` swapped, as a printer that took `select(f, t, cond)` for a C conditional `cond ? t : f` would print them; the comparison tokens `<` and `==` swapped; the suffix `u` of WGSL literals dropped; the tokens `&` and `|` swapped; the tokens `+` and `-` swapped in WGSL, and the methods `wrapping_add` and `wrapping_sub` in Rust; and the tokens `/` and `%` swapped. Each must fail on exactly the functions that `check.sh` lists. printer-check does not detect a change that gives the same tree: Rust and naga group `x ^ x << 13` as `x ^ (x << 13)`, so printer-check catches dropped parentheses only in `crc16_ccitt_false_magic_id`, where they change the grouping of `^`, and in the four xoshiro128 kernels, where the text no longer parses (in Rust the parentheses of the method calls go too; in WGSL `+` or `*` and `<<` may not be mixed without parentheses, and the array constructor and `(*state)[0u]` lose theirs); naga converts the unsuffixed literal of `x << 13`, of `s1 * 5` and of the index of `(*state)[0u]` to `u32`, so printer-check catches the dropped suffix only where it makes a `var` an `i32`; the Rust xoshiro128 output kernels have no shift, and the kernels other than those have no wrapping method. The swapped `+` and `*` reach the indirection `*state` of `xoshiro128_advance`, which then no longer parses, so the whole file `random/xoshiro128_state` and both its functions fail. `bounded_u32_try` is the only kernel with a `select` or an `if` and a comparison, so it is the one that the swapped values and comparisons reach; it has no shift; without the suffix `u`, naga makes `select(1, 0, r < t)` an `i32`, which `array<u32, 2>(...)` rejects. The WGSL grammar check fails on every WGSL function that a broken printer changes: on the eight with a shift for the swapped shifts, on all nine for the dropped parentheses (a parse error) and the dropped suffix, on the four xoshiro128 kernels and `bounded_u32_try` for the swapped `+` and `*`, and on `bounded_u32_try` for the swapped values and comparisons. The last three reach only the kernels with those tokens, and printer-check and the grammar check each fail on exactly these: the three functions of `image/tile_pattern` for all three; `bounded_u32_try` (an addition and `%`) for `+` and `-` and for `/` and `%`; `xoshiro128pp_output` (an addition) for `+` and `-`.

The loops of `random/chip_word` are reached by two of the broken printers in WGSL: without parentheses `for (...)` no longer parses, and with `<` and `==` swapped the condition `_k < 32u` becomes another tree. The increment `_k++` comes from the template of the loop, not from the token of `+`, so the swap of `+` and `*` leaves it as it is. The Rust loops `for _k in 0..32u32` have neither parentheses nor a comparison.

This tests the printers on these twenty-four functions, as parsed by these versions of syn and naga and, for WGSL, by the grammar check. It says nothing about other ASTs, and rustc or another WGSL implementation could read the text differently. No other WGSL implementation, such as Tint, was run.

## WGSL grammar check

naga 30.0.2 accepts `x ^ x << 13u` and `x << 1u << 2u` (checked with naga-cli 30.0.2 on a file holding them), which the WGSL grammar rejects. The rule, from the WGSL specification (W3C Candidate Recommendation Draft, 28 November 2026, <https://www.w3.org/TR/2026/CRD-WGSL-20261128/>), § 8.19 Expression Grammar Summary:

```
multiplicative_expression :
    unary_expression
  | multiplicative_expression multiplicative_operator unary_expression

additive_expression :
    multiplicative_expression
  | additive_expression additive_operator multiplicative_expression

shift_expression :
    additive_expression
  | unary_expression _shift_left unary_expression
  | unary_expression _shift_right unary_expression

binary_and_expression :
    unary_expression
  | binary_and_expression '&' unary_expression

binary_or_expression :
    unary_expression
  | binary_or_expression '|' unary_expression

binary_xor_expression :
    unary_expression
  | binary_xor_expression '^' unary_expression

bitwise_expression :
    binary_and_expression '&' unary_expression
  | binary_or_expression '|' unary_expression
  | binary_xor_expression '^' unary_expression
```

Every operand of `^` is a `unary_expression`, and so is each operand of `<<` and `>>`; a shift expression is a `unary_expression` only inside a `paren_expression` (`'(' expression ')'`). So `x ^ x << 13u` and `x << 13u ^ x` are not WGSL, and `x ^ (x << 13u)` is. Likewise an operand of `^` or of a shift cannot be an additive or multiplicative expression without parentheses: `x ^ y + z` and `x + y << 7u` are not WGSL, and `((x + y) << 7u)` is. The non-normative § 8.20 Operator Precedence and Associativity says the same in its table: a shift "requires parentheses" and binds "Unary"; binary XOR binds "Unary".

The suffix: an integer literal with the suffix `u` has type `u32`, and one without a suffix has type `AbstractInt` (§ 3.5.2 Numeric Literals). The shift `e1 << e2` with `e1: u32` takes `e2: u32` (§ 8.10 Bit Expressions), and an `AbstractInt` has a feasible automatic conversion to `u32` (§ 6.1.2 Conversion Rank), so `x << 13` is valid WGSL with the same value as `x << 13u`, and naga's IR, after its type inference, holds the same `u32` literal for both. That is why printer-check cannot see a dropped suffix in `xorshift32_step`. A `var` without a type takes the concretization of the type of its initializer (§ 7 Variable and Value Declarations), `i32` for `AbstractInt`, so `var c = 65535;` makes `c` an `i32`, and naga rejects the `^` of an `i32` and a `u32`; that is where printer-check sees it. The grammar check keeps the suffix in its form, so it sees every dropped suffix, as a form that differs from the AST.

`EvidentKernels.WgslGrammar` reads WGSL text with the productions of the grammar restricted to the forms that `Evidentc.Wgsl` prints for the `u32` subset and for the functions with several result words, and writes each function in the canonical form of `EvidentKernels.Canonical`. A text that needs any other production is rejected, even where it is valid WGSL: the check is strict, not complete. Each restricted production derives only what the production of the specification derives, so a text it accepts is a WGSL `translation_unit` (syntax only: types and the other rules are left to naga), and the tree it writes is the one the grammar gives. Its `#guard` fixtures check that it rejects `x ^ x << 13u`, `x << 13u ^ x`, `x << 1u << 2u` and a CRC-16 line without parentheses, and that it reads the printed text of every WGSL kernel as its AST; also that it reads `(*state)[0u]` and `*state[0u]` as different trees, rejects a trailing comma in an array constructor, an array constructor without a template list, a template list after another identifier, a pointer to another address space, an unclosed template list, a result type without a `return`, and a `return` without a result type. The subset:

| Subset (`EvidentKernels.WgslGrammar`) | Rule of the specification | Restriction |
|---|---|---|
| comments removed first | § 3.1 Parsing, § 3.3 Comments | line-ending comments only; a block comment is rejected |
| blankspace | § 3.2 Blankspace and Line Breaks | none |
| the longest token at each position | § 3.1 Parsing (longest token candidate), § 16.3 Syntactic Tokens | the parser accepts only `( ) [ ] { } , : ; = -> ^ & | << >> + - * / % < == ++` and the template lists below; no other `>`, and `<` only as a comparison of two `unary_expression`s, whose template list discovery candidate the closing `)` pops before any `>` at its depth |
| `_template_args_start`, `_template_args_end` | § 3.9 Template Lists (template list discovery) | only after the identifiers `array` and `ptr`, with `<` right after the identifier and not followed by `<` or `=`; each `>` up to the matching one ends a template list, so the `>>` that ends `ptr<function, array<u32, 4>>` is two template ends; inside, only identifiers, decimal literals, `,` and nested template lists |
| identifier | § 3.7 `ident`, `ident_pattern_token`; § 16.1 Keyword Summary; § 16.2 Reserved Words | ASCII `[A-Za-z_][A-Za-z0-9_]*` only; a keyword, a reserved word, `_` and a name starting with `__` are rejected |
| integer literal | § 3.5.2 `decimal_int_literal` | decimal only (`/0[iu]?/`, `/[1-9][0-9]*[iu]?/`); hexadecimal and floating point literals are rejected, and so is a `u` or `i` literal out of range |
| `function_decl*` | § 2 `translation_unit`, `global_decl` | no directives, no other declarations |
| `'fn' ident '(' param (',' param)* ')' ('->' type)? compound` | § 11.1 `function_decl`, `function_header`, `param_list` | no attributes, no trailing comma; a function with a result type ends with a `return`, one without has none |
| `ident ':' type` | § 11.1 `param` | no attributes |
| `type`: `ident`, `'array' '<' type ',' int_literal '>'`, `'ptr' '<' 'function' ',' type '>'` | § 6.9 `type_specifier`, `template_elaborated_ident`; § 6.2.9 Array Types; § 6.5.3 Reference and Pointer Types; § 14.3 Address Spaces | a template list only on `array` (an element count that is a decimal literal) and `ptr` (the address space `function`, no access mode) |
| `'{' statement* '}'` | § 9.1 `compound_statement` | no attributes |
| `'var' ident '=' expression ';'` | § 9.6 `statement`; § 7.4 `variable_or_value_statement`, `variable_decl`, `optionally_typed_ident` | no template list, no type |
| `'let' ident '=' expression ';'` | § 9.6 `statement`; § 7.4 `variable_or_value_statement`, `optionally_typed_ident`; § 7.2.3 let Declarations | no type |
| `'*' ident '=' expression ';'` | § 9.6 `statement`, `variable_updating_statement`; § 9.2 `assignment_statement`; § 8.19 `lhs_expression` (`'*' lhs_expression`), `core_lhs_expression`; § 9.2.1 Simple Assignment | one `*`, then an `ident` |
| `ident '=' expression ';'` | § 9.6 `statement`, `variable_updating_statement`; § 9.2 `assignment_statement`; § 8.19 `lhs_expression`, `core_lhs_expression` | the left-hand side is an `ident`; `=` only |
| `'for' '(' 'var' ident '=' expression ';' expression ';' ident '++' ')' '{' statement* '}'` | § 9.6 `statement`; § 9.4.4 `for_statement`, `for_header`, `for_init`, `for_update`; § 9.3 `increment_statement`; § 9.1 `compound_statement` | the initializer is a `var` declaration as above, the condition and the update are present, the update is an increment of an `ident`; no attributes; the body holds the statements of this table but no `return` |
| `'return' expression ';'` | § 9.6 `statement`; § 9.4.10 `return_statement` | with an expression, as the last statement of the body of a function with a result type |
| `unary ('^' unary)+`, `unary ('&' unary)+`, `unary ('\|' unary)+` | § 8.19 `expression` → `bitwise_expression` → `binary_xor_expression '^' unary_expression`, `binary_and_expression '&' unary_expression`, `binary_or_expression '\|' unary_expression` | one operator per chain (the grammar has no production that mixes them); grouped to the left, as the three productions are left recursive |
| `unary ('<<' \| '>>') unary` | § 8.19 `expression` → `relational_expression` → `shift_expression` | none |
| `unary ('<' \| '==') unary` | § 8.19 `expression` → `relational_expression` (`shift_expression _less_than shift_expression`, `shift_expression '==' shift_expression`), each `shift_expression` → `unary_expression`; § 8.9 Comparison Expressions | `<` and `==` only, each operand a `unary_expression` |
| `unary (('+' \| '-') unary)+` | § 8.19 `expression` → `relational_expression` → `shift_expression` → `additive_expression` → `additive_expression additive_operator multiplicative_expression`, each `multiplicative_expression` → `unary_expression` | `+` and `-`; grouped to the left, as `additive_expression` is left recursive |
| `unary (('*' \| '/' \| '%') unary)+` | § 8.19 `expression` → `relational_expression` → `shift_expression` → `additive_expression` → `multiplicative_expression` → `multiplicative_expression multiplicative_operator unary_expression` | `*`, `/` and `%`; grouped to the left, as `multiplicative_expression` is left recursive; `+` and `-` not mixed with `*`, `/` or `%` without parentheses |
| `unary` | § 8.19 `expression` → `relational_expression` → `shift_expression` → `additive_expression` → `multiplicative_expression` → `unary_expression` | none |
| `'*' unary` | § 8.19 `unary_expression` (`'*' unary_expression`); § 8.15 Indirection Expression | the only unary operator |
| `primary ('[' expression ']')?` | § 8.19 `unary_expression` → `singular_expression` (`primary_expression component_or_swizzle_specifier?`); § 8.5.3 Array Access Expression | at most one index, no member or swizzle |
| `ident`, `int_literal`, `'(' expression ')'`, `'array' '<' type ',' int_literal '>' '(' expression (',' expression)* ')'`, `'select' '(' expression ',' expression ',' expression ')'` | § 8.19 `primary_expression` (`template_elaborated_ident`, `literal`, `paren_expression`, `call_expression` → `call_phrase`); § 17.1.2.1 array; § 17.3.3 select | no call other than the array value constructor with its template list and `select` without one, with three arguments; no trailing comma in their arguments, no template list elsewhere, no bool or float literal |

The `f32` subset of `Evidentc.Wgsl` (its decimal literals) is not in the subset; no kernel of this crate uses it. The `u32` `+`, `-`, `*`, `/` and `%`, `&` and `|`, the comparisons `<` and `==`, and `select` are. The value of `e1 + e2`, `e1 - e2` and `e1 * e2` on `u32` is the sum, the difference and the product (§ 8.8 Arithmetic Expressions) modulo 2^32 ("Expressions on concrete integer types that overflow produce a result that is modulo 2^bitwidth", § 6.2.3 Integer Types). An expression is a const-expression (§ 8.1.1 const Expressions) only if every identifier in it resolves to a const-declaration or the like; `Evidentc.Ir.Program.toWgsl_noConstArith` proves that every `+`, `-`, `*` and `/` that the IR lowering emits has an operand that reads a parameter or a `var`, so none is a const-expression and the emitted code does not depend on how an implementation evaluates an overflowing constant. The value of `e1 % e2` on `u32` is the remainder of unsigned division (§ 8.8), and that of `e1 / e2` the quotient rounded toward zero (§ 8.8); a divisor of 0 is a shader-creation error when it is a const-expression, and otherwise `e1 % 0` gives 0 and `e1 / 0` gives `e1`; `Evidentc.Ir.Expr.checked` requires every divisor that the IR lowering emits to be non-zero by `Evidentc.Ir.Expr.nonZero`, which `Evidentc.Ir.Expr.nonZero_eval` proves. `select(f, t, cond)` is `t` when `cond` is true and `f` otherwise (§ 17.3.3 select), and `e1 < e2` and `e1 == e2` on `u32` are the unsigned order and equality (§ 8.9 Comparison Expressions).

Assumed, not checked: that the productions are copied correctly from the specification (by hand, from the version named above), and that the WGSL grammar is unambiguous, so that the tree written is the only one (§ 3.1 says it is parsed with an LALR(1) parser). Nothing about the check is proven.

Why a grammar check in Lean and not a second WGSL implementation: Tint, the WGSL front end of Dawn, is a large C++ build that CI would have to build or download, and it would test one more implementation rather than the rule. The parser of wgsl-analyzer and the grammar of tree-sitter-wgsl are third-party grammars, not the specification; whether they reject `x ^ x << 13u` was not tried. The Lean check adds no dependency (the `lake build` that `check.sh` already runs builds it), and each of its productions is set against a rule of the specification in the table above. It checks syntax only; a second implementation would also check types and the other rules, which here rest on naga alone.

## Mutation testing

`mutants.py` checks that the tests the crate ships fail when a generated kernel is wrong. A mutant is a copy of the crate in which one line of one kernel has one change, and these are all the changes made: `^` by `|` and by `&`, `^=` by `|=` and by `&=`, `<<` by `>>` and `>>` by `<<`; `&` by `|` and `|` by `&`; in WESL `+` by `-` and by `*`, `-` by `+`, and `*` by `+`; in Rust `wrapping_add` by `wrapping_sub` and by `wrapping_mul`, `wrapping_mul` by `wrapping_add`, `wrapping_sub` by `wrapping_add`, and `rotate_left` by `rotate_right`; `%` by `/` and `/` by `%`; the comparison `<` by `<=` and `==` by `!=`; in WESL the increment `++` of a loop by `--`; the two values of a choice swapped (the first two arguments of a WESL `select`, the two blocks of a Rust `if` expression); a shift amount n by n − 1 and n + 1 (within 0 to 31); an array index n (`state[n]`, `(*state)[nu]`) by n − 1 and n + 1 within the array (an index outside it does not compile); and any other integer constant n by n − 1 and n + 1 (below 2^32, since a larger `u32` literal does not compile). No other operator is mutated; `&`, `|`, `-` and `/` are mutated as binary operators written between spaces, as the printers write them. The indirection `*state` is not a product, and the element count `N` of `array<u32, N>` in a WESL body is part of a type (a wrong one does not compile); neither is mutated. The kernels are the eleven functions of the WESL package and the Rust functions of the same names: `xorshift32_step`, `xorshift32_chip_word`, `xorshift32_state32`, `xoshiro128pp_output`, `xoshiro128ss_output`, `xoshiro128_next`, `xoshiro128_advance`, `bounded_u32_try`, `tile_pattern_word`, `tile_pattern_masked_word` and `crc16_ccitt_false_magic_id` (not `xorshift32_next` or the host helper, which are not generated from a kernel AST).

- `mutants.py rust` (run by `check.sh`) mutates the Rust modules and runs `cargo test --features random,checksum,image` on each copy.
- `mutants.py wesl` (run by `experiments/gpu-conformance/run.sh`, on lavapipe) mutates `src/shaders/<domain>/<model>.wesl` and runs `cargo test --features gpu-test` on each copy, so that the WESL function runs on the Vulkan adapter.

A mutant counts as detected only if the copy compiles, `cargo test` exits with code 101, the vector test of the mutated model (`rust_matches_lean_vectors` or `wesl_on_gpu_matches_lean_vectors`) is among the failed tests, and no test of another model failed. A mutant that does not compile stops the script with an error; it is not counted. The script also requires that the unmutated copy passes (and, for `wesl`, that the GPU test ran all 12 functions and did not skip), and that cargo recompiled the crate for each mutant.

A line of a loop body is one line of the text, so its mutant changes every iteration: the 32 rounds of the chip word and of state32 are one loop body each. The CRC is unrolled, so its lines repeat (6 bytes). By default the script makes every mutant of each distinct line of a kernel at one occurrence of that line, chosen as SHA-256(path, function, line) mod (number of occurrences); this is the run in CI, 449 Rust and 482 WESL mutants. `--all` makes every mutant at every occurrence (579 Rust and 612 WESL mutants); it differs from the default selection only on the CRC, and is not run in CI. Both selections are deterministic; `--list` prints them. The bounds of a loop are constants like the others: the mutants change the start `0` and the count `32u32` of the Rust loops, and the initializer `0u`, the count `32u`, the comparison `<` and the increment `++` (to `--`) of the WESL loops.

### Equivalent mutants

A surviving mutant must be listed in `EQUIVALENT` in `mutants.py`, with a reason, and every listed mutant that is generated must survive. The listed mutants return the same value as the original on every input. The arguments below are by hand; they are not proven in Lean. The WESL lines are the same with the suffix `u` in place of `u32` on each integer literal and `var` for `let mut`, except in the rows marked (WESL) or (Rust), which are about one language only: the Rust module writes the rotation as `rotate_left`, the WESL module with two shifts and `^`; and the Rust module writes a `select` as an `if` expression.

| Function | Line (Rust) | Mutant | Occurrence | Why the result is unchanged |
|---|---|---|---|---|
| `xorshift32_chip_word` | `let mut w = 0u32;` | `0u32` → `1u32` | the only one | w is shifted left by 1 thirty-two times before it is returned, so its initial value leaves the 32-bit word |
| `xorshift32_chip_word` | `w = (w << 1u32) ^ (x >> 31u32);` | `^` → `\|` | the only one (in the loop body, so in all 32 rounds) | bit 0 of `w << 1` is 0 and `x >> 31` is 0 or 1, so the operands share no set bit and a ^ b = a \| b |
| `xoshiro128pp_output`, `xoshiro128ss_output` | (WESL) `return (((s0 + s3) << 7u) ^ ((s0 + s3) >> 25u)) + s0;`, `return (((s1 * 5u) << 7u) ^ ((s1 * 5u) >> 25u)) * 9u;` | `^` → `\|` | the only one | the operands of `^` are the two halves of a rotation by 7: bits 0 to 6 of `a << 7u` and bits 7 to 31 of `a >> 25u` are 0, so they share no set bit and a ^ b = a \| b |
| `xoshiro128_next`, `xoshiro128_advance` | (WESL) `a3 = (a3 << 11u) ^ (a3 >> 21u);` | `^` → `\|` | the only one | the same for a rotation by 11: bits 0 to 10 of `a3 << 11u` and bits 11 to 31 of `a3 >> 21u` are 0 |
| `bounded_u32_try` | the guard `if bound == 0u32 { 1u32 } else { bound }` of the second `%` (Rust), `select(bound, 1u, bound == 0u)` (WESL) | `1u32` → `2u32` (Rust), `1u` → `2u` (WESL) | the only one | the guard gives 2 instead of 1 only when bound is 0, where the dividend `-bound` is 0, and 0 % 2 = 0 % 1 = 0 |
| `bounded_u32_try` | (WESL) the guard `select(bound, 1u, bound == 0u)` of the first `%` and of the second | `1u` → `0u`, and `bound == 0u` → `bound == 1u` | the only one | the divisor becomes 0 only when bound is 0, where the original divides by 1, and for bound 1 the select still gives 1; WGSL gives `u32 % 0u` at run time the value 0 (§ 8.8 Arithmetic Expressions), and `r % 1u` and `0u % 1u` are 0 too. In Rust `% 0` panics, so these mutants are detected there; the IR rejects such a divisor (`Ir.Expr.nonZero`), so no generated kernel has one |
| `tile_pattern_word`, `tile_pattern_masked_word`, `tile_pattern_masked_pixel` | `let v = (word >> ((j << 3u32) & 24u32)) & 255u32;` (`pixel` in place of `word` in the pixel function) and the line that puts the byte back, `acc = acc \| (nb << ((j << 3u32) & 24u32));` (`nv` in the masked and the pixel function) | `24u32` → `25u32` | the only one (in the loop body) | j runs from 0 to 3, so `j << 3` is 0, 8, 16 or 24, whose bit 0 is 0, and `(j << 3) & 25 = (j << 3) & 24` |
| `tile_pattern_word`, `tile_pattern_masked_word`, `tile_pattern_masked_pixel` | `let hi = if s < 256u32 { s } else { 255u32 };` (Rust), `let hi = select(255u, s, s < 256u);` (WESL) | `256` → `255` | the only one | the comparisons differ only at s = 255, where both give 255, the value of s |
| `tile_pattern_word`, `tile_pattern_masked_word`, `tile_pattern_masked_pixel` | `let lo = if v < a { 0u32 } else { v.wrapping_sub(a) };` (Rust), `let lo = select(v - a, 0u, v < a);` (WESL) | `<` → `<=` | the only one | the comparisons differ only at v = a, where both give 0, the value of v − a |
| `tile_pattern_word`, `tile_pattern_masked_word`, `tile_pattern_masked_pixel` | (WESL) each guard `select(d, 1u, d == 0u)` of a `/` or `%` by `channels`, `width` or `scale` (five per word function, one more, of `c = b % channels`, in the masked function; the two of `scale` in the pixel function) | `1u` → `0u`, and `d == 0u` → `d == 1u` | the only one | the divisor becomes 0 only when d is 0, where the original divides by 1, and for d 1 the select still gives 1; WGSL gives `e / 0u` the value e and `e % 0u` the value 0 at run time (§ 8.8), which are `e / 1u` and `e % 1u`. In Rust these divisors panic; the IR rejects them (`Ir.Expr.nonZero`) |

The default selection generates the first two rows (one mutant each), the two rows of the rotations (one mutant per function, WESL only), the rows of `bounded_u32_try` (one mutant in Rust, five in WESL) and the rows of the tile pattern (4 mutants per function in Rust; 14 in WESL for `tile_pattern_word`, 16 for `tile_pattern_masked_word` and 8 for `tile_pattern_masked_pixel`).

When the chip word and state32 repeated their 32 rounds by hand, a mutant changed one round only, and more of them were equivalent: in the first round `w` is 0, so a changed shift of `w` gave the same value, and in the last round only bits 31 and 26 of `x ^ (x >> 17)` reach the result. In the loop a mutant changes every round, and those mutants are detected.

### Results

Mutation score: detected / (mutants − equivalent). Rust: `RUSTUP_TOOLCHAIN=1.97.1`, x86_64 Linux. WESL: the GPU test on Mesa lavapipe 26.2.4-1ubuntu1~26.04.1 (LLVM 22.1.2), adapter "llvmpipe (LLVM 22.1.2, 256 bits)", wgpu 30.0.2. Crate as of this commit; each count is printed at the end of the script's output (`mutation score`).

Default selection (CI):

| Kernel | Rust: mutants / detected / equivalent | WESL: mutants / detected / equivalent | Score (both) |
|---|---|---|---|
| `xorshift32_step` | 15 / 15 / 0 | 15 / 15 / 0 | 100% |
| `xorshift32_chip_word` | 26 / 24 / 2 | 28 / 26 / 2 | 100% |
| `xorshift32_state32` | 18 / 18 / 0 | 20 / 20 / 0 | 100% |
| `xoshiro128pp_output` | 7 / 7 / 0 | 14 / 13 / 1 | 100% |
| `xoshiro128ss_output` | 9 / 9 / 0 | 17 / 16 / 1 | 100% |
| `xoshiro128_next` | 16 / 16 / 0 | 21 / 20 / 1 | 100% |
| `xoshiro128_advance` | 22 / 22 / 0 | 27 / 26 / 1 | 100% |
| `bounded_u32_try` | 24 / 23 / 1 | 24 / 19 / 5 | 100% |
| `tile_pattern_word` | 100 / 96 / 4 | 102 / 88 / 14 | 100% |
| `tile_pattern_masked_word` | 121 / 117 / 4 | 123 / 107 / 16 | 100% |
| `tile_pattern_masked_pixel` | 87 / 83 / 4 | 89 / 81 / 8 | 100% |
| `crc16_ccitt_false_magic_id` | 91 / 91 / 0 | 91 / 91 / 0 | 100% |
| total | 536 / 521 / 15 | 571 / 522 / 49 | 100% |

Every occurrence (`--all`, run once, not in CI, before the xoshiro128 and bounded-u32 kernels were added and while the chip word and state32 still repeated their 32 rounds by hand; a record of that run. No line repeats within a body of the other kernels, and the rounds of the chip word and state32 are now a loop, so `--all` makes the same mutants as the default selection, above, except for the CRC):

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
