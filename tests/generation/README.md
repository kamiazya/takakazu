# generation

Downstream generation conformance: a small reference consumer that uses the takakazu libraries the way a downstream user does, and checks what it generates.

The suite is a Lake package, `generation`, that requires `evidentc` (the repository root) and `evident` (`std/`) by path, so a pull request is tested against its own tree. It holds one reference model, xorshift32 (shifts 13, 17, 5), in the namespace `Reference`:

- `Reference/Model.lean`: the model, a list of xorshift operations on `BitVec 32`, with `step_injective` (`bv_decide`), `step_zero` and `step_ne_zero`;
- `Reference/Contract.lean`: the contract (`nonzero` in, `nonzero` out) and `stepContract_sound`;
- `Reference/Ir.lean`, `Reference/RustLower.lean`, `Reference/WgslLower.lean`: the core IR, and its checked lowerings to the Rust and WGSL ASTs of `Evidentc.Target`, with the theorems that the ASTs denote the model (`rustStepOf_eval`, `wgslStepOf_eval`, `xorshift32Rust_eval`, `xorshift32Wgsl_eval` and the others listed in `Axioms.lean`);
- `Reference/Package.lean`: the WESL package of the crate in the package model of `Evidentc.Wesl`, with `referencePackage_layout`, and the link entry of its module;
- `Reference/Canonical.lean`: the Rust and WGSL ASTs in the canonical form that `printer-check` compares with the parsed text.

It also holds two fixtures of compiler constructs, stated in the shared IR `Evidentc.Ir` and lowered by `Evidentc.Ir.RustLower` and `Evidentc.Ir.WgslLower` (see [Fixtures](#fixtures)), and the negation cases of the shared printers (`F32NegPrint.lean`, `NegPrintCases.lean`; see [Negation cases](#negation-cases)).

The generator `Main.lean` (`lake exe generate`) writes the Rust step and its safe API, the Rust host helper, the WESL step, the test vectors (the model evaluated by compiled Lean on 64 boundary inputs and 1024 splitmix64 inputs), the link entry, and the manifest: its claims (proven, tested, assumed and unknown, each with its evidence and scope), the layer fingerprints (model, contract, mapping, and the IR program of each fixture) and the static cost. For the fixtures it writes the Rust and WESL modules and their test vectors, from the value model of each.

`generate.sh DIR` writes every generated file of the reference crate into DIR. `expected/` is that crate as committed: the generated files, plus a hand-written `Cargo.toml` (`publish = false`; the feature `xorshift32` for the Rust module, the features `array_state` and `guarded_div` for the Rust modules of the fixtures, and the opt-in feature `gpu-test`) and its `Cargo.lock`. It pins wesl 0.6.0, naga 30.0.2 and wgpu 30.0.2, with rust-version 1.97.1.

| File of `expected/` | Written from |
| --- | --- |
| `src/random/xorshift32.rs` | `generate rust-api`, then the module `host` with two doctests |
| `src/random/xorshift32/host.rs` | `generate rust-host` |
| `src/shaders/random/xorshift32.wesl` | `generate wesl`, with its function made `public` |
| `src/random/xorshift32/vectors.txt` | `generate oracle` |
| `src/random/xorshift32/link_entry.wesl` | `generate entry` |
| `src/fixture/NAME.rs` (NAME `array_state`, `guarded_div`) | `generate rust-fixture NAME` |
| `src/shaders/fixture/NAME.wesl` | `generate wesl-fixture NAME`, with its functions made `public` |
| `src/fixture/NAME/vectors.txt` | `generate oracle NAME` |
| `src/fixture/NAME/link_entry.wesl` | `generate entry fixture/NAME` |
| `manifest.json` | `generate manifest`, with the counts of `mutants.py --counts` |
| `src/lib.rs`, `src/random.rs`, `src/fixture.rs`, `src/test_support.rs`, `src/random/xorshift32/tests.rs`, `src/fixture/NAME/tests.rs`, `build.rs` | fixed text in `generate.sh` |

The generated tests (`src/random/xorshift32/tests.rs`) are:

- `rust_matches_lean_vectors` (feature `xorshift32`): the Rust step against `vectors.txt`;
- `wesl_module_links_and_validates` (always): the link entry linked with wesl against the WESL package of the crate, validated with naga;
- `wesl_on_gpu_matches_lean_vectors` (feature `gpu-test`): the WESL step run with wgpu on a Vulkan adapter against `vectors.txt`. Without an adapter it prints `SKIPPED` to standard error and checks nothing;
- `exhaustive_nonzero_and_next` and `exhaustive_period_from_seed_1`: ignored unless asked for, run by `check.sh --exhaustive`;
- the doctests of the module `host`: `gpu_seed_buffer` returns its seeds unchanged, and rustc rejects a `&[u32]` argument (`compile_fail,E0308`).

The generated tests of each fixture (`src/fixture/NAME/tests.rs`) are, in the same form:

- `rust_matches_lean_vectors` (feature NAME): the Rust functions against `vectors.txt`;
- `wesl_module_links_and_validates` (always): the link entry of the module, linked with wesl and validated with naga;
- one GPU test per WESL function (feature `gpu-test`): `wesl_next_on_gpu_matches_lean_vectors` and `wesl_advance_on_gpu_matches_lean_vectors` of `array_state`, and `wesl_on_gpu_matches_lean_vectors` of `guarded_div`. Each runs its function with wgpu on a Vulkan adapter and prints `generation-reference gpu-test: fixture::NAME::FUNCTION matched N vectors on ...`, or, without an adapter, `generation-reference gpu-test: SKIPPED, no Vulkan adapter (...): the WESL function fixture::NAME::FUNCTION was not run`, and checks nothing. A function that returns an array writes its words to the output buffer; `array_state_advance` is called on a function-scope `var` that holds the arguments, whose words are then written out.

## Run

```sh
bash tests/generation/check.sh               # every step but the exhaustive one
bash tests/generation/check.sh --exhaustive  # also step 11
```

To update `expected/` after a change to the generator, the model or the libraries:

```sh
bash tests/generation/generate.sh tests/generation/expected
```

Then review the diff and commit it. A change to `Cargo.toml` needs `cargo update -p <crate>` or `cargo metadata` without `--locked` to bring `Cargo.lock` up to date.

## Steps of `check.sh`

`check.sh` prints one `==>` line per step and stops at the first failure with `FAIL: <step>` and a nonzero exit code. Every cargo command runs with `--locked` and `RUSTFLAGS=-Dwarnings`. The copies of `expected/` in steps 9 and 10 build a crate of the same name into the same target directory, so each build of the crate or of a copy starts from `cargo clean -p generation-reference`, and steps 9 and 10 require that cargo compiled the copy.

1. `lake build` of `std/` alone and of the repository root alone, then of this package (the model, its proofs, the fixtures and their proofs, the WESL package, the generator and the negation cases), and the axioms of the 17 main theorems, of the 11 theorems of the fixtures and of `F32NegPrint.fixed_checked` in `Axioms.lean` (29 reports), checked with `scripts/check-axioms.py`: only `step_injective`, proven with `bv_decide`, may depend on `Lean.ofReduceBool`. The build of the repository root, the build of the negation cases and the axioms run with every Lean process under 3 GiB of resident memory (`scripts/lean-mem.py`). No Lean file of the suite may use `native_decide`.
2. Drift: `generate.sh` into `out/regen`, with `Cargo.toml` and `Cargo.lock` copied from `expected/`, must equal `expected/` (`diff -r`), the manifest with its fingerprints, claims and cost included. `cargo metadata --locked` fails if a `Cargo.lock` (of `expected/`, `printer-check/` or `link-check/`) is out of date.
3. Fingerprints: for each layer, the SHA-256 of `generate layer NAME` computed with `sha256sum` must equal the fingerprint that Lean prints (`generate fingerprints`) and the one in `expected/manifest.json`; there must be exactly the five layers: `model`, `contract`, `mapping`, and `fixture.array_state` and `fixture.guarded_div` (`reprStr` of the IR program of each fixture). The mapping layer also holds the printer rules that only the fixtures use and the fixed text of their modules (`fixtureMappingText`).
4. naga (`naga --input-kind wgsl`) validates the WESL module with `public` removed, and rejects it with its first shift amount replaced by `32u`. Then the fixtures: naga validates both of their modules with `public` removed; `grep -F` on their code lines (comment lines left out) must find the four constructs (see [Fixtures](#fixtures)), exactly one store through the pointer, and nine `u32` parameters of `guarded_div_rem`; and naga must reject each module changed on one line: `array_state_next` returning `array<u32, 3>` ("does not match the declared return type"), `*state = a0;` in `array_state_advance` ("doesn't match the type stored in"), the first guard of `guarded_div_rem` replaced by `0u` ("Division by zero") and by `select(d, 1u, d)` ("Expected selection condition to be a boolean value").
5. Printer round trip: `printer-check` parses `src/random/xorshift32.rs` with syn and `src/shaders/random/xorshift32.wesl` (with `public` removed) with naga, writes `xorshift32_step` in the canonical form of `Reference.Canonical`, and requires it to equal the AST it was printed from (`generate asts`); the same on the text the printers print for the ASTs alone (`generate printed`). Teeth: that text changed as four broken printers would print it (`<<` and `>>` swapped; `^` printed as `|`; each in Rust and in WGSL) must fail on exactly the function of that language.
6. Negation (see [Negation cases](#negation-cases)): `neg-print-cases` prints the Rust and WGSL functions of the cases and the canonical form of each AST; there must be `NEG_FUNCTIONS` (61) functions in each language, and `neg-print-check` (a second binary of `printer-check/`) must find all 122 equal to the trees they were printed from. naga-cli validates the WGSL, and `rustc -D warnings` compiles the Rust. Teeth: the Rust with the parentheses of a negated receiver of `sqrt`, `trunc` or `floor` dropped must still parse and differ in tree on exactly `NEG_RECEIVER` (6) functions, and with `-(n as f32)` written `-n as f32` on exactly `NEG_CONVERSION` (1); with `-(-x)` written `--x`, the WGSL must not parse (`ERROR wgsl`), and the Rust must not compile under `-D warnings` (rustc: use of a double negation). The counts are recorded in `out/tested-claims.json` (`neg.equal`, `neg.receiver`, `neg.conversion`).
7. Link: `link-check` links the link entry of the model with the wesl compiler (default options) against the WESL package of `expected/`, requires as many package functions in the result as the Lean linking model keeps (`// lean-link-keeps: 1`), and naga validates the linked WGSL. Teeth: an entry that imports and calls a name the module does not declare must fail with wesl's message that the module has no such declaration, and an entry that expects a wrong count must fail. wesl 0.6.0 does not resolve an import that the entry does not use, so an unused import of an undeclared name links without an error; the tooth uses the import. The same for the link entries of the fixtures (`lean-link-keeps: 2` and `1`; the entry calls the array functions and calls `array_state_advance` on a function-scope `var`), each with the tooth of a wrong count, and an entry that calls `guarded_div_rem` with eight arguments must fail with wesl's message of an incorrect number of arguments.
8. `cargo test` of `expected/`, then `cargo hack test --each-feature` and `cargo hack test --all-features`. Each run with the feature `gpu-test` must print the line of the GPU test (`matched N vectors` on an adapter, `SKIPPED` without one), and the line of the GPU test of each of the three functions of the fixtures, naming the function; the step prints these lines, and requires that the same check rejects copies of the two logs in which the line of one function (each of the four in turn) is missing, is cut inside the function's name by a `test ... ok` line, or follows a `test ... ` on the same line; it requires that the three vector tests and the `compile_fail` doctest ran.
9. Teeth in copies of `expected/`, each tested with the features `xorshift32,array_state,guarded_div`: with the first shift amount of the Rust step changed from 13 to 12, exactly `random_xorshift32_tests::rust_matches_lean_vectors` fails; with the first shift amount 9 of `array_state_next` made 8, exactly `fixture_array_state_tests::rust_matches_lean_vectors`; with the `1` of the guard of the `/` of `guarded_div_rem` made `2`, exactly `fixture_guarded_div_tests::rust_matches_lean_vectors`; with the link entry importing and calling an undeclared name, exactly `random_xorshift32_tests::wesl_module_links_and_validates` fails, with the same message of wesl.
10. Mutation testing (`mutants.py`): each mutant of `xorshift32_step` (one operator or one shift amount changed: `^=` by `|=` and `&=`, `<<` and `>>` swapped, a shift amount n by n - 1 and n + 1), and of the Rust functions of the fixtures (`^` by `|` and `&`, `&` by `|`, `/` and `%` swapped, `==` by `!=`, `wrapping_add`, `wrapping_sub`, `wrapping_mul` and `rotate_left` replaced, the two blocks of an `if` swapped, a shift amount, an array index or another constant n by n - 1 and n + 1, keeping shifts below 32 and indices in the array), runs `cargo test --features xorshift32,array_state,guarded_div`, and must fail the vector test of its own model and no other test. A divisor guard changed to give 0 panics in Rust, which fails the test. The script prints the numbers of mutants and of detected mutants of each function, and `check.sh` requires both to equal `MUTANTS` (15) for `xorshift32_step`, `MUTANTS_ARRAY_STATE_NEXT` (16), `MUTANTS_ARRAY_STATE_ADVANCE` (22) and `MUTANTS_GUARDED_DIV_REM` (23), so a list that silently shrinks fails. The manifest states the same counts, from `mutants.py --counts`, and the drift check compares them. The WESL functions are not mutated here.
11. With `--exhaustive`, in release mode (`cargo test --release -- --ignored`): every nonzero u32 is mapped to a nonzero u32 by the Rust step and `xorshift32_next` agrees with it, and from seed 1 the step returns to 1 after exactly 2^32 - 1 steps. The tests print both counts.
12. Tested claims: the steps above record what they observe in `out/tested-claims.json` (`scripts/tested-claims.py`): the rustc, naga-cli and host of the run, the crate versions of the three `Cargo.lock` files, the counts of the test vectors (from the header of `vectors.txt`, whose rows must add up to them), the numbers of mutants and of detected mutants, the number of vectors the GPU test matched where an adapter was found, and, with `--exhaustive`, the number of nonzero inputs and the period. `tested-claims.py verify` requires `expected/manifest.json` to state each of them, by the rules of `tested-claims.txt`, which has a rule for every tested claim; the claims checked only with `--exhaustive` are reported as not checked without it. The record also holds the vector counts of each fixture, the mutant counts of each function, and, where an adapter is found, the number of vectors each GPU test of the fixtures matched. As negative controls, the manifest with the count of detected mutants of `xorshift32_step` lowered by one must fail, and so must the manifest with the count of detected mutants of `guarded_div_rem` lowered by one.

## What the steps show and what they do not

This section is about the reference model xorshift32; the fixtures have their own list under [Fixtures](#fixtures). The theorems are proofs about the Rust and WGSL ASTs under the semantics of `Evidentc.Rust` and `Evidentc.Wgsl`. That those semantics agree with rustc and with WGSL, and that the printed text is the AST, are assumptions (`rust_semantics_faithful`, `wgsl_semantics_faithful`, `rust_printer_faithful`, `wgsl_printer_faithful` in the manifest). Steps 5 and 8 test them on this one output only: the round trip of one function per language, and the step on 1088 inputs. The exhaustive step covers every nonzero input of the Rust step on the CPU. The values computed by the WESL step on a GPU are not checked unless a Vulkan adapter is present (`gpu_matches_lean` is `unknown` in the manifest).

## Fixtures

The two fixtures in `Constructs/` cover four constructs of the lowerings of `Evidentc.Ir` that the reference model xorshift32 does not use. They are fixtures for testing the compiler, not functions for use. Each is a value model in plain Lean, test vectors printed from it, and an IR program (`Evidentc.Ir.ArrayProgram`) proven equal to it.

| Construct | Function | Fixture |
| --- | --- | --- |
| a function that returns `array<u32, N>` (`[u32; N]` in Rust) | `array_state_next` (N = 4), `guarded_div_rem` (N = 2) | `Constructs.ArrayState`, `Constructs.GuardedDiv` |
| a whole-array store through a `ptr<function, array<u32, 4>>` parameter (`&mut [u32; 4]` in Rust) | `array_state_advance` | `Constructs.ArrayState` |
| `/` and `%` by a divisor guarded with `select` (`if` in Rust) | `guarded_div_rem` | `Constructs.GuardedDiv` |
| 8 or 9 parameters | `guarded_div_rem` (9) | `Constructs.GuardedDiv` |

- `Constructs.ArrayState`: the linear state update of xoshiro128++ and xoshiro128** on four words (`next`), as one program lowered twice: `array_state_next(s0, s1, s2, s3) -> array<u32, 4>` and `array_state_advance(state: ptr<function, array<u32, 4>>)`, which ends with `*state = array<u32, 4>(..)`. Proven: `program_eval` (the program is `next` on every state), `nextRust_eval`, `advanceRust_run`, `nextWgsl_eval`, `advanceWgsl_run` (the Rust and WGSL ASTs, through `Evidentc.Ir.ArrayProgram.toRust?_eval`, `toRustInPlace?_run`, `toWgsl?_eval` and `toWgslInPlace?_run`), and `reference_vectors` (`decide`).
- `Constructs.GuardedDiv`: `guarded_div_rem(a0, ..., a7, d) -> array<u32, 2>` returns the quotient and the remainder of `t = (a0 + a1) ^ (a2 - a3) ^ (a4 * a5) ^ (a6 & a7)` (modulo 2^32) by `d`, a divisor of 0 read as 1 (`divRem`). The IR takes `/` and `%` only by a divisor that is non-zero by its form (`Evidentc.Ir.Expr.nonZero`), here `select(d, 1u, d == 0u)`. Proven: `program_eval`, `rust_eval`, `wgsl_eval`, `reference_vectors` (`decide`), and `divRem_toNat` (for `d ≠ 0`, the words are the quotient and remainder of the natural numbers).

No proof of the fixtures uses `bv_decide` or `native_decide`; step 1 checks that none depends on `Lean.ofReduceBool`.

The test vectors (`src/fixture/NAME/vectors.txt`) are the value models evaluated by compiled Lean. `array_state`: 24 boundary states (all words 0, 1, 2, 0x7fffffff, 0x80000000 or 0xffffffff; one word 1, 0x80000000 or 0xffffffff in each place; single bits that the shift by 9 and the rotation by 11 move out or around; two known states) and 256 splitmix64 states from seed 20240602. `guarded_div`: 70 boundary inputs, 7 mixes of the eight words (all zeros, all ones, 1 to 8, the mix 1, all 0x80000000, a mix that wraps around in `+`, `-` and `*`, and fixed words) each with the divisors 0 (guarded), 1, 2, 3, 7, 0x10000, 0x7fffffff, 0x80000000, 0xfffffffe and 0xffffffff, and 256 splitmix64 inputs from seed 20240603, whose divisor is the upper half of a ninth output shifted right by its low five bits, so that divisors of every size occur.

The constructs in the emitted WESL of `expected/` (step 4 checks the same lines with `grep -F`, after removing `public`):

```
$ grep -n '^public fn\|^    return\|^    \*state' src/shaders/fixture/*.wesl
src/shaders/fixture/array_state.wesl:10:public fn array_state_next(s0: u32, s1: u32, s2: u32, s3: u32) -> array<u32, 4> {
src/shaders/fixture/array_state.wesl:21:    return array<u32, 4>(a0, a1, a2, a3);
src/shaders/fixture/array_state.wesl:24:public fn array_state_advance(state: ptr<function, array<u32, 4>>) {
src/shaders/fixture/array_state.wesl:39:    *state = array<u32, 4>(a0, a1, a2, a3);
src/shaders/fixture/guarded_div.wesl:9:public fn guarded_div_rem(a0: u32, a1: u32, a2: u32, a3: u32, a4: u32, a5: u32, a6: u32, a7: u32, d: u32) -> array<u32, 2> {
src/shaders/fixture/guarded_div.wesl:11:    return array<u32, 2>(t / select(d, 1u, d == 0u), t % select(d, 1u, d == 0u));
```

In Rust the same functions are `-> [u32; 4]`, `state: &mut [u32; 4]` with `*state = [a0, a1, a2, a3];`, and `t / (if d == 0u32 { 1u32 } else { d })`.

What the steps show for the fixtures, and what they do not:

- **Proven** (Lean, under the semantics of `Evidentc.Rust` and `Evidentc.Wgsl`): the claims `fixture_reference_vectors`, `fixture_ir_matches_model`, `fixture_rust_ast_denotes_model` and `fixture_wgsl_ast_denotes_model` of the manifest.
- **Tested** (steps 2, 4, 7 to 10 and 12): the drift of the text; the constructs in the WGSL; naga validation and its four rejections; the link of each entry and its teeth; the Rust functions on the vectors; the Rust mutants; and, where a Vulkan adapter is found, the WESL functions on the vectors on that adapter.
- **Assumed**: that the semantics of the Rust and WGSL ASTs agree with rustc and WGSL on the subset the fixtures emit (`fixture_rust_semantics_faithful`, `fixture_wgsl_semantics_faithful`), and that the printed text is the AST (`fixture_printers_faithful`): step 5 (`printer-check`) does not compare the fixtures with their ASTs (`Reference.Canonical.notRoundTripped`).
- **Unknown in the manifest**: the values of the WESL functions on a GPU (`fixture_gpu_matches_lean`), as for xorshift32: check.sh does not require an adapter. The WESL functions are not mutated by this suite.

## Negation cases

Does the shared printer of evidentc put unary minus (`Evidentc.Ir.FExpr.neg`, Rust and WGSL `-e`) where it means what the AST says? A method call binds tighter than unary minus in Rust, so `(-x).sqrt()` printed without its parentheses is `-(x.sqrt())`; `-x as f32` is `(-x) as f32`; `--` is a token of WGSL (the decrement), and `--x` is linted in Rust. The printers' rules are not proven; step 6 tests them on the printed text.

`F32NegPrint.fixed` holds 14 expressions chosen for these cases (a negated receiver of `sqrt`, `trunc` and `floor`, a negated call, double and triple negation, a negated conversion, `a - -b`, a negated sum, negated literals, `-0.0`, a negated choice), and `F32NegPrint.random` the checked ones of 60 pseudo-random expressions of depth at most 4 (a fixed linear congruential generator; an inner node is a negation with probability 3/14, and can also be `+`, `-`, `*`, `/`, `sqrt`, `floor`, `trunc`, a conversion from `u32`, a choice `selectLt` or a bit cast `ofBits` of a shifted word): 47 of them (`#guard` in `F32NegPrint.lean` checks both lengths when it is built). Each is the result of a function `c<i>(x, a, b: f32, n: u32) -> f32`, lowered by `Ir.F32Program.toRust` and `Ir.F32Program.toWgsl` and printed by `lake exe neg-print-cases`.

- **Proven:** every expression of `fixed` is a checked program (`F32NegPrint.fixed_checked`, by `decide`, in `Axioms.lean`), so its Rust and WGSL functions have the IR's value over every binary32 interface (`Evidentc.Ir.F32Program.toRust?_eval`, `Evidentc.Ir.F32Program.toWgsl?_eval`).
- **Tested** (step 6, with syn and naga at the versions that `printer-check/Cargo.toml` pins, and the rustc and naga-cli of the run): the printed Rust parsed with syn and the printed WGSL parsed and validated with naga give, for every function, the tree it was printed from (`F32NegPrint.rustForm`, `F32NegPrint.wgslForm`; parentheses count through the tree only, and in WGSL a constant of literals and negations counts as its value, since naga folds it; a node kind that a side does not handle is written with its kind and side, `(other:<constructor>)`, `(other:syn:<kind>)`, `(other:naga:<kind>)`, so two such nodes are never equal); the printed Rust compiles with `rustc -D warnings` (the unused parameters allowed); naga-cli validates the WGSL. The teeth and their counts are those of step 6, which fails if a count differs.
- **Not tested:** other printers than those of `Evidentc.Target.Rust` and `Evidentc.Target.Wgsl`; expressions other than these 61; what a target computes for `-e` (assumed, see `Evidentc.Target.Rust` and `Evidentc.Target.Wgsl`). The generator of `tests/ir-fuzz` does not produce `neg`.

## Tools

CI needs: the Lean toolchain of `lean-toolchain` (through elan), Rust 1.97.1 or later (the MSRV of wesl 0.6.0), cargo-hack, naga-cli 30.0.2 exactly, python3, sha256sum, GNU sed and diff, and access to crates.io (or a filled cargo cache). The claims of the manifest name the rustc, naga-cli and host of CI (`env` of `.github/workflows/experiments.yml`: rustc 1.97.1, naga-cli 30.0.2, x86_64 Linux); a run with another version fails step 12, which says how to run with CI's (for example `RUSTUP_TOOLCHAIN=1.97.1`). A Vulkan driver is optional: without one the GPU test is skipped, and with one (for example Mesa lavapipe) it runs. Cargo builds go to `$CARGO_TARGET_DIR` if it is set, else to `out/cargo-target`.
