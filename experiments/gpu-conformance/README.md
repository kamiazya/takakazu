# gpu-conformance

Run each function of the WESL package `evident_kernels` (`crates/evident-kernels`) as a compute shader through wgpu, and compare every output word with the Rust module of the same crate on the same inputs.

The run uses Mesa lavapipe, a Vulkan driver that runs on the CPU (llvmpipe), so it needs no GPU hardware. A result on lavapipe says nothing about any other driver or GPU.

## How it works

Each file in `shaders/` is a WESL entry that imports one function from the package and applies it to every item of an input buffer. A function gives one output word per item, or several: the state update of xoshiro128 gives the four words of the next state, which the entry writes to `output[4 * i]` to `output[4 * i + 3]`, and one try of a uniform integer below a bound gives two words, the value and whether the candidate is accepted. `xoshiro128_next` returns them as an `array<u32, 4>`; `xoshiro128_advance` updates a function-scope `var` that holds the input state, through a `ptr<function, array<u32, 4>>`, and the entry writes the words it leaves there.

| Entry | Imported function | Rust function compared |
|---|---|---|
| `xorshift32_step.wesl` | `evident_kernels::random::xorshift32::xorshift32_step` | `random::xorshift32::xorshift32_step` |
| `xorshift32_chip_word.wesl` | `evident_kernels::random::chip_word::xorshift32_chip_word` | `random::chip_word::xorshift32_chip_word` |
| `xorshift32_state32.wesl` | `evident_kernels::random::chip_word::xorshift32_state32` | `random::chip_word::xorshift32_state32` |
| `crc16_ccitt_false_magic_id.wesl` | `evident_kernels::checksum::crc16_ccitt_false::crc16_ccitt_false_magic_id` | `checksum::crc16_ccitt_false::crc16_ccitt_false_magic_id` |
| `xoshiro128pp_output.wesl` | `evident_kernels::random::xoshiro128_output::xoshiro128pp_output` | `random::xoshiro128_output::xoshiro128pp_output` |
| `xoshiro128ss_output.wesl` | `evident_kernels::random::xoshiro128_output::xoshiro128ss_output` | `random::xoshiro128_output::xoshiro128ss_output` |
| `xoshiro128_next.wesl` | `evident_kernels::random::xoshiro128_state::xoshiro128_next` | `random::xoshiro128_state::xoshiro128_next` |
| `xoshiro128_advance.wesl` | `evident_kernels::random::xoshiro128_state::xoshiro128_advance` | `random::xoshiro128_state::xoshiro128_advance` |
| `bounded_u32_try.wesl` | `evident_kernels::random::bounded_u32::bounded_u32_try` | `random::bounded_u32::bounded_u32_try` |

The program (`src/main.rs`) links each entry with the `wesl` compiler (`=0.6.0`) through `evident_kernels::shaders::PACKAGE`, as a consumer of the crate would, passes the linked WGSL to wgpu (`=30.0.2`, Vulkan backend only), dispatches it, reads the output buffer back, and compares it word by word with the Rust function on the same items. Each function is given by its number of input words per item, its number of output words per item, and a Rust reference that writes the output words of one item into a slice (for `xoshiro128_advance`, the reference copies the input state into the slice and calls the Rust `xoshiro128_advance` on it). It runs two input sets per function:

- `vectors`: the inputs of the CPU tests of the per-model experiments. For `xorshift32_step`, the 1024 states from each of the seeds 1, 42 and 0xdeadbeef whose steps are the reference sequences of `experiments/integer-prng`, and 0, 0xffffffff and 0x80000000 (3075 items). For the chip word and state32, the seeds of `lake exe generate vectors` of `experiments/chip-word` (1006 items). For the CRC, the (magic, id) pairs of `lake exe generate vectors` of `experiments/crc16` (1006 items). For `xoshiro128pp_output`, the (s0, s3) pairs of `lake exe generate vectors` of `experiments/xoshiro128-output` (1008 items), and for `xoshiro128ss_output` the first word of each of those pairs (1008 items). For `xoshiro128_next` and `xoshiro128_advance`, the states of `lake exe generate vectors` of `experiments/xoshiro128-state` (1010 items of four words). For `bounded_u32_try`, the (candidate, bound) pairs of `lake exe generate vectors` of `experiments/bounded-u32` (1144 items: for each of 16 bounds the candidates at and around the threshold `2^32 mod bound`, and 1000 xorshift32-spread pairs with the bound shifted right by 0 to 31 bits). The program builds these inputs itself from the definitions in those experiments (`vectorSeeds`, `vectorInputs`); it does not read the Lean output. It also checks the documented known values of the chip word (0xd5976a94 gives 0x5b8ee2c9 and state 0xb66351fb; 0xb66351fb gives 0x41648457) of the xoshiro128 outputs (0x281 and 0x2d00 on the state {1, 2, 3, 4}; 0x5f3260c7 and 0xe032c2e3 on 0x9e3779b9 and 0x7f4a7c15), of the xoshiro128 state update ({1, 2, 3, 4} is followed by {7, 0, 0x402, 0x3000}), of the try of a bounded integer (with the bound 3, the candidate 1 gives [1, 1] and the candidate 0 is rejected) and of the CRC (magic 0x524B, id 1 gives 0x1872) on the Rust module.
- `random`: 4194304 items by default (the first argument changes it), whose words come from splitmix64 with a fixed seed per function. The CRC, `xoshiro128pp_output` and `bounded_u32_try` take two words per item, and the state update four.

The dispatch uses workgroups of 64 and a two-dimensional grid when more than 1024 workgroups are needed, so the `random` set covers the two-dimensional path and the `vectors` set covers a last, partly filled workgroup.

For each function and set the program prints the number of items, the number of mismatched output words, and FNV-1a 64 hashes of the input words, of the Rust output words and of the GPU output words, so that a run can be compared with another one, and then the first five mismatched words, each with its item, its word index within the item, the input words of the item, and the GPU and Rust words.

## Running

```sh
apt-get install mesa-vulkan-drivers libvulkan1   # Debian or Ubuntu
bash experiments/gpu-conformance/run.sh
```

Requires Rust 1.97.1 or later and network access to crates.io; cargo runs with `--locked` against the committed `Cargo.lock`. `run.sh` makes lavapipe the only driver the Vulkan loader sees (`VK_DRIVER_FILES` and `VK_ICD_FILENAMES`, set to `/usr/share/vulkan/icd.d/lvp_icd.json` or to `LVP_ICD`), prints the package versions of the driver and the loader, and runs the program, which prints the wgpu adapter. Then it runs a negative control: a copy of the entries in which `xorshift32_step` flips bit 0 of item 7, `xoshiro128_next`, which writes four words per item, flips bit 0 of word 2 of item 7, and the entry of `xoshiro128_advance` flips bit 0 of word 1 of item 7 in the array that the function updated through its pointer, must make the program exit with code 1, with exactly one mismatched word in each set of these three functions, reported as item 7, word 2 for `xoshiro128_next` and item 7, word 1 for `xoshiro128_advance`, and none in the other functions.

Then `run.sh` runs the crate's own opt-in GPU test, `cargo test --features gpu-test` of `crates/evident-kernels`, on the same driver. That test compares each WESL function with the test vectors that the Lean generators print (`vectors.txt` of each model), not with the Rust module. `run.sh` requires that it runs all 9 functions (no `SKIPPED` line) and passes, and then that a copy of the crate whose `src/shaders/random/xorshift32.wesl` has its first shift amount changed from `13u` to `12u` fails exactly the test `random_xorshift32_tests::wesl_on_gpu_matches_lean_vectors`.

Last, `run.sh` runs the mutation testing of that GPU test, `python3 ../evident-kernels/mutants.py wesl`: 254 copies of the crate, each with one operator or one integer constant of one WESL kernel replaced, must each fail the GPU test of the mutated model and no test of another model, except the mutants that the script lists as equivalent (they return the same value on every input). The mutants, the rule for counting a detection and the scores are in [the evident-kernels README](../evident-kernels/README.md#mutation-testing). The manifests of the crate record this run as the claim `wesl_tests_detect_mutants`, and the GPU test as `gpu_values` (chip word, xoshiro128 outputs and state update, bounded u32, CRC) and as a further support of `gpu_matches_lean` (xorshift32). `run.sh` therefore needs `python3`.

The program exits with 0 when every word matched, 1 when one did not, and 2 on a usage or setup error (no Vulkan adapter, a failed link). `run.sh` exits nonzero if the comparison or the negative control fails.

## Claims

| Claim | Status | Scope and evidence |
|---|---|---|
| On lavapipe, the GPU output of each of the nine package functions equals the Rust module of the crate on every input of the `vectors` and `random` sets, every output word of every item | tested | `run.sh` with the default count. Driver: Mesa lavapipe, package `mesa-vulkan-drivers` 25.2.8-0ubuntu0.24.04.5 (Ubuntu 24.04), driver info "Mesa 25.2.8-0ubuntu0.24.04.5 (LLVM 20.1.2)", Vulkan loader `libvulkan1` 1.3.275.0-1build1. Adapter: "llvmpipe (LLVM 20.1.2, 256 bits)", device type CPU, vendor 0x10005, Vulkan backend of wgpu 30.0.2. Inputs: the `vectors` set (3075, 1006, 1006, 1006, 1008, 1008, 1010, 1010 and 1144 items; four output words per item for `xoshiro128_next` and `xoshiro128_advance`, two for `bounded_u32_try`) and 4194304 `random` items per function; 0 mismatched words in each of the 18 runs |
| The comparison detects a single wrong output word, also one of several words of an item, for a returned array and for an update in place | tested | the negative control of `run.sh`, on the same driver: one flipped bit in item 7 of `xorshift32_step`, one in word 2 of item 7 of `xoshiro128_next`, and one in word 1 of item 7 of the array that `xoshiro128_advance` updated, are each reported once in each set (as item 7, word 2 and item 7, word 1 for the last two), and the program exits with 1 |
| On lavapipe, each of the nine package functions equals the Lean test vectors of its model in the crate's `gpu-test` | tested | `run.sh`, same driver and adapter: 1088 vectors for `xorshift32_step`, 1006 for each of the chip word, state32 and the CRC, 1008 for each of the two xoshiro128 outputs, 1010 (of four words) for each of `xoshiro128_next` and `xoshiro128_advance`, 1144 (of two words) for `bounded_u32_try` |
| The crate's `gpu-test` detects a changed WESL constant | tested | `run.sh`, same driver: with the first shift amount of `xorshift32.wesl` changed from `13u` to `12u`, exactly the GPU test of `random/xorshift32` fails. Says nothing about other changes |
| The crate's `gpu-test` detects each single-operator or single-constant mutant of the nine WESL kernels, except the ones listed as equivalent | tested | `run.sh`, same driver: 254 mutants (one occurrence of each distinct line), 243 detected, 11 listed as equivalent (argued by hand, not proven). Says nothing about other kinds of faults |
| The GPU output equals the Rust module on inputs outside these sets | unknown | not tested; the sets are finite samples of the input space (2^32 words, 2^64 pairs for the CRC and `xoshiro128pp_output`, or 2^128 states for the state update) |
| The GPU output equals the Rust module on any other driver, on GPU hardware, or with another wgpu version | unknown | not tested here |

The value theorems of each model (for example `Crc16.crcWgsl_eval`, `ChipWord.chipWordWgsl_eval` and `Xoshiro128State.advanceWgsl_run`) are about the WGSL AST under the semantics of the evidentc library. This test is about what one Vulkan driver computes from the WGSL that wgpu and naga translate; it does not check that semantics.

## An f32 function within a tolerance: rayleigh

`run-rayleigh.sh` runs a second, opt-in program (`src/bin/rayleigh.rs`, built with the cargo feature `rayleigh`). It runs the WGSL function `rayleigh` that `experiments/derive-rayleigh` generates (`out/rayleigh.wesl`), wrapped in a compute entry, on every f32 input from 1 to 10^6 (166994945 inputs), and compares each result with the generated Rust function (`out/rayleigh.rs`, compiled into the program) on the CPU. Unlike the functions above, an f32 function need not give the same bits on a GPU: WGSL fixes no rounding direction and allows 2.5 ULP for division. The comparison therefore uses the tolerance that `DeriveRayleigh.sky_cpu_gpu` proves under an error model of WGSL: the GPU result must be finite and within `43·u` (`u = 2^-24`, about `2.56·10^-6`) relative of the CPU result. The program also reports how many results are bit-identical and the largest relative error against the formula `k / (x / 1000)^4` evaluated in f64. Then a negative control: a copy of the WGSL with the constant `0.00124062` changed to `0.00124063` (a relative change of about `8·10^-6`) must make the program exit with 1.

Run `experiments/derive-rayleigh/check.sh` first, so that its `out/` holds the generated files; `run-rayleigh.sh` exits with 2 if they are missing. It uses the same lavapipe setup as `run.sh`.

| Claim | Status | Scope and evidence |
|---|---|---|
| On lavapipe, the WGSL `rayleigh` result is finite and within `43·u` relative of the Rust result on every f32 input from 1 to 10^6 | tested | `run-rayleigh.sh`. Driver: Mesa lavapipe, package `mesa-vulkan-drivers` 25.2.8-0ubuntu0.24.04.5 (Ubuntu 24.04), adapter "llvmpipe (LLVM 20.1.2, 256 bits)", Vulkan backend of wgpu 30.0.2; Rust 1.97.1 with `-O` (cargo release profile) on x86_64 Linux. 166994945 inputs, 0 outside the tolerance, all 166994945 bit-identical; largest relative error against the f64 formula `7.95·u` |
| The comparison detects a wrong constant | tested | the negative control of `run-rayleigh.sh`, on the same driver: every input is reported outside the tolerance and the program exits with 1 |
| The WGSL result is within the tolerance on another driver or on GPU hardware | unknown | not tested here; `DeriveRayleigh.sky_cpu_gpu` proves the tolerance for every result its WGSL error model allows, and that model is assumed (claim `wgsl_error_model` of derive-rayleigh) |

## An integer grid step: heat-grid

`run-heat.sh` runs a third, opt-in program (`src/bin/heat.rs`, built with the cargo feature `heat`). It runs the WGSL functions `heat_step` and `heat_advance` that `experiments/heat-grid` generates (one explicit step of the 1-D heat equation on 8 `u32` cells, `out/held/` and `out/reflecting/`, one per boundary rule), each wrapped in a compute entry that reads the 8 cells of a state and writes the 8 cells after the step, and compares every output word with the generated Rust functions (compiled into the program) on the CPU. The step is integer arithmetic, so the comparison is bitwise. For each boundary rule and function there are three input sets: the states of `generate vectors` (1012), 1048576 states of splitmix64 words (where the step wraps), and 1048576 states of splitmix64 words shifted right by `s` (every cell below `2^(32 - s)`, where the stability theorems of the model apply); the count of the last two is the optional argument. Then a negative control: a copy of the held WGSL whose first shift amount is changed from `>> 8u` to `>> 7u` must make the program exit with 1.

Run `experiments/heat-grid/check.sh` first, so that its `out/` holds the generated files; `run-heat.sh` exits with 2 if they are missing. It uses the same lavapipe setup as `run.sh`.

| Claim | Status | Scope and evidence |
|---|---|---|
| On lavapipe, the WGSL `heat_step` and `heat_advance` equal the Rust functions on every word of the three input sets, with held and with reflecting ends | tested | `run-heat.sh` with the default count. Driver: Mesa lavapipe, package `mesa-vulkan-drivers` 25.2.8-0ubuntu0.24.04.5 (Ubuntu 24.04), adapter "llvmpipe (LLVM 20.1.2, 256 bits)", Vulkan backend of wgpu 30.0.2; Rust 1.97.1 (release profile) on x86_64 Linux. 0 mismatched words in each of the 12 runs; output FNV-1a 64 hashes, held: `59c7e1f93029c4b3` (vectors), `8855f8153c18ba44` (random), `a50ba96cada65a76` (in-range); reflecting: `b2f398e7e1ed5112`, `3fcc084e721dfffc`, `0bc05ec5d7033af9` (equal for both functions and for CPU and GPU) |
| The comparison detects a changed shift amount | tested | the negative control of `run-heat.sh`, on the same driver: `heat_step` is reported with mismatched words in each set, and the program exits with 1 |
| The WGSL functions equal the Rust functions on other inputs, drivers or GPU hardware | unknown | not tested here; `HeatGrid.stepWgsl_eval` and `HeatGrid.advanceWgsl_run` are about the WGSL AST under the semantics of the evidentc library, and that semantics is assumed to match WGSL implementations |
