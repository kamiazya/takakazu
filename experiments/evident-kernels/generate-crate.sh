#!/usr/bin/env bash
# Regenerate the evident-kernels crate from the models: every file of the crate except
# Cargo.toml, which is written by hand (package metadata, features and the release version).
#
# The crate holds one Rust module and one WESL module per model. Their text comes from the
# generators of the per-model experiments, run through their own generate-crate.sh:
#
#   experiments/integer-prng   src/lib.rs, src/host.rs, xorshift32.wgsl, manifest.json
#     -> src/random/xorshift32.rs, src/random/xorshift32/host.rs,
#        src/shaders/random/xorshift32.wesl, manifests/random/xorshift32.json
#   experiments/chip-word      src/lib.rs, xorshift32_chip_word.wgsl, manifest.json
#     -> src/random/chip_word.rs, src/shaders/random/chip_word.wesl,
#        manifests/random/chip_word.json
#   experiments/xoshiro128-output  src/lib.rs, xoshiro128_output.wgsl, manifest.json
#     -> src/random/xoshiro128_output.rs, src/shaders/random/xoshiro128_output.wesl,
#        manifests/random/xoshiro128_output.json
#   experiments/xoshiro128-state  src/lib.rs, xoshiro128_state.wgsl, manifest.json
#     -> src/random/xoshiro128_state.rs, src/shaders/random/xoshiro128_state.wesl,
#        manifests/random/xoshiro128_state.json
#   experiments/bounded-u32  src/lib.rs, bounded_u32.wgsl, manifest.json
#     -> src/random/bounded_u32.rs, src/shaders/random/bounded_u32.wesl,
#        manifests/random/bounded_u32.json
#   experiments/tile-pattern  src/lib.rs, tile_pattern.wgsl, manifest.json
#     -> src/image/tile_pattern.rs, src/shaders/image/tile_pattern.wesl,
#        manifests/image/tile_pattern.json
#   experiments/crc16          src/lib.rs, crc16_ccitt_false.wgsl, manifest.json
#     -> src/checksum/crc16_ccitt_false.rs, src/shaders/checksum/crc16_ccitt_false.wesl,
#        manifests/checksum/crc16_ccitt_false.json
#
# The Rust modules are copied unchanged. In each WESL module, `fn ` at the start of a line
# becomes `public fn `: WESL lets another package import only a `public` declaration. Each
# manifest is the per-model one as this crate ships it (`lake exe generate manifest` of this
# experiment): the claim `wesl_output_validates`, which is about the per-model output without
# `public`, is replaced by `wesl_output_validates` and `wesl_package_links` about the module
# here; the claim `gpu_values`, about per-model WGSL that is not run, by the GPU test of this
# crate on lavapipe (`gpu_values`, and `gpu_values_other_platforms`, unknown); the GPU test
# is a further support of `gpu_matches_lean`, and, for image/tile_pattern, of
# `cpu_gpu_agreement_wesl` (tile_pattern_word), and replaces `masked_gpu_values`
# (tile_pattern_masked_word, not run per model), `pixel_gpu_values` (tile_pattern_masked_pixel,
# not run per model) and `gpu_values_other_platforms`; the check
# of the printers on the kernels
# (printer-check, and for WGSL the WGSL grammar check, in check.sh) is a further support of
# `rust_printer_faithful` and `wgsl_printer_faithful`; the claims `rust_tests_detect_mutants`
# and `wesl_tests_detect_mutants` record the mutation testing of the crate's tests, with the
# counts of `mutants.py --counts`; and every claim gets its target and layer. From the
# manifests, `lake exe generate report` writes the assurance report (REPORT below). Apart
# from these, the files below are the only text this script adds:
#
#   src/lib.rs        the domain modules, each behind its Cargo feature, and the WESL package
#   src/random.rs     the modules of the random domain
#   src/checksum.rs   the modules of the checksum domain
#   src/image.rs      the modules of the image domain
#   build.rs          packages src/shaders as the WESL package `evident_kernels` with the
#                     `wesl` crate
#   src/test_support.rs  helpers of the generated tests
#
# and, for each model <domain>/<model>, the generated tests, in the directory of its Rust
# module so that scripts/required-bump counts them as files of that model:
#
#   src/<domain>/<model>/vectors.txt     test vectors printed by the model's Lean generator:
#     random/xorshift32: `lake exe generate oracle 20240601 1024` of experiments/integer-prng
#     random/chip_word: `lake exe generate vectors` of experiments/chip-word
#     random/xoshiro128_output: `lake exe generate vectors` of experiments/xoshiro128-output
#     random/xoshiro128_state: `lake exe generate vectors` of experiments/xoshiro128-state
#     random/bounded_u32: `lake exe generate vectors` of experiments/bounded-u32
#     image/tile_pattern: `lake exe generate vectors` of experiments/tile-pattern, and
#       vectors_masked.txt, `lake exe generate vectors-masked` of the same, the vectors of
#       tile_pattern_masked_word, and vectors_pixel.txt, `lake exe generate vectors-pixel` of
#       the same, the vectors of tile_pattern_masked_pixel, whose arguments have other shapes
#     checksum/crc16_ccitt_false: `lake exe generate vectors` of experiments/crc16
#   src/<domain>/<model>/link_entry.wesl `lake exe generate entry <domain>/<model>` of this
#                                        experiment
#   src/<domain>/<model>/tests.rs        a #[cfg(test)] module (declared in src/lib.rs) that
#     compares the Rust functions with vectors.txt (with the Cargo feature of the domain),
#     links link_entry.wesl with wesl and validates the result with naga (always), and,
#     with the opt-in feature `gpu-test`, runs each WESL function with wgpu and compares it
#     with vectors.txt
#
# experiments/evident-kernels/check.sh regenerates the crate and fails when it differs from
# the committed one.
#
# Usage: bash experiments/evident-kernels/generate-crate.sh [DIR [REPORT]]
# DIR defaults to crates/evident-kernels at the repository root, and REPORT, the assurance
# report, to experiments/evident-kernels/ASSURANCE.md. Commit the result.
set -euo pipefail

here="$(cd "$(dirname "$0")" && pwd)"
if [ -d "$HOME/.elan/bin" ]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi
dest="${1:-$here/../../crates/evident-kernels}"
report="${2:-$here/ASSURANCE.md}"

mkdir -p "$dest"
dest="$(cd "$dest" && pwd)"
report="$(cd "$(dirname "$report")" && pwd)/$(basename "$report")"
# Generate into a temporary directory first, so that a failing generator leaves the crate
# unchanged.
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
bash "$here/../integer-prng/generate-crate.sh" "$tmp/xorshift32"
bash "$here/../chip-word/generate-crate.sh" "$tmp/chip_word"
bash "$here/../xoshiro128-output/generate-crate.sh" "$tmp/xoshiro128_output"
bash "$here/../xoshiro128-state/generate-crate.sh" "$tmp/xoshiro128_state"
bash "$here/../bounded-u32/generate-crate.sh" "$tmp/bounded_u32"
bash "$here/../tile-pattern/generate-crate.sh" "$tmp/tile_pattern"
bash "$here/../crc16/generate-crate.sh" "$tmp/crc16"

c="$tmp/crate"
mkdir -p "$c/src/random/xorshift32" "$c/src/random/chip_word" "$c/src/random/xoshiro128_output" \
  "$c/src/random/xoshiro128_state" "$c/src/random/bounded_u32" \
  "$c/src/image/tile_pattern" "$c/src/checksum/crc16_ccitt_false" \
  "$c/src/shaders/random" "$c/src/shaders/image" "$c/src/shaders/checksum" "$c/manifests/random" \
  "$c/manifests/image" "$c/manifests/checksum"

# wesl_module SRC DEST: the per-model WGSL file as a WESL module whose functions are public.
wesl_module() {
  sed 's/^fn /public fn /' "$1" > "$2"
  grep -q '^public fn ' "$2" || { echo "generate-crate.sh: no function in $1" >&2; exit 1; }
}

cp "$tmp/xorshift32/src/lib.rs" "$c/src/random/xorshift32.rs"
cp "$tmp/xorshift32/src/host.rs" "$c/src/random/xorshift32/host.rs"
wesl_module "$tmp/xorshift32/xorshift32.wgsl" "$c/src/shaders/random/xorshift32.wesl"

cp "$tmp/chip_word/src/lib.rs" "$c/src/random/chip_word.rs"
wesl_module "$tmp/chip_word/xorshift32_chip_word.wgsl" "$c/src/shaders/random/chip_word.wesl"

cp "$tmp/xoshiro128_output/src/lib.rs" "$c/src/random/xoshiro128_output.rs"
wesl_module "$tmp/xoshiro128_output/xoshiro128_output.wgsl" "$c/src/shaders/random/xoshiro128_output.wesl"

cp "$tmp/xoshiro128_state/src/lib.rs" "$c/src/random/xoshiro128_state.rs"
wesl_module "$tmp/xoshiro128_state/xoshiro128_state.wgsl" "$c/src/shaders/random/xoshiro128_state.wesl"

cp "$tmp/bounded_u32/src/lib.rs" "$c/src/random/bounded_u32.rs"
wesl_module "$tmp/bounded_u32/bounded_u32.wgsl" "$c/src/shaders/random/bounded_u32.wesl"

cp "$tmp/tile_pattern/src/lib.rs" "$c/src/image/tile_pattern.rs"
wesl_module "$tmp/tile_pattern/tile_pattern.wgsl" "$c/src/shaders/image/tile_pattern.wesl"

cp "$tmp/crc16/src/lib.rs" "$c/src/checksum/crc16_ccitt_false.rs"
wesl_module "$tmp/crc16/crc16_ccitt_false.wgsl" "$c/src/shaders/checksum/crc16_ccitt_false.wesl"

# model_tests MODULE FEATURE RADIX WIDTH VECTORS-DOC FUNCTION...: the test module
# src/MODULE/tests.rs of the model MODULE (<domain>/<model>). Each line of vectors.txt holds
# WIDTH numbers in base RADIX: the arguments, then the expected results. Each FUNCTION is
# NAME:ARITY:COLUMN or NAME:ARITY:COLUMN:WORDS:KIND, the function NAME of the model, its
# number of u32 arguments (the first columns), the first column of its expected result, the
# number of words of the result (default 1) and how the function gives them (default
# Value): Value, a u32 result; Array, a [u32; WORDS] result; InPlace, an update of the
# array &mut [u32; WORDS] that holds the arguments (ARITY = WORDS). A function whose
# arguments have another shape than those of vectors.txt is
# NAME:ARITY:COLUMN:WORDS:KIND:FILE:FILE-WIDTH, with its own vector file FILE (in base RADIX
# too) of FILE-WIDTH numbers per line; its tests read that file instead.
model_tests() {
  local module="$1" feature="$2" radix="$3" width="$4" doc="$5"
  shift 5
  local rust_path="${module//\//::}" functions="" calls="" names="" i=0 f name arity column words kind args k call
  local file fwidth rows_var cname consts="" extra_rows="" gpu_calls="" files="\`vectors.txt\`"
  for f in "$@"; do
    IFS=: read -r name arity column words kind file fwidth <<< "$f"
    words="${words:-1}"
    kind="${kind:-Value}"
    rows_var=rows
    if [ -n "$file" ]; then
      [ -n "$fwidth" ] || { echo "model_tests: $name: FILE without FILE-WIDTH" >&2; exit 1; }
      rows_var="${file%.txt}_rows"
      cname="${file%.txt}"
      cname="${cname^^}"
      consts+="
#[cfg(any(feature = \"$feature\", feature = \"gpu-test\"))]
const $cname: &str = include_str!(\"$file\");
"
      extra_rows+="    let $rows_var = rows($cname, $radix, $fwidth);"$'\n'
      files+=" or \`$file\`"
    fi
    args=""
    for ((k = 0; k < arity; k++)); do
      args+="${args:+, }a[$k]"
    done
    case "$kind" in
      Value) call="vec![$name($args)]" ;;
      Array) call="$name($args).to_vec()" ;;
      InPlace)
        [ "$arity" -eq "$words" ] || { echo "model_tests: $name: InPlace needs ARITY = WORDS" >&2; exit 1; }
        call="{ let mut s = [$args]; $name(&mut s); s.to_vec() }" ;;
      *) echo "model_tests: $name: unknown kind $kind" >&2; exit 1 ;;
    esac
    functions+="    Function { name: \"$name\", arity: $arity, expected: $column, words: $words, kind: Kind::$kind },"$'\n'
    calls+="    check_rust(&$rows_var, FUNCTIONS[$i], |a| $call);"$'\n'
    gpu_calls+="    crate::test_support::check_gpu(\"$rust_path\", &$rows_var, &FUNCTIONS[$i..$((i + 1))]);"$'\n'
    names+="${names:+ }$name"
    i=$((i + 1))
  done
  local uses="$names"
  [ "$i" -eq 1 ] || uses="{${names// /, }}"
  # With one vector file, the GPU test runs every function on its rows at once.
  [ -n "$extra_rows" ] || gpu_calls="    crate::test_support::check_gpu(\"$rust_path\", &rows, &FUNCTIONS);"$'\n'
  local fn_doc="/// The functions of the model: the arguments are the first columns of a row of
/// \`vectors.txt\`, and the \`words\` words of the result are the columns from \`expected\` on."
  local rust_doc="/// The Rust functions equal the Lean reference on every row of \`vectors.txt\`."
  local gpu_doc="/// Each WESL function, run with wgpu on the Vulkan adapter, equals the Lean reference on
/// every row of \`vectors.txt\`. Without an adapter the test prints a message and checks
/// nothing."
  if [ -n "$extra_rows" ]; then
    fn_doc="/// The functions of the model: the arguments are the first columns of a row of the vector
/// file of the function ($files), and the \`words\` words of the result
/// are the columns from \`expected\` on."
    rust_doc="/// The Rust functions equal the Lean reference on every row of their vector files."
    gpu_doc="/// Each WESL function, run with wgpu on the Vulkan adapter, equals the Lean reference on
/// every row of its vector file. Without an adapter the test prints a message and checks
/// nothing."
  fi
  cat > "$c/src/$module/tests.rs" <<RS
//! Tests of the model \`$module\` against test vectors computed from its Lean
//! reference. Generated by takakazu; do not edit.
//!
//! \`vectors.txt\` is $doc
//! \`link_entry.wesl\` is \`lake exe generate entry $module\` of
//! experiments/evident-kernels: it imports every public function of the WESL module.
use crate::test_support::link;
#[cfg(any(feature = "$feature", feature = "gpu-test"))]
use crate::test_support::{rows, Function, Kind};

#[cfg(any(feature = "$feature", feature = "gpu-test"))]
const VECTORS: &str = include_str!("vectors.txt");
${consts}
$fn_doc
#[cfg(any(feature = "$feature", feature = "gpu-test"))]
const FUNCTIONS: [Function; $#] = [
${functions}];

$rust_doc
#[cfg(feature = "$feature")]
#[test]
fn rust_matches_lean_vectors() {
    use crate::test_support::check_rust;
    use crate::$rust_path::$uses;
${extra_rows}    let rows = rows(VECTORS, $radix, $width);
${calls}}

/// The entry that imports every public function of the WESL module links with wesl against
/// the package, and naga validates the linked WGSL.
#[test]
fn wesl_module_links_and_validates() {
    link(include_str!("link_entry.wesl"));
}

$gpu_doc
#[cfg(feature = "gpu-test")]
#[test]
fn wesl_on_gpu_matches_lean_vectors() {
${extra_rows}    let rows = rows(VECTORS, $radix, $width);
${gpu_calls}}
RS
}

(cd "$here/../integer-prng" && lake exe generate oracle 20240601 1024) > "$c/src/random/xorshift32/vectors.txt"
(cd "$here/../chip-word" && lake exe generate vectors) > "$c/src/random/chip_word/vectors.txt"
(cd "$here/../xoshiro128-output" && lake exe generate vectors) > "$c/src/random/xoshiro128_output/vectors.txt"
(cd "$here/../xoshiro128-state" && lake exe generate vectors) > "$c/src/random/xoshiro128_state/vectors.txt"
(cd "$here/../bounded-u32" && lake exe generate vectors) > "$c/src/random/bounded_u32/vectors.txt"
(cd "$here/../tile-pattern" && lake exe generate vectors) > "$c/src/image/tile_pattern/vectors.txt"
(cd "$here/../tile-pattern" && lake exe generate vectors-masked) > "$c/src/image/tile_pattern/vectors_masked.txt"
(cd "$here/../tile-pattern" && lake exe generate vectors-pixel) > "$c/src/image/tile_pattern/vectors_pixel.txt"
(cd "$here/../crc16" && lake exe generate vectors) > "$c/src/checksum/crc16_ccitt_false/vectors.txt"
for m in random/xorshift32 random/chip_word random/xoshiro128_output random/xoshiro128_state \
  random/bounded_u32 image/tile_pattern checksum/crc16_ccitt_false; do
  (cd "$here" && lake exe generate entry "$m") > "$c/src/$m/link_entry.wesl"
done
# The manifests: each per-model manifest as the crate ships it (`lake exe generate
# manifest`), with the counts of the mutants that mutants.py selects by default.
python3 "$here/mutants.py" rust --crate "$c" --counts > "$tmp/mutants-rust.txt"
python3 "$here/mutants.py" wesl --crate "$c" --counts > "$tmp/mutants-wesl.txt"
manifest() { # MODULE SRC [VECTORS...]: further vector files of the module, after vectors.txt
  local m="$1" src="$2"
  shift 2
  (cd "$here" && lake exe generate manifest "$m" "$src" "$c/src/$m/vectors.txt" \
    "$tmp/mutants-rust.txt" "$tmp/mutants-wesl.txt" "$@") > "$c/manifests/$m.json"
}
manifest random/xorshift32 "$tmp/xorshift32/manifest.json"
manifest random/chip_word "$tmp/chip_word/manifest.json"
manifest random/xoshiro128_output "$tmp/xoshiro128_output/manifest.json"
manifest random/xoshiro128_state "$tmp/xoshiro128_state/manifest.json"
manifest random/bounded_u32 "$tmp/bounded_u32/manifest.json"
manifest image/tile_pattern "$tmp/tile_pattern/manifest.json" "$c/src/image/tile_pattern/vectors_masked.txt" \
  "$c/src/image/tile_pattern/vectors_pixel.txt"
manifest checksum/crc16_ccitt_false "$tmp/crc16/manifest.json"
(cd "$here" && lake exe generate report "$c/manifests") > "$tmp/ASSURANCE.md"

model_tests random/xorshift32 random 16 2 \
  '`lake exe generate oracle 20240601 1024` of
//! experiments/integer-prng: after the `#` header, one line `input expected` (hex) per input,
//! 64 boundary inputs and 1024 splitmix64 inputs from seed 20240601, where expected is
//! IntegerPrng.step input evaluated by compiled Lean.' \
  xorshift32_step:1:1
model_tests random/chip_word random 10 3 \
  '`lake exe generate vectors` of experiments/chip-word: one
//! line `seed chip state32` (decimal) per seed, from ChipWord.chips and ChipWord.state32
//! evaluated by compiled Lean.' \
  xorshift32_chip_word:1:1 xorshift32_state32:1:2
model_tests random/xoshiro128_output random 10 4 \
  '`lake exe generate vectors` of experiments/xoshiro128-output:
//! one line `a b plusplus starstar` (decimal) per input, where plusplus is
//! Xoshiro128Output.plusPlus a b and starstar is Xoshiro128Output.starStar a, evaluated by
//! compiled Lean.' \
  xoshiro128pp_output:2:2 xoshiro128ss_output:1:3
model_tests random/xoshiro128_state random 10 8 \
  '`lake exe generate vectors` of experiments/xoshiro128-state:
//! one line `s0 s1 s2 s3 n0 n1 n2 n3` (decimal) per state, where n0 to n3 are the words of
//! Xoshiro128State.next of the state s0 to s3, evaluated by compiled Lean.' \
  xoshiro128_next:4:4:4:Array xoshiro128_advance:4:4:4:InPlace
model_tests random/bounded_u32 random 10 4 \
  '`lake exe generate vectors` of experiments/bounded-u32: one
//! line `r bound value accepted` (decimal) per pair of a candidate and a bound, where value
//! and accepted are the words of BoundedU32.tryWords r bound, evaluated by compiled Lean.' \
  bounded_u32_try:2:2:2:Array
model_tests image/tile_pattern image 10 9 \
  '`lake exe generate vectors` of experiments/tile-pattern: one
//! line `g0 g1 w channels width scale amp word result` (decimal) per input, where result is
//! the value of TilePattern.program, which the generator requires to equal
//! TilePattern.reference, evaluated by compiled Lean. `vectors_masked.txt` is `lake exe
//! generate vectors-masked` of the same: one line `g0 g1 w channels mask width scale amp word
//! result` per input, where result is the value of TilePattern.programMasked, which the
//! generator requires to equal TilePattern.referenceMasked. `vectors_pixel.txt` is `lake exe
//! generate vectors-pixel` of the same: one line `g0 g1 x y mask scale amp pixel result` per
//! input, where result is the value of TilePattern.programPixel, which the generator requires
//! to equal TilePattern.referencePixel.' \
  tile_pattern_word:8:8 tile_pattern_masked_word:9:9:1:Value:vectors_masked.txt:10 \
  tile_pattern_masked_pixel:8:8:1:Value:vectors_pixel.txt:9
model_tests checksum/crc16_ccitt_false checksum 10 3 \
  '`lake exe generate vectors` of experiments/crc16: one
//! line `magic id crc` (decimal) per input, from Crc16.crcMagicId evaluated by compiled
//! Lean.' \
  crc16_ccitt_false_magic_id:2:2

cat > "$c/src/lib.rs" <<'RS'
//! Kernels generated by takakazu from Lean models, for Rust and WGSL. Generated by
//! takakazu; do not edit.
//!
//! Rust: one module per model, each domain behind the Cargo feature of the same name:
//! `random::xorshift32`, `random::chip_word`, `random::xoshiro128_output`,
//! `random::xoshiro128_state` and `random::bounded_u32` (feature `random`),
//! `image::tile_pattern` (feature `image`), and `checksum::crc16_ccitt_false` (feature
//! `checksum`).
//!
//! WESL: the same models as the WESL package `evident_kernels`, one module per model
//! (`src/shaders/<domain>/<model>.wesl`), whatever the features. Add [`shaders::PACKAGE`]
//! to the `wesl` compiler and import single items, as in
//! `import evident_kernels::random::xorshift32::xorshift32_step;`.
//!
//! What is proven, tested and assumed about each model is listed in
//! `manifests/<domain>/<model>.json`, each claim with its target (`rust`, `wesl` or
//! `shared`) and layer. The claims about the WESL modules (`wesl_output_validates`,
//! `wesl_package_links`), about the GPU test (`gpu_values`, `gpu_values_other_platforms`,
//! and the further supports of `gpu_matches_lean`), about the printed kernels (the further
//! supports of `rust_printer_faithful` and `wgsl_printer_faithful`) and about the mutation
//! testing of the tests (`rust_tests_detect_mutants`, `wesl_tests_detect_mutants`) are
//! about this crate;
//! the other claims are those of the model's own generator, whose output differs from the
//! modules here only in that the WESL functions are `public`.
//!
//! [`shaders::PACKAGE`] has the type `StaticPackage` of wesl-core 0.1.0, on which wesl 0.6
//! depends, so a consumer needs `wesl` 0.6 (tested with 0.6.0). A wesl version that depends
//! on another wesl-core does not accept it.
//!
//! Tests (`cargo test`): for each model, `src/<domain>/<model>/tests.rs` compares the Rust
//! functions (with the feature of the domain) with `vectors.txt`, test vectors printed by the
//! model's Lean generator from its reference, and links an entry that imports every public
//! function of the WESL module with `wesl` and validates the linked WGSL with `naga`. With
//! the opt-in feature `gpu-test`, it also runs each WESL function with `wgpu` (Vulkan backend)
//! and compares the output with `vectors.txt`; when no Vulkan adapter is found, that test
//! writes a message to standard error and checks nothing. The vectors are finite samples of
//! the inputs.

#[cfg(feature = "random")]
pub mod random;

#[cfg(feature = "image")]
pub mod image;

#[cfg(feature = "checksum")]
pub mod checksum;

wesl_core::wesl_pkg!(
    /// The WESL package `evident_kernels`, built from `src/shaders` by the build script.
    pub shaders,
    "evident_kernels.rs"
);

#[cfg(test)]
mod test_support;

#[cfg(test)]
#[path = "random/xorshift32/tests.rs"]
mod random_xorshift32_tests;

#[cfg(test)]
#[path = "random/chip_word/tests.rs"]
mod random_chip_word_tests;

#[cfg(test)]
#[path = "random/xoshiro128_output/tests.rs"]
mod random_xoshiro128_output_tests;

#[cfg(test)]
#[path = "random/xoshiro128_state/tests.rs"]
mod random_xoshiro128_state_tests;

#[cfg(test)]
#[path = "random/bounded_u32/tests.rs"]
mod random_bounded_u32_tests;

#[cfg(test)]
#[path = "image/tile_pattern/tests.rs"]
mod image_tile_pattern_tests;

#[cfg(test)]
#[path = "checksum/crc16_ccitt_false/tests.rs"]
mod checksum_crc16_ccitt_false_tests;
RS

cat > "$c/src/test_support.rs" <<'RS'
//! Helpers of the generated tests (`src/<domain>/<model>/tests.rs`). Generated by takakazu;
//! do not edit.
use std::borrow::Cow;

use wesl::resolver::PackageResolver;
use wesl::syntax::{ModulePath, PathOrigin};

/// How a function gives its result words. Only models of the domain `random` give an array or
/// update one in place, so with the feature `checksum` or `image` alone those variants are not
/// built.
#[cfg(any(feature = "random", feature = "checksum", feature = "image", feature = "gpu-test"))]
#[cfg_attr(not(any(feature = "random", feature = "gpu-test")), allow(dead_code))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Kind {
    /// One u32 result.
    Value,
    /// An array result, `[u32; N]` in Rust and `array<u32, N>` in WESL.
    Array,
    /// An update of the array that holds the arguments, through `&mut [u32; N]` in Rust and
    /// `ptr<function, array<u32, N>>` in WESL.
    InPlace,
}

/// A function of a model: its name, the number of its u32 arguments, which are the first
/// columns of a row of test vectors, the first column of its expected result, the number of
/// words of the result (the columns from `expected` on), and how it gives them.
#[cfg(any(feature = "random", feature = "checksum", feature = "image", feature = "gpu-test"))]
#[derive(Clone, Copy)]
pub(crate) struct Function {
    pub name: &'static str,
    pub arity: usize,
    pub expected: usize,
    pub words: usize,
    pub kind: Kind,
}

/// The rows of test vectors printed by a Lean generator: one row per line of `width` numbers
/// in base `radix` separated by single spaces; lines that start with `#` are comments.
/// Panics on a malformed line, and when there is no row.
#[cfg(any(feature = "random", feature = "checksum", feature = "image", feature = "gpu-test"))]
pub(crate) fn rows(text: &str, radix: u32, width: usize) -> Vec<Vec<u32>> {
    let mut rows = Vec::new();
    for (n, line) in text.lines().enumerate() {
        if line.starts_with('#') {
            continue;
        }
        let row: Vec<u32> = line
            .split(' ')
            .map(|f| {
                u32::from_str_radix(f, radix)
                    .unwrap_or_else(|e| panic!("vectors line {}: {f:?}: {e}", n + 1))
            })
            .collect();
        assert_eq!(row.len(), width, "vectors line {}: {line:?}", n + 1);
        rows.push(row);
    }
    assert!(!rows.is_empty(), "no test vectors");
    rows
}

/// Checks the Rust function `rust` of `f`, which returns the words of the result, on every
/// row.
#[cfg(any(feature = "random", feature = "checksum", feature = "image"))]
pub(crate) fn check_rust(rows: &[Vec<u32>], f: Function, rust: impl Fn(&[u32]) -> Vec<u32>) {
    for (n, row) in rows.iter().enumerate() {
        let args = &row[..f.arity];
        assert_eq!(
            rust(args),
            &row[f.expected..f.expected + f.words],
            "{} ({:?}) on vector {n}, arguments {args:#010x?}",
            f.name,
            f.kind
        );
    }
}

/// Resolves the main module to `entry`, and every other module from the WESL package of
/// this crate.
struct EntryResolver<'a> {
    entry: &'a str,
    packages: PackageResolver,
}

impl wesl::Resolver for EntryResolver<'_> {
    fn resolve_source<'b>(&'b self, path: &ModulePath) -> Result<Cow<'b, str>, wesl::error::ResolveError> {
        if path.origin == PathOrigin::Absolute && path.components.is_empty() {
            Ok(Cow::Borrowed(self.entry))
        } else {
            self.packages.resolve_source(path)
        }
    }
}

/// Links the WESL module `entry`, which imports from the package `evident_kernels`, with the
/// wesl compiler (default `CompileOptions`) against [`crate::shaders::PACKAGE`], checks that
/// naga parses and validates the linked WGSL (`ValidationFlags::all()`, no optional
/// capabilities), and returns it.
pub(crate) fn link(entry: &str) -> String {
    let mut packages = PackageResolver::new();
    packages.add_package(&crate::shaders::PACKAGE);
    let wgsl = wesl::Compiler::new_with_resolver(
        wesl::CompileOptions::default(),
        EntryResolver { entry, packages },
    )
    .compile_root()
    .unwrap_or_else(|e| panic!("wesl failed to link the entry:\n{e}\n{entry}"))
    .to_string();
    let module = naga::front::wgsl::parse_str(&wgsl)
        .unwrap_or_else(|e| panic!("naga cannot parse the linked WGSL:\n{}", e.emit_to_string(&wgsl)));
    naga::valid::Validator::new(naga::valid::ValidationFlags::all(), naga::valid::Capabilities::empty())
        .validate(&module)
        .unwrap_or_else(|e| panic!("naga rejects the linked WGSL:\n{}", e.emit_to_string(&wgsl)));
    wgsl
}

/// Runs each function of `functions`, from the WESL module `module` (`<domain>::<model>`), as
/// a compute shader with wgpu on the first Vulkan adapter, on the arguments of every row, and
/// checks each output word against the expected columns: the result of a `Value` function,
/// the words of the array of an `Array` function, and the words that an `InPlace` function
/// leaves in a function-scope `var` that holds the arguments. When there is no Vulkan
/// adapter, writes a message to standard error (which the test harness does not capture) and
/// checks nothing.
#[cfg(feature = "gpu-test")]
pub(crate) fn check_gpu(module: &str, rows: &[Vec<u32>], functions: &[Function]) {
    use std::io::Write;
    let instance = wgpu::Instance::new(wgpu::InstanceDescriptor {
        backends: wgpu::Backends::VULKAN,
        ..wgpu::InstanceDescriptor::new_without_display_handle()
    });
    let adapter = match pollster::block_on(instance.request_adapter(&Default::default())) {
        Ok(adapter) => adapter,
        Err(e) => {
            let _ = writeln!(
                std::io::stderr(),
                "evident-kernels gpu-test: SKIPPED, no Vulkan adapter ({e}): the WESL functions of {module} were not run"
            );
            return;
        }
    };
    let info = adapter.get_info();
    let (device, queue) = pollster::block_on(adapter.request_device(&Default::default()))
        .unwrap_or_else(|e| panic!("cannot create a device on {:?}: {e}", info.name));
    for f in functions {
        let args = (0..f.arity).map(|k| format!("input[{}u * i + {k}u]", f.arity)).collect::<Vec<_>>().join(", ");
        let stores = |result: &str| {
            (0..f.words).map(|k| format!("        output[{}u * i + {k}u] = {result}[{k}u];\n", f.words)).collect::<String>()
        };
        let body = match f.kind {
            Kind::Value => format!("        output[i] = {}({args});\n", f.name),
            Kind::Array => format!("        let r = {}({args});\n{}", f.name, stores("r")),
            Kind::InPlace => {
                format!("        var s = array<u32, {}>({args});\n        {}(&s);\n{}", f.words, f.name, stores("s"))
            }
        };
        let entry = format!(
            "import evident_kernels::{module}::{name};

@group(0) @binding(0) var<storage, read> input: array<u32>;
@group(0) @binding(1) var<storage, read_write> output: array<u32>;

@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) gid: vec3<u32>) {{
    let i = gid.x;
    if i < arrayLength(&output) / {words}u {{
{body}    }}
}}
",
            name = f.name,
            words = f.words
        );
        let wgsl = link(&entry);
        let input: Vec<u32> = rows.iter().flat_map(|r| r[..f.arity].iter().copied()).collect();
        let output = run(&device, &queue, &wgsl, &input, rows.len() * f.words);
        for (n, row) in rows.iter().enumerate() {
            assert_eq!(
                &output[n * f.words..(n + 1) * f.words],
                &row[f.expected..f.expected + f.words],
                "{module}::{} on the GPU ({:?}), vector {n}, arguments {:#010x?}",
                f.name,
                info.name,
                &row[..f.arity]
            );
        }
        let _ = writeln!(
            std::io::stderr(),
            "evident-kernels gpu-test: {module}::{} matched {} vectors on {:?} ({:?}, driver {:?})",
            f.name,
            rows.len(),
            info.name,
            info.backend,
            info.driver_info
        );
    }
}

/// Runs the compute entry point `main` of `wgsl` on `input` (binding 0) and returns the
/// `words` words of the output buffer (binding 1).
#[cfg(feature = "gpu-test")]
fn run(device: &wgpu::Device, queue: &wgpu::Queue, wgsl: &str, input: &[u32], words: usize) -> Vec<u32> {
    use wgpu::util::DeviceExt;
    let module = device.create_shader_module(wgpu::ShaderModuleDescriptor {
        label: None,
        source: wgpu::ShaderSource::Wgsl(wgsl.into()),
    });
    let pipeline = device.create_compute_pipeline(&wgpu::ComputePipelineDescriptor {
        label: None,
        layout: None,
        module: &module,
        entry_point: Some("main"),
        compilation_options: Default::default(),
        cache: None,
    });
    let bytes: Vec<u8> = input.iter().flat_map(|w| w.to_le_bytes()).collect();
    let input_buf = device.create_buffer_init(&wgpu::util::BufferInitDescriptor {
        label: None,
        contents: &bytes,
        usage: wgpu::BufferUsages::STORAGE,
    });
    let size = (words * 4) as u64;
    let output_buf = device.create_buffer(&wgpu::BufferDescriptor {
        label: None,
        size,
        usage: wgpu::BufferUsages::STORAGE | wgpu::BufferUsages::COPY_SRC,
        mapped_at_creation: false,
    });
    let read_buf = device.create_buffer(&wgpu::BufferDescriptor {
        label: None,
        size,
        usage: wgpu::BufferUsages::MAP_READ | wgpu::BufferUsages::COPY_DST,
        mapped_at_creation: false,
    });
    let bind = device.create_bind_group(&wgpu::BindGroupDescriptor {
        label: None,
        layout: &pipeline.get_bind_group_layout(0),
        entries: &[
            wgpu::BindGroupEntry { binding: 0, resource: input_buf.as_entire_binding() },
            wgpu::BindGroupEntry { binding: 1, resource: output_buf.as_entire_binding() },
        ],
    });
    let mut encoder = device.create_command_encoder(&Default::default());
    {
        let mut pass = encoder.begin_compute_pass(&Default::default());
        pass.set_pipeline(&pipeline);
        pass.set_bind_group(0, &bind, &[]);
        pass.dispatch_workgroups((words as u32).div_ceil(64), 1, 1);
    }
    encoder.copy_buffer_to_buffer(&output_buf, 0, &read_buf, 0, size);
    queue.submit([encoder.finish()]);
    let slice = read_buf.slice(..);
    slice.map_async(wgpu::MapMode::Read, |r| r.expect("mapping the output buffer failed"));
    device
        .poll(wgpu::PollType::Wait { submission_index: None, timeout: None })
        .expect("waiting for the GPU failed");
    let output: Vec<u32> = slice
        .get_mapped_range()
        .expect("cannot read the output buffer")
        .chunks_exact(4)
        .map(|c| u32::from_le_bytes(c.try_into().unwrap()))
        .collect();
    read_buf.unmap();
    output
}
RS

cat > "$c/src/random.rs" <<'RS'
//! Random number generation. Generated by takakazu; do not edit.

pub mod bounded_u32;
pub mod chip_word;
pub mod xorshift32;
pub mod xoshiro128_output;
pub mod xoshiro128_state;
RS

cat > "$c/src/checksum.rs" <<'RS'
//! Checksums. Generated by takakazu; do not edit.

pub mod crc16_ccitt_false;
RS

cat > "$c/src/image.rs" <<'RS'
//! Images: functions on the bytes of an image packed in u32 words. Generated by takakazu; do
//! not edit.

pub mod tile_pattern;
RS

cat > "$c/build.rs" <<'RS'
//! Packages the WESL modules under src/shaders as the WESL package `evident_kernels`, in
//! OUT_DIR/evident_kernels.rs, which src/lib.rs includes. Generated by takakazu; do not edit.

fn main() {
    println!("cargo::rerun-if-changed=src/shaders");
    wesl::PackageBuilder::new("evident_kernels")
        .scan_root("src/shaders")
        .expect("failed to scan the WESL modules in src/shaders")
        .validate()
        .expect("a WESL module in src/shaders is not valid")
        .build_artifact()
        .expect("failed to write the WESL package");
}
RS

# Replace the generated files of the crate, keeping Cargo.toml and cargo's files, and the
# assurance report.
rm -rf "$dest/src" "$dest/manifests" "$dest/build.rs"
mv "$c/src" "$c/manifests" "$c/build.rs" "$dest/"
mv "$tmp/ASSURANCE.md" "$report"
