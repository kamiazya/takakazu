#!/usr/bin/env bash
# Run the checks of the evident-kernels crate (crates/evident-kernels), the crate that holds
# the generated kernels as Rust modules and as the WESL package `evident_kernels`.
# Exit code 0 means every check passed. On the first failure, print which check failed and
# exit with a nonzero code.
#
# Default:
# * lake build (the scanner of WESL text with its fixtures, kernelsPackage_layout) and the
#   axioms of the layout theorems;
# * crate drift: crates/evident-kernels equals what generate-crate.sh produces, with its
#   hand-kept Cargo.toml and Cargo.lock, and Cargo.lock is up to date with Cargo.toml
#   (every cargo command runs with --locked); this is the check that the committed crate is
#   up to date with the generators of the per-model experiments; and ASSURANCE.md equals
#   the assurance report that generate-crate.sh writes from the manifests;
# * required bump: scripts/required-bump on copies of the crate, each with one change
#   (layer fingerprints, generated code, an added or a removed model, a model without
#   layer fingerprints, a shared file), from versions 1.2.3, 0.4.0 and 0.0.1;
# * layout: the WESL package in src/shaders, read into the package model of
#   Evidentc.Wesl, passes checkLayout and equals kernelsPackage up to the function bodies
#   (and the check rejects a wildcard import, an entry point and a non-public function);
# * naga validates each WESL module with `public` removed (plain WGSL);
# * printers: each Rust kernel, parsed with syn, and each WESL kernel (with `public`
#   removed), parsed and validated with naga, equals the AST it was printed from, compared in
#   the canonical form of EvidentKernels.Canonical (printer-check); each WESL kernel read
#   with the rules of the WGSL grammar (a subset, EvidentKernels.WgslGrammar) equals it as
#   well; the same holds for the text the printers print for the ASTs alone, and that text
#   changed as nine broken printers would print it (shift tokens swapped, parentheses
#   dropped, the WGSL tokens + and * or the Rust methods wrapping_add and wrapping_mul
#   swapped, the two values of a WGSL select or a Rust if swapped, the comparison tokens <
#   and == swapped, WGSL literal suffix dropped, the tokens & and | swapped, the WGSL tokens
#   + and - or the Rust methods wrapping_add and wrapping_sub swapped, the tokens / and %
#   swapped; Rust has eight of them, without the suffix) fails on exactly the functions listed;
# * static cost: the member cost of each manifest (Evidentc.Cost) names every kernel printed
#   from an AST, in Rust and WGSL; it is compared by the crate drift check, which fails on a
#   copy with one count changed;
# * link: for each module, the entry that imports all its exported names (`generate entry`)
#   is linked with the wesl compiler against the package as the crate ships it, keeps as
#   many package functions as the Lean linking model, and the WGSL result passes naga
#   (and an import of a name the module does not declare fails to link);
# * cargo build and test of the crate, and cargo hack test with --each-feature and
#   --all-features (the generated tests: the Rust functions against the Lean test vectors,
#   the link of each WESL module with wesl, validated with naga; the opt-in GPU test runs
#   only where a Vulkan adapter is found, and otherwise prints that it was skipped);
# * teeth: in a copy of the crate, a changed Rust constant and a link entry that imports an
#   undeclared name make exactly the two generated tests that cover them fail;
# * mutation testing (mutants.py rust): each mutant of a generated Rust kernel (one operator
#   or one integer constant replaced, or the two values of an if swapped; the list is in
#   mutants.py) must fail the vector test of its model in the crate's
#   cargo test, and no test of another model, unless mutants.py lists it as equivalent;
# * the vector and oracle tests of the per-model experiments, run against the crate: the
#   xorshift32 reference sequences (seeds 1, 42, 3735928559), the xorshift32 oracle, the
#   host helper (and its rejection of &[u32]), and the chip-word, xoshiro128 output,
#   xoshiro128 state update, bounded u32, tile pattern (the three functions, with the native
#   implementations and the host loop of experiments/tile-pattern) and CRC-16 vectors.
# * tested claims: the committed manifests of the crate state what these checks observe (tool
#   versions, counts; out/tested-claims.json) and the committed record of
#   experiments/gpu-conformance/run.sh (records/lavapipe.json), by scripts/tested-claims.py
#   verify with the rules in tested-claims.txt; a manifest with a wrong count must fail it.
# --exhaustive: additionally the exhaustive xorshift32 checks (every nonzero u32, and the
# full period from seed 1) against the crate.
#
# Requires lake, cargo and rustc 1.97.1 or later (the MSRV of wesl 0.6.0; with rustup, for
# example RUSTUP_TOOLCHAIN=1.97.1), cargo-hack, naga-cli, python3 and network access to
# crates.io for the wesl, syn and naga crates.
#
# Usage: bash experiments/evident-kernels/check.sh [--exhaustive]
set -euo pipefail

exhaustive=0
case "${1:-}" in
  "") ;;
  --exhaustive) exhaustive=1 ;;
  *) echo "usage: check.sh [--exhaustive]" >&2; exit 2 ;;
esac

cd "$(dirname "$0")"
if [ -d "$HOME/.elan/bin" ]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi

current=""
on_exit() {
  status=$?
  if [ "$status" -ne 0 ]; then
    echo "FAIL: ${current:-setup} (exit code $status)" >&2
  fi
}
trap on_exit EXIT

step() {
  current="$1"
  echo "==> $1"
}

for tool in lake cargo cargo-hack rustc naga python3 diff cmp sed; do
  command -v "$tool" >/dev/null || { echo "FAIL: required tool not found: $tool" >&2; exit 127; }
done
rust_version=$(rustc --version | cut -d' ' -f2)
if [ "$(printf '%s\n1.97.1\n' "$rust_version" | sort -V | head -n1)" != "1.97.1" ]; then
  echo "FAIL: rustc $rust_version is older than 1.97.1, the MSRV of wesl 0.6.0" >&2
  exit 127
fi

checker=../../scripts/check-generated.sh
crate=../../crates/evident-kernels
target=out/cargo-target
mkdir -p out
# What the checks observe, for the tested claims of the crate's manifests
# (scripts/tested-claims.py).
tc=../../scripts/tested-claims.py
rec=out/tested-claims.json
rm -f "$rec"
python3 "$tc" set "$rec" rustc "$rust_version"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"

step "lake build (WESL scanner and its fixtures, kernelsPackage_layout)"
lake build

step "axioms of the layout theorems"
axioms=$(lake env lean Axioms.lean)
echo "$axioms"
# Each of the 3 theorems depends on propext and Quot.sound, and on nothing else.
python3 -I ../../scripts/check-axioms.py check --allowed propext,Quot.sound --exact --count 3 <<<"$axioms"

step "crate drift: crates/evident-kernels equals what generate-crate.sh produces"
rm -rf out/crate out/ASSURANCE.md
bash generate-crate.sh out/crate out/ASSURANCE.md
# Cargo.toml is written by hand and Cargo.lock is kept by cargo; both are committed. The
# generator writes neither, so they are copied, and --locked fails if Cargo.lock does not
# match Cargo.toml. target/ is cargo's build output.
cp "$crate/Cargo.toml" "$crate/Cargo.lock" out/crate/
cargo metadata --locked --format-version 1 --manifest-path out/crate/Cargo.toml > /dev/null
if ! diff -r --exclude=target out/crate "$crate"; then
  echo "crates/evident-kernels is out of date with the generator (diff above: regenerated, then committed)." >&2
  echo "Run: bash experiments/evident-kernels/generate-crate.sh, and commit the result." >&2
  exit 1
fi
echo "crates/evident-kernels matches the generator output"
if ! diff out/ASSURANCE.md ASSURANCE.md; then
  echo "experiments/evident-kernels/ASSURANCE.md is out of date with the manifests (diff above: regenerated, then committed)." >&2
  echo "Run: bash experiments/evident-kernels/generate-crate.sh, and commit the result." >&2
  exit 1
fi
echo "ASSURANCE.md matches the report of the manifests"

step "required bump: scripts/required-bump on the per-model manifests of the crate"
# Fixtures are copies of the regenerated crate (out/crate, equal to the committed crate),
# each with one change. A changed layer gets the SHA-256 of an arbitrary text, since the
# script only compares fingerprints; the Rust module and WESL module are edited to match.
bump=../../scripts/required-bump
b=out/bump
rm -rf "$b"
mkdir -p "$b"
x=manifests/random/xorshift32.json
set_layer() { # DIR LAYER
  local h
  h=$(echo "edited $2" | sha256sum | cut -d' ' -f1)
  sed -i "s/\"$2\": {\"sha256\": \"[0-9a-f]*\"/\"$2\": {\"sha256\": \"$h\"/" "$1/$x"
  grep -q "\"$2\": {\"sha256\": \"$h\"" "$1/$x" || { echo "could not set layer $2 in $1/$x" >&2; exit 1; }
}
edit_code() { # DIR FILE...
  local d="$1"
  shift
  for f in "$@"; do
    printf '// edited\n' >> "$d/$f"
  done
}
add_model() { # DIR: random/xorshift32_copy, a copy of random/xorshift32
  cp "$1/src/random/xorshift32.rs" "$1/src/random/xorshift32_copy.rs"
  cp -r "$1/src/random/xorshift32" "$1/src/random/xorshift32_copy"
  cp "$1/src/shaders/random/xorshift32.wesl" "$1/src/shaders/random/xorshift32_copy.wesl"
  cp "$1/$x" "$1/manifests/random/xorshift32_copy.json"
  printf 'pub mod xorshift32_copy;\n' >> "$1/src/random.rs"
}
remove_chip_word() { # DIR: removes random/chip_word, whose manifest has no fingerprints
  rm "$1/src/random/chip_word.rs" "$1/src/shaders/random/chip_word.wesl" "$1/manifests/random/chip_word.json"
  sed -i '/^pub mod chip_word;$/d' "$1/src/random.rs"
}
for c in same model mapping-code mapping-same unattributed added removed mapping-added mapping-removed \
  no-fp-code no-fp-manifest no-fp-wesl shared; do
  cp -r out/crate "$b/$c"
done
set_layer "$b/model" model
edit_code "$b/model" src/random/xorshift32.rs src/shaders/random/xorshift32.wesl
set_layer "$b/mapping-code" mapping
edit_code "$b/mapping-code" src/random/xorshift32/host.rs
set_layer "$b/mapping-same" mapping
edit_code "$b/unattributed" src/random/xorshift32/host.rs
add_model "$b/added"
remove_chip_word "$b/removed"
set_layer "$b/mapping-added" mapping
edit_code "$b/mapping-added" src/random/xorshift32.rs
add_model "$b/mapping-added"
set_layer "$b/mapping-removed" mapping
edit_code "$b/mapping-removed" src/random/xorshift32.rs
remove_chip_word "$b/mapping-removed"
edit_code "$b/no-fp-code" src/checksum/crc16_ccitt_false.rs
sed -i 's/"status": "tested"/"status": "assumed"/' "$b/no-fp-manifest/manifests/random/chip_word.json"
cmp -s "$b/no-fp-manifest/manifests/random/chip_word.json" out/crate/manifests/random/chip_word.json \
  && { echo "could not edit the chip_word manifest" >&2; exit 1; }
edit_code "$b/no-fp-wesl" src/shaders/random/chip_word.wesl
edit_code "$b/shared" src/lib.rs
# The fixtures must keep the layout the script reads: one manifest per model, and only
# random/xorshift32 with layer fingerprints.
grep -q '"layers"' out/crate/manifests/random/chip_word.json out/crate/manifests/random/xoshiro128_output.json \
  out/crate/manifests/random/xoshiro128_state.json out/crate/manifests/random/bounded_u32.json \
  out/crate/manifests/image/tile_pattern.json out/crate/manifests/checksum/crc16_ccitt_false.json \
  && { echo "chip_word, xoshiro128_output, xoshiro128_state, bounded_u32, tile_pattern or crc16_ccitt_false now has layer fingerprints; update the fixtures" >&2; exit 1; }
grep -q '"layers"' "out/crate/$x" || { echo "random/xorshift32 has no layer fingerprints" >&2; exit 1; }
cases=0
while read -r c version want; do
  set +e
  got=$(python3 "$bump" --version "$version" out/crate "$b/$c" 2> "$b/$c.$version.log")
  rc=$?
  set -e
  [ "$rc" -eq 0 ] || got="exit$rc"
  [ "$got" = "$want" ] || { cat "$b/$c.$version.log" >&2; echo "required-bump $c from $version: got $got, expected $want" >&2; exit 1; }
  if [ "$rc" -ne 0 ] && [ -n "$(python3 "$bump" --version "$version" out/crate "$b/$c" 2> /dev/null)" ]; then
    echo "required-bump $c from $version: exit code $rc with output on stdout" >&2
    exit 1
  fi
  cases=$((cases + 1))
  echo "$c from $version: $got ($(cat "$b/$c.$version.log"))"
done <<'EOF'
same 1.2.3 none
same 0.0.1 none
model 1.2.3 major
model 0.4.0 minor
model 0.0.1 patch
mapping-code 1.2.3 patch
mapping-code 0.0.1 patch
mapping-same 1.2.3 none
mapping-same 0.0.1 none
unattributed 1.2.3 exit1
added 1.2.3 minor
added 0.4.0 patch
added 0.0.1 patch
removed 1.2.3 major
removed 0.4.0 minor
removed 0.0.1 patch
mapping-added 1.2.3 minor
mapping-removed 1.2.3 major
no-fp-code 1.2.3 exit2
no-fp-code 0.0.1 exit2
no-fp-manifest 1.2.3 exit2
no-fp-wesl 0.0.1 exit2
shared 1.2.3 exit1
EOF
echo "required-bump cases passed: $cases / 23"
[ "$cases" -eq 23 ] || { echo "expected 23 required-bump cases" >&2; exit 1; }
for c in no-fp-code no-fp-manifest; do
  grep -q 'no layer fingerprints' "$b/$c.1.2.3.log" \
    || { cat "$b/$c.1.2.3.log" >&2; echo "required-bump $c: no message about missing layer fingerprints" >&2; exit 1; }
done
# Two layouts at once: a one-model crate (manifest.json) against this crate is refused.
mkdir -p "$b/single"
cp "out/crate/$x" "$b/single/manifest.json"
set +e
python3 "$bump" --version 1.2.3 "$b/single" out/crate > "$b/single.out" 2> "$b/single.log"
rc=$?
set -e
[ "$rc" -eq 2 ] && [ ! -s "$b/single.out" ] \
  || { cat "$b/single.log" >&2; echo "required-bump accepted two layouts (exit code $rc)" >&2; exit 1; }
echo "single against several models: exit code 2 ($(cat "$b/single.log"))"

step "layout: src/shaders read into the package model passes checkLayout and equals kernelsPackage"
lake exe generate layout "$crate/src/shaders"
# Teeth: each mutated copy of the package must be rejected, with the expected message.
reject_layout() { # NAME SED-SCRIPT FILE MESSAGE
  local d="out/layout-teeth/$1"
  rm -rf "$d"
  mkdir -p "$(dirname "$d")"
  cp -r "$crate/src/shaders" "$d"
  sed -i "$2" "$d/$3"
  set +e
  lake exe generate layout "$d" > "$d.log" 2>&1
  local rc=$?
  set -e
  if [ "$rc" -eq 0 ] || ! grep -q "$4" "$d.log"; then
    cat "$d.log" >&2
    echo "layout check did not reject $1 with '$4'" >&2
    exit 1
  fi
  echo "layout check rejects $1: $(grep -m1 "$4" "$d.log")"
}
reject_layout wildcard-import '1i import package::random::xorshift32::*;' \
  random/chip_word.wesl 'checkLayout: false'
reject_layout entry-point 's/^public fn xorshift32_step/@compute @workgroup_size(1) public fn xorshift32_step/' \
  random/xorshift32.wesl 'checkLayout: false'
reject_layout not-public 's/^public fn /fn /' \
  checksum/crc16_ccitt_false.wesl 'differs from kernelsPackage'

step "naga validates each WESL module as WGSL once \`public\` is removed (shared checker)"
rm -rf out/plain
mkdir -p out/plain
for f in "$crate"/src/shaders/*/*.wesl; do
  rel="${f#"$crate/src/shaders/"}"
  sed 's/^public fn /fn /' "$f" > "out/plain/${rel//\//_}"
done
bash "$checker" wgsl out/plain/*.wesl
python3 "$tc" set "$rec" naga-cli "$(naga --version)"

step "printers: the Rust and WESL kernels parsed back (syn, naga, WGSL grammar) equal the ASTs they were printed from"
# `generate asts` writes each AST in the canonical form of EvidentKernels.Canonical;
# printer-check parses the crate's files and writes the functions in the same form.
p=out/printer
rm -rf "$p"
mkdir -p "$p"
lake exe generate asts > "$p/asts.txt"
modules=$(lake exe generate modules)
[ "$(wc -l < "$p/asts.txt")" -eq 24 ] || { echo "expected 24 kernel ASTs (12 Rust, 12 WGSL)" >&2; exit 1; }
RUSTFLAGS=-Dwarnings cargo build --locked --manifest-path printer-check/Cargo.toml --target-dir "$target"
printer_check="$target/debug/evident-kernels-printer-check"
"$printer_check" "$p/asts.txt" "$crate/src" "$crate/src/shaders"
python3 "$tc" lock "$rec" printer-check. printer-check/Cargo.lock syn@2 naga
# The WESL kernels read with the productions of the WGSL grammar (a subset), which, unlike
# naga, rejects `x ^ x << 13u` and keeps the suffix of a literal.
lake exe generate wgsl-grammar "$crate/src/shaders"
# The same on the text that the printers print for the ASTs, alone; then teeth: that text
# as broken printers would print it must fail on exactly the functions listed: the six below,
# and three more after them. The
# changes are made on the body lines (four spaces of indent), where every `<<`, `>>`, `+`,
# `*`, `<`, `==`, method name, parenthesis, value of a select or an if, and literal suffix
# comes from BinOp.token, CmpOp.token, Method.token, parenTemplate, methodTemplate,
# selectTemplate, ifElseTemplate and Ty.literalSuffix: the tokens of << and >> swapped;
# parenTemplate without parentheses (in Rust this also drops the parentheses of
# methodTemplate, so the method calls of the xoshiro128 kernels no longer parse); the
# tokens of + and * swapped in WGSL, and the methods wrapping_add and wrapping_mul in Rust;
# the two values of every select (its first two arguments) in WGSL and of every if in Rust
# swapped, as a printer that took select for a C conditional would print them; the
# comparison tokens < and == swapped; the suffix u of WGSL literals dropped. Only
# random/bounded_u32 and image/tile_pattern have a select or an if; they and the loop
# conditions of random/chip_word in WGSL (`_k < 32u`, from the for template) have a
# comparison. The increment `++` of a WGSL loop
# comes from the for template, not from the token of +, so the swap of + and * leaves it as it
# is. Where a change gives the same tree it is not a
# wrong printer for that function and printer-check does not detect it: Rust and naga
# group `x ^ x << 13` as `x ^ (x << 13)`, and naga converts the literal of `x << 13`, of
# `s1 * 5` and of the index in `(*state)[0]` to u32; the Rust xoshiro128 output kernels have
# no shift, and no kernel but those, random/bounded_u32 and image/tile_pattern has a wrapping
# method. For WGSL the grammar check
# (GRAMMAR-FAILURES) must fail on every function that the change reaches: the WGSL grammar
# has no `x ^ x << 13u` (an operand of ^ or of a shift is a unary_expression), and its
# form keeps the suffix of a literal.
for m in $modules; do
  mkdir -p "$p/printed/rust/$(dirname "$m")" "$p/printed/wgsl/$(dirname "$m")"
  lake exe generate printed rust "$m" > "$p/printed/rust/$m.rs"
  lake exe generate printed wgsl "$m" > "$p/printed/wgsl/$m.wesl"
done
"$printer_check" "$p/asts.txt" "$p/printed/rust" "$p/printed/wgsl"
lake exe generate wgsl-grammar "$p/printed/wgsl"
printer_teeth() { # LANG CHANGE SED-SCRIPT EXPECTED-FAILURES [GRAMMAR-FAILURES, for wgsl]
  local d="$p/$1-$2" ext=rs failed rc
  [ "$1" = wgsl ] && ext=wesl
  cp -r "$p/printed" "$d"
  for m in $modules; do
    sed -i "$3" "$d/$1/$m.$ext"
  done
  diff -rq "$p/printed" "$d" > /dev/null && { echo "printer teeth $1 $2: no file changed" >&2; exit 1; }
  set +e
  "$printer_check" "$p/asts.txt" "$d/rust" "$d/wgsl" > "$d.log" 2>&1
  rc=$?
  set -e
  failed=$(grep -E '^(MISMATCH|ERROR) ' "$d.log" | sort)
  if [ "$rc" -ne 1 ] || [ "$failed" != "$4" ]; then
    cat "$d.log" >&2
    echo "printer teeth $1 $2: expected exit code 1 and these failures:" >&2
    echo "$4" >&2
    exit 1
  fi
  echo "printer teeth $1 $2: fails on" $(echo "$failed" | cut -d' ' -f1,4)
  [ "$1" = wgsl ] || return 0
  set +e
  lake exe generate wgsl-grammar "$d/wgsl" > "$d.grammar.log" 2>&1
  rc=$?
  set -e
  failed=$(grep -E '^(MISMATCH|ERROR) ' "$d.grammar.log" | sort)
  if [ "$rc" -ne 1 ] || [ "$failed" != "$5" ]; then
    cat "$d.grammar.log" >&2
    echo "grammar teeth $2: expected exit code 1 and these failures:" >&2
    echo "$5" >&2
    exit 1
  fi
  echo "grammar teeth $2: fails on" $(echo "$failed" | cut -d' ' -f1,4)
}
swap='/^    /{s/<</\x01/g;s/>>/<</g;s/\x01/>>/g}'
parens='/^    /s/[()]//g'
all4() { # STATUS LANG: the four functions with shifts in both languages
  printf '%s\n' "$1 $2 checksum/crc16_ccitt_false crc16_ccitt_false_magic_id" \
    "$1 $2 random/chip_word xorshift32_chip_word" "$1 $2 random/chip_word xorshift32_state32" \
    "$1 $2 random/xorshift32 xorshift32_step"
}
xoshiro() { # STATUS LANG
  printf '%s\n' "$1 $2 random/xoshiro128_output xoshiro128pp_output" \
    "$1 $2 random/xoshiro128_output xoshiro128ss_output"
}
state() { # STATUS LANG: the two functions with several result words
  printf '%s\n' "$1 $2 random/xoshiro128_state xoshiro128_advance" \
    "$1 $2 random/xoshiro128_state xoshiro128_next"
}
all8() { # STATUS LANG: the functions with shifts
  { all4 "$1" "$2"; xoshiro "$1" "$2"; state "$1" "$2"; } | sort
}
bounded() { # STATUS LANG: the function with %, select or if, and comparisons
  echo "$1 $2 random/bounded_u32 bounded_u32_try"
}
chip() { # STATUS LANG: the two functions with a loop
  printf '%s\n' "$1 $2 random/chip_word xorshift32_chip_word" "$1 $2 random/chip_word xorshift32_state32"
}
tile() { # STATUS LANG: the three functions of the tile pattern, which have every construct above
  printf '%s\n' "$1 $2 image/tile_pattern tile_pattern_masked_pixel" "$1 $2 image/tile_pattern tile_pattern_masked_word" \
    "$1 $2 image/tile_pattern tile_pattern_word"
}
all12() { # STATUS LANG
  { all8 "$1" "$2"; bounded "$1" "$2"; tile "$1" "$2"; } | sort
}
# The state update has a shift in both languages; without parentheses its method call
# (Rust), its array constructor and its indirection (WGSL) no longer parse; and the token *
# of its indirection, swapped with +, no longer parses either, which makes the whole file of
# random/xoshiro128_state, and so both its functions, an error. It has no + or * otherwise.
# The try of random/bounded_u32 has no shift; without parentheses its method call and its
# if expressions (Rust) and its select calls and array constructor (WGSL) no longer parse;
# it has a wrapping_add (Rust) and a + (WGSL). Without the suffix u, naga makes the select of
# 1 and 0 an i32, which the array<u32, 2> constructor rejects. The loops of random/chip_word
# have no parentheses in Rust (`for _k in 0..32u32`); in WGSL, `for (...)` without parentheses
# no longer parses, and the condition `_k < 32u` with == in place of < gives another tree.
# The three functions of image/tile_pattern have shifts, comparisons, if expressions (Rust) and
# select calls (WGSL), wrapping_add and wrapping_mul (Rust) and + and * (WGSL, outside the
# loop increment), method calls (Rust) and a loop; so each change reaches both: without
# parentheses their method calls, if expressions and select calls no longer parse, and without
# the suffix u the `var acc = 0` is an i32, which naga then rejects.
printer_teeth rust swap-shifts "$swap" "$({ all4 MISMATCH rust; state MISMATCH rust; tile MISMATCH rust; } | sort)"
printer_teeth rust drop-parens "$parens" \
  "$({ echo "MISMATCH rust checksum/crc16_ccitt_false crc16_ccitt_false_magic_id"; xoshiro ERROR rust; state ERROR rust; bounded ERROR rust; tile ERROR rust; } | sort)"
printer_teeth rust swap-arith '/^    /{s/wrapping_add/\x01/g;s/wrapping_mul/wrapping_add/g;s/\x01/wrapping_mul/g}' \
  "$({ xoshiro MISMATCH rust; bounded MISMATCH rust; tile MISMATCH rust; } | sort)"
printer_teeth rust swap-choice '/^    /s/{ \([^{}]*\) } else { \([^{}]*\) }/{ \2 } else { \1 }/g' \
  "$({ bounded MISMATCH rust; tile MISMATCH rust; } | sort)"
printer_teeth rust swap-compare '/^    /{s/ < /\x01/g;s/ == / < /g;s/\x01/ == /g}' \
  "$({ bounded MISMATCH rust; tile MISMATCH rust; } | sort)"
printer_teeth wgsl swap-shifts "$swap" "$({ all8 MISMATCH wgsl; tile MISMATCH wgsl; } | sort)" \
  "$({ all8 MISMATCH wgsl; tile MISMATCH wgsl; } | sort)"
printer_teeth wgsl drop-parens "$parens" \
  "$({ echo "MISMATCH wgsl checksum/crc16_ccitt_false crc16_ccitt_false_magic_id"; chip ERROR wgsl; xoshiro ERROR wgsl; state ERROR wgsl; bounded ERROR wgsl; tile ERROR wgsl; } | sort)" \
  "$(all12 ERROR wgsl)"
printer_teeth wgsl swap-arith '/^    /{s/++/\x02/g;s/+/\x01/g;s/\*/+/g;s/\x01/*/g;s/\x02/++/g}' \
  "$({ xoshiro MISMATCH wgsl; state ERROR wgsl; bounded MISMATCH wgsl; tile MISMATCH wgsl; } | sort)" \
  "$({ xoshiro MISMATCH wgsl; state ERROR wgsl; bounded MISMATCH wgsl; tile MISMATCH wgsl; } | sort)"
printer_teeth wgsl swap-choice '/^    /s/select(\([^,()]*\), \([^,()]*\),/select(\2, \1,/g' \
  "$({ bounded MISMATCH wgsl; tile MISMATCH wgsl; } | sort)" "$({ bounded MISMATCH wgsl; tile MISMATCH wgsl; } | sort)"
printer_teeth wgsl swap-compare '/^    /{s/ < /\x01/g;s/ == / < /g;s/\x01/ == /g}' \
  "$({ chip MISMATCH wgsl; bounded MISMATCH wgsl; tile MISMATCH wgsl; } | sort)" \
  "$({ chip MISMATCH wgsl; bounded MISMATCH wgsl; tile MISMATCH wgsl; } | sort)"
# A `var` initialized with an unsuffixed literal is an i32, which naga then rejects.
printer_teeth wgsl drop-suffix '/^    /s/\([0-9]\)u\b/\1/g' \
  "$({ all4 ERROR wgsl | grep -v xorshift32_step; bounded ERROR wgsl; tile ERROR wgsl; } | sort)" "$(all12 MISMATCH wgsl)"
# Three more broken printers, for the tokens of BinOp that only random/bounded_u32 and
# image/tile_pattern use: & and | swapped (only image/tile_pattern has them); + and - swapped in
# WGSL, and the methods wrapping_add and wrapping_sub in Rust (random/xoshiro128_output has an
# addition only in xoshiro128pp_output); / and % swapped (random/bounded_u32 has only %). Each
# changes the token of a binary operator written between spaces, so it gives another operator in
# the tree, which naga and the grammar check both accept.
pp() { # STATUS LANG: the output function with an addition
  echo "$1 $2 random/xoshiro128_output xoshiro128pp_output"
}
for lang in rust wgsl; do
  printer_teeth "$lang" swap-bitwise '/^    /{s/ & /\x01/g;s/ | / \& /g;s/\x01/ | /g}' \
    "$(tile MISMATCH "$lang")" "$(tile MISMATCH "$lang")"
  printer_teeth "$lang" swap-div '/^    /{s/ \/ /\x01/g;s/ % / \/ /g;s/\x01/ % /g}' \
    "$({ bounded MISMATCH "$lang"; tile MISMATCH "$lang"; } | sort)" \
    "$({ bounded MISMATCH "$lang"; tile MISMATCH "$lang"; } | sort)"
done
printer_teeth rust swap-sub '/^    /{s/wrapping_add/\x01/g;s/wrapping_sub/wrapping_add/g;s/\x01/wrapping_sub/g}' \
  "$({ pp MISMATCH rust; bounded MISMATCH rust; tile MISMATCH rust; } | sort)"
printer_teeth wgsl swap-sub '/^    /{s/ + /\x01/g;s/ - / + /g;s/\x01/ - /g}' \
  "$({ pp MISMATCH wgsl; bounded MISMATCH wgsl; tile MISMATCH wgsl; } | sort)" \
  "$({ pp MISMATCH wgsl; bounded MISMATCH wgsl; tile MISMATCH wgsl; } | sort)"

step "static cost: each manifest records the cost of every kernel, and a changed count fails the crate drift check"
# The member cost of each manifest (Evidentc.Cost, written by the per-model generators) is part
# of the crate, so the crate drift check above compares it with what the generators produce.
# Here: it names exactly the Rust and WGSL functions printed from ASTs (`generate asts`), and,
# as a negative control, a copy of the regenerated crate with one count of a manifest changed
# differs from the committed crate.
python3 - "$p/asts.txt" "$crate/manifests" <<'PY'
import json, os, sys
asts, root = sys.argv[1], sys.argv[2]
want = {}
for line in open(asts):
    lang, module, name = line.split(" ", 3)[:3]
    want.setdefault(module, {"rust": [], "wgsl": []})[lang].append(name)
for module, fns in sorted(want.items()):
    cost = json.load(open(os.path.join(root, module + ".json")))["cost"]
    for lang in ("rust", "wgsl"):
        if list(cost[lang]) != fns[lang]:
            sys.exit(f"{module}: the cost names the {lang} functions {list(cost[lang])}, not {fns[lang]}")
    print(f"{module}: cost of {len(fns['rust'])} Rust and {len(fns['wgsl'])} WGSL functions")
PY
rm -rf out/cost-teeth
cp -r out/crate out/cost-teeth
sed -i '0,/"xorshift32_step": {"static": {"u32.xor": 3,/s//"xorshift32_step": {"static": {"u32.xor": 4,/' \
  "out/cost-teeth/$x"
cmp -s "out/cost-teeth/$x" "out/crate/$x" && { echo "could not change a count of the cost in $x" >&2; exit 1; }
if diff -r --exclude=target out/cost-teeth "$crate" > out/cost-teeth.log; then
  echo "the crate drift check accepted a manifest with a changed count of the cost" >&2
  exit 1
fi
echo "crate drift check rejects $x with the count u32.xor of xorshift32_step changed from 3 to 4"

step "link: each module's exports imported by an entry, linked with wesl 0.6.0, validated by naga"
rm -rf out/link
mkdir -p out/link
for m in $modules; do
  lake exe generate entry "$m" > "out/link/${m//\//_}.wesl"
done
RUSTFLAGS=-Dwarnings cargo build --locked --manifest-path link-check/Cargo.toml --target-dir "$target"
link_check="$target/debug/evident-kernels-link-check"
"$link_check" out/link out/link/*.wesl
python3 "$tc" lock "$rec" link-check. link-check/Cargo.lock wesl
[ "$(ls out/link/*.wgsl | wc -l)" -eq "$(echo "$modules" | wc -l)" ] \
  || { echo "expected one linked WGSL file per module" >&2; exit 1; }
bash "$checker" wgsl out/link/*.wgsl
# Teeth: an import of a name the module does not declare fails to link, and a wrong
# expected count is reported.
mkdir -p out/link-teeth
sed 's/::xorshift32_step;/::xorshift32_nope;/' out/link/random_xorshift32.wesl > out/link-teeth/missing.wesl
sed 's/lean-link-keeps: 1/lean-link-keeps: 2/' out/link/random_xorshift32.wesl > out/link-teeth/count.wesl
for t in missing count; do
  set +e
  "$link_check" out/link-teeth "out/link-teeth/$t.wesl" > "out/link-teeth/$t.log" 2>&1
  rc=$?
  set -e
  [ "$rc" -eq 1 ] || { cat "out/link-teeth/$t.log" >&2; echo "link-check accepted the $t entry (exit code $rc)" >&2; exit 1; }
  echo "link-check rejects the $t entry: exit code 1"
done

step "cargo build and test of the crate (all features)"
RUSTFLAGS=-Dwarnings cargo build --locked --manifest-path "$crate/Cargo.toml" --target-dir "$target" --all-features
RUSTFLAGS=-Dwarnings cargo test --locked --manifest-path "$crate/Cargo.toml" --target-dir "$target" --all-features

step "cargo hack test --each-feature and --all-features"
RUSTFLAGS=-Dwarnings cargo hack test --locked --manifest-path "$crate/Cargo.toml" --target-dir "$target" --each-feature
RUSTFLAGS=-Dwarnings cargo hack test --locked --manifest-path "$crate/Cargo.toml" --target-dir "$target" --all-features

step "teeth: the crate's generated tests fail on a changed Rust constant and on a bad link entry"
# A copy of the regenerated crate (out/crate) with two changes: the first shift amount of
# xorshift32_step (13) set to 12, and the link entry of crc16_ccitt_false importing a name
# the module does not declare. Exactly the two generated tests that cover them must fail.
# (The opt-in GPU test is checked the same way, with a changed WESL constant, by
# experiments/gpu-conformance/run.sh, which needs a Vulkan driver.)
rm -rf out/teeth
cp -r out/crate out/teeth
sed -i '0,/x \^= x << 13u32;/s//x ^= x << 12u32;/' out/teeth/src/random/xorshift32.rs
grep -q 'x ^= x << 12u32;' out/teeth/src/random/xorshift32.rs || { echo "could not change the Rust constant" >&2; exit 1; }
sed -i 's/::crc16_ccitt_false_magic_id;/::crc16_ccitt_false_nope;/' out/teeth/src/checksum/crc16_ccitt_false/link_entry.wesl
grep -q '::crc16_ccitt_false_nope;' out/teeth/src/checksum/crc16_ccitt_false/link_entry.wesl \
  || { echo "could not change the link entry" >&2; exit 1; }
set +e
RUSTFLAGS=-Dwarnings cargo test --locked --manifest-path out/teeth/Cargo.toml --target-dir "$target" \
  --features random,checksum --no-fail-fast > out/teeth.log 2>&1
rc=$?
set -e
failed=$(grep -E '^test .* \.\.\. FAILED$' out/teeth.log | sed -E 's/^test (.*) \.\.\. FAILED$/\1/' | sort)
expected_failed="checksum_crc16_ccitt_false_tests::wesl_module_links_and_validates
random_xorshift32_tests::rust_matches_lean_vectors"
if [ "$rc" -eq 0 ] || [ "$failed" != "$expected_failed" ]; then
  cat out/teeth.log >&2
  echo "expected exactly these tests to fail (exit code $rc):" >&2
  echo "$expected_failed" >&2
  exit 1
fi
echo "failed as expected:" $failed

step "mutation testing: every Rust mutant of the kernels must fail the crate's tests or be a listed equivalent"
# The WESL mutants are run by experiments/gpu-conformance/run.sh, which needs a Vulkan driver.
python3 mutants.py rust --crate "$crate" --work out/mutants-rust --target-dir "$target" | tee out/mutants-rust.txt
python3 "$tc" grab-all "$rec" mutants-rust. out/mutants-rust.txt \
  '^  (?P<key>(?!total )[a-z0-9_]+) (?P<mutants>[0-9]+) (?P<detected>[0-9]+) (?P<equivalent>[0-9]+)$'

step "vectors and oracle of the per-model experiments, against the crate"
# The crate as an rlib (release, all features), and one shim crate per crate name that the
# test programs of the experiments link against, re-exporting the module of
# evident-kernels, so that those programs compile unchanged.
RUSTFLAGS=-Dwarnings cargo build --locked --release --manifest-path "$crate/Cargo.toml" --target-dir "$target" \
  --all-features --message-format=json > out/cargo-release.json
rlib=$(python3 -c '
import json, sys
for line in open(sys.argv[1]):
    m = json.loads(line)
    if m.get("reason") == "compiler-artifact" and m["target"]["name"] == "evident_kernels" \
            and "lib" in m["target"]["kind"]:
        print([f for f in m["filenames"] if f.endswith(".rlib")][0])
' out/cargo-release.json)
[ -f "$rlib" ] || { echo "no rlib of evident_kernels in the cargo output" >&2; exit 1; }
deps="$target/release/deps"
t=out/tests
rm -rf "$t"
mkdir -p "$t"
shim() { # CRATE-NAME MODULE-PATH
  echo "pub use evident_kernels::$2::*;" > "$t/$1.rs"
  rustc --edition=2021 -Dwarnings -O --crate-type rlib --crate-name "$1" "$t/$1.rs" \
    --extern evident_kernels="$rlib" -L dependency="$deps" -o "$t/lib$1.rlib"
}
shim xorshift32_api random::xorshift32
shim xorshift32_host random::xorshift32::host
shim chip_word random::chip_word
shim xoshiro128_output random::xoshiro128_output
shim xoshiro128_state random::xoshiro128_state
shim bounded_u32 random::bounded_u32
shim tile_pattern image::tile_pattern
shim tile_pattern_masked image::tile_pattern
shim tile_pattern_pixel image::tile_pattern
shim crc16 checksum::crc16_ccitt_false
link=(-L dependency="$deps" -L dependency="$t")
# Programs that include out/<file>.rs by #[path]: copied next to an out/ directory whose
# module re-exports the crate's module.
redirect() { # PROGRAM PATH-FILE
  mkdir -p "$t/redirect/out"
  cp "../integer-prng/$1" "$t/redirect/$1"
  echo "pub use evident_kernels::random::xorshift32::*;" > "$t/redirect/out/$2"
}
prng=../integer-prng

current="xorshift32 reference sequences"
redirect sequence_cpu.rs xorshift32.rs
rustc --edition=2021 -O "$t/redirect/sequence_cpu.rs" --extern evident_kernels="$rlib" "${link[@]}" -o "$t/sequence_cpu"
for s in 1 42 3735928559; do
  (cd "$prng" && lake exe generate reference "$s" 1024) > "$t/ref_$s.txt"
  "$t/sequence_cpu" "$s" 1024 > "$t/cpu_$s.txt"
  [ "$(wc -l < "$t/ref_$s.txt")" -eq 1024 ] || { echo "reference for seed $s is not 1024 lines" >&2; exit 1; }
  cmp "$t/cpu_$s.txt" "$t/ref_$s.txt"
  echo "seed $s: 1024 outputs of evident_kernels::random::xorshift32 match the Lean reference"
done

current="xorshift32 oracle"
(cd "$prng" && lake exe generate oracle) > "$t/oracle.txt"
rustc --edition=2021 -O "$prng/oracle_cpu.rs" --extern xorshift32_api="$t/libxorshift32_api.rlib" "${link[@]}" -o "$t/oracle_cpu"
"$t/oracle_cpu" "$t/oracle.txt" | tee "$t/oracle_cpu.log"
expected=$(sha256sum "$t/oracle.txt" | cut -d' ' -f1)
grep -qx "oracle sha256: $expected" "$t/oracle_cpu.log" \
  || { echo "oracle_cpu SHA-256 differs from sha256sum ($expected)" >&2; exit 1; }

current="xorshift32 host helper"
rustc --edition=2021 -Dwarnings "$prng/host_cpu.rs" --extern xorshift32_host="$t/libxorshift32_host.rlib" "${link[@]}" -o "$t/host_cpu"
"$t/host_cpu"
set +e
rustc --edition=2021 "$prng/host_reject_u32.rs" --extern xorshift32_host="$t/libxorshift32_host.rlib" "${link[@]}" \
  -o "$t/host_reject_u32" > "$t/host_reject_u32.log" 2>&1
rc=$?
set -e
if [ "$rc" -eq 0 ] || ! grep -q 'E0308' "$t/host_reject_u32.log"; then
  cat "$t/host_reject_u32.log" >&2
  echo "gpu_seed_buffer(&[u32]) was not rejected with a type mismatch (E0308)" >&2
  exit 1
fi
echo "gpu_seed_buffer(&[u32]) rejected by rustc: E0308"

current="chip-word vectors"
(cd ../chip-word && lake exe generate vectors) > "$t/chip_vectors.txt"
rustc --edition=2021 -Dwarnings -O ../chip-word/vectors_cpu.rs --extern chip_word="$t/libchip_word.rlib" "${link[@]}" -o "$t/chip_vectors_cpu"
"$t/chip_vectors_cpu" "$t/chip_vectors.txt"

current="xoshiro128 output vectors"
(cd ../xoshiro128-output && lake exe generate vectors) > "$t/xoshiro_vectors.txt"
rustc --edition=2021 -Dwarnings -O ../xoshiro128-output/vectors_cpu.rs --extern xoshiro128_output="$t/libxoshiro128_output.rlib" \
  "${link[@]}" -o "$t/xoshiro_vectors_cpu"
"$t/xoshiro_vectors_cpu" "$t/xoshiro_vectors.txt"

current="xoshiro128 state update vectors"
(cd ../xoshiro128-state && lake exe generate vectors) > "$t/xoshiro_state_vectors.txt"
rustc --edition=2021 -Dwarnings -O ../xoshiro128-state/vectors_cpu.rs --extern xoshiro128_state="$t/libxoshiro128_state.rlib" \
  "${link[@]}" -o "$t/xoshiro_state_vectors_cpu"
"$t/xoshiro_state_vectors_cpu" "$t/xoshiro_state_vectors.txt"

current="bounded u32 vectors"
(cd ../bounded-u32 && lake exe generate vectors) > "$t/bounded_vectors.txt"
rustc --edition=2021 -Dwarnings -O ../bounded-u32/vectors_cpu.rs --extern bounded_u32="$t/libbounded_u32.rlib" \
  "${link[@]}" -o "$t/bounded_vectors_cpu"
"$t/bounded_vectors_cpu" "$t/bounded_vectors.txt"

current="tile pattern vectors"
(cd ../tile-pattern && lake exe generate vectors) > "$t/tile_vectors.txt"
(cd ../tile-pattern && lake exe generate vectors-masked) > "$t/tile_vectors_masked.txt"
(cd ../tile-pattern && lake exe generate vectors-pixel) > "$t/tile_vectors_pixel.txt"
rustc --edition=2021 -Dwarnings -O ../tile-pattern/vectors_cpu.rs --extern tile_pattern="$t/libtile_pattern.rlib" \
  --extern tile_pattern_masked="$t/libtile_pattern_masked.rlib" \
  --extern tile_pattern_pixel="$t/libtile_pattern_pixel.rlib" "${link[@]}" -o "$t/tile_vectors_cpu"
"$t/tile_vectors_cpu" "$t/tile_vectors.txt" "$t/tile_vectors_masked.txt" "$t/tile_vectors_pixel.txt"

current="CRC-16 vectors"
(cd ../crc16 && lake exe generate vectors) > "$t/crc_vectors.txt"
rustc --edition=2021 -Dwarnings -O ../crc16/vectors_cpu.rs --extern crc16="$t/libcrc16.rlib" "${link[@]}" -o "$t/crc_vectors_cpu"
"$t/crc_vectors_cpu" "$t/crc_vectors.txt"

if [ "$exhaustive" -eq 1 ]; then
  step "exhaustive: the crate's xorshift32 safe API on every nonzero input"
  redirect api_cpu.rs xorshift32_api.rs
  rustc --edition=2021 -O "$t/redirect/api_cpu.rs" --extern evident_kernels="$rlib" "${link[@]}" -o "$t/api_cpu"
  "$t/api_cpu"

  step "exhaustive: full period of the crate's xorshift32 from seed 1"
  redirect period_cpu.rs xorshift32.rs
  rustc --edition=2021 -O "$t/redirect/period_cpu.rs" --extern evident_kernels="$rlib" "${link[@]}" -o "$t/period_cpu"
  "$t/period_cpu"
fi

step "tested claims: the committed manifests state what the checks above and the record of gpu-conformance/run.sh observed"
python3 "$tc" verify "$rec" tested-claims.txt "$crate"/manifests/*/*.json
# Teeth: a manifest with a wrong count of detected Rust mutants must fail.
read -r m n < <(python3 -c 'import json, sys; r = json.load(open(sys.argv[1])); k = "mutants-rust.xorshift32_chip_word."
print(r[k + "mutants"], r[k + "detected"])' "$rec")
python3 "$tc" teeth "$rec" tested-claims.txt "$crate/manifests/random/chip_word.json" rust_tests_detect_mutants \
  "xorshift32_chip_word: $m mutants, $n detected" "xorshift32_chip_word: $m mutants, $((n - 1)) detected"

current=""
if [ "$exhaustive" -eq 1 ]; then
  echo "All evident-kernels checks passed, including the exhaustive ones."
else
  echo "All default evident-kernels checks passed (exhaustive checks skipped; run with --exhaustive)."
fi
