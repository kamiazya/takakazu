#!/usr/bin/env bash
# Run the checks of the downstream generation suite: the reference model xorshift32, the
# fixtures of Constructs (array_state, guarded_div), their generator, and the reference crate
# expected/, which holds the generated Rust and WESL and their generated tests.
# Exit code 0 means every check passed. On the first failure, print which check failed and
# exit with a nonzero code.
#
# Steps:
#  1. lake build of evident-std alone and of the shared evidentc library alone, then of this
#     package (the model, its contract, the lowerings with their proofs, the fixtures with
#     their proofs, the WESL package with its layout theorem, the generator, the negation cases
#     of step 6); every Lean process of
#     the evidentc build, of the negation cases and of the axioms under a bound of 3 GiB of
#     resident memory (scripts/lean-mem.py); no native_decide in the Lean files; the axioms of
#     the main theorems;
#  2. drift: generate.sh writes the generated files into a temporary directory; with the
#     hand-kept Cargo.toml and Cargo.lock of expected/ they must equal expected/, the manifest
#     with its layer fingerprints and cost included, and Cargo.lock must be up to date with
#     Cargo.toml (every cargo command runs with --locked);
#  3. fingerprints: the SHA-256 of the canonical text of each layer (`generate layer NAME`),
#     computed by sha256sum, equals the fingerprint that Lean prints and the one in
#     expected/manifest.json;
#  4. naga validates the WESL modules with `public` removed (plain WGSL), and rejects the one
#     of xorshift32 with a shift amount of 32; the WGSL of the fixtures has the four constructs
#     they are for (an array<u32, N> result, a whole-array store through a
#     ptr<function, array<u32, 4>> parameter, / and % by select(d, 1u, d == 0u), nine
#     parameters), and naga rejects it with a wrong array result type, a store of a u32 through
#     the pointer, the guard replaced by 0u, and a u32 condition of select;
#  5. printers: printer-check parses the Rust step (syn) and the WESL step (naga) of expected/
#     and the text the printers print for the ASTs, and requires each function to equal the
#     AST it was printed from (canonical form of Reference.Canonical); the text as four broken
#     printers would print it (<< and >> swapped, ^ printed as |, in Rust and in WGSL) must
#     fail;
#  6. negation: the Rust and WGSL that the shared printers print for the negation cases
#     (F32NegPrint.lean, NEG_FUNCTIONS functions in each language), parsed back with syn and
#     with naga (validated), have the trees they were printed from (neg-print-check); naga-cli
#     validates the WGSL and rustc -D warnings compiles the Rust. Teeth: the Rust with the
#     parentheses of a negated receiver dropped must fail the comparison on exactly
#     NEG_RECEIVER functions, with `-(n as f32)` written `-n as f32` on exactly NEG_CONVERSION,
#     and parse in both; `-(-x)` written `--x` must not parse as WGSL and must not compile as
#     Rust under -D warnings (the lint double_negations);
#  7. link: link-check links the link entry of the model and of each fixture with the wesl
#     compiler against the WESL package of expected/, requires as many package functions as the
#     Lean linking model keeps, and naga validates the linked WGSL; an entry that imports and
#     calls an undeclared name must fail with wesl's message that the module has no such
#     declaration, and one with a wrong expected count must fail (for each entry); an entry
#     that calls guarded_div_rem with eight arguments must be rejected;
#  8. cargo test of expected/, then cargo hack test --each-feature and --all-features (the
#     opt-in GPU test runs where a Vulkan adapter is found, and otherwise prints that it was
#     skipped); the check of the GPU test lines must reject copies of the two logs without the
#     line of one function, with it cut by a `test ... ok` line, or after a `test ... `;
#  9. teeth: in a copy of expected/ with the first shift amount of the Rust step changed, exactly
#     the vector test fails; the same with a constant of each fixture changed and the vector
#     test of that fixture; in a copy whose link entry imports and calls an undeclared name,
#     exactly the link test fails, with the same message;
# 10. mutation testing (mutants.py): every mutant of the generated Rust step and of the Rust
#     functions of the fixtures fails the vector test of its model and no other test; the
#     numbers of mutants and of detected mutants of each function must equal MUTANTS_* below;
# 11. --exhaustive only: in release mode, every nonzero u32 stays nonzero under the Rust step
#     and xorshift32_next agrees with it, and the period from seed 1 is 2^32 - 1;
# 12. tested claims: the steps above record what they observe (rustc, naga-cli and host, the
#     crate versions of the Cargo.lock files, the vector counts, the mutant counts, the GPU
#     count when an adapter is found, the exhaustive counts, and the negation counts of
#     step 6) in out/tested-claims.json; scripts/tested-claims.py verify requires
#     expected/manifest.json to state them (rules in tested-claims.txt; the negation counts
#     are stated in README.md, not in the manifest, and step 6 requires them to equal the
#     NEG_* numbers below), and fails on the manifest with a wrong count of detected mutants,
#     of xorshift32_step and of a fixture.
#
# Requires lake, cargo and rustc 1.97.1 or later (the MSRV of wesl 0.6.0; with rustup, for
# example RUSTUP_TOOLCHAIN=1.97.1), cargo-hack, naga-cli 30.0.2, python3, sha256sum, and
# network access to crates.io (or a filled cargo cache) for the crates of the Cargo.lock files.
# Cargo builds go to $CARGO_TARGET_DIR if it is set, else to out/cargo-target.
#
# Usage: bash tests/generation/check.sh [--exhaustive]
set -euo pipefail

# The number of Rust mutants of each function that mutants.py makes; all must be detected.
MUTANTS=15
MUTANTS_ARRAY_STATE_NEXT=16
MUTANTS_ARRAY_STATE_ADVANCE=22
MUTANTS_GUARDED_DIV_REM=23
# The Cargo features of the Rust modules (not gpu-test).
features=xorshift32,array_state,guarded_div
# Step 6: the number of negation cases (functions in each language), and of Rust functions
# that the receiver and the conversion teeth change; README.md states these numbers.
NEG_FUNCTIONS=61
NEG_RECEIVER=6
NEG_CONVERSION=1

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

for tool in lake cargo cargo-hack rustc naga python3 sha256sum diff cmp sed awk; do
  command -v "$tool" >/dev/null || { echo "FAIL: required tool not found: $tool" >&2; exit 127; }
done
rust_version=$(rustc --version | cut -d' ' -f2)
if [ "$(printf '%s\n1.97.1\n' "$rust_version" | sort -V | head -n1)" != "1.97.1" ]; then
  echo "FAIL: rustc $rust_version is older than 1.97.1, the MSRV of wesl 0.6.0" >&2
  exit 127
fi
rustc --version
cargo hack --version
echo "naga $(naga --version)"

mkdir -p out
# What the checks observe, for the tested claims of expected/manifest.json
# (scripts/tested-claims.py; rules in tested-claims.txt, verified in step 12). The claims name
# CI's rustc, naga-cli and host; a run with others fails there and says how to run with CI's.
tc=../../scripts/tested-claims.py
rec=out/tested-claims.json
rm -f "$rec"
python3 -I "$tc" set "$rec" rustc "$rust_version"
python3 -I "$tc" set "$rec" naga-cli "$(naga --version)"
python3 -I "$tc" set "$rec" host "$(uname -m) $(uname -s)"
target="${CARGO_TARGET_DIR:-$PWD/out/cargo-target}"
# Every cargo command denies warnings with the same flags, so that they share their builds.
export RUSTFLAGS=-Dwarnings
crate=expected
lt=(--locked --target-dir "$target")

# The memory bound of a Lean process: resident memory, in KiB (scripts/lean-mem.py, which stops
# the command as soon as one of its processes is over it). The bound of virtual memory only
# stops a runaway allocation between two readings of the resident memory. Lean elaborates the
# theorems of a module in parallel threads; each thread's malloc arena reserves address space,
# which counts against that bound, and two arenas keep the reservation small.
export MALLOC_ARENA_MAX=2
rss_kib=3145728
vm_kib=67108864
lean_mem=(python3 -I "$PWD/../../scripts/lean-mem.py" "$rss_kib" --vm-kib "$vm_kib" --)
gib=$((rss_kib / 1048576))

step "1. lake build of evident-std alone (std/, Lean core only)"
(cd ../../std && lake build)

step "1. lake build of the shared evidentc library alone (repository root), every process under $gib GiB"
(cd ../.. && "${lean_mem[@]}" lake build)

step "1. lake build of the negation cases (F32NegPrint), every process under $gib GiB"
"${lean_mem[@]}" lake build F32NegPrint neg-print-cases

step "1. lake build (the reference model, its proofs, the WESL package and the generator)"
lake build

step "1. no native_decide in the Lean files (the kernel must decide concrete statements)"
if grep -rn "native_decide" --include='*.lean' --exclude-dir=.lake --exclude-dir=out .; then
  echo "native_decide is not allowed" >&2
  exit 1
fi

step "1. axioms of the main theorems, every process under $gib GiB"
axioms=$("${lean_mem[@]}" lake env lean Axioms.lean)
echo "$axioms"
# Only the bv_decide proof (step_injective) may trust the compiler (Lean.ofReduceBool); in
# particular step_ne_zero and stepContract_sound, on which the generated unsafe code
# (NonZeroU32::new_unchecked) rests, the lowering theorems and F32NegPrint.fixed_checked must
# not; nor may the theorems of the fixtures (Constructs). --count is the number of
# `#print axioms` lines of Axioms.lean.
python3 -I ../../scripts/check-axioms.py check --count 29 --native Reference.step_injective <<<"$axioms"

step "2. drift: the regenerated output equals expected/"
rm -rf out/regen
bash generate.sh out/regen
# Cargo.toml is written by hand and Cargo.lock is kept by cargo; the generator writes neither,
# so they are copied, and --locked fails if Cargo.lock does not match Cargo.toml.
cp "$crate/Cargo.toml" "$crate/Cargo.lock" out/regen/
cargo metadata --locked --format-version 1 --manifest-path out/regen/Cargo.toml > /dev/null
for c in printer-check link-check; do
  cargo metadata --locked --format-version 1 --manifest-path "$c/Cargo.toml" > /dev/null
done
if ! diff -r --exclude=target out/regen "$crate"; then
  echo "tests/generation/expected is out of date with the generator (diff above: regenerated, then committed)." >&2
  echo "Run: bash tests/generation/generate.sh tests/generation/expected, and commit the result." >&2
  exit 1
fi
echo "expected/ matches the generator output ($(find out/regen -type f | wc -l) files)"
# The crate versions that cargo builds: every cargo command below runs with --locked.
python3 -I "$tc" lock "$rec" expected. "$crate/Cargo.lock" wesl wesl-core naga wgpu pollster
python3 -I "$tc" lock "$rec" printer-check. printer-check/Cargo.lock syn@2 naga
python3 -I "$tc" lock "$rec" link-check. link-check/Cargo.lock wesl
# The inputs of the vector test, from the header of vectors.txt, which must hold as many rows.
v="$crate/src/random/xorshift32/vectors.txt"
python3 -I "$tc" grab "$rec" vectors.boundary "$v" '^# boundary ([0-9]+)$'
python3 -I "$tc" grab "$rec" vectors.random "$v" '^# random ([0-9]+)$'
python3 -I "$tc" grab "$rec" vectors.seed "$v" '^# seed ([0-9]+)$'
rows=$(grep -vc '^#' "$v")
header() { sed -n "s/^# $1 \([0-9][0-9]*\)\$/\1/p" "$v"; }
[ "$rows" -eq $(( $(header boundary) + $(header random) )) ] \
  || { echo "$v: $rows rows, not the boundary and random counts of its header" >&2; exit 1; }
# The same for the vectors of each fixture.
for f in array_state guarded_div; do
  v="$crate/src/fixture/$f/vectors.txt"
  python3 -I "$tc" grab "$rec" "vectors.$f.boundary" "$v" '^# boundary ([0-9]+)$'
  python3 -I "$tc" grab "$rec" "vectors.$f.random" "$v" '^# random ([0-9]+)$'
  python3 -I "$tc" grab "$rec" "vectors.$f.seed" "$v" '^# seed ([0-9]+)$'
  rows=$(grep -vc '^#' "$v")
  [ "$rows" -eq $(( $(header boundary) + $(header random) )) ] \
    || { echo "$v: $rows rows, not the boundary and random counts of its header" >&2; exit 1; }
done

step "3. fingerprints: each layer's SHA-256, recomputed with sha256sum, equals Lean's and the manifest's"
lake exe generate fingerprints > out/fingerprints.txt
layers=0
while read -r name hash; do
  layers=$((layers + 1))
  ext=$(lake exe generate layer "$name" | sha256sum | cut -d' ' -f1)
  [ "$ext" = "$hash" ] || { echo "layer $name: Lean SHA-256 $hash, sha256sum $ext" >&2; exit 1; }
  manifest=$(python3 -I -c 'import json, sys; print(json.load(open(sys.argv[1]))["layers"][sys.argv[2]]["sha256"])' \
    "$crate/manifest.json" "$name")
  [ "$manifest" = "$ext" ] || { echo "layer $name: manifest $manifest, sha256sum $ext" >&2; exit 1; }
  echo "layer $name: $ext"
done < out/fingerprints.txt
[ "$layers" -eq 5 ] || { echo "expected 5 layers, got $layers" >&2; exit 1; }
python3 -I -c 'import json, sys; l = json.load(open(sys.argv[1]))["layers"]; sys.exit(sorted(l) != ["contract", "fixture.array_state", "fixture.guarded_div", "mapping", "model"])' \
  "$crate/manifest.json" || { echo "the manifest does not have exactly the layers model, contract, mapping, fixture.array_state and fixture.guarded_div" >&2; exit 1; }

step "4. naga validates the WESL module as WGSL once \`public\` is removed"
rm -rf out/plain
mkdir -p out/plain
sed 's/^public fn /fn /' "$crate/src/shaders/random/xorshift32.wesl" > out/plain/xorshift32.wgsl
naga --input-kind wgsl out/plain/xorshift32.wgsl
echo "out/plain/xorshift32.wgsl: naga ok"
# Teeth: with its first shift amount 32u, naga must reject it.
sed '0,/<< 13u/s//<< 32u/' out/plain/xorshift32.wgsl > out/plain/shift32.wgsl
cmp -s out/plain/xorshift32.wgsl out/plain/shift32.wgsl && { echo "could not change the shift amount" >&2; exit 1; }
if NO_COLOR=1 naga --input-kind wgsl out/plain/shift32.wgsl > out/plain/shift32.log 2>&1 \
  || ! grep -q 'Shift amount exceeds the bit width' out/plain/shift32.log; then
  cat out/plain/shift32.log >&2
  echo "naga did not reject a u32 shift by 32u (Shift amount exceeds the bit width)" >&2
  exit 1
fi
echo "with << 32u: rejected by naga (Shift amount exceeds the bit width)"

step "4. fixtures: naga validates their WESL modules as WGSL, which have the four constructs"
for f in array_state guarded_div; do
  sed 's/^public fn /fn /' "$crate/src/shaders/fixture/$f.wesl" > "out/plain/$f.wgsl"
  naga --input-kind wgsl "out/plain/$f.wgsl"
  echo "out/plain/$f.wgsl: naga ok"
  # The code of the module, without its comment lines, which name the constructs too.
  grep -v '^ *//' "out/plain/$f.wgsl" > "out/plain/$f.code"
done
# The constructs that the fixtures are for, in the emitted WGSL (fixed strings, one per line).
construct() { # FIXTURE WHAT TEXT
  grep -Fq -- "$3" "out/plain/$1.code" \
    || { echo "out/plain/$1.wgsl: no $2: $3" >&2; exit 1; }
  echo "$1: $2: $1.wgsl:$(grep -Fn -- "$3" "out/plain/$1.wgsl" | grep -v '^[0-9]*: *//' | head -n1)"
}
constructs=(
  array_state "array result" 'fn array_state_next(s0: u32, s1: u32, s2: u32, s3: u32) -> array<u32, 4> {'
  array_state "array returned" 'return array<u32, 4>(a0, a1, a2, a3);'
  array_state "pointer parameter" 'fn array_state_advance(state: ptr<function, array<u32, 4>>) {'
  array_state "whole-array store" '*state = array<u32, 4>(a0, a1, a2, a3);'
  guarded_div "nine parameters and an array result" 'fn guarded_div_rem(a0: u32, a1: u32, a2: u32, a3: u32, a4: u32, a5: u32, a6: u32, a7: u32, d: u32) -> array<u32, 2> {'
  guarded_div "guarded / and %" 'return array<u32, 2>(t / select(d, 1u, d == 0u), t % select(d, 1u, d == 0u));'
)
for ((i = 0; i < ${#constructs[@]}; i += 3)); do
  f=${constructs[i]} what=${constructs[i+1]} text=${constructs[i+2]}
  construct "$f" "$what" "$text"
  # Teeth: the same module with that line changed (a different return type, parameter or
  # expression) must lack the construct.
  grep -vF -- "$text" "out/plain/$f.code" > "out/plain/$f-without.code"
  grep -F -- "$text" "out/plain/$f.code" | sed 's/array<u32, \([24]\)>/array<i32, \1>/g; s/select(d, 1u, d == 0u)/d/g; s/d: u32)/d: i32)/' \
    >> "out/plain/$f-without.code"
  if ( construct "$f-without" "$what" "$text" ) > /dev/null 2>&1; then
    echo "teeth: the check of the $what of $f passed on a module without it" >&2; exit 1
  fi
  echo "teeth: $f without the $what: rejected"
done
# No store through the pointer but the whole-array one, and nine parameters exactly.
[ "$(grep -c '^ *\*state' out/plain/array_state.code)" -eq 1 ] \
  || { echo "out/plain/array_state.wgsl: not exactly one store through the pointer" >&2; exit 1; }
[ "$(sed -n 's/^fn guarded_div_rem(\(.*\)) -> .*/\1/p' out/plain/guarded_div.code | tr ',' '\n' | grep -c ': u32$')" -eq 9 ] \
  || { echo "out/plain/guarded_div.wgsl: guarded_div_rem does not have nine u32 parameters" >&2; exit 1; }
# Teeth: naga must reject each module changed on one code line (four spaces of indent or a
# function header), with the message of the construct.
naga_rejects() { # FIXTURE NAME SED-SCRIPT MESSAGE
  local d="out/plain/$1-$2.wgsl" log="out/plain/$1-$2.log"
  sed "$3" "out/plain/$1.wgsl" > "$d"
  [ "$(diff "out/plain/$1.wgsl" "$d" | grep -c '^>')" -eq 1 ] || { echo "naga teeth $1 $2: not one line changed" >&2; exit 1; }
  if NO_COLOR=1 naga --input-kind wgsl "$d" > "$log" 2>&1 || ! grep -qF -- "$4" "$log"; then
    cat "$log" >&2
    echo "naga did not reject $d with: $4" >&2
    exit 1
  fi
  echo "naga teeth $1 $2: rejected ($4)"
}
naga_rejects array_state result-type 's/^\(fn array_state_next(.*\) -> array<u32, 4> {$/\1 -> array<u32, 3> {/' \
  'does not match the declared return type'
naga_rejects array_state store-u32 's/^    \*state = array<u32, 4>(a0, a1, a2, a3);$/    *state = a0;/' \
  "doesn't match the type stored in"
naga_rejects guarded_div guard-zero '/^    return /s/t \/ select(d, 1u, d == 0u)/t \/ 0u/' 'Division by zero'
naga_rejects guarded_div select-u32 '/^    return /s/t \/ select(d, 1u, d == 0u)/t \/ select(d, 1u, d)/' \
  'Expected selection condition to be a boolean value'

step "5. printers: the Rust and WESL steps parsed back (syn, naga) equal the ASTs they were printed from"
p=out/printer
rm -rf "$p"
mkdir -p "$p/printed/rust/random" "$p/printed/wgsl/random"
lake exe generate asts > "$p/asts.txt"
[ "$(wc -l < "$p/asts.txt")" -eq 2 ] || { echo "expected 2 ASTs (1 Rust, 1 WGSL)" >&2; exit 1; }
cargo build "${lt[@]}" --manifest-path printer-check/Cargo.toml
printer_check="$target/debug/generation-printer-check"
"$printer_check" "$p/asts.txt" "$crate/src" "$crate/src/shaders"
lake exe generate printed rust > "$p/printed/rust/random/xorshift32.rs"
lake exe generate printed wgsl > "$p/printed/wgsl/random/xorshift32.wesl"
"$printer_check" "$p/asts.txt" "$p/printed/rust" "$p/printed/wgsl"
# Teeth: the printed text changed on its body lines (four spaces of indent) as a broken
# printer would print it must fail on the function of that language, and only on it: as a
# MISMATCH (another tree) or as an ERROR (printer-check cannot read the text into the form:
# of the Rust compound assignments it reads only ^=, <<=, >>=, *= and /=, so `|=` is one).
printer_teeth() { # LANG CHANGE SED-SCRIPT STATUS
  local d="$p/$1-$2" ext=rs failed rc want="$4 $1 random/xorshift32 xorshift32_step"
  [ "$1" = wgsl ] && ext=wesl
  cp -r "$p/printed" "$d"
  sed -i "$3" "$d/$1/random/xorshift32.$ext"
  diff -rq "$p/printed" "$d" > /dev/null && { echo "printer teeth $1 $2: no file changed" >&2; exit 1; }
  set +e
  "$printer_check" "$p/asts.txt" "$d/rust" "$d/wgsl" > "$d.log" 2>&1
  rc=$?
  set -e
  failed=$(grep -E '^(MISMATCH|ERROR) ' "$d.log" | sort)
  if [ "$rc" -ne 1 ] || [ "$failed" != "$want" ]; then
    cat "$d.log" >&2
    echo "printer teeth $1 $2: expected exit code 1 and the one failure $want" >&2
    exit 1
  fi
  echo "printer teeth $1 $2: fails on $failed"
}
swap='/^    /{s/<</\x01/g;s/>>/<</g;s/\x01/>>/g}'
printer_teeth rust swap-shifts "$swap" MISMATCH
printer_teeth wgsl swap-shifts "$swap" MISMATCH
printer_teeth rust xor-as-or '/^    /s/\^/|/g' ERROR
printer_teeth wgsl xor-as-or '/^    /s/\^/|/g' MISMATCH

step "6. negation: the printed Rust and WGSL of the negation cases parse back to their trees"
n=out/neg
rm -rf "$n"
mkdir -p "$n/teeth"
lake exe neg-print-cases rust > "$n/cases.rs"
lake exe neg-print-cases wgsl > "$n/cases.wgsl"
lake exe neg-print-cases forms > "$n/forms.txt"
for lang in rust wgsl; do
  c=$(grep -c "^$lang"$'\t' "$n/forms.txt" || true)
  [ "$c" -eq "$NEG_FUNCTIONS" ] || { echo "expected $NEG_FUNCTIONS $lang forms, found $c" >&2; exit 1; }
done
[ "$(wc -l < "$n/forms.txt")" -eq $((2 * NEG_FUNCTIONS)) ] || { echo "unexpected lines in forms.txt" >&2; exit 1; }
# printer-check/ holds the binary neg-print-check (src/bin), built in step 5.
neg_check="$target/debug/neg-print-check"
"$neg_check" "$n/forms.txt" "$n/cases.rs" "$n/cases.wgsl" | tee "$n/check.log"
grep -qx "$((2 * NEG_FUNCTIONS)) of $((2 * NEG_FUNCTIONS)) functions parsed back to the tree they were printed from" \
  "$n/check.log" || { echo "not every function of the negation cases parsed back to its tree" >&2; exit 1; }
python3 -I "$tc" grab "$rec" neg.equal "$n/check.log" '^([0-9]+) of [0-9]+ functions parsed back'
naga "$n/cases.wgsl"
echo "$n/cases.wgsl: naga ok"
rustc --edition 2021 --crate-type lib -D warnings --out-dir "$n" "$n/cases.rs"
echo "$n/cases.rs: rustc -D warnings ok"
# Teeth. A negated receiver of .sqrt(), .trunc() or .floor() without its parentheses; a
# negated conversion without them, where it is not a receiver (`-n as f32.trunc()` would not
# parse at all). Both still parse, so the comparison of trees has to catch them.
neg_teeth() { # NAME SED-SCRIPT EXPECTED-COUNT
  local f="$n/teeth/$1.rs" log="$n/teeth/$1.log" c rc
  sed -E "$2" "$n/cases.rs" > "$f"
  cmp -s "$n/cases.rs" "$f" && { echo "negation teeth $1: no function changed" >&2; exit 1; }
  set +e
  "$neg_check" "$n/forms.txt" "$f" "$n/cases.wgsl" > "$log" 2>&1
  rc=$?
  set -e
  [ "$rc" -eq 1 ] || { cat "$log" >&2; echo "negation teeth $1: expected exit code 1, got $rc" >&2; exit 1; }
  if grep '^ERROR' "$log" >&2; then echo "negation teeth $1: the Rust did not parse" >&2; exit 1; fi
  c=$(grep -c '^MISMATCH rust ' "$log" || true)
  [ "$c" -eq "$3" ] && [ "$(grep -c '^MISMATCH ' "$log")" -eq "$3" ] \
    || { cat "$log" >&2; echo "negation teeth $1: expected $3 Rust mismatches and no other, found $c" >&2; exit 1; }
  python3 -I "$tc" set "$rec" "neg.$1" "$c"
  echo "negation teeth $1: $c Rust functions differ"
}
neg_teeth receiver 's/\((-[a-z]+)\)\.(sqrt|trunc|floor)\(/\1.\2(/g' "$NEG_RECEIVER"
neg_teeth conversion 's/-\(n as f32\)($|\))/-n as f32\1/' "$NEG_CONVERSION"
# A double negation `-(-x)` written `--x`: not WGSL (`--` is the decrement token), and in Rust
# a double negation that rustc rejects under -D warnings (the lint double_negations).
double='s/-\(-([a-z]+)\)/--\1/g'
sed -E "$double" "$n/cases.wgsl" > "$n/teeth/double.wgsl"
sed -E "$double" "$n/cases.rs" > "$n/teeth/double.rs"
cmp -s "$n/cases.wgsl" "$n/teeth/double.wgsl" && { echo "negation teeth double: no WGSL changed" >&2; exit 1; }
cmp -s "$n/cases.rs" "$n/teeth/double.rs" && { echo "negation teeth double: no Rust changed" >&2; exit 1; }
set +e
"$neg_check" "$n/forms.txt" "$n/cases.rs" "$n/teeth/double.wgsl" > "$n/teeth/double-wgsl.log" 2>&1
rc=$?
set -e
[ "$rc" -eq 1 ] && grep -q '^ERROR wgsl' "$n/teeth/double-wgsl.log" \
  || { cat "$n/teeth/double-wgsl.log" >&2; echo "negation teeth double: the WGSL with -- parsed" >&2; exit 1; }
grep '^ERROR wgsl' "$n/teeth/double-wgsl.log"
set +e
rustc --edition 2021 --crate-type lib -D warnings --out-dir "$n/teeth" "$n/teeth/double.rs" \
  > "$n/teeth/double-rustc.log" 2>&1
rc=$?
set -e
[ "$rc" -ne 0 ] && grep -q '^error: use of a double negation' "$n/teeth/double-rustc.log" \
  || { cat "$n/teeth/double-rustc.log" >&2; echo "negation teeth double: the Rust with -- compiled" >&2; exit 1; }
grep -m1 '^error: use of a double negation' "$n/teeth/double-rustc.log"

step "7. link: the link entry, linked with wesl against the WESL package, validated by naga"
rm -rf out/link
mkdir -p out/link out/link-teeth
cargo build "${lt[@]}" --manifest-path link-check/Cargo.toml
link_check="$target/debug/generation-link-check"
cp "$crate/src/random/xorshift32/link_entry.wesl" out/link/xorshift32.wesl
"$link_check" out/link out/link/xorshift32.wesl
naga --input-kind wgsl out/link/xorshift32.wgsl
echo "out/link/xorshift32.wgsl: naga ok"
# Teeth: an entry that imports and calls a name the module does not declare (xorshift32_nope)
# fails to link, with wesl's message that the module has no such declaration; an entry with a
# wrong expected count is reported. (wesl 0.6.0 does not resolve an import that the entry does
# not use: an entry with an unused import of an undeclared name links without an error, so
# the import is used here.)
undeclared='s/::xorshift32_step;/::xorshift32_nope;/;s/= xorshift32_step(/= xorshift32_nope(/'
nodecl='has no declaration `xorshift32_nope`'
sed "$undeclared" out/link/xorshift32.wesl > out/link-teeth/undeclared.wesl
sed 's/lean-link-keeps: 1/lean-link-keeps: 2/' out/link/xorshift32.wesl > out/link-teeth/count.wesl
for t in undeclared count; do
  [ "$(diff out/link/xorshift32.wesl "out/link-teeth/$t.wesl" | grep -c '^>')" -eq "$([ "$t" = count ] && echo 1 || echo 2)" ] \
    || { echo "could not make the $t entry" >&2; exit 1; }
  set +e
  "$link_check" out/link-teeth "out/link-teeth/$t.wesl" > "out/link-teeth/$t.log" 2>&1
  rc=$?
  set -e
  [ "$rc" -eq 1 ] || { cat "out/link-teeth/$t.log" >&2; echo "link-check accepted the $t entry (exit code $rc)" >&2; exit 1; }
  echo "link-check rejects the $t entry: exit code 1"
done
grep -q "$nodecl" out/link-teeth/undeclared.log \
  || { cat out/link-teeth/undeclared.log >&2; echo "the undeclared entry failed, but not with: $nodecl" >&2; exit 1; }
echo "the undeclared entry fails with: $nodecl"

step "7. link: the link entries of the fixtures, linked with wesl against the WESL package, validated by naga"
link_rejects() { # DIR ENTRY MESSAGE: link-check must exit with 1, and print MESSAGE if not empty
  local rc
  set +e
  "$link_check" "$1" "$2" > "${2%.wesl}.log" 2>&1
  rc=$?
  set -e
  [ "$rc" -eq 1 ] || { cat "${2%.wesl}.log" >&2; echo "link-check accepted $2 (exit code $rc)" >&2; exit 1; }
  if [ -n "$3" ] && ! grep -qF -- "$3" "${2%.wesl}.log"; then
    cat "${2%.wesl}.log" >&2
    echo "link-check rejected $2, but not with: $3" >&2
    exit 1
  fi
  echo "link-check rejects $2: exit code 1${3:+, with: $3}"
}
for f in array_state guarded_div; do
  cp "$crate/src/fixture/$f/link_entry.wesl" "out/link/$f.wesl"
  "$link_check" out/link "out/link/$f.wesl"
  naga --input-kind wgsl "out/link/$f.wgsl"
  echo "out/link/$f.wgsl: naga ok"
  # Teeth: the entry with one more expected function.
  keeps=$(sed -n 's/^\/\/ lean-link-keeps: \([0-9]*\)$/\1/p' "out/link/$f.wesl")
  sed "s/^\/\/ lean-link-keeps: $keeps\$/\/\/ lean-link-keeps: $((keeps + 1))/" "out/link/$f.wesl" > "out/link-teeth/$f-count.wesl"
  [ "$(diff "out/link/$f.wesl" "out/link-teeth/$f-count.wesl" | grep -c '^>')" -eq 1 ] \
    || { echo "could not make the $f count entry" >&2; exit 1; }
  link_rejects out/link-teeth "out/link-teeth/$f-count.wesl" ""
done
# Teeth: guarded_div_rem called with eight of its nine arguments.
sed 's/, io\[8\]);$/);/' out/link/guarded_div.wesl > out/link-teeth/guarded_div-arity.wesl
[ "$(diff out/link/guarded_div.wesl out/link-teeth/guarded_div-arity.wesl | grep -c '^>')" -eq 1 ] \
  || { echo "could not make the guarded_div arity entry" >&2; exit 1; }
link_rejects out/link-teeth out/link-teeth/guarded_div-arity.wesl 'incorrect number of arguments'

# The copies of expected/ in steps 9 and 10 build a package of the same name and version into
# the same target directory, with the same artifact names; cargo decides by modification times
# whether an artifact is up to date, so a copy with older files could reuse the artifact of
# another copy. Every build of the crate or of a copy therefore starts from `cargo clean -p`.
clean_crate() { # MANIFEST
  cargo clean --locked --target-dir "$target" --manifest-path "$1" -p generation-reference --quiet
}

step "8. cargo test of expected/, then cargo hack test --each-feature and --all-features"
clean_crate "$crate/Cargo.toml"
cargo test "${lt[@]}" --manifest-path "$crate/Cargo.toml" -- --show-output 2>&1 | tee out/cargo-test.log
cargo hack test "${lt[@]}" --manifest-path "$crate/Cargo.toml" --each-feature -- --show-output 2>&1 | tee out/cargo-hack-each.log
cargo hack test "${lt[@]}" --manifest-path "$crate/Cargo.toml" --all-features -- --show-output 2>&1 | tee out/cargo-hack-all.log
# What the opt-in GPU test did: matched on an adapter, or skipped without one.
# The line goes through the harness's capture and --show-output prints it after the tests, whole.
# Each run with the feature gpu-test must print one of the two for the model and for each
# function of the fixtures; nothing else is required.
gpu_lines() { # LOG: the line of the GPU test of each function, from the start of a line
  local fn
  for fn in random::xorshift32::xorshift32_step fixture::array_state::array_state_next \
    fixture::array_state::array_state_advance fixture::guarded_div::guarded_div_rem; do
    grep -Eq "^generation-reference gpu-test: (SKIPPED, .*: the WESL function $fn was not run|$fn matched [0-9]+ vectors)" "$1" \
      || { echo "$1: no line of the GPU test of $fn" >&2; return 1; }
  done
}
for log in out/cargo-hack-each.log out/cargo-hack-all.log; do
  gpu_lines "$log" || exit 1
done
grep -h '^generation-reference gpu-test: ' out/cargo-hack-all.log
# Teeth, on copies of the two logs: without the line of one function, with the line cut inside
# the function's name by a `test ... ok` line of the harness, or with the line after a
# `test ... ` that the harness had not ended, the check must name that function. The list is
# written out again rather than shared with gpu_lines, so that dropping a function from the
# check fails here.
rm -rf out/gpu-teeth
mkdir -p out/gpu-teeth
for log in out/cargo-hack-each.log out/cargo-hack-all.log; do
  for fn in random::xorshift32::xorshift32_step fixture::array_state::array_state_next \
    fixture::array_state::array_state_advance fixture::guarded_div::guarded_div_rem; do
    for shape in missing split prefixed; do
      d="out/gpu-teeth/$(basename "$log" .log)-${fn##*::}-$shape"
      awk -v fn="$fn" -v shape="$shape" '
        index($0, "generation-reference gpu-test: ") == 1 && (i = index($0, " " fn " ")) {
          if (shape == "missing") next
          if (shape == "split") {
            i += 1 + int(length(fn) / 2)
            print substr($0, 1, i - 1) "test gpu_teeth ... ok"
            print substr($0, i)
            next
          }
          print "test gpu_teeth ... " $0
          print "ok"
          next
        }
        { print }' "$log" > "$d.log"
      cmp -s "$log" "$d.log" && { echo "gpu teeth $d: no line of $fn changed" >&2; exit 1; }
      gpu_lines "$d.log" 2> "$d.err" && { echo "gpu teeth $d: the check accepted the log" >&2; exit 1; }
      grep -qxF "$d.log: no line of the GPU test of $fn" "$d.err" \
        || { cat "$d.err" >&2; echo "gpu teeth $d: rejected, but not for $fn" >&2; exit 1; }
    done
  done
  echo "gpu teeth: $log without, cut inside and after a test fragment, the line of each function: rejected"
done
# The number of vectors the GPU test matched, when a Vulkan adapter was found.
if grep -q '^generation-reference gpu-test: .* matched' out/cargo-hack-all.log; then
  python3 -I "$tc" grab "$rec" gpu.vectors out/cargo-hack-all.log \
    '^generation-reference gpu-test: random::xorshift32::xorshift32_step matched ([0-9]+) vectors'
  for fn in array_state::array_state_next array_state::array_state_advance guarded_div::guarded_div_rem; do
    python3 -I "$tc" grab "$rec" "gpu.${fn#*::}.vectors" out/cargo-hack-all.log \
      "^generation-reference gpu-test: fixture::$fn matched ([0-9]+) vectors"
  done
fi
for t in random_xorshift32_tests fixture_array_state_tests fixture_guarded_div_tests; do
  grep -q "^test $t::rust_matches_lean_vectors \.\.\. ok\$" out/cargo-hack-all.log \
    || { echo "the vector test $t::rust_matches_lean_vectors did not run with --all-features" >&2; exit 1; }
done
grep -q 'compile fail \.\.\. ok$' out/cargo-hack-all.log \
  || { echo "the compile_fail doctest of the host helper did not run" >&2; exit 1; }

step "9. teeth: a changed Rust constant fails exactly the vector test of its model, a bad link entry exactly the link test"
teeth() { # NAME EXPECTED-FAILED-TEST FILE SED-SCRIPT CHANGED-TEXT [MESSAGE IN THE LOG]
  local d="out/teeth/$1" failed rc
  rm -rf "$d"
  mkdir -p out/teeth
  cp -r out/regen "$d"
  sed -i "$4" "$d/$3"
  grep -q "$5" "$d/$3" || { echo "teeth $1: could not change $3" >&2; exit 1; }
  clean_crate "$d/Cargo.toml"
  set +e
  cargo test "${lt[@]}" --manifest-path "$d/Cargo.toml" --features "$features" --no-fail-fast > "$d.log" 2>&1
  rc=$?
  set -e
  grep -q 'Compiling generation-reference' "$d.log" || { cat "$d.log" >&2; echo "teeth $1: the copy was not compiled" >&2; exit 1; }
  failed=$(grep -E '^test .* \.\.\. FAILED$' "$d.log" | sed -E 's/^test (.*) \.\.\. FAILED$/\1/' | sort)
  if [ "$rc" -eq 0 ] || [ "$failed" != "$2" ]; then
    cat "$d.log" >&2
    echo "teeth $1: expected exactly the test $2 to fail (exit code $rc)" >&2
    exit 1
  fi
  if [ -n "${6:-}" ] && ! grep -q "$6" "$d.log"; then
    cat "$d.log" >&2
    echo "teeth $1: the test failed, but not with: $6" >&2
    exit 1
  fi
  echo "teeth $1: failed as expected: $failed"
}
teeth rust-constant random_xorshift32_tests::rust_matches_lean_vectors src/random/xorshift32.rs \
  '0,/x \^= x << 13u32;/s//x ^= x << 12u32;/' 'x ^= x << 12u32;'
teeth link-entry random_xorshift32_tests::wesl_module_links_and_validates src/random/xorshift32/link_entry.wesl \
  "$undeclared" '= xorshift32_nope(' "$nodecl"
# The fixtures: the shift amount 9 of array_state_next (its first occurrence) made 8, and the
# 1 of the guard of the / of guarded_div_rem made 2.
teeth array-state-constant fixture_array_state_tests::rust_matches_lean_vectors src/fixture/array_state.rs \
  '0,/a2 = a2 ^ (s1 << 9u32);/s//a2 = a2 ^ (s1 << 8u32);/' 'a2 = a2 ^ (s1 << 8u32);'
teeth guarded-div-constant fixture_guarded_div_tests::rust_matches_lean_vectors src/fixture/guarded_div.rs \
  's/\[t \/ (if d == 0u32 { 1u32 }/[t \/ (if d == 0u32 { 2u32 }/' '\[t / (if d == 0u32 { 2u32 }'

step "10. mutation testing: every Rust mutant of xorshift32_step and of the fixtures fails the vector test of its model"
python3 -I mutants.py --crate "$crate" --work out/mutants --target-dir "$target" | tee out/mutants.txt
mutant_score() { # FUNCTION EXPECTED
  local score
  score=$(sed -n "s/^score $1: //p" out/mutants.txt)
  [ "$score" = "$2 $2" ] \
    || { echo "$1: mutants and detected: $score, expected $2 $2" >&2; exit 1; }
  echo "$1: mutants: $2, detected: $2"
  python3 -I "$tc" grab "$rec" "mutants.$1.mutants" out/mutants.txt "^score $1: ([0-9]+) [0-9]+\$"
  python3 -I "$tc" grab "$rec" "mutants.$1.detected" out/mutants.txt "^score $1: [0-9]+ ([0-9]+)\$"
}
mutant_score xorshift32_step "$MUTANTS"
mutant_score array_state_next "$MUTANTS_ARRAY_STATE_NEXT"
mutant_score array_state_advance "$MUTANTS_ARRAY_STATE_ADVANCE"
mutant_score guarded_div_rem "$MUTANTS_GUARDED_DIV_REM"
total=$((MUTANTS + MUTANTS_ARRAY_STATE_NEXT + MUTANTS_ARRAY_STATE_ADVANCE + MUTANTS_GUARDED_DIV_REM))
[ "$(sed -n 's/^score: //p' out/mutants.txt)" = "$total $total" ] \
  || { echo "mutants and detected of all functions: expected $total $total" >&2; exit 1; }

if [ "$exhaustive" -eq 1 ]; then
  step "11. exhaustive (release): every nonzero u32, xorshift32_next against the step, the period from seed 1"
  clean_crate "$crate/Cargo.toml"
  cargo test "${lt[@]}" --manifest-path "$crate/Cargo.toml" --release --features xorshift32 --lib -- --ignored --nocapture \
    2>&1 | tee out/exhaustive.log
  for t in exhaustive_nonzero_and_next exhaustive_period_from_seed_1; do
    grep -q "^test random_xorshift32_tests::$t \.\.\. ok$" out/exhaustive.log \
      || { echo "the exhaustive test $t did not pass" >&2; exit 1; }
  done
  python3 -I "$tc" grab "$rec" exhaustive.inputs out/exhaustive.log '^exhaustive: ([0-9]+) nonzero inputs'
  python3 -I "$tc" grab "$rec" exhaustive.period out/exhaustive.log '^exhaustive: period from seed 1: ([0-9]+)$'
fi

step "12. tested claims: expected/manifest.json states what the checks above observed"
python3 -I "$tc" verify "$rec" tested-claims.txt "$crate/manifest.json"
# Teeth: the manifest with one count of detected mutants changed must fail.
python3 -I "$tc" teeth "$rec" tested-claims.txt "$crate/manifest.json" rust_tests_detect_mutants \
  "xorshift32_step: $MUTANTS mutants, $MUTANTS detected" "xorshift32_step: $MUTANTS mutants, $((MUTANTS - 1)) detected"
python3 -I "$tc" teeth "$rec" tested-claims.txt "$crate/manifest.json" fixture_rust_tests_detect_mutants \
  "guarded_div_rem: $MUTANTS_GUARDED_DIV_REM mutants, $MUTANTS_GUARDED_DIV_REM detected" \
  "guarded_div_rem: $MUTANTS_GUARDED_DIV_REM mutants, $((MUTANTS_GUARDED_DIV_REM - 1)) detected"

current=""
if [ "$exhaustive" -eq 1 ]; then
  echo "All generation checks passed, including the exhaustive ones."
else
  echo "All default generation checks passed (exhaustive checks skipped; run with --exhaustive)."
fi
