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
#   (every cargo command runs with --locked);
# * the differences from the per-model crates are only those that compare-legacy.sh
#   explains (it passes on the regenerated crate and rejects a changed shift amount);
# * layout: the WESL package in src/shaders, read into the package model of
#   Evidentc.Wesl, passes checkLayout and equals kernelsPackage up to the function bodies
#   (and the check rejects a wildcard import, an entry point and a non-public function);
# * naga validates each WESL module with `public` removed (plain WGSL);
# * link: for each module, the entry that imports all its exported names (`generate entry`)
#   is linked with the wesl compiler against the package as the crate ships it, keeps as
#   many package functions as the Lean linking model, and the WGSL result passes naga
#   (and an import of a name the module does not declare fails to link);
# * cargo build and test of the crate, and cargo hack test with --each-feature and
#   --all-features;
# * the vector and oracle tests of the per-model experiments, run against the crate: the
#   xorshift32 reference sequences (seeds 1, 42, 3735928559), the xorshift32 oracle, the
#   host helper (and its rejection of &[u32]), and the chip-word and CRC-16 vectors.
# --exhaustive: additionally the exhaustive xorshift32 checks (every nonzero u32, and the
# full period from seed 1) against the crate.
#
# Requires lake, cargo and rustc 1.97.1 or later (the MSRV of wesl 0.6.0; with rustup, for
# example RUSTUP_TOOLCHAIN=1.97.1), cargo-hack, naga-cli, python3 and network access to
# crates.io for the wesl crates.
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

step "lake build (WESL scanner and its fixtures, kernelsPackage_layout)"
lake build

step "axioms of the layout theorems"
axioms=$(lake env lean Axioms.lean)
echo "$axioms"
if [ "$(echo "$axioms" | grep -c 'depends on axioms: \[propext, Quot.sound\]$')" -ne 3 ]; then
  echo "expected 3 theorems depending on propext and Quot.sound only" >&2
  exit 1
fi

step "crate drift: crates/evident-kernels equals what generate-crate.sh produces"
rm -rf out/crate
bash generate-crate.sh out/crate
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

step "differences from the per-model crates: only those compare-legacy.sh explains"
bash compare-legacy.sh "$crate"
# Teeth: a copy of the regenerated crate passes; the same copy with a changed shift amount
# in a WESL module is not explained.
rm -rf out/legacy-teeth
cp -r out/crate out/legacy-teeth
bash compare-legacy.sh out/legacy-teeth > out/legacy-teeth-before.log 2>&1 \
  || { cat out/legacy-teeth-before.log >&2; echo "compare-legacy.sh rejected the unchanged copy" >&2; exit 1; }
sed -i 's/>> 17u/>> 16u/' out/legacy-teeth/src/shaders/random/xorshift32.wesl
set +e
bash compare-legacy.sh out/legacy-teeth > out/legacy-teeth.log 2>&1
rc=$?
set -e
unexplained=$(grep -c UNEXPLAINED out/legacy-teeth.log || true)
if [ "$rc" -eq 0 ] || [ "$unexplained" -lt 1 ]; then
  cat out/legacy-teeth.log >&2
  echo "compare-legacy.sh did not reject a changed shift amount (exit code $rc, $unexplained unexplained)" >&2
  exit 1
fi
echo "compare-legacy.sh passes the unchanged copy and rejects a changed shift amount: exit code $rc, $unexplained unexplained"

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

step "link: each module's exports imported by an entry, linked with wesl 0.6.0, validated by naga"
rm -rf out/link
mkdir -p out/link
modules=$(lake exe generate modules)
for m in $modules; do
  lake exe generate entry "$m" > "out/link/${m//\//_}.wesl"
done
RUSTFLAGS=-Dwarnings cargo build --locked --manifest-path link-check/Cargo.toml --target-dir "$target"
link_check="$target/debug/evident-kernels-link-check"
"$link_check" out/link out/link/*.wesl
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

step "vectors and oracle of the per-model experiments, against the crate"
# The crate as an rlib (release, all features), and one shim crate per old crate name that
# re-exports the module of evident-kernels, so that the test programs of the experiments
# compile unchanged.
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

current=""
if [ "$exhaustive" -eq 1 ]; then
  echo "All evident-kernels checks passed, including the exhaustive ones."
else
  echo "All default evident-kernels checks passed (exhaustive checks skipped; run with --exhaustive)."
fi
