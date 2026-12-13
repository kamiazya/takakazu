#!/usr/bin/env bash
# Run the checks of the exp-total experiment (PREREGISTRATION.md).
# Exit code 0 means every check passed. On the first failure, print which check failed and exit
# with a nonzero code.
#
# Steps: the self-test of the shared checker of emitted code; evident-std and the shared evidentc
# library each on its own, and the core layer of this package (the program, H1-H4, the controls
# and the generator), each under a bound of 3 GiB of resident memory; that no core module imports
# mathlib or the bound layer; the proofs of this package (the bound layer with mathlib, through
# experiments/binary32-real and experiments/exp-f32; no memory bound: mathlib's build cannot
# create its threads under it); no native_decide; the axioms of the theorems; generation (rust,
# wesl, vectors, manifest, cost); the static cost against the committed cost.json; rustc and naga
# on the emitted code; the emitted Rust, compiled with -O, against the Lean vectors and on all
# 2^32 bit patterns (H11, run once here); the vector check against a result one ulp off; the
# mutants of the negative controls through the same exhaustive run; and the tested claims, with a
# negative control.
#
# The mathlib build cache is expected in .lake/packages (CI installs it, see ci.json).
#
# Usage: bash experiments/exp-total/check.sh
set -euo pipefail

case "${1:-}" in
  "") ;;
  *) echo "usage: check.sh" >&2; exit 2 ;;
esac

cd "$(dirname "$0")"
if [ -d "$HOME/.elan/bin" ]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi
# Lean elaborates the theorems of a module in parallel threads; each thread's malloc arena
# reserves address space, which counts against the bound of virtual memory below (only a stop
# for a runaway allocation).
export MALLOC_ARENA_MAX=2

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

for tool in lake python3 rustc naga; do
  command -v "$tool" >/dev/null || { echo "FAIL: required tool not found: $tool" >&2; exit 127; }
done

checker=../../scripts/check-generated.sh
tc=../../scripts/tested-claims.py
rec=out/tested-claims.json
mkdir -p out
rm -f "$rec"
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"

step "shared checker self-test"
bash "$checker" self-test out/check-generated-self-test

step "lake build of evident-std alone (std/, Lean core only)"
(cd ../../std && lake build)

# The memory bound of every core Lean process: resident memory, in KiB (scripts/lean-mem.py,
# which stops the command as soon as one of its processes is over it). The bound of virtual
# memory only stops a runaway allocation between two readings of the resident memory.
rss_kib=3145728
vm_kib=67108864
lean_mem="python3 -I $PWD/../../scripts/lean-mem.py"
step "lake build of the shared evidentc library alone (no mathlib), under $((rss_kib / 1048576)) GiB of resident memory"
(cd ../.. && $lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake build)

core="ExpTotal/Program.lean ExpTotal/Total.lean ExpTotal/Lower.lean ExpTotal/Mutants.lean Main.lean"
step "the core layer and the generator import Lean core, evidentc and the core layer only"
# shellcheck disable=SC2086
bad=$(grep -hE '^import ' $core | grep -vE '^import (Evidentc(\.[A-Za-z.]+)?|ExpTotal\.(Program|Total|Lower|Mutants))$' || true)
[ -z "$bad" ] || { echo "a core module imports: $bad" >&2; exit 1; }

step "lake build of the core layer and the generator, under $((rss_kib / 1048576)) GiB of resident memory"
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake build ExpTotal.Program ExpTotal.Total ExpTotal.Lower ExpTotal.Mutants generate

step "lake build (the bound layer, with mathlib)"
lake build

step "no native_decide in the sources"
if grep -rn "native_decide" --include='*.lean' --exclude-dir=.lake .; then
  echo "native_decide is not allowed (the kernel must decide concrete statements)" >&2
  exit 1
fi

step "axioms of the theorems"
axioms=$(lake env lean Axioms.lean)
echo "$axioms"
python3 -I ../../scripts/check-axioms.py check --count 50 <<<"$axioms"

step "code generation (rust, wesl, vectors, manifest, cost)"
lake exe generate rust > out/exp_total.rs
lake exe generate wesl > out/exp_total.wesl
lake exe generate vectors > out/vectors.txt
lake exe generate manifest > out/manifest.json
lake exe generate cost > out/cost.json
for f in out/exp_total.rs out/exp_total.wesl out/vectors.txt out/manifest.json out/cost.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
if grep -q ' none$' out/vectors.txt; then
  echo "a vector without a value (ExpTotal.total says there is none)" >&2
  exit 1
fi
grep -qF 'let tc: f32 = if (e_t) < (254.0) { if (1.0) < (e_t) { e_t } else { 1.0 } } else { 254.0 };' \
  out/exp_total.rs || { echo "out/exp_total.rs does not clamp t" >&2; exit 1; }
grep -qF 'let inf: f32 = (1.0) / ((q) - (q));' out/exp_total.rs \
  || { echo "out/exp_total.rs does not compute +inf as 1 / (q - q)" >&2; exit 1; }

step "static cost: the committed cost.json equals the generator's (scripts/cost-check.py)"
python3 ../../scripts/cost-check.py cost.json out/cost.json out/manifest.json

step "rustc compiles the emitted Rust (printed from the Rust AST; shared checker)"
bash "$checker" rust out out/exp_total.rs

step "naga validates the emitted WESL as WGSL (printed from the WGSL AST; shared checker)"
bash "$checker" wgsl out/exp_total.wesl
python3 "$tc" set "$rec" naga-cli "$(naga --version)"

# A library crate `exp_total` from FILE, with -O, in DIR, and the checker linked to it.
build_cpu() { # FILE DIR [RUSTC FLAGS...]
  local file="$1" dir="$2"
  shift 2
  mkdir -p "$dir"
  rustc --edition=2021 --crate-type lib -O "$@" --crate-name exp_total "$file" -o "$dir/libexp_total.rlib"
  rustc --edition=2021 -Dwarnings -O exp_total_cpu.rs --extern exp_total="$dir/libexp_total.rlib" \
    -o "$dir/exp_total_cpu"
}

step "the vector check rejects a result one ulp off (control 8)"
build_cpu out/exp_total.rs out/opt -Dwarnings
# The result for x = 87 (0x42AE0000 = 1118699520) moved up by one unit in the last place.
awk '$1 == 1118699520 { $2 = $2 + 1 } { print }' out/vectors.txt > out/vectors_teeth.txt
cmp -s out/vectors.txt out/vectors_teeth.txt && { echo "the control did not change the vectors" >&2; exit 1; }
set +e
./out/opt/exp_total_cpu out/vectors_teeth.txt > out/vectors_teeth.log 2>&1
rc=$?
set -e
cat out/vectors_teeth.log
[ "$rc" = 1 ] && grep -q '^mismatch: x=0x42ae0000' out/vectors_teeth.log \
  || { echo "exp_total_cpu: exit code $rc, expected the mismatch at 0x42ae0000" >&2; exit 1; }

step "H11, H12: the emitted Rust against the Lean vectors, then on all 2^32 bit patterns (once)"
./out/opt/exp_total_cpu out/vectors.txt | tee out/exp_total_cpu.log
python3 "$tc" grab-all "$rec" "" out/exp_total_cpu.log \
  '^(?P<key>vectors): (?P<compared>[0-9]+) results compared, (?P<nan>[0-9]+) both NaN \((?P<nan_differ>[0-9]+) of them with different bits\), (?P<mismatched>[0-9]+) mismatched$'
python3 "$tc" grab-all "$rec" h11. out/exp_total_cpu.log \
  '^(?P<key>nan|inf|zero|normal|upper|lower): (?P<count>[0-9]+) inputs, (?P<outside>[0-9]+) outside'
python3 "$tc" grab-all "$rec" h11max. out/exp_total_cpu.log \
  '^(?P<key>normal|upper|lower): .*, largest relative error (?P<max_u>[0-9.]+) u at x=(?P<at>0x[0-9a-f]+)$'

step "negative controls 2-6: each mutant is found outside the claims by the exhaustive run"
# Control 1 (no clamp) is the kernel's only (ExpTotal.Mutants.noClamp_none): Rust's `as u32`
# saturates, so the Rust of that mutant has a value everywhere. Control 7 is the kernel's
# (ExpTotal.Mutants.p87_bits). The mutants leave declarations unread, so their crates are built
# without -Dwarnings.
while read -r name range; do
  lake exe generate mutant "$name" > "out/mutant_$name.rs"
  build_cpu "out/mutant_$name.rs" "out/mutant_$name" -A unused
  set +e
  "./out/mutant_$name/exp_total_cpu" --exhaustive-only > "out/mutant_$name.log" 2>&1
  rc=$?
  set -e
  grep -E '^(exhaustive|[a-z]+: first)' "out/mutant_$name.log"
  [ "$rc" = 1 ] && grep -qE "^$range: [0-9]+ inputs, [1-9][0-9]* outside" "out/mutant_$name.log" \
    || { echo "mutant $name: exit code $rc, expected inputs outside in the range $range" >&2; exit 1; }
done <<'EOF'
h-low upper
no-inf inf
no-flush zero
nan-zero nan
no-halving upper
EOF
python3 "$tc" grab "$rec" control.h_low.outside out/mutant_h-low.log '^exhaustive: [0-9]+ inputs, ([0-9]+) outside$'

step "tested claims: the manifest states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json cpu_exhaustive \
  "the 225815 inputs in (87, H)" "the 225816 inputs in (87, H)"

current=""
echo "All exp-total checks passed."
