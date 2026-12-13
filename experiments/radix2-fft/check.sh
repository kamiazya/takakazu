#!/usr/bin/env bash
# Run the checks of the radix2-fft experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the self-test of the shared checker of emitted code (scripts/check-generated.sh);
# evident-std and the shared evidentc library each on its own; the proofs, the negative controls
# (Radix2Fft.Controls, decided by the kernel) and the generator (Lean core, evidentc,
# experiments/ntt-convolution and experiments/modular-arithmetic only, every Lean process under
# a bound of 3 GiB of resident memory); no native_decide; axioms of the theorems (none may trust
# Lean.ofReduceBool), and every theorem that a proven claim of the manifest names must be among
# them; code generation (rust, wesl, vectors, manifest; `generate vectors` fails unless every
# value equals the model on natural numbers, and fftIter equals fft and ntt); the static cost
# of the emitted function against the committed cost.json (scripts/cost-check.py); rustc on the
# emitted Rust and naga on the emitted WESL (through the shared checker); the requirement
# checker (the proven claims met; iterative_network_unproven, which is not proven, unmet); the
# vectors against an oracle on Python integers that shares nothing with the generator
# (check_vectors.py), with the counts of the controls, and two negative controls, each a copy
# of the vectors with one result changed, which must fail with exactly that line reported; the
# emitted Rust against the vectors (vectors_cpu.rs); and three mutated copies of the emitted
# Rust, which must make vectors_cpu.rs fail.
# Last, tested claims: the manifest must state what these checks observe (tool versions,
# counts; out/tested-claims.json), by scripts/tested-claims.py verify with the rules in
# tested-claims.txt; a copy with a wrong count must fail that verification.
#
# The emitted WGSL is validated, not run: there is no GPU run of this experiment.
#
# Usage: bash experiments/radix2-fft/check.sh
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
# for a runaway allocation). Two arenas keep the reservation small without limiting the threads.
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

# naga is required too; the self-test of the shared checker fails with exit code 127 if it or
# rustc is missing.
for tool in lake python3 rustc; do
  command -v "$tool" >/dev/null || { echo "FAIL: required tool not found: $tool" >&2; exit 127; }
done

checker=../../scripts/check-generated.sh
# What the checks observe, for the tested claims of the manifest (scripts/tested-claims.py).
tc=../../scripts/tested-claims.py
rec=out/tested-claims.json
mkdir -p out
rm -f "$rec"

step "shared checker self-test: rustc and naga present, a u32 shift by 32 rejected in Rust and WGSL"
bash "$checker" self-test out/check-generated-self-test

step "lake build of evident-std alone (std/, Lean core only)"
(cd ../../std && lake build)

# The memory bound of every Lean process: resident memory, in KiB (scripts/lean-mem.py, which
# stops the command as soon as one of its processes is over it). The bound of virtual memory
# only stops a runaway allocation between two readings of the resident memory.
rss_kib=3145728
vm_kib=67108864
lean_mem="python3 -I $PWD/../../scripts/lean-mem.py"
step "lake build of the shared evidentc library alone (repository root, no mathlib), every process under $((rss_kib / 1048576)) GiB of resident memory"
(cd ../.. && $lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake build)

step "lake build (checks the proofs and the negative controls), every process under $((rss_kib / 1048576)) GiB of resident memory"
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake build

step "no native_decide in the sources"
if grep -rn "native_decide" Radix2Fft Radix2Fft.lean Main.lean; then
  echo "native_decide is not allowed (the kernel must decide concrete statements)" >&2
  exit 1
fi

step "axioms of the theorems"
axioms=$($lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean Axioms.lean)
echo "$axioms"
# No proof here may trust the compiler (Lean.ofReduceBool).
python3 -I ../../scripts/check-axioms.py check --count 61 <<<"$axioms"

step "code generation (rust, wesl, vectors, manifest)"
lake exe generate rust > out/radix2_fft.rs
lake exe generate wesl > out/radix2_fft.wesl
lake exe generate vectors > out/vectors.txt
lake exe generate manifest > out/manifest.json
for f in out/radix2_fft.rs out/radix2_fft.wesl out/vectors.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
# The function is printed (kernel? accepted the instance), with the root 7669 modulo 65521 in
# its last stage.
grep -qF 'pub fn fft8(' out/radix2_fft.rs || { echo "out/radix2_fft.rs: no function fft8" >&2; exit 1; }
grep -qF 'fn fft8(' out/radix2_fft.wesl || { echo "out/radix2_fft.wesl: no function fft8" >&2; exit 1; }
grep -qF 'let ft1 = foy1.wrapping_mul(7669u32) % 65521u32;' out/radix2_fft.rs || { echo "out/radix2_fft.rs: no twiddle 7669 modulo 65521" >&2; exit 1; }
python3 "$tc" set "$rec" gen.fft "$(grep -c '^fft ' out/vectors.txt)"

step "every theorem named by a proven claim is listed in Axioms.lean"
python3 - out/manifest.json Axioms.lean <<'PY'
import json, re, sys
manifest, axioms = sys.argv[1:]
listed = set(re.findall(r"^#print axioms (\S+)$", open(axioms).read(), re.M))
missing, named = [], 0
for c in json.load(open(manifest))["claims"]:
    if c["status"] != "proven":
        continue
    for name in re.findall(r"((?:Radix2Fft|NttConvolution|ModularArithmetic|Evidentc)\.[A-Za-z0-9_.?]+?)(?=[,; )]|$)", c["evidence"]):
        named += 1
        if name not in listed:
            missing.append(name)
if missing or named == 0:
    sys.exit(f"theorems named by proven claims but not in Axioms.lean: {missing} (named: {named})")
print(f"theorems named by proven claims, all in Axioms.lean: {named}")
PY

step "static cost: the committed cost.json equals the generator's (scripts/cost-check.py)"
lake exe generate cost > out/cost.json
python3 ../../scripts/cost-check.py cost.json out/cost.json out/manifest.json

step "rustc compiles the emitted Rust (printed from the Rust AST; shared checker, full library build)"
bash "$checker" rust out out/radix2_fft.rs
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"

step "naga validates the emitted WESL as WGSL (printed from the WGSL AST; shared checker)"
bash "$checker" wgsl out/radix2_fft.wesl
python3 "$tc" set "$rec" naga-cli "$(naga --version)"

step "generate check: the proven claims are met; iterative_network_unproven, which is not proven, is not"
lake exe generate check fast_transform_exact=proven,admissible_roots_turn_half=proven,inverse_exact=proven,convolution_through_fft=proven,correlation_theorem=proven,padding_crop_and_necessity=proven,butterfly_count=proven,kernel_exact=proven,rust_lowering_exact=proven,wgsl_lowering_exact=proven,negative_controls=proven
set +e
lake exe generate check fast_transform_exact=proven,iterative_network_unproven=proven > out/check_unmet.log 2>&1
rc=$?
set -e
cat out/check_unmet.log
if [ "$rc" -ne 1 ] || ! grep -qF 'iterative_network_unproven: required proven, actual unknown' out/check_unmet.log \
  || [ "$(grep -c '^  [a-z_0-9]*: required' out/check_unmet.log || true)" -ne 1 ]; then
  echo "generate check did not report exactly iterative_network_unproven as unmet with exit code 1 (exit code $rc)" >&2
  exit 1
fi
echo "generate check: iterative_network_unproven unmet (exit code 1), as expected"

step "the vectors against the oracle on Python integers (pow-based transforms, plain convolutions), and the counts of the controls"
python3 -I check_vectors.py out/vectors.txt | tee out/oracle.log
python3 "$tc" grab "$rec" oracle.count out/oracle.log '^oracle: ([0-9]+) vectors'
python3 "$tc" grab "$rec" oracle.mismatches out/oracle.log '^oracle: [0-9]+ vectors, ([0-9]+) mismatches$'
python3 "$tc" grab "$rec" oracle.padded out/oracle.log '^oracle padded: ([0-9]+) vectors'
python3 "$tc" grab "$rec" ctl.twiddle out/oracle.log '^oracle controls: twiddle ([0-9]+) of'
python3 "$tc" grab "$rec" ctl.twiddle.total out/oracle.log '^oracle controls: twiddle [0-9]+ of ([0-9]+),'
python3 "$tc" grab "$rec" ctl.nobitrev out/oracle.log ', nobitrev ([0-9]+) of'
python3 "$tc" grab "$rec" ctl.nobitrev.total out/oracle.log ', nobitrev [0-9]+ of ([0-9]+),'
python3 "$tc" grab "$rec" ctl.short out/oracle.log ', short ([0-9]+) of'
python3 "$tc" grab "$rec" ctl.short.total out/oracle.log ', short [0-9]+ of ([0-9]+)$'

step "negative control: the oracle rejects a copy of the vectors with one result changed, and reports exactly that line"
# plant NAME PREFIX: in a copy of the vectors, add 1 to the last result (or subtract 1 from a
# result that is not below its modulus minus 1, read as the second field) of the first line
# that starts with PREFIX; the oracle must exit with 1 and report that line and no other.
plant() {
  local name="$1" prefix="$2" line code
  line=$(python3 - "$prefix" out/vectors.txt "out/vectors_$name.txt" <<'PY'
import sys
prefix, src, dst = sys.argv[1:]
lines = open(src).read().split("\n")
for i, l in enumerate(lines):
    if l.startswith(prefix):
        parts = l.split()
        v = int(parts[-1])
        parts[-1] = str(v + 1 if v + 1 < int(parts[1]) else v - 1)
        lines[i] = " ".join(parts)
        open(dst, "w").write("\n".join(lines))
        print(i + 1)
        break
else:
    sys.exit(f"no vector starts with: {prefix}")
PY
)
  set +e
  python3 -I check_vectors.py "out/vectors_$name.txt" > "out/oracle_$name.log" 2>&1
  code=$?
  set -e
  if [ "$code" -ne 1 ] || [ "$(grep -c '^line ' "out/oracle_$name.log")" -ne 1 ] \
    || ! grep -q "^line $line: " "out/oracle_$name.log" \
    || ! grep -q '^oracle: [0-9]* vectors, 1 mismatches$' "out/oracle_$name.log"; then
    cat "out/oracle_$name.log" >&2
    echo "oracle control $name: exit code $code, expected 1 with exactly line $line reported" >&2
    exit 1
  fi
  echo "oracle control $name: $(grep '^line ' "out/oracle_$name.log")"
}
# A transform of length 64 modulo 998244353, and a padded convolution of length 16 modulo 65521.
plant fft64 'fft 998244353 922799308 6 '
plant padded 'conv-padded 65521 11938 '

step "the emitted Rust against the vectors"
rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern radix2_fft=out/libradix2_fft.rlib -o out/vectors_cpu
./out/vectors_cpu out/vectors.txt | tee out/vectors_cpu.log
python3 "$tc" grab "$rec" vectors.count out/vectors_cpu.log '^vectors: ([0-9]+) input vectors'
python3 "$tc" grab "$rec" vectors.mismatches out/vectors_cpu.log '^vectors: [0-9]+ input vectors, ([0-9]+) mismatches$'

step "negative control: three mutated copies of the emitted Rust fail vectors_cpu.rs"
# mutate NAME FROM=TO...: a copy of the emitted Rust with each fixed text FROM replaced by TO,
# in order (each FROM must occur), which must compile and make vectors_cpu exit with 1, with
# mismatches.
mutants=0
mutate() {
  local name="$1" dir="out/mutants/$1" code
  shift
  mkdir -p "$dir"
  python3 - out/radix2_fft.rs "$dir/radix2_fft.rs" "$@" <<'PY'
import sys
src, dst, *pairs = sys.argv[1:]
text = open(src).read()
for pair in pairs:
    old, new = pair.split("=>")
    if old not in text:
        sys.exit(f"the text to mutate does not occur: {old}")
    text = text.replace(old, new)
open(dst, "w").write(text)
PY
  rustc --edition=2021 --crate-type lib -Dwarnings --crate-name radix2_fft "$dir/radix2_fft.rs" -o "$dir/libradix2_fft.rlib"
  rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern radix2_fft="$dir/libradix2_fft.rlib" -o "$dir/vectors_cpu"
  set +e
  "$dir/vectors_cpu" out/vectors.txt > "$dir/log" 2>&1
  code=$?
  set -e
  if [ "$code" != 1 ] || ! grep -q '^vectors: [0-9]* input vectors, [1-9][0-9]* mismatches$' "$dir/log"; then
    cat "$dir/log" >&2
    echo "mutant $name: exit code $code, expected 1 with mismatches" >&2
    exit 1
  fi
  mutants=$((mutants + 1))
  echo "mutant $name: $(grep '^vectors:' "$dir/log")"
}
# A twiddle factor of the middle stage changed.
mutate twiddle 'let fet1 = feoy1.wrapping_mul(41224u32)=>let fet1 = feoy1.wrapping_mul(41225u32)'
# The sum and the difference of one butterfly of the last stage swapped.
mutate butterfly-swap 'let fy0 = =>let fyswap = ' 'let fy4 = =>let fy0 = ' 'let fyswap = =>let fy4 = '
# Two inputs in the wrong order, as with a wrong bit-reversal permutation (1 = 001, 4 = 100).
mutate input-order 'x1: u32, x2: u32, x3: u32, x4: u32=>x4: u32, x2: u32, x3: u32, x1: u32'
[ "$mutants" -eq 3 ] || { echo "expected 3 mutants, ran $mutants" >&2; exit 1; }
python3 "$tc" set "$rec" mutants.count "$mutants"

step "tested claims: the manifest states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the vectors must fail.
n=$(sed -n 's/^vectors: \([0-9]*\) input vectors.*/\1/p' out/vectors_cpu.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json cpu_matches_vectors \
  "on the $n fft8 input vectors" "on the $((n + 1)) fft8 input vectors"

current=""
echo "All radix2-fft checks passed."
