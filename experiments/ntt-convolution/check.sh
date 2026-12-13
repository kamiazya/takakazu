#!/usr/bin/env bash
# Run the checks of the ntt-convolution experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the self-test of the shared checker of emitted code (scripts/check-generated.sh);
# evident-std and the shared evidentc library each on its own; the proofs, the negative controls
# (NttConvolution.Controls, decided by the kernel) and the generator (Lean core, evidentc and
# experiments/modular-arithmetic only, every Lean process under a bound of 3 GiB of resident
# memory); no native_decide; axioms of the theorems (none may trust Lean.ofReduceBool), and
# every theorem that a proven claim of the manifest names must be among them; code generation
# (rust, wesl, vectors, manifest; `generate vectors` fails unless every result of every program
# equals the model on natural numbers); the static cost of the emitted functions against the
# committed cost.json (scripts/cost-check.py, with its negative control); rustc on the emitted
# Rust and naga on the emitted WESL (through the shared checker); the requirement checker (the
# proven claims met; fast_transform_unproven, which is not proven, unmet); the vectors against
# an oracle on Python integers that shares nothing with the generator (check_vectors.py: plain
# integer convolution and pow-based transforms), with two negative controls, each a copy of the
# vectors with one result changed, which must fail with exactly that line reported; the emitted
# Rust against the vectors (vectors_cpu.rs); and ten mutated copies of the emitted Rust, each
# of one function, which must make vectors_cpu.rs fail on the vectors of that function and of
# no other.
# Last, tested claims: the manifest must state what these checks observe (tool versions,
# counts; out/tested-claims.json), by scripts/tested-claims.py verify with the rules in
# tested-claims.txt; a copy with a wrong count must fail that verification.
#
# The emitted WGSL is validated, not run: there is no GPU run of this experiment.
#
# Usage: bash experiments/ntt-convolution/check.sh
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
if grep -rn "native_decide" NttConvolution NttConvolution.lean Main.lean; then
  echo "native_decide is not allowed (the kernel must decide concrete statements)" >&2
  exit 1
fi

step "axioms of the theorems"
axioms=$($lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean Axioms.lean)
echo "$axioms"
# No proof here may trust the compiler (Lean.ofReduceBool).
python3 -I ../../scripts/check-axioms.py check --count 49 <<<"$axioms"

step "code generation (rust, wesl, vectors, manifest)"
lake exe generate rust > out/ntt_convolution.rs
lake exe generate wesl > out/ntt_convolution.wesl
lake exe generate vectors > out/vectors.txt
lake exe generate manifest > out/manifest.json
for f in out/ntt_convolution.rs out/ntt_convolution.wesl out/vectors.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
# The three functions are printed (kernels? accepted the instance), with the root and the
# inverse of the length that the instance prescribes.
for fn in ntt8 intt8 conv8; do
  grep -qF "pub fn $fn(" out/ntt_convolution.rs || { echo "out/ntt_convolution.rs: no function $fn" >&2; exit 1; }
  grep -qF "fn $fn(" out/ntt_convolution.wesl || { echo "out/ntt_convolution.wesl: no function $fn" >&2; exit 1; }
done
grep -qF 'x1.wrapping_mul(7669u32) % 65521u32' out/ntt_convolution.rs || { echo "out/ntt_convolution.rs: no root 7669 modulo 65521" >&2; exit 1; }
grep -qF '(fc1 * 57331u) % 65521u' out/ntt_convolution.wesl || { echo "out/ntt_convolution.wesl: no inverse 57331 of the length" >&2; exit 1; }

step "every theorem named by a proven claim is listed in Axioms.lean"
python3 - out/manifest.json Axioms.lean <<'PY'
import json, re, sys
manifest, axioms = sys.argv[1:]
listed = set(re.findall(r"^#print axioms (\S+)$", open(axioms).read(), re.M))
missing, named = [], 0
for c in json.load(open(manifest))["claims"]:
    if c["status"] != "proven":
        continue
    for name in re.findall(r"((?:NttConvolution|ModularArithmetic)\.[A-Za-z0-9_.?]+?)(?=[,; )]|$)", c["evidence"]):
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
bash "$checker" rust out out/ntt_convolution.rs
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"

step "naga validates the emitted WESL as WGSL (printed from the WGSL AST; shared checker)"
bash "$checker" wgsl out/ntt_convolution.wesl
python3 "$tc" set "$rec" naga-cli "$(naga --version)"

step "generate check: the proven claims are met; fast_transform_unproven, which is not proven, is not"
lake exe generate check admissible_parameters=proven,inverse_exact=proven,convolution_theorem=proven,integer_convolution_exact=proven,padding_gives_linear_convolution=proven,kernels_exact=proven,instance_parameters=proven,negative_controls=proven,rust_lowering_exact=proven,wgsl_lowering_exact=proven
set +e
lake exe generate check convolution_theorem=proven,fast_transform_unproven=proven > out/check_unmet.log 2>&1
rc=$?
set -e
cat out/check_unmet.log
if [ "$rc" -ne 1 ] || ! grep -qF 'fast_transform_unproven: required proven, actual unknown' out/check_unmet.log \
  || [ "$(grep -c '^  [a-z_0-9]*: required' out/check_unmet.log || true)" -ne 1 ]; then
  echo "generate check did not report exactly fast_transform_unproven as unmet with exit code 1 (exit code $rc)" >&2
  exit 1
fi
echo "generate check: fast_transform_unproven unmet (exit code 1), as expected"

step "the vectors against the oracle on Python integers (plain integer convolution, pow-based transforms)"
python3 -I check_vectors.py out/vectors.txt | tee out/oracle.log
python3 "$tc" grab "$rec" oracle.count out/oracle.log '^oracle: ([0-9]+) vectors'
python3 "$tc" grab "$rec" oracle.mismatches out/oracle.log '^oracle: [0-9]+ vectors, ([0-9]+) mismatches$'
python3 "$tc" grab "$rec" oracle.exact out/oracle.log '^oracle conv8 exact: ([0-9]+) vectors'
python3 "$tc" grab "$rec" oracle.linear out/oracle.log '^oracle conv8 linear: ([0-9]+) of them'

step "negative control: the oracle rejects a copy of the vectors with one result changed, and reports exactly that line"
# plant NAME PREFIX: in a copy of the vectors, add 1 to the last result (or subtract 1 from a
# result 65520) of the first line that starts with PREFIX; the oracle must exit with 1 and
# report that line and no other.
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
        parts[-1] = str(v + 1 if v < 65520 else v - 1)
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
# A transform, and the convolution of sixteen arguments 90 (the exact range: every coefficient
# is 64800).
plant ntt 'ntt8 0 1 2 3 4 5 6 7 '
plant conv-exact 'conv8 90 90 90 90 90 90 90 90 90 90 90 90 90 90 90 90 '

step "the emitted Rust against the vectors"
rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern ntt_convolution=out/libntt_convolution.rlib -o out/vectors_cpu
./out/vectors_cpu out/vectors.txt | tee out/vectors_cpu.log
python3 "$tc" grab "$rec" vectors.count out/vectors_cpu.log '^vectors: ([0-9]+) input vectors'
python3 "$tc" grab "$rec" vectors.mismatches out/vectors_cpu.log '^vectors: [0-9]+ input vectors, ([0-9]+) mismatches$'

step "negative control: ten mutated copies of the emitted Rust, each of one function, fail vectors_cpu.rs on the vectors of that function only"
# mutate NAME FN FROM TO: a copy of the emitted Rust with the fixed text FROM replaced by TO in
# the body of the function FN only (from `pub fn FN(` to the closing brace of the item), which
# must compile and make vectors_cpu exit with 1, with mismatches on the vectors of FN and none
# on the vectors of any other function.
mutants=0
mutate() {
  local name="$1" fn="$2" dir="out/mutants/$1" code
  mkdir -p "$dir"
  python3 - "$fn" "$3" "$4" out/ntt_convolution.rs "$dir/ntt_convolution.rs" <<'PY'
import sys
fn, old, new, src, dst = sys.argv[1:]
text = open(src).read()
start = text.find(f"pub fn {fn}(")
if start < 0:
    sys.exit(f"no function {fn}")
end = text.index("\n}\n", start) + 3
body = text[start:end]
if body.count(old) == 0:
    sys.exit(f"the text to mutate does not occur in {fn}: {old}")
open(dst, "w").write(text[:start] + body.replace(old, new) + text[end:])
PY
  rustc --edition=2021 --crate-type lib -Dwarnings --crate-name ntt_convolution "$dir/ntt_convolution.rs" -o "$dir/libntt_convolution.rlib"
  rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern ntt_convolution="$dir/libntt_convolution.rlib" -o "$dir/vectors_cpu"
  set +e
  "$dir/vectors_cpu" out/vectors.txt > "$dir/log" 2>&1
  code=$?
  set -e
  if [ "$code" != 1 ] || ! grep -q "^function $fn: [0-9]* vectors, [1-9][0-9]* mismatches\$" "$dir/log" \
    || [ "$(grep -c '^function [a-z_0-9]*: [0-9]* vectors, [1-9][0-9]* mismatches$' "$dir/log")" -ne 1 ]; then
    cat "$dir/log" >&2
    echo "mutant $name: exit code $code, expected 1 with mismatches on the vectors of $fn and of no other function" >&2
    exit 1
  fi
  mutants=$((mutants + 1))
  echo "mutant $name: $(grep -m1 "^function $fn:" "$dir/log")"
}
mutate ntt-constant ntt8 'x1.wrapping_mul(7669u32)' 'x1.wrapping_mul(7670u32)'
mutate ntt-product-modulus ntt8 'x2.wrapping_mul(41224u32) % 65521u32' 'x2.wrapping_mul(41224u32) % 65519u32'
# The last result without its final reduction: differs where the sum of the eight reduced
# products is 65521 or more.
mutate ntt-final-reduction ntt8 '% 65521u32) % 65521u32]' '% 65521u32)]'
mutate intt-constant intt8 'x0.wrapping_mul(57331u32)' 'x0.wrapping_mul(57332u32)'
mutate intt-final-reduction intt8 '% 65521u32) % 65521u32]' '% 65521u32)]'
mutate conv-a-constant conv8 'a1.wrapping_mul(7669u32)' 'a1.wrapping_mul(7670u32)'
mutate conv-b-constant conv8 'b7.wrapping_mul(57490u32)' 'b7.wrapping_mul(57491u32)'
mutate conv-product-modulus conv8 'let fc3 = fa3.wrapping_mul(fb3) % 65521u32;' 'let fc3 = fa3.wrapping_mul(fb3) % 65519u32;'
mutate conv-inverse-constant conv8 'fc1.wrapping_mul(57331u32)' 'fc1.wrapping_mul(57332u32)'
# A pointwise product replaced by a sum.
mutate conv-product-sum conv8 'let fc5 = fa5.wrapping_mul(fb5)' 'let fc5 = fa5.wrapping_add(fb5)'
[ "$mutants" -eq 10 ] || { echo "expected 10 mutants, ran $mutants" >&2; exit 1; }
python3 "$tc" set "$rec" mutants.count "$mutants"

step "tested claims: the manifest states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the vectors must fail.
n=$(sed -n 's/^vectors: \([0-9]*\) input vectors.*/\1/p' out/vectors_cpu.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json cpu_matches_vectors \
  "on the $n input vectors" "on the $((n + 1)) input vectors"

current=""
echo "All ntt-convolution checks passed."
