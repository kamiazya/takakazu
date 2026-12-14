#!/usr/bin/env bash
# Run the checks of the f32-array-program experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the self-test of the shared checker of emitted code (scripts/check-generated.sh);
# evident-std and the shared evidentc library each on its own; the proofs (Lean core and
# evidentc, no mathlib, every Lean process under a bound of 3 GiB of resident memory); no
# native_decide; the axioms of the theorems (none may trust Lean.ofReduceBool); code generation
# (rust, wgsl, vectors, manifest); rustc and naga on the emitted code (through the shared
# checker); the count of square roots in the printed rewritten R and D (12 each, H4), and the
# same count on the unrewritten R, which must fail (C9); the Lean vectors against an independent
# Python implementation (check_vectors.py), and a copy with one bit of one output changed, which
# it must reject (C8); the compiled Rust functions against the Lean vectors (check_bits.rs, H5,
# H8), and C2's mutant in place of the rewritten program, which must differ on at least one
# input, the first among them (C7); the SHA-256 of the vectors and of the observed bits against
# records/rust-check.json; last, the tested claims of the manifest against what these
# checks observed (scripts/tested-claims.py verify, and its negative control). It does not run
# the timing (run-timing.sh, by hand).
#
# Usage: bash experiments/f32-array-program/check.sh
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

# rustc and naga are required too; the self-test of the shared checker, the first step,
# fails with exit code 127 if either is missing.
for tool in lake python3; do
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

step "lake build (checks the proofs), every process under $((rss_kib / 1048576)) GiB of resident memory"
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake build

step "no native_decide in the sources"
# Every Lean file of the experiment, also a module directory or a Main.lean added later.
if grep -rn "native_decide" --include='*.lean' --exclude-dir=.lake .; then
  echo "native_decide is not allowed (the kernel must decide concrete statements)" >&2
  exit 1
fi

step "axioms of the theorems"
axioms=$($lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean Axioms.lean)
echo "$axioms"
# --count is the number of `#print axioms` lines of Axioms.lean. No proof here may trust the
# compiler (Lean.ofReduceBool).
python3 -I ../../scripts/check-axioms.py check --count 35 <<<"$axioms"

step "code generation (rust, wgsl, vectors, manifest)"
gen() { $lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake exe generate "$@"; }
gen rust > out/f32_array_program.rs
gen wgsl > out/f32_array_program.wgsl
gen vectors > out/vectors.txt
gen manifest > out/manifest.json
for f in out/f32_array_program.rs out/f32_array_program.wgsl out/vectors.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done

step "rustc compiles the emitted Rust (printed from the Rust AST; shared checker, full library build)"
bash "$checker" rust out out/f32_array_program.rs
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"

step "naga validates the emitted WGSL (printed from the WGSL AST; shared checker)"
bash "$checker" wgsl out/f32_array_program.wgsl
python3 "$tc" set "$rec" naga-cli "$(naga --version)"

step "square roots in the printed rewritten R and D: 12 each (H4); on the unrewritten R the count fails (C9)"
# The number of square roots in the printed text of one function: Rust .sqrt(), WGSL sqrt(.
count_sqrt() {
  local lang="$1" name="$2" pattern
  if [ "$lang" = rust ]; then pattern='.sqrt()'; else pattern='sqrt('; fi
  gen "fn-$lang" "$name" > "out/fn_${lang}_$name.txt"
  grep -oF "$pattern" "out/fn_${lang}_$name.txt" | wc -l
}
# Succeeds when the function has 12 square roots in both texts, and records the counts.
twelve() {
  local name="$1" ok=0 lang n
  for lang in rust wgsl; do
    n=$(count_sqrt "$lang" "$name")
    python3 "$tc" set "$rec" "sqrt.$lang.$name" "$n"
    echo "$name, $lang: $n square roots"
    [ "$n" -eq 12 ] || ok=1
  done
  return "$ok"
}
twelve oklab_r_rw || { echo "the rewritten R does not print 12 square roots" >&2; exit 1; }
twelve oklab_d_rw || { echo "the rewritten D does not print 12 square roots" >&2; exit 1; }
if twelve oklab_r; then
  echo "C9: the count accepted the unrewritten R" >&2
  exit 1
fi
echo "C9: the count rejects the unrewritten R"

step "Lean vectors against an independent Python implementation; a changed copy is rejected (C8)"
python3 -I check_vectors.py out/vectors.txt | tee out/check_vectors.log
python3 "$tc" grab "$rec" python.oklab out/check_vectors.log '^Lean vectors equal to the Python implementation: ([0-9]+) oklab lines'
python3 "$tc" grab "$rec" python.div out/check_vectors.log '^Lean vectors equal to the Python implementation: .* and ([0-9]+) div lines'
python3 "$tc" grab "$rec" python.mismatched out/check_vectors.log '^Lean vectors equal to the Python implementation: .* div lines, ([0-9]+) mismatched$'
# C8: the lowest bit of the first output (L) of the third colour flipped.
python3 -I -c 'import sys
lines = open(sys.argv[1]).read().split("\n")
w = lines[2].split()
w[4] = "%08x" % (int(w[4], 16) ^ 1)
lines[2] = " ".join(w)
open(sys.argv[2], "w").write("\n".join(lines))' out/vectors.txt out/vectors_c8.txt
cmp -s out/vectors.txt out/vectors_c8.txt && { echo "the C8 copy did not change the vectors" >&2; exit 1; }
if python3 -I check_vectors.py out/vectors_c8.txt > out/check_vectors_c8.log 2>&1; then
  echo "C8: check_vectors.py accepted a changed bit" >&2
  exit 1
fi
cat out/check_vectors_c8.log
grep -q ', 1 mismatched$' out/check_vectors_c8.log || { echo "C8: not exactly one mismatch" >&2; exit 1; }
python3 "$tc" grab "$rec" c8.mismatched out/check_vectors_c8.log ', ([0-9]+) mismatched$'

step "the compiled Rust functions against the Lean vectors (H5, H8); C2's mutant in place of the rewrite must differ (C7)"
mkdir -p out/opt
rustc --edition=2021 -C opt-level=3 --crate-type rlib out/f32_array_program.rs -o out/opt/libf32_array_program.rlib
rustc --edition=2021 -Dwarnings -C opt-level=3 check_bits.rs \
  --extern f32_array_program=out/opt/libf32_array_program.rlib -o out/check_bits
./out/check_bits out/vectors.txt | tee out/check_bits.log
python3 "$tc" grab-all "$rec" bits. out/check_bits.log \
  '^(?P<key>oklab|div): (?P<inputs>[0-9]+) inputs, (?P<compared>[0-9]+) results compared, (?P<nan>[0-9]+) NaN on both sides, (?P<mismatched>[0-9]+) mismatched$'
set +e
./out/check_bits out/vectors.txt --assoc-mutant > out/check_bits_c7.log 2>&1
rc=$?
set -e
cat out/check_bits_c7.log
if [ "$rc" -ne 1 ] || ! grep -qE '^assoc \(assoc_mutant\): [0-9]+ triples, [1-9][0-9]* differ from assoc, the first differs$' out/check_bits_c7.log; then
  echo "C7: the bits check did not reject C2's mutant on the first input (exit code $rc)" >&2
  exit 1
fi
python3 "$tc" grab-all "$rec" c7. out/check_bits_c7.log \
  '^assoc \((?P<key>assoc_mutant)\): (?P<triples>[0-9]+) triples, (?P<differ>[0-9]+) differ from assoc, the first differs$'

step "records/rust-check.json: the SHA-256 of the vectors and of the observed bits match this run"
./out/check_bits out/vectors.txt --dump > out/check_bits_dump.log
python3 -I -c '
import hashlib, json, sys
rec = json.load(open(sys.argv[1]))
vec = hashlib.sha256(open(sys.argv[2], "rb").read()).hexdigest()
obs = [l for l in open(sys.argv[3]).read().split("\n") if l.startswith("observed ")]
got = {"vectors_sha256": vec, "observed_lines": len(obs),
       "observed_sha256": hashlib.sha256(("\n".join(obs) + "\n").encode()).hexdigest()}
bad = [k for k in got if rec[k] != got[k]]
for k in got:
    print(k, got[k], "matches the record" if k not in bad else "differs from the record " + str(rec[k]))
sys.exit(1 if bad else 0)' records/rust-check.json out/vectors.txt out/check_bits_dump.log

step "tested claims: the manifest states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong number of compared results must fail.
n=$(sed -n 's/^oklab: [0-9]* inputs, \([0-9]*\) results compared.*/\1/p' out/check_bits.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json cpu_matches_vectors \
  "$n results compared" "$((n + 1)) results compared"

current=""
echo "All f32-array-program checks passed."
