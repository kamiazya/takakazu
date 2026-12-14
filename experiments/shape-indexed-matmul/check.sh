#!/usr/bin/env bash
# Run the checks of the shape-indexed-matmul experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the self-test of the shared checker of emitted code (scripts/check-generated.sh);
# evident-std and the shared evidentc library each on its own; the proofs, the concrete
# instances and the negative controls (decided by the kernel) and the generator (Lean core and
# evidentc, no mathlib, every Lean process under a bound of 3 GiB of resident memory); no
# native_decide and no sorry; axioms of the theorems (none may trust Lean.ofReduceBool), and
# every theorem that a proven claim of the manifest names must be among them; the negative
# control of the Lean types (negative/MismatchedProduct.lean must fail to elaborate with
# exactly one error, a missing HMul, at its last declaration); code generation (rust, wesl,
# vectors, manifest; `generate vectors` fails unless the program of each shape leaves the
# product of the model); the vectors against Python's int (check_vectors.py), and four
# vectors with a wrong product, which must each fail it with exactly one mismatch, at the
# added line; the static cost of the emitted functions against the committed cost.json
# (scripts/cost-check.py, with its negative control); rustc on the emitted Rust and naga on
# the emitted WESL (through the shared checker); the shape check of the generator (a
# mismatched pair of shapes prints nothing); the requirement checker (the proven claims met;
# const_generic_proven, which is unknown, unmet); the hand-written const-generic Rust
# (matrix.rs) and the emitted Rust against the vectors (vectors_cpu.rs); six mutated copies,
# four of matrix.rs and two of the emitted Rust, which must each make vectors_cpu.rs fail in
# exactly the comparisons that call the mutated function.
#
# Then the probes of the target type systems, whose outcomes are recorded as observed and
# pinned, each rejection with its number of errors and the locations of its diagnostics: rustc
# on a product of mismatched shapes (E0308; the matched product compiles and runs); rustc on
# flat storage [u32; R * C] and on a result type with R1 + R2 rows (rejected with a message
# that has no error code), on the same with the unstable feature and the bound it asks for
# (E0554, the only error), and on the alternative with an inline const assertion (the wrong
# use passes --emit=metadata and fails code generation with E0080; the right use compiles and
# runs; the wrong use in a generic function that nothing calls compiles); naga on a function
# with template parameters and on a runtime-sized array parameter (rejected), and on an array
# parameter whose length is an override declaration (accepted; naga's own WGSL output for it
# is rejected). A change of rustc or naga that changes one of these fails this check: the
# record of what is expressible is then out of date.
# Last, tested claims: the manifest must state what these checks observe (tool versions,
# counts, error codes; out/tested-claims.json), by scripts/tested-claims.py verify with the
# rules in tested-claims.txt; a copy with a wrong count must fail that verification.
#
# The emitted WGSL is validated, not run: there is no GPU run of this experiment.
#
# Usage: bash experiments/shape-indexed-matmul/check.sh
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

for tool in lake python3 rustc naga; do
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

step "lake build (checks the proofs, the concrete instances and the negative controls), every process under $((rss_kib / 1048576)) GiB of resident memory"
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake build

step "no native_decide and no sorry in the sources"
if grep -rnw -e "native_decide" -e "sorry" ShapeIndexedMatmul ShapeIndexedMatmul.lean Main.lean negative; then
  echo "native_decide and sorry are not allowed (the kernel must decide concrete statements)" >&2
  exit 1
fi

step "axioms of the theorems"
axioms=$($lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean Axioms.lean)
echo "$axioms"
# No proof here may trust the compiler (Lean.ofReduceBool).
python3 -I ../../scripts/check-axioms.py check --count 42 <<<"$axioms"

step "negative control of the Lean types: the product of a 2×3 and a 2×2 matrix does not elaborate"
python3 "$tc" set "$rec" lean "$($lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean --version | sed -n 's/^Lean (version \([0-9.]*\),.*/\1/p')"
# The file must fail with exactly one error, at line 13 (the last declaration; the product of
# matched shapes before it elaborates), a failure to synthesize HMul for the two types.
set +e
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean negative/MismatchedProduct.lean > out/negative-lean.log 2>&1
rc=$?
set -e
cat out/negative-lean.log
if [ "$rc" -ne 1 ] || [ "$(grep -cE 'error(\([^)]*\))?:' out/negative-lean.log)" -ne 1 ] \
  || ! grep -qE '^negative/MismatchedProduct.lean:13:[0-9]*: error(\(lean\.synthInstanceFailed\))?: failed to synthesize( instance of type class)?$' out/negative-lean.log \
  || ! grep -qF 'HMul (Matrix 2 3) (Matrix 2 2)' out/negative-lean.log; then
  echo "negative/MismatchedProduct.lean: expected exit code 1 and exactly one error, a missing HMul (Matrix 2 3) (Matrix 2 2) at line 13 (exit code $rc)" >&2
  exit 1
fi
python3 "$tc" set "$rec" negative.lean.errors "$(grep -cE 'error(\([^)]*\))?:' out/negative-lean.log)"
echo "negative/MismatchedProduct.lean: rejected at line 13, as expected"

step "code generation (rust, wesl, vectors, manifest)"
lake exe generate rust > out/shape_indexed_matmul.rs
lake exe generate wesl > out/shape_indexed_matmul.wesl
lake exe generate vectors > out/vectors.txt
lake exe generate manifest > out/manifest.json
for f in out/shape_indexed_matmul.rs out/shape_indexed_matmul.wesl out/vectors.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
# One function per shipped shape, on an array of the length of that shape.
grep -qxF 'pub fn matmul_2x3_3x2(state: &mut [u32; 16]) {' out/shape_indexed_matmul.rs || { echo "out/shape_indexed_matmul.rs: no matmul_2x3_3x2 on 16 words" >&2; exit 1; }
grep -qxF 'pub fn matmul_3x3_3x3(state: &mut [u32; 27]) {' out/shape_indexed_matmul.rs || { echo "out/shape_indexed_matmul.rs: no matmul_3x3_3x3 on 27 words" >&2; exit 1; }
grep -qxF 'fn matmul_2x3_3x2(state: ptr<function, array<u32, 16>>) {' out/shape_indexed_matmul.wesl || { echo "out/shape_indexed_matmul.wesl: no matmul_2x3_3x2 on 16 words" >&2; exit 1; }
grep -qxF 'fn matmul_3x3_3x3(state: ptr<function, array<u32, 27>>) {' out/shape_indexed_matmul.wesl || { echo "out/shape_indexed_matmul.wesl: no matmul_3x3_3x3 on 27 words" >&2; exit 1; }
# At least the 448 vectors of the manifest (the manifest and the record both come from the
# generator, so this number is pinned here).
[ "$(wc -l < out/vectors.txt)" -ge 448 ] || { echo "out/vectors.txt: fewer than 448 vectors" >&2; exit 1; }
# The input of the theorem kernel_example, as a vector.
grep -qxF '2 3 2 1 2 3 4 5 6 7 8 9 10 11 12 = 58 64 139 154' out/vectors.txt || { echo "out/vectors.txt: no vector of ShapeIndexedMatmul.kernel_example" >&2; exit 1; }

step "every theorem named by a proven claim is listed in Axioms.lean"
python3 - out/manifest.json Axioms.lean <<'PY'
import json, re, sys
manifest, axioms = sys.argv[1:]
listed = set(re.findall(r"^#print axioms (\S+)$", open(axioms).read(), re.M))
missing, named = [], 0
for c in json.load(open(manifest))["claims"]:
    if c["status"] != "proven":
        continue
    for name in re.findall(r"((?:ShapeIndexedMatmul|Evidentc)\.[A-Za-z0-9_.'?]+?)(?=[,; )]|$)", c["evidence"]):
        named += 1
        if name not in listed:
            missing.append(name)
if missing or named == 0:
    sys.exit(f"theorems named by proven claims but not in Axioms.lean: {missing} (named: {named})")
print(f"theorems named by proven claims, all in Axioms.lean: {named}")
PY

step "the vectors against Python's int (check_vectors.py)"
python3 check_vectors.py out/vectors.txt | tee out/check_vectors.log
python3 "$tc" grab "$rec" python.count out/check_vectors.log "^Lean vectors compared with Python's int: ([0-9]+), [0-9]+ mismatches\$"
python3 "$tc" grab "$rec" python.mismatches out/check_vectors.log "^Lean vectors compared with Python's int: [0-9]+, ([0-9]+) mismatches\$"

step "negative control: check_vectors.py rejects a product that is not reduced, the product in the other order, the column-major reading and a word off by one"
# One more line of the vectors, each with a wrong product: 65536 * 65536 as 2^32 (the model
# has 0); B * A in place of A * B (ShapeIndexedMatmul.mul_not_comm); the product of the
# column-major reading (ShapeIndexedMatmul.column_major_differs); and the last word of
# ShapeIndexedMatmul.kernel_example as 155 in place of 154. check_vectors.py must exit with 1
# and report exactly one mismatch, at the number of the added line.
planted=$(($(wc -l < out/vectors.txt) + 1))
controls=0
while IFS= read -r line; do
  { cat out/vectors.txt; echo "$line"; } > out/vectors_control.txt
  set +e
  python3 check_vectors.py out/vectors_control.txt > out/check_vectors_control.log 2>&1
  rc=$?
  set -e
  if [ "$rc" -ne 1 ] || ! grep -qE "^Lean vectors compared with Python's int: [0-9]+, 1 mismatches\$" out/check_vectors_control.log \
    || ! grep -qF "line $planted: " out/check_vectors_control.log \
    || [ "$(grep -c '^line [0-9]*: ' out/check_vectors_control.log)" -ne 1 ]; then
    cat out/check_vectors_control.log >&2
    echo "check_vectors.py did not report exactly one mismatch, at line $planted (exit code $rc): $line" >&2
    exit 1
  fi
  echo "check_vectors.py: one mismatch at line $planted (exit code 1), as expected: $line"
  controls=$((controls + 1))
done <<'LINES'
1 1 1 65536 65536 = 4294967296
2 2 2 1 2 3 4 0 1 1 0 = 3 4 1 2
2 2 2 1 2 3 4 5 6 7 8 = 23 31 34 46
2 3 2 1 2 3 4 5 6 7 8 9 10 11 12 = 58 64 139 155
LINES
[ "$controls" -eq 4 ] || { echo "expected 4 controls of the vectors, ran $controls" >&2; exit 1; }
python3 "$tc" set "$rec" python.controls "$controls"

step "static cost: the committed cost.json equals the generator's (scripts/cost-check.py)"
lake exe generate cost > out/cost.json
python3 ../../scripts/cost-check.py cost.json out/cost.json out/manifest.json

step "rustc compiles the emitted Rust (printed from the Rust AST; shared checker, full library build)"
bash "$checker" rust out out/shape_indexed_matmul.rs
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"

step "naga validates the emitted WESL as WGSL (printed from the WGSL AST; shared checker), and the function of a third shape"
lake exe generate wesl-shape 1 4 4 1 > out/matmul_1x4_4x1.wesl
grep -qxF 'fn matmul_1x4_4x1(state: ptr<function, array<u32, 9>>) {' out/matmul_1x4_4x1.wesl || { echo "out/matmul_1x4_4x1.wesl: no matmul_1x4_4x1 on 9 words" >&2; exit 1; }
bash "$checker" wgsl out/shape_indexed_matmul.wesl out/matmul_1x4_4x1.wesl
python3 "$tc" set "$rec" naga-cli "$(naga --version)"

step "shape check of the generator: 2×3 · 2×2 prints nothing, 2×3 · 3×2 prints the function of generate wesl"
set +e
lake exe generate wesl-shape 2 3 2 2 > out/mismatch.wesl 2> out/mismatch.log
rc=$?
set -e
cat out/mismatch.log
if [ "$rc" -ne 1 ] || [ -s out/mismatch.wesl ] \
  || ! grep -qxF 'shape mismatch: the left matrix has 3 columns and the right one 2 rows; nothing generated' out/mismatch.log; then
  echo "generate wesl-shape 2 3 2 2 did not refuse the shapes with exit code 1 and no output (exit code $rc)" >&2
  exit 1
fi
python3 "$tc" set "$rec" generator.mismatch.exit "$rc"
lake exe generate wesl-shape 2 3 3 2 > out/matched.wesl
python3 "$tc" set "$rec" generator.matched.exit 0
python3 - out/matched.wesl out/shape_indexed_matmul.wesl <<'PY'
import sys
one, both = (open(p).read() for p in sys.argv[1:])
if not one.startswith("fn matmul_2x3_3x2(") or one not in both:
    sys.exit("generate wesl-shape 2 3 3 2 is not the function matmul_2x3_3x2 of generate wesl")
print("generate wesl-shape 2 3 3 2: the function matmul_2x3_3x2 of generate wesl")
PY

step "generate check: the proven claims are met; const_generic_proven, which is unknown, is not"
lake exe generate check product_laws=proven,flat_agrees_with_indexed=proven,kernel_computes_product=proven,shape_check_in_generator=proven,lowered_denotes_model_rust=proven,lowered_denotes_model_wesl=proven,controls=proven
set +e
lake exe generate check product_laws=proven,const_generic_proven=proven > out/check_unmet.log 2>&1
rc=$?
set -e
cat out/check_unmet.log
if [ "$rc" -ne 1 ] || ! grep -qF 'const_generic_proven: required proven, actual unknown' out/check_unmet.log \
  || [ "$(grep -c '^  [a-z_0-9]*: required' out/check_unmet.log || true)" -ne 1 ]; then
  echo "generate check did not report exactly const_generic_proven as unmet with exit code 1 (exit code $rc)" >&2
  exit 1
fi
echo "generate check: const_generic_proven unmet (exit code 1), as expected"

step "the hand-written const-generic Rust (matrix.rs) and the emitted Rust against the vectors"
rustc --edition=2021 --crate-type lib -Dwarnings --crate-name matrix matrix.rs -o out/libmatrix.rlib
rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern matrix=out/libmatrix.rlib \
  --extern shape_indexed_matmul=out/libshape_indexed_matmul.rlib -o out/vectors_cpu
./out/vectors_cpu out/vectors.txt | tee out/vectors_cpu.log
python3 "$tc" grab "$rec" cpu.product out/vectors_cpu.log '^const-generic product: ([0-9]+) compared, [0-9]+ mismatches$'
python3 "$tc" grab "$rec" cpu.product.mismatches out/vectors_cpu.log '^const-generic product: [0-9]+ compared, ([0-9]+) mismatches$'
python3 "$tc" grab "$rec" cpu.identity out/vectors_cpu.log '^identity products: ([0-9]+) compared, [0-9]+ mismatches$'
python3 "$tc" grab "$rec" cpu.identity.mismatches out/vectors_cpu.log '^identity products: [0-9]+ compared, ([0-9]+) mismatches$'
python3 "$tc" grab "$rec" cpu.lowered.2x3 out/vectors_cpu.log '^lowered matmul_2x3_3x2: ([0-9]+) compared, [0-9]+ mismatches$'
python3 "$tc" grab "$rec" cpu.lowered.2x3.mismatches out/vectors_cpu.log '^lowered matmul_2x3_3x2: [0-9]+ compared, ([0-9]+) mismatches$'
python3 "$tc" grab "$rec" cpu.lowered.3x3 out/vectors_cpu.log '^lowered matmul_3x3_3x3: ([0-9]+) compared, [0-9]+ mismatches$'
python3 "$tc" grab "$rec" cpu.lowered.3x3.mismatches out/vectors_cpu.log '^lowered matmul_3x3_3x3: [0-9]+ compared, ([0-9]+) mismatches$'

step "negative control: six mutated copies, four of matrix.rs and two of the emitted Rust, fail vectors_cpu.rs in exactly the comparisons that call the mutated function"
# mutate NAME FILE LABELS FROM TO: a copy of FILE (matrix.rs or the emitted Rust) with the
# fixed text FROM, which must occur exactly once, replaced by TO; it must compile and make
# vectors_cpu exit with 1, with mismatches in exactly the comparisons LABELS, each written
# `label=count` with the number of mismatches observed for it (joined with `|`): those that
# call the mutated function. The product of matrix.rs is also called by the
# identity products.
mutants=0
mutate() {
  local name="$1" file="$2" labels="$3" dir="out/mutants/$1" code failed
  mkdir -p "$dir"
  cp matrix.rs "$dir/matrix.rs"
  cp out/shape_indexed_matmul.rs "$dir/shape_indexed_matmul.rs"
  python3 - "$4" "$5" "$dir/$file" <<'PY'
import sys
old, new, path = sys.argv[1:]
text = open(path).read()
if text.count(old) != 1:
    sys.exit(f"the text to mutate occurs {text.count(old)} times in {path}: {old}")
open(path, "w").write(text.replace(old, new))
PY
  rustc --edition=2021 --crate-type lib -Dwarnings --crate-name matrix "$dir/matrix.rs" -o "$dir/libmatrix.rlib"
  rustc --edition=2021 --crate-type lib -Dwarnings --crate-name shape_indexed_matmul "$dir/shape_indexed_matmul.rs" -o "$dir/libshape_indexed_matmul.rlib"
  rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern matrix="$dir/libmatrix.rlib" \
    --extern shape_indexed_matmul="$dir/libshape_indexed_matmul.rlib" -o "$dir/vectors_cpu"
  set +e
  "$dir/vectors_cpu" out/vectors.txt > "$dir/log" 2>&1
  code=$?
  set -e
  failed=$(sed -n 's/^\([a-z_0-9 -]*\): [0-9]* compared, \([1-9][0-9]*\) mismatches$/\1=\2/p' "$dir/log" | paste -sd'|' -)
  if [ "$code" != 1 ] || [ "$failed" != "$labels" ]; then
    cat "$dir/log" >&2
    echo "mutant $name: exit code $code with mismatches in '$failed', expected 1 with mismatches in exactly '$labels'" >&2
    exit 1
  fi
  mutants=$((mutants + 1))
  echo "mutant $name: mismatches in exactly: $failed"
}
# matrix.rs: the sum of the products is a difference.
mutate sum-as-difference matrix.rs 'const-generic product=434|identity products=882' 'acc = acc.wrapping_add(' 'acc = acc.wrapping_sub('
# matrix.rs: the left entry is read from column 0.
mutate left-column-0 matrix.rs 'const-generic product=305|identity products=752' 'self.0[i][l].wrapping_mul(' 'self.0[i][0].wrapping_mul('
# matrix.rs: the accumulator starts at 1.
mutate accumulator-1 matrix.rs 'const-generic product=448|identity products=896' 'let mut acc = 0u32;' 'let mut acc = 1u32;'
# matrix.rs: the diagonal of the identity is 2.
mutate identity-2 matrix.rs 'identity products=882' 'out[i][i] = 1;' 'out[i][i] = 2;'
# Emitted Rust: word 13 of matmul_2x3_3x2 multiplies w0 by w6 in place of w7.
mutate lowered-2x3-operand shape_indexed_matmul.rs 'lowered matmul_2x3_3x2=61' 'state[13] = w0.wrapping_mul(w7)' 'state[13] = w0.wrapping_mul(w6)'
# Emitted Rust: word 26 of matmul_3x3_3x3 is stored to word 25.
mutate lowered-3x3-store shape_indexed_matmul.rs 'lowered matmul_3x3_3x3=64' 'state[26] = ' 'state[25] = '
[ "$mutants" -eq 6 ] || { echo "expected 6 mutants, ran $mutants" >&2; exit 1; }
python3 "$tc" set "$rec" mutants.count "$mutants"

# The probes below record what the pinned tools report. probe_rustc KEY FILE ARGS...: compile
# negative/FILE.rs against matrix.rs with ARGS; the exit code is left in $rc and the distinct
# error codes of the diagnostics, in order, joined with `,`, or `none`, in $codes, and the
# number of errors that rustc counts (`aborting due to N previous error(s)`; 0 without that
# line) in $errors. All three are recorded under rust.KEY.
probe_rustc() {
  local key="$1" file="$2" log="out/probe-$1.log"
  shift 2
  set +e
  rustc --edition=2021 "$@" "negative/$file.rs" --extern matrix=out/libmatrix.rlib > "$log" 2>&1
  rc=$?
  set -e
  codes=$(sed -n 's/^error\[\(E[0-9]*\)\].*/\1/p' "$log" | sort -u | paste -sd, -)
  codes=${codes:-none}
  errors=$(sed -n 's/^error: aborting due to \([0-9]*\) previous errors\{0,1\}.*/\1/p' "$log")
  errors=${errors:-0}
  python3 "$tc" set "$rec" "rust.$key.errors" "$errors"
  python3 "$tc" set "$rec" "rust.$key.exit" "$rc"
  python3 "$tc" set "$rec" "rust.$key.codes" "$codes"
  echo "rustc on negative/$file.rs ($*): exit code $rc, errors: $errors, error codes: $codes"
}
# expect WHAT CONDITION...: fail with the log of the last probe unless the condition holds.
expect() {
  local what="$1"
  shift
  if ! "$@"; then
    cat "$log_of_probe" >&2
    echo "not observed: $what" >&2
    exit 1
  fi
}
# at LOCATION...: the log of the last probe reports each LOCATION (file:line:column) after
# rustc's `-->` or naga's `┌─`.
at() {
  local loc
  for loc in "$@"; do
    expect "a diagnostic at $loc" grep -qE "^ *(-->|┌─) $loc\$" "$log_of_probe"
  done
}

step "probe: rustc rejects the product of a Matrix<2, 3> and a Matrix<2, 2> with E0308; the matched product compiles and runs"
probe_rustc matched matched -o out/probe-matched
log_of_probe=out/probe-matched.log
expect "negative/matched.rs compiles" [ "$rc" -eq 0 ]
./out/probe-matched | tee out/probe-matched.out
grep -qxF 'matched product: [[58, 64], [139, 154]]' out/probe-matched.out || { echo "negative/matched.rs: not the product of ShapeIndexedMatmul.kernel_example" >&2; exit 1; }
probe_rustc mismatch mismatch -o out/probe-mismatch
log_of_probe=out/probe-mismatch.log
expect "negative/mismatch.rs rejected with exactly E0308" [ "$rc" -eq 1 ] 
expect "negative/mismatch.rs rejected with exactly E0308" [ "$codes" = "E0308" ]
expect "negative/mismatch.rs: one error" [ "$errors" -eq 1 ]
at negative/mismatch.rs:8:19
expect "the mismatch is reported as expected 3, found 2" grep -qF 'expected `3`, found `2`' "$log_of_probe"
probe_rustc mismatch.metadata mismatch --emit=metadata -o out/probe-mismatch.rmeta
log_of_probe=out/probe-mismatch.metadata.log
expect "negative/mismatch.rs rejected by the type checker alone with E0308" [ "$rc" -eq 1 ]
expect "negative/mismatch.rs rejected by the type checker alone with E0308" [ "$codes" = "E0308" ]
expect "negative/mismatch.rs: one error from the type checker alone" [ "$errors" -eq 1 ]
at negative/mismatch.rs:8:19

step "probe: rustc on flat storage [u32; R * C] and on a result type with R1 + R2 rows over const parameters"
generic_message='error: generic parameters may not be used in const operations'
probe_rustc flat flat_generic -o out/probe-flat
log_of_probe=out/probe-flat.log
expect "negative/flat_generic.rs rejected" [ "$rc" -eq 1 ]
expect "negative/flat_generic.rs rejected with a message without an error code" [ "$codes" = "none" ]
expect "negative/flat_generic.rs: $generic_message" grep -qxF "$generic_message" "$log_of_probe"
# One error for each of the two parameters.
expect "negative/flat_generic.rs: two errors" [ "$errors" -eq 2 ]
expect "negative/flat_generic.rs: both errors are that message" [ "$(grep -cxF "$generic_message" "$log_of_probe")" -eq 2 ]
at negative/flat_generic.rs:3:59 negative/flat_generic.rs:3:63
probe_rustc flat_feature flat_generic_feature -o out/probe-flat-feature
log_of_probe=out/probe-flat_feature.log
expect "negative/flat_generic_feature.rs rejected" [ "$rc" -eq 1 ]
expect "negative/flat_generic_feature.rs rejected with exactly E0554" [ "$codes" = "E0554" ]
expect "negative/flat_generic_feature.rs: one error" [ "$errors" -eq 1 ]
expect "negative/flat_generic_feature.rs: no error line without a code besides the count" [ "$(grep -c '^error: ' "$log_of_probe")" -eq 1 ]
at negative/flat_generic_feature.rs:5:1
probe_rustc concat concat_generic -o out/probe-concat
log_of_probe=out/probe-concat.log
expect "negative/concat_generic.rs rejected" [ "$rc" -eq 1 ]
expect "negative/concat_generic.rs rejected with a message without an error code" [ "$codes" = "none" ]
expect "negative/concat_generic.rs: $generic_message" grep -qxF "$generic_message" "$log_of_probe"
expect "negative/concat_generic.rs: two errors" [ "$errors" -eq 2 ]
expect "negative/concat_generic.rs: both errors are that message" [ "$(grep -cxF "$generic_message" "$log_of_probe")" -eq 2 ]
at negative/concat_generic.rs:6:17 negative/concat_generic.rs:6:22

step "probe: the alternative for a computed shape, a further const parameter with an inline const assertion"
probe_rustc concat_assert_ok concat_assert_ok -o out/probe-concat-assert-ok
log_of_probe=out/probe-concat_assert_ok.log
expect "negative/concat_assert_ok.rs compiles" [ "$rc" -eq 0 ]
./out/probe-concat-assert-ok | tee out/probe-concat-assert-ok.out
grep -qxF 'stacked rows: [[1, 2], [3, 4], [5, 6]]' out/probe-concat-assert-ok.out || { echo "negative/concat_assert_ok.rs: not the stacked rows" >&2; exit 1; }
probe_rustc concat_assert_bad.metadata concat_assert_bad --emit=metadata -o out/probe-concat-assert-bad.rmeta
log_of_probe=out/probe-concat_assert_bad.metadata.log
expect "negative/concat_assert_bad.rs passes the type checker alone" [ "$rc" -eq 0 ]
probe_rustc concat_assert_bad concat_assert_bad -o out/probe-concat-assert-bad
log_of_probe=out/probe-concat_assert_bad.log
expect "negative/concat_assert_bad.rs rejected at code generation" [ "$rc" -eq 1 ]
expect "negative/concat_assert_bad.rs rejected with exactly E0080" [ "$codes" = "E0080" ]
expect "the failed assertion is R == R1 + R2" grep -qF 'assertion failed: R == R1 + R2' "$log_of_probe"
expect "negative/concat_assert_bad.rs: one error" [ "$errors" -eq 1 ]
# The assertion in matrix.rs, and the call that instantiates the function.
at matrix.rs:50:13 negative/concat_assert_bad.rs:8:27
# A generic function that makes the same wrong use for every number of columns, and that
# nothing calls, is never instantiated: a full library build accepts it.
probe_rustc concat_assert_uninstantiated concat_assert_uninstantiated --crate-type lib -Dwarnings -o out/libprobe_uninstantiated.rlib
log_of_probe=out/probe-concat_assert_uninstantiated.log
expect "negative/concat_assert_uninstantiated.rs compiles as a library" [ "$rc" -eq 0 ]

# probe_naga KEY FILE [OUTPUT]: validate FILE with naga (and write OUTPUT); the exit code is
# left in $rc and recorded under wgsl.KEY.exit. The log has naga's colors removed.
probe_naga() {
  local key="$1" file="$2"
  shift 2
  log_of_probe="out/probe-$key.log"
  set +e
  naga --input-kind wgsl "$file" "$@" > "$log_of_probe.raw" 2>&1
  rc=$?
  set -e
  sed 's/\x1b\[[0-9;]*m//g' "$log_of_probe.raw" > "$log_of_probe"
  python3 "$tc" set "$rec" "wgsl.$key.exit" "$rc"
  echo "naga on $file: exit code $rc"
}

step "probe: naga on a function with template parameters, on a runtime-sized array parameter and on an array parameter whose length is an override declaration"
probe_naga generic_fn negative/generic_fn.wgsl
expect "negative/generic_fn.wgsl rejected by the parser" [ "$rc" -eq 1 ]
expect "negative/generic_fn.wgsl: expected (, found <" grep -qF 'error: expected `(`, found "<"' "$log_of_probe"
at negative/generic_fn.wgsl:2:10
probe_naga runtime_array negative/runtime_array_param.wgsl
expect "negative/runtime_array_param.wgsl rejected by the validator" [ "$rc" -eq 255 ]
expect "negative/runtime_array_param.wgsl: a type that can't be passed into functions" grep -qF "has a type that can't be passed into functions" "$log_of_probe"
# naga names this file without its directory.
at runtime_array_param.wgsl:3:1
probe_naga override_array negative/override_array_param.wgsl out/override_array_param.out.wgsl
expect "negative/override_array_param.wgsl accepted" [ "$rc" -eq 0 ]
expect "naga writes the parameter as array<N>" grep -qxF 'fn first(a: array<N>) -> u32 {' out/override_array_param.out.wgsl
probe_naga override_array.output out/override_array_param.out.wgsl
expect "naga's WGSL output for negative/override_array_param.wgsl rejected by its parser" [ "$rc" -eq 1 ]
expect "naga's WGSL output: Could not parse WGSL" grep -qF 'Could not parse WGSL' "$log_of_probe"
at out/override_array_param.out.wgsl:3:19

step "tested claims: the manifest states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the products must fail.
n=$(sed -n 's/^const-generic product: \([0-9]*\) compared.*/\1/p' out/vectors_cpu.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json const_generic_matches_model \
  "equals the model on the $n products" "equals the model on the $((n + 1)) products"

current=""
echo "All shape-indexed-matmul checks passed."
