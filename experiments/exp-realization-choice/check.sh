#!/usr/bin/env bash
# Run the checks of the exp-realization-choice experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed and exit
# with a nonzero code.
#
# Steps: evident-std and the shared evidentc library each on its own (the library under a bound
# of 3 GiB of resident memory); the proofs of this package (with mathlib, assumed-ops and
# binary32-real, without the bound: mathlib's build cannot create its threads under it); no
# native_decide; the axioms of the theorems; generation (both rows by name, the met requests, the
# refused requests, the manifests); rustc and naga on the emitted code; the manifests of six
# choices against the emitted text, with controls 1 and 3; the selector on the command line, with
# control 4; the compiled rows against the Lean vectors; the oracle comparison of H11 against
# Python's decimal module, with control 5 (the native row stated at 1u) and the checker's own
# controls; the requirement check; and the tested claims, with a negative control.
#
# The timing (run-timing.sh) is run by hand; nothing here depends on it.
#
# Usage: bash experiments/exp-realization-choice/check.sh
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

mkdir -p out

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

step "lake build (checks the proofs, with mathlib, assumed-ops and binary32-real; no memory bound)"
lake build

step "no native_decide in the sources"
if grep -rn "native_decide" --include='*.lean' --exclude-dir=.lake .; then
  echo "native_decide is not allowed (the kernel must decide concrete statements)" >&2
  exit 1
fi

step "axioms of the theorems"
axioms=$(lake env lean Axioms.lean)
echo "$axioms"
python3 -I ../../scripts/check-axioms.py check --count 47 <<<"$axioms"

checker=../../scripts/check-generated.sh
tc=../../scripts/tested-claims.py
rec=out/tested-claims.json
rm -f "$rec"
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"
gen() { lake exe generate "$@"; }

step "code generation: both rows by name, the met requests, the manifests and the vectors"
gen rust name native > out/erc_native.rs
gen rust name polynomial > out/erc_poly.rs
gen rust 30 assumed-allowed > out/erc_rust_30_assumed.rs
gen rust 30 proven-only > out/erc_rust_30_proven.rs
gen rust 22 assumed-allowed > out/erc_rust_22_assumed.rs
gen wesl name native > out/erc_native.wesl
gen wesl name polynomial > out/erc_poly.wesl
gen vectors > out/vectors.txt
gen manifest > out/manifest.json
for f in out/erc_native.rs out/erc_poly.rs out/erc_rust_30_assumed.rs out/erc_rust_30_proven.rs \
  out/erc_rust_22_assumed.rs out/erc_native.wesl out/erc_poly.wesl out/vectors.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
# The native rows call the target's exp; the polynomial rows do not.
grep -qF 'let ex: f32 = y.exp();' out/erc_native.rs || { echo "out/erc_native.rs does not call y.exp()" >&2; exit 1; }
grep -qF 'let ex: f32 = exp(y);' out/erc_native.wesl || { echo "out/erc_native.wesl does not call exp(y)" >&2; exit 1; }
grep -qF 'y.exp()' out/erc_rust_30_assumed.rs || { echo "rust 30 assumed-allowed did not choose native" >&2; exit 1; }
for f in out/erc_poly.rs out/erc_poly.wesl out/erc_rust_30_proven.rs; do
  if grep -qE '(\.exp\(\)|[^_a-z.]exp\()' <(grep -v '^ *//' "$f"); then
    echo "$f calls exp" >&2
    exit 1
  fi
done

step "refused requests: generate exits with 1 and prints the diagnostics of both rows"
for r in "rust 20 assumed-allowed" "wesl 100 assumed-allowed"; do
  set +e
  # shellcheck disable=SC2086
  gen $r > out/refused.txt 2>&1
  rc=$?
  set -e
  cat out/refused.txt
  [ "$rc" = 1 ] && grep -q '^refused$' out/refused.txt && grep -q '^  native: ' out/refused.txt \
    && grep -q '^  polynomial: ' out/refused.txt \
    || { echo "generate $r: exit code $rc, expected a refusal with exit code 1" >&2; exit 1; }
done

step "rustc compiles the emitted Rust (printed from the Rust AST; shared checker, full library build)"
bash "$checker" rust out out/erc_native.rs out/erc_poly.rs out/erc_rust_30_assumed.rs \
  out/erc_rust_30_proven.rs out/erc_rust_22_assumed.rs

step "naga validates the emitted WESL as WGSL (printed from the WGSL AST; shared checker)"
bash "$checker" wgsl out/erc_native.wesl out/erc_poly.wesl
python3 "$tc" set "$rec" naga-cli "$(naga --version | cut -d' ' -f2)"

step "the manifests of six choices against the emitted text; controls 1 and 3"
n=0
while IFS='|' read -r name req file; do
  # shellcheck disable=SC2086
  gen manifest $req > "out/manifest_$name.json"
  python3 -I check_manifest.py "out/manifest_$name.json" "$file"
  n=$((n + 1))
done <<'EOF'
rust_native|rust name native|out/erc_native.rs
rust_poly|rust name polynomial|out/erc_poly.rs
rust_30_assumed|rust 30 assumed-allowed|out/erc_rust_30_assumed.rs
rust_30_proven|rust 30 proven-only|out/erc_rust_30_proven.rs
wgsl_native|wgsl name native|out/erc_native.wesl
wgsl_poly|wgsl name polynomial|out/erc_poly.wesl
EOF
python3 "$tc" set "$rec" manifest.choices "$n"
# Control 3: the manifest of the mutant that drops the call.
gen manifest rust 30 assumed-allowed --mutant drop > out/manifest_drop.json
if python3 -I check_manifest.py out/manifest_drop.json out/erc_rust_30_assumed.rs; then
  echo "check_manifest.py accepted a manifest without the assumed call (control 3)" >&2
  exit 1
fi
# Control 1: the mutant that ignores the trust level chooses native under proven-only; the code of
# that choice is the native row's. The generator's code commands take no mutant, so the mutant's
# manifest is paired by hand with the native row's emitted text (out/erc_native.rs, from
# `generate rust name native`); the grep below checks that the mutant did choose native, so the
# pairing is the text of the mutant's choice.
gen select rust 30 proven-only --mutant ignore-trust | tee out/select_ignore_trust.txt
grep -q '^chosen native ' out/select_ignore_trust.txt || { echo "the mutant did not choose native" >&2; exit 1; }
gen manifest rust 30 proven-only --mutant ignore-trust > out/manifest_ignore_trust.json
if python3 -I check_manifest.py out/manifest_ignore_trust.json out/erc_native.rs; then
  echo "check_manifest.py accepted a proven-only choice that calls exp (control 1)" >&2
  exit 1
fi
echo "controls 1 and 3 detected"

step "the selector on the command line: refusals, and the fallback mutant (control 4)"
# The bound check: a choice for a requirement of N u must have a bound of at most N u.
bound_ok() { # REQUIREMENT_N SELECT_OUTPUT
  local b
  b=$(sed -n 's/^chosen [a-z]* bound \([0-9]*\) cost [0-9]*$/\1/p' "$2")
  [ -n "$b" ] && [ "$b" -le "$1" ]
}
for r in "rust 20 assumed-allowed" "rust 22 proven-only" "wgsl 100 assumed-allowed"; do
  set +e
  # shellcheck disable=SC2086
  gen select $r > out/select.txt
  rc=$?
  set -e
  cat out/select.txt
  [ "$rc" = 1 ] && [ "$(grep -c '^  [a-z]*: ' out/select.txt)" = 2 ] \
    || { echo "select $r: exit code $rc, expected a refusal of both rows" >&2; exit 1; }
done
gen select rust 30 assumed-allowed | tee out/select.txt
bound_ok 30 out/select.txt || { echo "select rust 30 assumed-allowed: bound above 30u" >&2; exit 1; }
gen select rust 20 assumed-allowed --mutant fallback | tee out/select_fallback.txt
if bound_ok 20 out/select_fallback.txt; then
  echo "the bound check accepted the fallback mutant's choice (control 4)" >&2
  exit 1
fi
echo "control 4 detected"

step "the compiled rows against the Lean vectors (bit equality up to NaN)"
rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern erc_native=out/liberc_native.rlib \
  --extern erc_poly=out/liberc_poly.rlib -o out/vectors_cpu
./out/vectors_cpu out/vectors.txt | tee out/vectors_cpu.log
python3 "$tc" grab-all "$rec" vectors. out/vectors_cpu.log \
  '^(?P<key>native|polynomial): (?P<compared>[0-9]+) results compared, (?P<nan>[0-9]+) both NaN \((?P<nan_differ>[0-9]+) of them with different bits\), (?P<mismatched>[0-9]+) mismatched$'
python3 "$tc" grab "$rec" vectors.none out/vectors_cpu.log '^polynomial without a Lean value: ([0-9]+) lines$'

step "H11: both rows against paper * wash * e^(-v k) to 60 digits (Python decimal)"
rustc --edition=2021 -Dwarnings -O oracle_cpu.rs --extern erc_native=out/liberc_native.rlib \
  --extern erc_poly=out/liberc_poly.rlib -o out/oracle_cpu
./out/oracle_cpu out/vectors.txt out/oracle.txt | tee out/oracle_inputs.log
python3 "$tc" grab "$rec" oracle.inputs out/oracle_inputs.log '^inputs: ([0-9]+) '
python3 "$tc" grab "$rec" oracle.from_vectors out/oracle_inputs.log '\(([0-9]+) from the vectors'
python3 "$tc" grab "$rec" oracle.random out/oracle_inputs.log ', ([0-9]+) pseudo-random\)$'
python3 -I check_oracle.py check out/oracle.txt | tee out/oracle.log
python3 "$tc" grab-all "$rec" oracle. out/oracle.log \
  '^(?P<key>native|polynomial): [0-9]+ inputs, (?P<outside>[0-9]+) outside [0-9]+u, largest error (?P<max_u>[0-9.]+) u$'
python3 "$tc" grab "$rec" oracle.reference.max out/oracle.log 'the largest difference ([0-9.]+) units of 2\^-53$'

step "control 5: the native row stated at 1u; the oracle checker's controls"
set +e
python3 -I check_oracle.py check out/oracle.txt 1 25 > out/oracle_1u.log
rc=$?
set -e
tail -n 3 out/oracle_1u.log
[ "$rc" = 1 ] || { echo "check_oracle.py accepted the native row at 1u (control 5)" >&2; exit 1; }
python3 "$tc" grab "$rec" control.native1.outside out/oracle_1u.log '^native: [0-9]+ inputs, ([0-9]+) outside 1u'
python3 -I check_oracle.py perturb-ref out/oracle.txt out/oracle_ref.txt 1000
if python3 -I check_oracle.py check out/oracle_ref.txt > out/oracle_ref.log 2>&1; then
  echo "check_oracle.py accepted a reference 2^-40 off" >&2
  exit 1
fi
grep -q '^mismatch: line 1000,' out/oracle_ref.log \
  || { cat out/oracle_ref.log >&2; echo "check_oracle.py failed for another reason" >&2; exit 1; }
python3 -I check_oracle.py perturb-poly out/oracle.txt out/oracle_poly.txt 1000 25
if python3 -I check_oracle.py check out/oracle_poly.txt > out/oracle_poly.log 2>&1; then
  echo "check_oracle.py accepted a polynomial result past 25u" >&2
  exit 1
fi
grep -q '^  polynomial outside 25u: line 1000:' out/oracle_poly.log \
  || { cat out/oracle_poly.log >&2; echo "check_oracle.py failed for another reason" >&2; exit 1; }
echo "check_oracle.py detects the row at 1u, a reference 2^-40 off and a result past 25u"

step "generate check: proven is refused for both rows' bounds; the polynomial channel's bound is met"
lake exe generate check channel_bound_polynomial=proven
for c in channel_error_bound_rust_native channel_error_bound_rust_polynomial; do
  set +e
  lake exe generate check "$c=proven" > out/check_unmet.log 2>&1
  rc=$?
  set -e
  cat out/check_unmet.log
  [ "$rc" = 1 ] && grep -qF "$c: required proven, actual assumed" out/check_unmet.log \
    || { echo "generate check $c=proven: exit code $rc, expected the refusal" >&2; exit 1; }
done

step "tested claims: the manifest states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
n=$(sed -n 's/^native: \([0-9]*\) inputs, .*/\1/p' out/oracle.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json oracle_cpu \
  "on $n inputs" "on $((n + 1)) inputs"

current=""
echo "All exp-realization-choice checks passed."
