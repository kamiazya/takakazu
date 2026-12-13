#!/usr/bin/env bash
# Run the checks of the derive-rayleigh experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the self-test of the shared checker of emitted code (scripts/check-generated.sh),
# build evident-std and the shared evidentc library each on its own, the module with a named
# rewritten Ir.F32Program (Evidentc/Ir/F32Rewrite.lean) elaborated under a bound of 3 GiB of
# resident memory (with the negative control that evaluating that rewrite in the kernel exceeds
# it), fetch the mathlib
# build cache, build the DeriveRayleigh library and the Binary32Real package it requires
# (experiments/binary32-real; checks the proofs), axioms of the
# theorems, code generation (rust, wesl, manifest), the static cost of the emitted function
# against the committed cost.json (scripts/cost-check.py, with its negative control), the
# record of the exact f32 rewrites against the declarations of the emitted code
# (scripts/rewrites-check.py, with its negative control), rustc on the emitted Rust and naga on
# the emitted WESL (through the shared checker), the same for an f32 example program of the
# shared IR that uses every f32 construct (`generate f32-example`), the requirement checker
# (`generate check`, and `generate f32-example check` for a control model with no error
# bound), edge_cpu.rs (sampled and edge inputs, and every f32 input from 1 to 10^6
# against the proven error bound), and reference_cpu.rs (a hand-written powi reference,
# built as a release and a debug build, one claim per build profile; the results compared under
# bit equality up to NaN, scripts/f32_results.rs, with the counts of NaN results, and a negative
# control of that equality).
#
# Building the generator executable compiles the C code of every mathlib module it
# imports; without a warm .lake directory this takes more than ten minutes.
# Last, tested claims: the manifest must state what these checks observe (tool versions,
# counts; out/tested-claims.json) and the committed record of
# experiments/gpu-conformance/run-rayleigh.sh (records/rayleigh.json), by
# scripts/tested-claims.py verify with the rules in tested-claims.txt; a copy with a wrong
# count must fail that verification.
#
# Usage: bash experiments/derive-rayleigh/check.sh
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
# fails with exit code 127 if either is missing, before the long mathlib build.
for tool in lake; do
  command -v "$tool" >/dev/null || { echo "FAIL: required tool not found: $tool" >&2; exit 127; }
done

# The shared checker of emitted Rust and WGSL; see its header for the modes.
checker=../../scripts/check-generated.sh
# What the checks observe, for the tested claims of the manifest (scripts/tested-claims.py).
tc=../../scripts/tested-claims.py
rec=out/tested-claims.json
mkdir -p out
rm -f "$rec"

step "shared checker self-test: rustc and naga present, a u32 shift by 32 rejected in Rust and WGSL"
bash "$checker" self-test out/check-generated-self-test

step "lake build of evident-std alone (std/, Lean core only)"
# The model-facing standard library, built as its own package, so it cannot use the
# generator or anything (such as mathlib) that only an experiment requires.
(cd ../../std && lake build)

step "lake build of the shared evidentc library alone (repository root, no mathlib)"
# Builds the library as its own package, so it cannot use anything (such as mathlib) that
# only an experiment requires. Its #guard test vectors run during this build.
(cd ../.. && lake build)

# The memory bound of the Lean processes of the next two steps: 3 GiB of resident memory per
# process, with 64 GiB of virtual memory against a runaway allocation (scripts/lean-mem.py, which
# stops the command as soon as one of its processes is over the resident bound; in KiB).
# `Evidentc.Ir.sumOfPowersRewritten` names the rewrite of an `Ir.F32Program` and theorems state
# facts about the name; with a rewrite whose first component the kernel could only reach by
# evaluating the whole rewrite, checking them took a peak of 5.7 GB.
rss_kib=3145728
vm_kib=67108864
lean_mem="python3 -I $PWD/../../scripts/lean-mem.py"
step "named rewrite of an Ir.F32Program: Evidentc/Ir/F32Rewrite.lean elaborated under $((rss_kib / 1048576)) GiB of resident memory"
# A cached build would skip the module; elaborate it again under the bound.
(cd ../.. && $lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean Evidentc/Ir/F32Rewrite.lean)

step "memory bound has teeth: deciding sumOfPowersRewritten.checked by evaluation in the kernel exceeds it"
cat > out/kernel-decide.lean <<'LEAN'
import Evidentc.Ir.F32Rewrite
example : Evidentc.Ir.sumOfPowersRewritten.checked = true := by decide +kernel
LEAN
# Exit code 3 and its line: lean-mem.py stopped the command over the resident bound.
control=0
(cd ../.. && $lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean "experiments/derive-rayleigh/out/kernel-decide.lean") \
  > out/kernel-decide.log 2>&1 || control=$?
if [ "$control" -eq 0 ]; then
  echo "decide +kernel on sumOfPowersRewritten.checked succeeded within the bound; the negative control has no teeth" >&2
  exit 1
fi
if [ "$control" -ne 3 ] || ! grep -q "^lean-mem: the largest process used .* over the bound" out/kernel-decide.log; then
  cat out/kernel-decide.log >&2
  echo "decide +kernel on sumOfPowersRewritten.checked failed (exit code $control), but not by exceeding the resident bound" >&2
  exit 1
fi

step "lake exe cache get (mathlib build cache)"
# The download of the cache tool (leantar) has failed transiently in CI with a short non-archive
# response; a failed download leaves a broken archive that the next attempt would reuse. Retry
# up to three times, removing that archive before each retry.
mathlib_cache="${XDG_CACHE_HOME:-$HOME/.cache}/mathlib"
for attempt in 1 2 3; do
  if lake exe cache get; then break; fi
  if [ "$attempt" = 3 ]; then echo "lake exe cache get failed 3 times" >&2; exit 1; fi
  rm -f "$mathlib_cache"/leantar-*.tar.gz
  echo "lake exe cache get failed; retrying in $((attempt * 20))s" >&2
  sleep $((attempt * 20))
done

step "lake build (checks the proofs)"
lake build

step "axioms of the theorems"
axioms=$(lake env lean Axioms.lean)
echo "$axioms"
python3 -I ../../scripts/check-axioms.py check --count 55 <<<"$axioms"

step "code generation (rust, wesl, manifest)"
mkdir -p out
lake exe generate rust > out/rayleigh.rs
lake exe generate wesl > out/rayleigh.wesl
lake exe generate manifest > out/manifest.json
for f in out/rayleigh.rs out/rayleigh.wesl out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done

step "static cost: the committed cost.json equals the generator's (scripts/cost-check.py)"
lake exe generate cost > out/cost.json
python3 ../../scripts/cost-check.py cost.json out/cost.json out/manifest.json

step "rewrites: the member rewrites of the manifest names the declarations of the emitted code"
# The exact f32 rewrite (Evidentc.Ir.F32Program.rewrite) shares lambda_um * lambda_um as cse_0;
# the record must name exactly the cse_ declarations of the emitted Rust and WGSL.
python3 ../../scripts/rewrites-check.py out/manifest.json out/rayleigh.rs out/rayleigh.wesl
grep -qF '"rayleigh": {"fold_constants": 0, "share_subexpression": 1, "bound": ["cse_0"], "rounding": "unchanged"}' \
  out/manifest.json || { echo "out/manifest.json does not record the shared square of rayleigh" >&2; exit 1; }
# Negative control: a manifest that records one shared subexpression fewer for rayleigh must
# fail against the emitted code.
python3 - out/manifest.json out/rewrites-teeth.json <<'PY'
import json, sys
m = json.load(open(sys.argv[1]))
r = m["rewrites"]["rayleigh"]
assert r["bound"], "rayleigh has no shared subexpression"
r["bound"].pop()
r["share_subexpression"] -= 1
json.dump(m, open(sys.argv[2], "w"), indent=2)
PY
if python3 ../../scripts/rewrites-check.py out/rewrites-teeth.json out/rayleigh.rs out/rayleigh.wesl \
    > out/rewrites-teeth.log 2>&1; then
  cat out/rewrites-teeth.log >&2
  echo "rewrites-check.py accepted a manifest that records one shared subexpression fewer" >&2
  exit 1
fi
grep -q 'the manifest records' out/rewrites-teeth.log \
  || { cat out/rewrites-teeth.log >&2; echo "rewrites-check.py failed for another reason" >&2; exit 1; }
echo "rewrites-check.py rejects a manifest with one shared subexpression fewer"

step "rustc compiles the emitted Rust (shared checker, full library build)"
bash "$checker" rust out out/rayleigh.rs

step "naga validates the emitted WESL as WGSL (shared checker)"
bash "$checker" wgsl out/rayleigh.wesl

step "f32 example of the shared IR (+, -, *, /, literal, u32 to f32, power, u32 statements, f32 let): rustc and naga"
# The Rayleigh function uses only *, /, a power and literals; this program, lowered with the same
# shared checked lowerings, covers the other f32 constructs (DeriveRayleigh/F32Example.lean).
lake exe generate f32-example rust > out/f32_example.rs
lake exe generate f32-example wesl > out/f32_example.wesl
# The printed text must hold every construct, so a smaller example cannot pass unnoticed.
for pattern in ') + (' ') - (' ') * (' ') / (' ' as f32)' 'let mut t = ' 't = t.wrapping_add(' \
  '    let v: f32 = (t as f32) * (w);' ' - (v)' '(((v) * (v)) * (v)) + ('; do
  grep -qF -- "$pattern" out/f32_example.rs \
    || { echo "out/f32_example.rs does not contain: $pattern" >&2; exit 1; }
done
for pattern in ') + (' ') - (' ') * (' ') / (' '(f32(t))' '(f32(a >> 8u))' 'var t = ' 't = t + (' \
  '    let v: f32 = (f32(t)) * (w);' ' - (v)' '(((v) * (v)) * (v)) + ('; do
  grep -qF -- "$pattern" out/f32_example.wesl \
    || { echo "out/f32_example.wesl does not contain: $pattern" >&2; exit 1; }
done
bash "$checker" rust out out/f32_example.rs
bash "$checker" wgsl out/f32_example.wesl

step "generate check: proven requirements are met, unmet ones fail, the control model has no bound"
# Requirements whose claims are proven must be met (exit code 0), including the bound on
# the f32 error (DeriveRayleigh.sky_f32_error).
lake exe generate check real_model_equivalence=proven,bounded_numeric_error=proven
# expect_unmet LOG CLAIM_LINE ARGS...: the checker must refuse, with exit code exactly 1,
# report exactly one unmet requirement, and that line must be CLAIM_LINE. This asserts an
# expected failure; it does not turn an unmet requirement into a pass.
expect_unmet() {
  local log="$1" line="$2"
  shift 2
  set +e
  lake exe generate "$@" > "$log" 2>&1
  local rc=$?
  set -e
  cat "$log"
  local unmet
  unmet=$(grep -c '^  [a-z_]*: required' "$log" || true)
  if [ "$rc" -ne 1 ] || ! grep -q '^requirements unmet:' "$log" || [ "$unmet" -ne 1 ] \
    || ! grep -qF "$line" "$log"; then
    echo "generate $* did not report exactly '$line' as unmet with exit code 1 (exit code $rc)" >&2
    exit 1
  fi
}
# The README's example: the bound is met, finiteness on every positive input is refuted.
expect_unmet out/check_unmet.log 'finite_on_positive_inputs: required tested, actual refuted' \
  check real_model_equivalence=proven,bounded_numeric_error=proven,finite_on_positive_inputs=tested
# The control: the f32 example program has no established bound, so the same requirement
# fails for it.
expect_unmet out/check_control.log 'bounded_numeric_error: required proven, actual unknown' \
  f32-example check bounded_numeric_error=proven
echo "generate check: bounded_numeric_error met for rayleigh, unmet for the control (exit code 1), as expected"
# Claims per build profile: the debug claim is met, the release claim is refuted, and a
# requirement that names no build profile finds no claim.
lake exe generate check powi_reference_bits_debug=tested,powi_reference_within_bound_release=tested,powi_reference_within_bound_debug=tested
expect_unmet out/check_release.log 'powi_reference_bits_release: required tested, actual refuted' \
  check powi_reference_bits_debug=tested,powi_reference_bits_release=tested
set +e
lake exe generate check powi_reference_bits=tested > out/check_profile_free.log 2>&1
rc=$?
set -e
cat out/check_profile_free.log
if [ "$rc" -ne 1 ] || ! grep -qx '  powi_reference_bits: no such claim' out/check_profile_free.log; then
  echo "a requirement without a build profile was not reported as 'no such claim' (exit code $rc)" >&2
  exit 1
fi
grep -qF '"claim": "powi_reference_bits_release", "target": "rust", "layer": "execution", "status": "refuted", "build_profile": "release"' out/manifest.json \
  || { echo "out/manifest.json does not list powi_reference_bits_release with its build profile" >&2; exit 1; }
echo "generate check: one claim per build profile, a requirement without one unmet, as expected"

step "edge_cpu.rs: 11 visible wavelengths, edge inputs, every input from 1 to 10^6"
rustc --edition=2021 -Dwarnings -O edge_cpu.rs -o out/edge_cpu
./out/edge_cpu | tee out/edge_cpu.txt
visible=$(grep -cE '^[0-9]+,' out/edge_cpu.txt || true)
[ "$visible" -eq 11 ] || { echo "expected 11 visible wavelengths, got $visible" >&2; exit 1; }
if grep -E '^[0-9]+,' out/edge_cpu.txt | grep -qiE 'inf|nan'; then
  echo "a visible wavelength gave a non-finite value" >&2
  exit 1
fi
echo "visible wavelengths: 11 / 11 finite"
# Claim finite_on_visible_band: the number of visible wavelengths with a finite value.
finite=$(grep -E '^[0-9]+,' out/edge_cpu.txt | grep -cviE 'inf|nan' || true)
python3 "$tc" set "$rec" visible.finite "$finite"
# The refutation of finite_on_positive_inputs: some positive input gives a non-finite value.
grep -q '^edge,min_subnormal,.*,finite=false$' out/edge_cpu.txt \
  || { echo "expected the smallest subnormal input to give a non-finite value" >&2; exit 1; }
echo "edge min_subnormal: non-finite, as the refuted claim states"
# Claim rust_error_within_bound: every f32 input from 1 to 10^6 within the proven bound.
grep -qE '^exhaustive,count=166994945,over_bound=0,' out/edge_cpu.txt \
  || { echo "expected 166994945 inputs in [1, 10^6], none over the bound" >&2; exit 1; }
echo "inputs 1 to 10^6: 166994945 / 166994945 within the proven bound"
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"
python3 "$tc" grab "$rec" edge.count out/edge_cpu.txt '^exhaustive,count=([0-9]+),over_bound=0,'
max_rel=$(sed -n 's/^exhaustive,.*,max_rel_over_u=//p' out/edge_cpu.txt)
python3 "$tc" set "$rec" edge.max_rel_over_u "$(printf '%.2f' "$max_rel")"

step "reference_cpu.rs: a powi reference in a release and a debug build"
# The 1000 wavelengths 1, 2, ..., 1000 nm, written as constants.
{
  echo '{'
  for nm in $(seq 1 1000); do
    echo "    constants.add($nm.0, reference($nm.0), rayleigh::rayleigh($nm.0));"
  done
  echo '}'
} > out/reference_constants.rs
rustc --edition=2021 -Dwarnings -C opt-level=3 reference_cpu.rs -o out/reference_cpu_release
rustc --edition=2021 -Dwarnings -C opt-level=0 -C debug-assertions=on -C overflow-checks=on \
  reference_cpu.rs -o out/reference_cpu_debug
for profile in release debug; do
  ./out/reference_cpu_$profile | tee out/reference_cpu_$profile.txt
  # Claims powi_reference_within_bound_<profile>, and the run-time half of
  # powi_reference_bits_<profile>.
  grep -qx 'runtime,count=166994945,differ=0,nan=0,nan_differ=0,reference_over_bound=0' out/reference_cpu_$profile.txt \
    || { echo "$profile: expected the same bits, no NaN and the bound on every input from 1 to 10^6" >&2; exit 1; }
done
# Claim powi_reference_bits_release (refuted): 455 of the 1000 constants differ. The count
# depends on rustc/LLVM and the target (pinned by ci.json's rust-toolchain, x86_64); when the
# pin is raised, update this count and the claim's evidence and scope in Main.lean.
grep -qx 'constants,count=1000,differ=455,nan=0,nan_differ=0,reference_over_bound=0' out/reference_cpu_release.txt \
  || { echo "release: expected 455 of 1000 constant wavelengths to differ, within the bound" >&2; exit 1; }
# Claim powi_reference_bits_debug (tested): none of them differs.
grep -qx 'constants,count=1000,differ=0,nan=0,nan_differ=0,reference_over_bound=0' out/reference_cpu_debug.txt \
  || { echo "debug: expected the same bits at the 1000 constant wavelengths" >&2; exit 1; }
echo "powi reference: release differs at 455 / 1000 constants, debug at 0; no result NaN; both within the bound"
# The equality of scripts/f32_results.rs identifies NaNs and nothing else. Negative control: the
# debug build with the generated result of the first constant wavelength replaced by a NaN (a
# lowering that turned a value into a NaN) must count exactly one difference. No result above is
# a NaN, so the converse controls (a NaN for another NaN passes, a NaN against a value fails in
# the other order) cannot be made from these inputs; reference_cpu.rs runs the self-test of
# scripts/f32_results.rs, which checks them on boundary patterns, before it compares anything.
./out/reference_cpu_debug generated-to-nan | tee out/reference_cpu_control.txt
grep -qx 'constants,count=1000,differ=1,nan=0,nan_differ=0,reference_over_bound=0' out/reference_cpu_control.txt \
  || { echo "generated-to-nan: expected exactly one difference at the 1000 constant wavelengths" >&2; exit 1; }
echo "a generated result changed to a NaN is counted as one difference"
for profile in release debug; do
  python3 "$tc" grab-all "$rec" "$profile." out/reference_cpu_$profile.txt \
    '^(?P<key>runtime|constants),count=(?P<count>[0-9]+),differ=(?P<differ>[0-9]+),nan=(?P<nan>[0-9]+),nan_differ=(?P<nan_differ>[0-9]+),reference_over_bound=(?P<over>[0-9]+)$'
done

step "tested claims: the manifest states what the checks above and the record of run-rayleigh.sh observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the constant wavelengths that differ must fail.
n=$(python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["release.constants.differ"])' "$rec")
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json powi_reference_bits_release \
  "differ at $n of" "differ at $((n + 1)) of"
# and with a wrong count of the NaN results of the debug build.
m=$(python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["debug.runtime.nan"])' "$rec")
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json powi_reference_bits_debug \
  "and $m of the run-time results were NaN" "and $((m + 1)) of the run-time results were NaN"

current=""
echo "All derive-rayleigh checks passed."
