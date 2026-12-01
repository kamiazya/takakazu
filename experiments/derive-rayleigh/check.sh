#!/usr/bin/env bash
# Run the checks of the derive-rayleigh experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the self-test of the shared checker of emitted code (scripts/check-generated.sh),
# build evident-std and the shared evidentc library each on its own, fetch the mathlib
# build cache, build the DeriveRayleigh library and the Binary32Real package it requires
# (experiments/binary32-real; checks the proofs), axioms of the
# theorems, code generation (rust, wesl, manifest), rustc on the emitted Rust and naga on
# the emitted WESL (through the shared checker), the same for an f32 example program of the
# shared IR that uses every f32 construct (`generate f32-example`), the requirement checker
# (`generate check`, and `generate f32-example check` for a control model with no error
# bound), and edge_cpu.rs (sampled and edge inputs, and every f32 input from 1 to 10^6
# against the proven error bound).
#
# Building the generator executable compiles the C code of every mathlib module it
# imports; without a warm .lake directory this takes more than ten minutes.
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
if echo "$axioms" | grep -q sorryAx; then
  echo "a theorem depends on sorryAx" >&2
  exit 1
fi
allowed='propext|Classical.choice|Quot.sound'
unexpected=$(echo "$axioms" | sed -n 's/.*depends on axioms: \[\(.*\)\]/\1/p' | tr ',' '\n' | tr -d ' ' | grep -Ev "^($allowed)$" || true)
if [ -n "$unexpected" ]; then
  echo "unexpected axioms: $unexpected" >&2
  exit 1
fi
reports=$(echo "$axioms" | grep -c -e 'depends on axioms' -e 'does not depend on any axioms' || true)
if [ "$reports" -ne 38 ]; then
  echo "expected axiom reports for 38 theorems, got $reports" >&2
  exit 1
fi

step "code generation (rust, wesl, manifest)"
mkdir -p out
lake exe generate rust > out/rayleigh.rs
lake exe generate wesl > out/rayleigh.wesl
lake exe generate manifest > out/manifest.json
for f in out/rayleigh.rs out/rayleigh.wesl out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done

step "rustc compiles the emitted Rust (shared checker, full library build)"
bash "$checker" rust out out/rayleigh.rs

step "naga validates the emitted WESL as WGSL (shared checker)"
bash "$checker" wgsl out/rayleigh.wesl

step "f32 example of the shared IR (+, -, *, /, literal, u32 to f32, power, u32 statements, f32 let): rustc and naga"
# The Rayleigh function uses only *, / and literals; this program, lowered with the same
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
# The refutation of finite_on_positive_inputs: some positive input gives a non-finite value.
grep -q '^edge,min_subnormal,.*,finite=false$' out/edge_cpu.txt \
  || { echo "expected the smallest subnormal input to give a non-finite value" >&2; exit 1; }
echo "edge min_subnormal: non-finite, as the refuted claim states"
# Claim rust_error_within_bound: every f32 input from 1 to 10^6 within the proven bound.
grep -qE '^exhaustive,count=166994945,over_bound=0,' out/edge_cpu.txt \
  || { echo "expected 166994945 inputs in [1, 10^6], none over the bound" >&2; exit 1; }
echo "inputs 1 to 10^6: 166994945 / 166994945 within the proven bound"

current=""
echo "All derive-rayleigh checks passed."
