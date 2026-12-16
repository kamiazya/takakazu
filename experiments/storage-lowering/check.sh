#!/usr/bin/env bash
# Run the checks of the storage-lowering experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the self-test of the shared checker of emitted code (scripts/check-generated.sh);
# evident-std and the shared evidentc library each on its own; the proofs (Lean core and
# evidentc, no mathlib, every Lean process under a bound of 3 GiB of resident memory); no
# native_decide;
# the axioms of the theorems (none may trust Lean.ofReduceBool). Then, for the shipped 8 x 8
# grid: code generation (the per-cell kernel, the mutant without the bounds check, the loop
# form in WGSL and Rust, vectors, manifest); the loop forms equal the ones shown in the README
# of experiments/wave-grid, whose program the wave program here copies, and a changed copy
# differs (same_as_wave_grid.py); the kernel has the bounds check and the mutant
# differs from it in those lines only; naga validates the three WGSL modules and rustc the
# Rust; the kernel evaluated in Lean against the loop program on the vectors, and the mutant
# differs; the negative controls are refused per cell and lowered in loop form. Scalar parameters
# in a uniform binding (PREREGISTRATION.md): the kernels of the wave step and the gather and four
# mutants (as-element added after the pre-registration), naga on them, the vectors against a
# Python implementation (and a changed copy), the kernels evaluated in Lean against the
# programs, and the mutants. naga and the
# Lean comparison also for grids of 3, 4, 5, 13 and 64 cells a side. Last, tested claims: the
# manifest must state what these checks observe (scripts/tested-claims.py verify, with
# tested-claims.txt and the committed GPU record), and copies with a wrong count must fail (also
# for the GPU run of the uniform entry points, PREREGISTRATION-uniform-gpu.md).
#
# Usage: bash experiments/storage-lowering/check.sh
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

step "lake build (checks the proofs and the generator), every process under $((rss_kib / 1048576)) GiB of resident memory"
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

dir=out/default
mkdir -p "$dir"
step "code generation for the shipped 8 x 8 grid (kernel, kernel-no-bounds, loop-wesl, rust, vectors, manifest)"
lake exe generate kernel > "$dir/wave_kernel.wgsl"
lake exe generate kernel-no-bounds > "$dir/wave_kernel_no_bounds.wgsl"
lake exe generate loop-wesl > "$dir/wave_loop.wesl"
lake exe generate rust > "$dir/wave_loop.rs"
lake exe generate vectors > "$dir/vectors.txt"
lake exe generate manifest > "$dir/manifest.json"
for f in "$dir"/wave_kernel.wgsl "$dir"/wave_kernel_no_bounds.wgsl "$dir"/wave_loop.wesl "$dir"/wave_loop.rs \
  "$dir"/vectors.txt "$dir"/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
python3 -c 'import json, sys; json.load(open(sys.argv[1]))' "$dir/manifest.json"

step "the loop forms equal the code shown in the README of experiments/wave-grid; a changed copy differs"
python3 -I same_as_wave_grid.py ../wave-grid/README.md "$dir/wave_loop.rs" "$dir/wave_loop.wesl" | tee "$dir/same.log"
python3 "$tc" grab "$rec" same.rust "$dir/same.log" 'wave_loop\.rs: equal to the rust block of wave-grid \(([0-9]+) lines\)$'
python3 "$tc" grab "$rec" same.wesl "$dir/same.log" 'wave_loop\.wesl: equal to the wgsl block of wave-grid \(([0-9]+) lines\)$'
# Negative control: the coefficient 0.2 changed to 0.21 in a copy of each form.
sed 's/(0\.2)/(0.21)/' "$dir/wave_loop.rs" > "$dir/wave_loop_changed.rs"
sed 's/(0\.2)/(0.21)/' "$dir/wave_loop.wesl" > "$dir/wave_loop_changed.wesl"
for changed in rs wesl; do
  if cmp -s "$dir/wave_loop.$changed" "$dir/wave_loop_changed.$changed"; then
    echo "the changed copy of wave_loop.$changed is not changed" >&2; exit 1
  fi
done
set +e
python3 -I same_as_wave_grid.py ../wave-grid/README.md "$dir/wave_loop_changed.rs" "$dir/wave_loop_changed.wesl" 2>/dev/null
changed_status=$?
set -e
[ "$changed_status" = 1 ] || { echo "the changed copies passed the comparison (exit $changed_status)" >&2; exit 1; }

step "the kernel has the bounds check and storage bindings; the mutant lacks only the check"
grep -qxF '    if (gid.x >= 6u) || (gid.y >= 6u) || (gid.z >= 1u) {' "$dir/wave_kernel.wgsl"
grep -qxF '@group(0) @binding(0) var<storage, read> cur: array<f32, 64>;' "$dir/wave_kernel.wgsl"
grep -qxF '@group(0) @binding(1) var<storage, read_write> prev: array<f32, 64>;' "$dir/wave_kernel.wgsl"
if grep -q 'gid.x >=' "$dir/wave_kernel_no_bounds.wgsl"; then
  echo "the mutant has a bounds check" >&2; exit 1
fi
# The two files differ in the comment line of the mutant and the three lines of the check.
removed=$(diff "$dir/wave_kernel.wgsl" "$dir/wave_kernel_no_bounds.wgsl" | grep -c '^<' || true)
added=$(diff "$dir/wave_kernel.wgsl" "$dir/wave_kernel_no_bounds.wgsl" | grep -c '^>' || true)
[ "$removed" = 3 ] && [ "$added" = 1 ] || {
  echo "the mutant differs from the kernel in $removed removed and $added added lines, expected 3 and 1" >&2
  exit 1
}

step "naga validates the kernel, the mutant and the loop form; rustc compiles the loop form (shared checker)"
bash "$checker" wgsl "$dir/wave_kernel.wgsl" "$dir/wave_kernel_no_bounds.wgsl" "$dir/wave_loop.wesl"
python3 "$tc" set "$rec" naga-cli "$(naga --version)"
bash "$checker" rust "$dir" "$dir/wave_loop.rs"

step "the kernel evaluated in Lean against the loop program on the vectors; the mutant differs"
lake exe generate compare | tee "$dir/compare.log"
python3 "$tc" grab "$rec" compare.count "$dir/compare.log" '^all ([0-9]+) vectors equal, bit for bit$'
python3 "$tc" grab "$rec" compare.ids "$dir/compare.log" '^kernel: the dispatch of ([0-9]+) ids'
python3 "$tc" grab "$rec" compare.mutant "$dir/compare.log" '^no-bounds mutant .*: differs on ([0-9]+) of'

step "negative controls: refused by the per-cell lowering, lowered in the loop form"
lake exe generate controls

step "scalar parameters in a uniform binding: kernels, mutants, naga, vectors, Python, Lean comparison"
# PREREGISTRATION.md. Files of their own in out/uniform, so that the outputs above are unchanged.
udir=out/uniform
mkdir -p "$udir"
lake exe generate uniform-kernel > "$udir/wave_kernel.wgsl"
lake exe generate uniform-gather > "$udir/gather_kernel.wgsl"
for m in swap-fields same-field u32-as-f32 as-element; do
  lake exe generate uniform-mutant "$m" > "$udir/mutant_$m.wgsl"
done
lake exe generate uniform-vectors > "$udir/wave_vectors.txt"
lake exe generate uniform-gather-vectors > "$udir/gather_vectors.txt"
for f in "$udir"/*.wgsl "$udir"/*.txt; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
grep -qxF '@group(0) @binding(2) var<uniform> params: Params;' "$udir/wave_kernel.wgsl"
grep -qxF '@group(0) @binding(2) var<uniform> params: Params;' "$udir/gather_kernel.wgsl"
for l in '    let a = params.a;' '    let b = params.b;' '    let d = params.d;'; do
  grep -qxF "$l" "$udir/wave_kernel.wgsl"
done
grep -qxF '    k: u32,' "$udir/gather_kernel.wgsl"
# The text mutant differs from the kernel in its comment line and the let of b only.
removed=$(diff "$udir/wave_kernel.wgsl" "$udir/mutant_same-field.wgsl" | grep -c '^<' || true)
added=$(diff "$udir/wave_kernel.wgsl" "$udir/mutant_same-field.wgsl" | grep -c '^>' || true)
[ "$removed" = 1 ] && [ "$added" = 2 ] || {
  echo "the same-field mutant differs in $removed removed and $added added lines, expected 1 and 2" >&2
  exit 1
}
grep -qxF '    let b = params.a;' "$udir/mutant_same-field.wgsl"
# The as-element mutant (added after the pre-registration) differs in its comment line, the member
# a renamed _a with its let, and a load of a from cur at the stored index.
removed=$(diff "$udir/wave_kernel.wgsl" "$udir/mutant_as-element.wgsl" | grep -c '^<' || true)
added=$(diff "$udir/wave_kernel.wgsl" "$udir/mutant_as-element.wgsl" | grep -c '^>' || true)
[ "$removed" = 2 ] && [ "$added" = 4 ] || {
  echo "the as-element mutant differs in $removed removed and $added added lines, expected 2 and 4" >&2
  exit 1
}
grep -qxF '    _a: f32,' "$udir/mutant_as-element.wgsl"
grep -qxF '    let _a = params._a;' "$udir/mutant_as-element.wgsl"
grep -qxF '    let a = cur[((j + 1u) * 8u) + (i + 1u)];' "$udir/mutant_as-element.wgsl"
# naga accepts the kernels and the three mutants that only exchange values (it cannot catch them),
# and rejects the gather whose u32 parameter is declared f32.
bash "$checker" wgsl "$udir/wave_kernel.wgsl" "$udir/gather_kernel.wgsl" "$udir/mutant_swap-fields.wgsl" \
  "$udir/mutant_same-field.wgsl" "$udir/mutant_as-element.wgsl"
if naga --input-kind wgsl "$udir/mutant_u32-as-f32.wgsl" > "$udir/mutant_u32-as-f32.log" 2>&1; then
  echo "naga accepted the gather with k declared f32" >&2; exit 1
fi
echo "mutant_u32-as-f32.wgsl: rejected by naga"
python3 -I uniform_reference.py "$udir/wave_vectors.txt" "$udir/gather_vectors.txt" | tee "$udir/reference.log"
python3 "$tc" grab "$rec" uref.count "$udir/reference.log" '^all ([0-9]+) vectors agree with the Python implementation$'
# Negative control: a copy with the last result word of the first wave vector changed must fail.
awk 'NR == 2 { $NF = ($NF == "0") ? "1065353216" : "0" } { print }' "$udir/wave_vectors.txt" > "$udir/wave_vectors_changed.txt"
if cmp -s "$udir/wave_vectors.txt" "$udir/wave_vectors_changed.txt"; then
  echo "the changed copy of the wave vectors is not changed" >&2; exit 1
fi
set +e
python3 -I uniform_reference.py "$udir/wave_vectors_changed.txt" "$udir/gather_vectors.txt" > "$udir/reference_changed.log"
changed_status=$?
set -e
[ "$changed_status" = 1 ] || { echo "the changed wave vectors passed the Python check (exit $changed_status)" >&2; exit 1; }
lake exe generate uniform-compare | tee "$udir/compare.log"
python3 "$tc" grab "$rec" ucompare.count "$udir/compare.log" '^all ([0-9]+) uniform vectors equal, bit for bit$'
python3 "$tc" grab "$rec" ucompare.wave "$udir/compare.log" '^uniform wave kernel: .* on ([0-9]+) of [0-9]+ vectors$'
python3 "$tc" grab "$rec" ucompare.gather "$udir/compare.log" '^uniform gather kernel: .* on ([0-9]+) of [0-9]+ vectors$'
python3 "$tc" grab "$rec" ucompare.swap "$udir/compare.log" '^swap-fields mutant: differs on ([0-9]+) of'
python3 "$tc" grab "$rec" ucompare.same "$udir/compare.log" '^same-field mutant: differs on ([0-9]+) of'
python3 "$tc" grab "$rec" ucompare.u32 "$udir/compare.log" '^u32-as-f32 mutant: no value on ([0-9]+) of'
python3 "$tc" grab-all "$rec" ucompare.set. "$udir/compare.log" \
  '^set (?P<key>[a-z_]+): swap-fields differs on (?P<swap>[0-9]+), same-field on (?P<same>[0-9]+) of'
python3 "$tc" grab "$rec" ucompare.aelem "$udir/compare.log" '^as-element mutant: differs on ([0-9]+) of'
python3 "$tc" grab-all "$rec" ucompare.aset. "$udir/compare.log" \
  '^set (?P<key>[a-z_]+): as-element differs on (?P<aelem>[0-9]+) of'

step "other grids: naga on the kernel and the loop form, and the Lean comparison"
# 13 has 11 interior cells a side, so the workgroups of 8 x 8 hold ids past the grid in both
# directions; 64 is the largest side of the model.
for n in 3 4 5 13 64; do
  sub=out/n$n
  mkdir -p "$sub"
  lake exe generate --n "$n" kernel > "$sub/wave_kernel.wgsl"
  lake exe generate --n "$n" loop-wesl > "$sub/wave_loop.wesl"
  bash "$checker" wgsl "$sub/wave_kernel.wgsl" "$sub/wave_loop.wesl"
  # The entry point with the coefficients in a uniform binding (PREREGISTRATION.md, H3).
  lake exe generate --n "$n" uniform-kernel > "$sub/uniform_kernel.wgsl"
  bash "$checker" wgsl "$sub/uniform_kernel.wgsl"
  if [ "$n" != 64 ]; then
    lake exe generate --n "$n" --count 20 compare
  else
    # The 64 x 64 grid: the inputs of tests/gpu-conformance/run-storage.sh.
    lake exe generate --n 64 --count 2 compare
    lake exe generate --n 64 rust > "$sub/wave_loop.rs"
    lake exe generate --n 64 --count 4 vectors > "$sub/vectors.txt"
    bash "$checker" rust "$sub" "$sub/wave_loop.rs"
  fi
done

step "tested claims: the manifest states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims.txt "$dir/manifest.json"
count=$(sed -n 's/^all \([0-9]*\) vectors equal, bit for bit$/\1/p' "$dir/compare.log")
python3 "$tc" teeth "$rec" tested-claims.txt "$dir/manifest.json" lean_kernel_matches_loop \
  "on the $count pairs" "on the $((count + 1)) pairs"
swap=$(sed -n 's/^swap-fields mutant: differs on \([0-9]*\) of.*/\1/p' "$udir/compare.log")
python3 "$tc" teeth "$rec" tested-claims.txt "$dir/manifest.json" uniform_negative_controls \
  "on $swap of the" "on $((swap + 1)) of the"
aelem=$(sed -n 's/^as-element mutant: differs on \([0-9]*\) of.*/\1/p' "$udir/compare.log")
python3 "$tc" teeth "$rec" tested-claims.txt "$dir/manifest.json" uniform_as_element_control \
  "on $aelem of the" "on $((aelem + 1)) of the"
# The GPU run of the entry points with a uniform binding (PREREGISTRATION-uniform-gpu.md), from the
# committed record: a mismatched value or a changed count of a control must fail.
grec=../../tests/gpu-conformance/records/storage.json
gkey() { python3 -I -c 'import json, sys; print(json.load(open(sys.argv[1]))[sys.argv[2]])' "$grec" "$1"; }
gc=$(gkey "uniform.gather.compared")
gm=$(gkey "uniform.gather.mismatched")
python3 "$tc" teeth "$rec" tested-claims.txt "$dir/manifest.json" uniform_gpu_values \
  "the gather $gc of $gc, with $gm mismatched" "the gather $gc of $gc, with $((gm + 1)) mismatched"
gs=$(gkey "uniform-control.gather-swap-fields.gather.differ")
python3 "$tc" teeth "$rec" tested-claims.txt "$dir/manifest.json" uniform_gpu_values \
  "exchanged on $gs of" "exchanged on $((gs - 1)) of"

current=""
echo "All storage-lowering checks passed."
