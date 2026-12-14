#!/usr/bin/env bash
# Run the checks of the separable-conv experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the self-test of the shared checker of emitted code (scripts/check-generated.sh);
# evident-std and the shared evidentc library each on its own; the proofs, the negative controls
# C1 to C8 (decided by the kernel) and the generator (Lean core, evidentc,
# experiments/ntt-convolution and experiments/conv-cost-model, no mathlib, every Lean process
# under a bound of 3 GiB of resident memory), with the wall-clock time and the peak resident set
# size of the package's build written to out/build.json (never to records/); no native_decide;
# the axioms of the theorems (none may trust Lean.ofReduceBool), and every theorem that a proven
# claim names must be among them; code generation (rust, wesl, vectors, finder, manifest;
# `generate vectors` fails unless every result equals the model and the two programs of a kernel
# agree); the static cost against the committed cost.json (scripts/cost-check.py) and the
# predicted counts; rustc and naga on the emitted code (shared checker); the vectors and the
# finder lines against the oracle check_vectors.py, with three negative controls (C10); the
# emitted Rust against the vectors (vectors_cpu.rs), and three mutated copies of it, each of
# one function (C9); and the tested claims of the manifest against what these observed.
#
# The emitted WGSL is validated, not run: there is no GPU run of this experiment.
#
# Requires lake, python3, rustc 1.97.1 (for example RUSTUP_TOOLCHAIN=1.97.1) and naga-cli.
#
# Usage: bash experiments/separable-conv/check.sh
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

# rustc and naga are required too; the self-test of the shared checker fails with exit code
# 127 if either is missing.
for tool in lake python3; do
  command -v "$tool" >/dev/null || { echo "FAIL: required tool not found: $tool" >&2; exit 127; }
done

checker=../../scripts/check-generated.sh
# What the checks observe, for the tested claims of the manifest (scripts/tested-claims.py).
tc=../../scripts/tested-claims.py
rec=out/tested-claims.json
if [ -d .lake/build ]; then before=present; else before=none; fi
mkdir -p out
rm -f "$rec"

step "shared checker self-test: rustc and naga present"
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

step "lake build (checks the proofs and the negative controls), every process under $((rss_kib / 1048576)) GiB of resident memory, measured to out/build.json"
# getrusage(RUSAGE_CHILDREN).ru_maxrss: the peak resident set size of the largest single process
# of the build (lake and every Lean process it waited for), in KiB.
python3 -I - out/build.json "$before" "$rss_kib" "$vm_kib" <<'PY'
import datetime, json, platform, resource, subprocess, sys, time
path, before, mem, vm = sys.argv[1:]
t0 = time.time()
code = subprocess.run(["python3", "-I", "../../scripts/lean-mem.py", mem, "--vm-kib", vm, "--", "lake", "build"]).returncode
seconds = time.time() - t0
cpu = next((l.split(":", 1)[1].strip() for l in open("/proc/cpuinfo") if l.startswith("model name")), "unknown")
rev = subprocess.run(["git", "rev-parse", "--short", "HEAD"], capture_output=True, text=True).stdout.strip()
dirty = subprocess.run(["git", "status", "--porcelain", "."], capture_output=True, text=True).stdout.strip()
rec = {
    "date": datetime.date.today().isoformat(),
    "host": f"{platform.machine()} {platform.system()}",
    "cpu": cpu,
    "lean_toolchain": open("lean-toolchain").read().strip(),
    "revision": rev + (" with uncommitted changes in experiments/separable-conv" if dirty else ""),
    "package_build_output_before": before,
    "exit_code": str(code),
    "seconds.package": f"{seconds:.1f}",
    "peak_rss_kib": str(resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss),
    "peak_rss_method": "getrusage(RUSAGE_CHILDREN).ru_maxrss after the build of the package: the largest single process",
    "memory_bound_kib": mem,
    "note": "one run on a machine shared with other work; an observation, not a tested claim",
}
with open(path, "w") as f:
    json.dump(rec, f, indent=2, sort_keys=True)
    f.write("\n")
print(json.dumps(rec, indent=2, sort_keys=True))
sys.exit(code)
PY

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
python3 -I ../../scripts/check-axioms.py check --count 80 <<<"$axioms"

step "code generation (rust, wesl, vectors, finder, manifest)"
lake exe generate rust > out/separable_conv.rs
lake exe generate wesl > out/separable_conv.wesl
lake exe generate vectors > out/vectors.txt
lake exe generate finder > out/finder.txt
lake exe generate manifest > out/manifest.json
for f in out/separable_conv.rs out/separable_conv.wesl out/vectors.txt out/finder.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
for fn in direct2d_a sep2d_a direct2d_b sep2d_b; do
  grep -qF "pub fn $fn(" out/separable_conv.rs || { echo "out/separable_conv.rs: no function $fn" >&2; exit 1; }
  grep -qF "fn $fn(" out/separable_conv.wesl || { echo "out/separable_conv.wesl: no function $fn" >&2; exit 1; }
done

step "every theorem named by a proven claim is listed in Axioms.lean"
python3 -I - out/manifest.json Axioms.lean <<'PY'
import json, re, sys
manifest, axioms = sys.argv[1:]
listed = set(re.findall(r"^#print axioms (\S+)$", open(axioms).read(), re.M))
missing, named = [], 0
for c in json.load(open(manifest))["claims"]:
    if c["status"] != "proven":
        continue
    for name in re.findall(r"(SeparableConv\.[A-Za-z0-9_.?]+?)(?=[,; )]|$)", c["evidence"]):
        named += 1
        if name not in listed:
            missing.append(name)
if missing or named == 0:
    sys.exit(f"theorems named by proven claims but not in Axioms.lean: {missing} (named: {named})")
print(f"theorems named by proven claims, all in Axioms.lean: {named}")
PY

step "static cost: the committed cost.json equals the generator's (scripts/cost-check.py), with the predicted counts"
lake exe generate cost > out/cost.json
python3 ../../scripts/cost-check.py cost.json out/cost.json out/manifest.json
add_mul='\{"static": \{"u32.add": ([0-9]+), "u32.mul": [0-9]+\}, "per_call"'
mul_of='\{"static": \{"u32.add": [0-9]+, "u32.mul": ([0-9]+)\}, "per_call"'
python3 "$tc" grab "$rec" cost.direct.add out/cost.json "^ *\"direct2d_[ab]\": $add_mul"
python3 "$tc" grab "$rec" cost.direct.mul out/cost.json "^ *\"direct2d_[ab]\": $mul_of"
python3 "$tc" grab "$rec" cost.sep.add out/cost.json "^ *\"sep2d_[ab]\": $add_mul"
python3 "$tc" grab "$rec" cost.sep.mul out/cost.json "^ *\"sep2d_[ab]\": $mul_of"
[ "$(grep -cE "^ *\"(direct2d|sep2d)_[ab]\": \{\"static\": \{\"u32.add\": [0-9]+, \"u32.mul\": [0-9]+\}, \"per_call\": \{\"u32.add\": [0-9]+, \"u32.mul\": [0-9]+\}, \"loops\": \[\]\}" out/cost.json)" -eq 8 ] \
  || { echo "out/cost.json: a function with an operation other than u32 add and mul, or a loop" >&2; exit 1; }

step "rustc compiles the emitted Rust (shared checker, full library build); naga validates the WESL"
bash "$checker" rust out out/separable_conv.rs
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"
bash "$checker" wgsl out/separable_conv.wesl
python3 "$tc" set "$rec" naga-cli "$(naga --version)"

step "generate check: the proven claims are met; finder_complete_unproven, which is not proven, is not"
lake exe generate check checker_sound=proven,separable_equals_direct=proven,finder_sound=proven,finder_named_kernels=proven,counts_and_cost_model=proven,kernels_exact=proven,programs_checked=proven,rust_lowering_exact=proven,wgsl_lowering_exact=proven,negative_controls=proven
set +e
lake exe generate check finder_sound=proven,finder_complete_unproven=proven > out/check_unmet.log 2>&1
rc=$?
set -e
cat out/check_unmet.log
if [ "$rc" -ne 1 ] || ! grep -qF 'finder_complete_unproven: required proven, actual unknown' out/check_unmet.log \
  || [ "$(grep -c '^  [a-z_0-9]*: required' out/check_unmet.log || true)" -ne 1 ]; then
  echo "generate check did not report exactly finder_complete_unproven as unmet with exit code 1 (exit code $rc)" >&2
  exit 1
fi

step "the vectors and the finder lines against the oracle on Python integers"
python3 -I check_vectors.py out/vectors.txt out/finder.txt | tee out/oracle.log
python3 "$tc" grab "$rec" oracle.count out/oracle.log '^oracle vectors: ([0-9]+) vectors'
python3 "$tc" grab "$rec" oracle.mismatches out/oracle.log '^oracle vectors: [0-9]+ vectors, ([0-9]+) mismatches$'
python3 "$tc" grab "$rec" oracle.exact out/oracle.log '^oracle vectors exact: ([0-9]+) vectors'
python3 "$tc" grab "$rec" finder.count out/oracle.log '^oracle finder: ([0-9]+) kernels'
python3 "$tc" grab "$rec" finder.mismatches out/oracle.log '^oracle finder: [0-9]+ kernels, ([0-9]+) mismatches$'
for s in s2x2 s3x3 outer line; do
  python3 "$tc" grab "$rec" "finder.$s.rank1" out/oracle.log "^oracle finder $s: [0-9]+ kernels, the expected set, ([0-9]+) of rank at most one"
done

step "negative control (C10): the oracle rejects copies with one value changed, and reports exactly that line"
# plant NAME FILE PREFIX MODE: in a copy of FILE, change the first line that starts with PREFIX
# (MODE value: add 1 to the last word, modulo 2^32; MODE verdict: replace the verdict `some ...`
# by `none`); check_vectors.py must exit with 1 and report that line and no other.
teeth=0
plant() {
  local name="$1" file="$2" prefix="$3" mode="$4" line code v f
  line=$(python3 -I - "$prefix" "$mode" "out/$file.txt" "out/${file}_$name.txt" <<'PY'
import sys
prefix, mode, src, dst = sys.argv[1:]
lines = open(src).read().split("\n")
for i, l in enumerate(lines):
    if l.startswith(prefix) and (mode == "value" or " some " in l):
        if mode == "value":
            parts = l.split()
            parts[-1] = str((int(parts[-1]) + 1) % 2 ** 32)
            lines[i] = " ".join(parts)
        else:
            lines[i] = l[:l.index(" some ")] + " none"
        open(dst, "w").write("\n".join(lines))
        print(i + 1)
        break
else:
    sys.exit(f"no line starts with: {prefix}")
PY
)
  if [ "$file" = vectors ]; then v="out/vectors_$name.txt"; f=out/finder.txt; else v=out/vectors.txt; f="out/finder_$name.txt"; fi
  set +e
  python3 -I check_vectors.py "$v" "$f" > "out/oracle_$name.log" 2>&1
  code=$?
  set -e
  if [ "$code" -ne 1 ] || [ "$(grep -c '^[a-z]* line ' "out/oracle_$name.log")" -ne 1 ] \
    || ! grep -q "^$file line $line: " "out/oracle_$name.log"; then
    cat "out/oracle_$name.log" >&2
    echo "oracle control $name: exit code $code, expected 1 with exactly $file line $line reported" >&2
    exit 1
  fi
  teeth=$((teeth + 1))
  echo "oracle control $name: $(grep '^[a-z]* line ' "out/oracle_$name.log")"
}
plant direct-a vectors 'direct2d_a 1 1 1 1 ' value
plant sep-b vectors 'sep2d_b ' value
plant verdict finder 's3x3 3 3 1 ' verdict
[ "$teeth" -eq 3 ] || { echo "expected 3 oracle controls, ran $teeth" >&2; exit 1; }
python3 "$tc" set "$rec" teeth.count "$teeth"

step "the emitted Rust against the vectors"
rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern separable_conv=out/libseparable_conv.rlib -o out/vectors_cpu
./out/vectors_cpu out/vectors.txt | tee out/vectors_cpu.log
python3 "$tc" grab "$rec" vectors.count out/vectors_cpu.log '^vectors: ([0-9]+) input vectors'
python3 "$tc" grab "$rec" vectors.mismatches out/vectors_cpu.log '^vectors: [0-9]+ input vectors, ([0-9]+) mismatches$'
# 148 images (4 constant, 16 impulses, 64 + 64 pseudo-random) for each of the four functions.
[ "$(sed -n 's/^vectors: \([0-9]*\) input vectors.*/\1/p' out/vectors_cpu.log)" = 592 ] \
  || { echo "expected 592 vectors (148 images for each of 4 functions)" >&2; exit 1; }

step "negative control (C9): three mutated copies of the emitted Rust, each of one function, fail vectors_cpu.rs on the vectors of that function only"
# mutate NAME FN FROM TO: a copy of the emitted Rust with the first occurrence of FROM in the
# body of FN (from `pub fn FN(` to the closing brace of the item) replaced by TO, which must
# compile and make vectors_cpu exit with 1, with mismatches on the vectors of FN only.
mutants=0
mutate() {
  local name="$1" fn="$2" dir="out/mutants/$1" code
  mkdir -p "$dir"
  python3 -I - "$fn" "$3" "$4" out/separable_conv.rs "$dir/separable_conv.rs" <<'PY'
import sys
fn, old, new, src, dst = sys.argv[1:]
text = open(src).read()
start = text.find(f"pub fn {fn}(")
if start < 0:
    sys.exit(f"no function {fn}")
end = text.index("\n}\n", start) + 3
body = text[start:end]
if old not in body:
    sys.exit(f"the text to mutate does not occur in {fn}: {old}")
open(dst, "w").write(text[:start] + body.replace(old, new, 1) + text[end:])
PY
  rustc --edition=2021 --crate-type lib -Dwarnings --crate-name separable_conv "$dir/separable_conv.rs" -o "$dir/libseparable_conv.rlib"
  rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern separable_conv="$dir/libseparable_conv.rlib" -o "$dir/vectors_cpu"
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
# The first product by u = 4 is in the column pass (v = (1, 5, 9) has no 4).
mutate column-constant sep2d_b '.wrapping_mul(4u32)' '.wrapping_mul(5u32)'
# The first read of y00 by a product is in the results (the column pass): read y01 instead.
mutate row-read-shift sep2d_a 'y00.wrapping_mul' 'y01.wrapping_mul'
mutate direct-constant direct2d_a '.wrapping_mul(4u32)' '.wrapping_mul(5u32)'
[ "$mutants" -eq 3 ] || { echo "expected 3 mutants, ran $mutants" >&2; exit 1; }
python3 "$tc" set "$rec" mutants.count "$mutants"

step "tested claims: the manifest states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the vectors must fail.
n=$(sed -n 's/^vectors: \([0-9]*\) input vectors.*/\1/p' out/vectors_cpu.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json cpu_matches_vectors \
  "on the $n input vectors" "on the $((n + 1)) input vectors"

current=""
echo "All separable-conv checks passed."
