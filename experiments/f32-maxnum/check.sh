#!/usr/bin/env bash
# Run the checks of the f32-maxnum experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: evident-std, the shared evidentc library and this package, each on its own, each build
# timed into out/build.json (measure.py); the proofs (Lean core and evidentc, no mathlib, every
# Lean process under a bound of 3 GiB of resident memory); no native_decide; the axioms of the
# theorems (none may trust Lean.ofReduceBool); the generator (rust, wgsl, rust-builtin,
# manifest); rustc on the printed Rust and naga on the printed WGSL (scripts/check-generated.sh);
# the Rust check of H4 (check_maxnum.rs against the printed max_num and min_num, which must pass);
# the same check against f32::max and f32::min (H5, the negative control), whose outcome, pass or
# fail, must equal the committed records/rust-check.json; and the rules of tested-claims.txt on
# the manifest (the tested claims state what the checks observed).
#
# Usage: bash experiments/f32-maxnum/check.sh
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

mkdir -p out/builtin
here=$(pwd)
checker=../../scripts/check-generated.sh
tc=../../scripts/tested-claims.py
rec=out/tested-claims.json
rm -f "$rec" out/build.json

# `lake build` (with no other argument) is timed: measure.py runs it and writes its cost (wall
# time, peak resident set size, exit code, toolchain, CPU, date) into out/build.json, under the
# name of the package being built. out/ is not tracked: a run does not change the committed
# records/build.json, which is the record of one run from a state with no build output of this
# package. Every other use of lake runs it unchanged.
# The function puts the build under the memory bound (rss_kib, below), so a call of `lake build`
# alone needs no bound of its own.
lake() {
  if [ "$#" -eq 1 ] && [ "$1" = build ]; then
    $lean_mem "$rss_kib" --vm-kib "$vm_kib" -- python3 -I "$here/measure.py" "$here/out/build.json" - . -- lake build
  else
    command lake "$@"
  fi
}

# The memory bound of every Lean process: resident memory, in KiB (scripts/lean-mem.py, which
# stops the command as soon as one of its processes is over it). The bound of virtual memory
# only stops a runaway allocation between two readings of the resident memory.
rss_kib=3145728
vm_kib=67108864
lean_mem="python3 -I $PWD/../../scripts/lean-mem.py"
step "lake build of evident-std alone (std/, Lean core only), every process under $((rss_kib / 1048576)) GiB of resident memory"
(cd ../../std && lake build)

step "lake build of the shared evidentc library alone (repository root, no mathlib), every process under $((rss_kib / 1048576)) GiB of resident memory"
(cd ../.. && lake build)

step "lake build (checks the proofs), every process under $((rss_kib / 1048576)) GiB of resident memory"
lake build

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
python3 -I ../../scripts/check-axioms.py check --count 15 <<<"$axioms"

step "generator: rust, wgsl, rust-builtin, manifest"
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake exe generate rust > out/maxnum.rs
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake exe generate wgsl > out/maxnum.wgsl
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake exe generate rust-builtin > out/builtin/maxnum.rs
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake exe generate manifest > out/manifest.json
# The printed functions are comparisons and choices, not built-in calls (comments not searched).
if grep -nHE '\.(min|max)\(|[^._a-z](min|max)\(' out/maxnum.rs out/maxnum.wgsl | grep -v ':[0-9]*: *//'; then
  echo "the printed code calls a built-in min or max" >&2
  exit 1
fi

step "rustc builds the printed Rust and the built-ins; naga validates the printed WGSL"
bash "$checker" rust out out/maxnum.rs
bash "$checker" rust out/builtin out/builtin/maxnum.rs
bash "$checker" wgsl out/maxnum.wgsl
python3 -I "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 -I "$tc" set "$rec" host "$(uname -m) $(uname -s)"
python3 -I "$tc" set "$rec" naga-cli "$(naga --version)"

step "the Rust check of H4: the printed max_num and min_num on the 441 pairs"
rustc --edition=2021 -Dwarnings -O check_maxnum.rs --extern maxnum=out/libmaxnum.rlib -o out/check_generated
./out/check_generated generated > out/check-generated.json 2> out/check-generated.log
cat out/check-generated.log

step "H5: the same check on f32::max and f32::min (either outcome; it must equal records/rust-check.json)"
rustc --edition=2021 -Dwarnings -O check_maxnum.rs --extern maxnum=out/builtin/libmaxnum.rlib -o out/check_builtin
set +e
./out/check_builtin builtin > out/check-builtin.json 2> out/check-builtin.log
rc=$?
set -e
cat out/check-builtin.log
[ "$rc" -eq 0 ] || [ "$rc" -eq 1 ] || { echo "the built-in check ended with exit code $rc" >&2; exit 1; }
# out/rust-check.json: the settings of this run, both summaries, and one row per pair with the
# expected and both observed bits of max and min; the summaries and rows are compared with the
# committed record, the settings are not.
python3 -I - out/check-generated.json out/check-builtin.json records/rust-check.json \
  "$(rustc -vV)" "$(grep -m1 '^model name' /proc/cpuinfo | cut -d: -f2- | sed 's/^ //')" <<'EOF'
import json, sys
gen, bui, recorded, rustc_vv, cpu = sys.argv[1:6]
g, b = json.load(open(gen)), json.load(open(bui))
rows = {}
for (op, x, y, want, got, ok), (op2, x2, y2, want2, got2, ok2) in zip(g["rows"], b["rows"]):
    if (op, x, y, want) != (op2, x2, y2, want2):
        sys.exit(f"the two runs expect different bits on {op}({x}, {y})")
    rows.setdefault((x, y), [x, y]).extend([want, got, got2])
out = {
    "columns": ["x", "y", "max expected", "max_num printed", "f32::max", "min expected",
                "min_num printed", "f32::min"],
    "generated": {k: v for k, v in g.items() if k != "rows"},
    "builtin": {k: v for k, v in b.items() if k != "rows"},
    "rows": list(rows.values()),
}
out["builtin"]["failed_rows"] = [r for r in b["rows"] if not r[5]]
out["settings"] = {
    "rustc": dict(l.split(": ", 1) for l in rustc_vv.splitlines()[1:] if ": " in l),
    "library": "scripts/check-generated.sh rust: rustc --edition=2021 --crate-type lib -Dwarnings (no -O: opt-level 0)",
    "check": "rustc --edition=2021 -Dwarnings -O (opt-level 2) check_maxnum.rs --extern maxnum=LIBRARY",
    "cpu_model": cpu,
}
with open("out/rust-check.json", "w") as f:
    f.write("{\n")
    for k in ("columns", "generated", "builtin", "settings"):
        f.write(f" {json.dumps(k)}: {json.dumps(out[k], sort_keys=True)},\n")
    f.write(' "rows": [\n' + ",\n".join("  " + json.dumps(r) for r in out["rows"]) + "\n ]\n}\n")
want = json.load(open(recorded))
for k in ("generated", "builtin", "rows"):
    if out[k] != want[k]:
        sys.exit(f"the {k} outcome differs from records/rust-check.json (see out/rust-check.json)")
print("both outcomes equal records/rust-check.json")
EOF

step "tested claims: the manifest states what the checks observed"
python3 -I "$tc" grab "$rec" generated.pairs out/check-generated.log '^generated: ([0-9]+) pairs'
python3 -I "$tc" grab "$rec" generated.comparisons out/check-generated.log '^generated: [0-9]+ pairs, ([0-9]+) comparisons'
python3 -I "$tc" grab "$rec" generated.failed out/check-generated.log ' comparisons, ([0-9]+) failed$'
python3 -I "$tc" grab "$rec" builtin.comparisons out/check-builtin.log '^builtin: [0-9]+ pairs, ([0-9]+) comparisons'
python3 -I "$tc" grab "$rec" builtin.failed out/check-builtin.log ' comparisons, ([0-9]+) failed$'
python3 -I "$tc" grab "$rec" builtin.zeros out/check-builtin.log '^builtin: two zeros of different sign: (.*)$'
python3 -I "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Negative control: a manifest that states another count must fail the verification.
python3 -I "$tc" teeth "$rec" tested-claims.txt out/manifest.json maxnum_rust \
  "0 of 882 comparisons failed" "1 of 882 comparisons failed"

current=""
echo "All f32-maxnum checks passed."
