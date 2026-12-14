#!/usr/bin/env bash
# Run the checks of the conv-fusion experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: evident-std and the shared evidentc library each on its own; the proofs, the negative
# controls (ConvFusion.Controls, decided by the kernel) and the generator (Lean core, evidentc,
# experiments/modular-arithmetic and experiments/ntt-convolution only, every Lean process under
# a bound of 3 GiB of resident memory); no native_decide; axioms of the theorems (none may trust
# Lean.ofReduceBool), and every theorem that a proven claim of the manifest names must be among
# them; generation (vectors, stats, manifest); the requirement checker (the proven claims met;
# fast_transform_unproven, which is not proven, unmet); the vectors against an oracle on Python
# integers that shares nothing with the generator (check_vectors.py: double-loop convolutions,
# no transform), whose statistics of the controls must equal those of the generator, with two
# negative controls, each a copy of the vectors with one value changed, which must fail with
# exactly that line reported.
# Last, tested claims: the manifest must state what these checks observe (counts;
# out/tested-claims.json), by scripts/tested-claims.py verify with the rules in
# tested-claims.txt; copies with a wrong count must fail that verification.
#
# No code is generated: there is no Rust or WGSL to compile, validate or run.
#
# Usage: bash experiments/conv-fusion/check.sh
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

# What the checks observe, for the tested claims of the manifest (scripts/tested-claims.py).
tc=../../scripts/tested-claims.py
rec=out/tested-claims.json
mkdir -p out
rm -f "$rec"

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
python3 -I ../../scripts/check-axioms.py check --count 57 <<<"$axioms"

step "generation (vectors, stats, manifest)"
lake exe generate vectors > out/vectors.txt
lake exe generate stats > out/stats.txt
lake exe generate manifest > out/manifest.json
for f in out/vectors.txt out/stats.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
python3 -c 'import json, sys; json.load(open(sys.argv[1]))' out/manifest.json
cat out/stats.txt
# The staged and the fused forms agree on every case vector of the generator.
if grep -vE '^instance [0-9 ]+: vectors ([0-9]+), staged=fused \1,' out/stats.txt; then
  echo "the staged and the fused values differ on a case vector" >&2; exit 1
fi

step "every theorem named by a proven claim is listed in Axioms.lean"
python3 - out/manifest.json Axioms.lean <<'PY'
import json, re, sys
manifest, axioms = sys.argv[1:]
listed = set(re.findall(r"^#print axioms (\S+)$", open(axioms).read(), re.M))
missing, named = [], 0
for c in json.load(open(manifest))["claims"]:
    if c["status"] != "proven":
        continue
    for name in re.findall(r"((?:ConvFusion|NttConvolution)\.[A-Za-z0-9_.?]+?)(?=[,; )]|$)", c["evidence"]):
        named += 1
        if name not in listed:
            missing.append(name)
if missing or named == 0:
    sys.exit(f"theorems named by proven claims but not in Axioms.lean: {missing} (named: {named})")
print(f"theorems named by proven claims, all in Axioms.lean: {named}")
PY

step "generate check: the proven claims are met; fast_transform_unproven, which is not proven, is not"
lake exe generate check convolution_associative=proven,fusion_exact=proven,normalization_once=proven,chain_rewrite_exact=proven,static_counts=proven,instances_admissible=proven,tabulation_exact=proven,negative_controls=proven
set +e
lake exe generate check fusion_exact=proven,fast_transform_unproven=proven > out/check_unmet.log 2>&1
rc=$?
set -e
cat out/check_unmet.log
if [ "$rc" -ne 1 ] || ! grep -qF 'fast_transform_unproven: required proven, actual unknown' out/check_unmet.log \
  || [ "$(grep -c '^  [a-z_0-9]*: required' out/check_unmet.log || true)" -ne 1 ]; then
  echo "generate check did not report exactly fast_transform_unproven as unmet with exit code 1 (exit code $rc)" >&2
  exit 1
fi
echo "generate check: fast_transform_unproven unmet (exit code 1), as expected"

step "the vectors against the oracle on Python integers (double-loop convolutions, no transform)"
python3 -I check_vectors.py out/vectors.txt out/stats_oracle.txt | tee out/oracle.log
python3 "$tc" grab "$rec" oracle.mismatches out/oracle.log '^oracle: [0-9]+ vectors, ([0-9]+) mismatches$'
python3 "$tc" grab "$rec" oracle.cases out/oracle.log '^oracle cases: ([0-9]+), padding: [0-9]+$'
python3 "$tc" grab "$rec" oracle.pads out/oracle.log '^oracle cases: [0-9]+, padding: ([0-9]+)$'
python3 "$tc" grab-all "$rec" cc. out/oracle.log \
  '^counts (?P<key>[0-9]+-[0-9]+): vectors (?P<vectors>[0-9]+), crop (?P<crop>[0-9]+), clip (?P<clip>[0-9]+), square (?P<square>[0-9]+), remod (?P<remod>[0-9]+), halve (?P<halve>[0-9]+), norm2 (?P<norm2>[0-9]+), pad (?P<pad>[0-9]+) of (?P<padn>[0-9]+), padok (?P<padok>[0-9]+) of (?P<padokn>[0-9]+)$'

step "the statistics of the controls: the generator's equal the oracle's"
diff out/stats.txt out/stats_oracle.txt
echo "statistics equal: $(wc -l < out/stats.txt) instances"

step "negative control: the oracle rejects a copy of the vectors with one value changed, and reports exactly that line"
# plant NAME PREFIX FIELD: in a copy of the vectors, change the last value of the field FIELD
# (to another residue) of the first line that starts with PREFIX; the oracle must exit with 1
# and report that line and no other.
plant() {
  local name="$1" prefix="$2" field="$3" line code
  line=$(python3 - "$prefix" "$field" out/vectors.txt "out/vectors_$name.txt" <<'PY'
import sys
prefix, field, src, dst = sys.argv[1:]
lines = open(src).read().split("\n")
for i, l in enumerate(lines):
    if l.startswith(prefix):
        parts = l.split(" | ")
        m = int(parts[0].split()[1])
        for k, p in enumerate(parts):
            words = p.split()
            if words[0] == field:
                v = int(words[-1])
                words[-1] = str((v + 1) % m)
                parts[k] = " ".join(words)
                break
        else:
            sys.exit(f"no field {field}")
        lines[i] = " | ".join(parts)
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
plant fused 'case 65521 8 ' fused
plant chain-crop 'case 257 16 ' chain-crop

step "tested claims: the manifest states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count must fail.
cases=$(sed -n 's/^oracle cases: \([0-9]*\), padding.*/\1/p' out/oracle.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json oracle_matches_vectors \
  "on the $cases case vectors" "on the $((cases + 1)) case vectors"
remod=$(sed -n 's/^counts 65521-8: .*, remod \([0-9]*\), .*/\1/p' out/oracle.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json control_counts \
  "counts 65521-8: vectors 104, crop 102, clip 100, square 102, remod $remod," \
  "counts 65521-8: vectors 104, crop 102, clip 100, square 102, remod $((remod - 1)),"

current=""
echo "All conv-fusion checks passed."
