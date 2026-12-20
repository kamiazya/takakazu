#!/usr/bin/env bash
# Run the checks of the realization-plan-check trial (PREREGISTRATION.md, Reproduction plan).
# Exit code 0 means every check passed. On the first failure, print which check failed, with
# the prediction it serves, and exit with a nonzero code.
#
# Steps: the tool versions and the seven blobs under trial (R1); the oracle's SHA-256, that it
# and PREREGISTRATION.md are unchanged since the preregistration commit, and its self-test (H5),
# with a copy of oracle.py changed by one byte (N7); the reuse conditions R2 and R3 by git,
# and R4 by running the second trial's check.sh unchanged; the edited files (H13); evident-std,
# the shared evidentc library and the trial (every #guard and theorem), each Lean process under
# a bound of 3 GiB of resident memory; the scan of the sources and lint-experiments.py; the
# axioms of every registered theorem; N5 and N4 (controls that must fail to elaborate); the
# literal texts and the five texts that the checked plans give, against the pinned SHA-256
# (H1, H2); rustc on the four Rust texts with a driver, each run judged by the oracle at the
# accuracy of its plan's need (H6); N1 and N2; naga on the WGSL text and N6 (H7; validated,
# not executed).
#
# Usage: RUSTUP_TOOLCHAIN=1.97.1 LEAN_NUM_THREADS=1 ./check.sh
set -euo pipefail

case "${1:-}" in
  "") ;;
  *) echo "usage: check.sh" >&2; exit 2 ;;
esac

cd "$(dirname "$0")"
if [ -d "$HOME/.elan/bin" ]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi
# Each thread's malloc arena reserves address space, which counts against the bound of
# virtual memory below (only a stop for a runaway allocation).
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

for tool in lake python3 rustc naga sha256sum git; do
  command -v "$tool" >/dev/null || { echo "FAIL: required tool not found: $tool" >&2; exit 127; }
done

mkdir -p out
tmp=out/tmp
rm -rf "$tmp"
mkdir -p "$tmp"

# The commits that PREREGISTRATION.md fixes.
under_trial=17710181a6e677fce05ec6b1340d617db38817f1
trial2_run=f685c4d
prereg=$(git log --diff-filter=A --format=%H -- PREREGISTRATION.md)

step "versions"
echo "commit: $(git rev-parse HEAD)"
echo "preregistration commit: $prereg"
if [ -n "$(git status --porcelain -- . ../../governance/units/realization-plan-check)" ]; then
  echo "working tree: changes under experiments/realization-plan-check or its unit (not committed)"
else
  echo "working tree: clean for experiments/realization-plan-check and its unit"
fi
lean --version
rustc --version
naga --version
python3 -I --version
rustc --version | grep -q '^rustc 1\.97\.1 ' || { echo "rustc is not 1.97.1 (a pinned tool): H6 and N2 cannot be run" >&2; exit 1; }
naga --version | grep -q '30\.0\.2' || { echo "naga-cli is not 30.0.2 (a pinned tool): H7 and N6 are not run" >&2; exit 1; }

step "R1: the seven blobs under trial, at the run commit, at $under_trial, and in the working tree"
blobs="std/Evident/Computation/Realization.lean 75afe0243beb
std/Evident/Computation/Quality.lean c73e54cf33df
Evidentc/Realization/Plan.lean a418474b667c
Evidentc/Realization/Select.lean c6171476d985
Evidentc/Realization/SelectControls.lean a698571d16d7
Evidentc/Realization/Examples.lean 35389fd742cc
Evidentc/Realization/Negative.lean a9c191573793"
while read -r path blob; do
  at_head=$(git rev-parse "HEAD:$path" | cut -c1-12)
  at_trial=$(git rev-parse "$under_trial:$path" | cut -c1-12)
  echo "$path: HEAD $at_head, $under_trial $at_trial, pinned $blob"
  if [ "$at_head" != "$blob" ] || [ "$at_trial" != "$blob" ]; then
    echo "R1 fails: the blob of $path differs" >&2
    exit 1
  fi
  (cd ../.. && git diff --quiet HEAD -- "$path") || { echo "R1 fails: $path is changed in the working tree" >&2; exit 1; }
done <<<"$blobs"

# The SHA-256 of a file equals the pinned value (H5, N7).
hash_ok() {
  [ "$(sha256sum "$1" | cut -d' ' -f1)" = "$2" ]
}

step "H5: the oracle's SHA-256, unchanged since $prereg, and PREREGISTRATION.md unchanged"
oracle_sums="oracle/oracle.py 4266ad42039f5e671dbf194e1c4406b1625fa05bb801b2943728bcd867158cad
oracle/SPEC.md c7580600e9630ddf5884758feb1198363bcffad059f5e9e69722b72e319412ac
oracle/selftest.sh 9d1ffff1b923ea5006eb7de29a4aa97f4f5ca61f5832291334460e02d71398b9"
while read -r path sum; do
  sha256sum "$path"
  hash_ok "$path" "$sum" || { echo "H5 incomplete: the SHA-256 of $path differs from the pinned value" >&2; exit 1; }
done <<<"$oracle_sums"
git diff --quiet "$prereg" HEAD -- oracle/ PREREGISTRATION.md || { echo "H5 incomplete: oracle/ or PREREGISTRATION.md changed since $prereg" >&2; exit 1; }
git diff --quiet HEAD -- oracle/ PREREGISTRATION.md || { echo "H5 incomplete: oracle/ or PREREGISTRATION.md changed in the working tree" >&2; exit 1; }
if [ -n "$(git status --porcelain -- oracle/ PREREGISTRATION.md)" ] \
    || [ "$(git ls-files oracle/ | tr '\n' ' ')" != "oracle/SPEC.md oracle/oracle.py oracle/selftest.sh " ]; then
  echo "H5 incomplete: oracle/ holds other files than the three registered ones" >&2
  exit 1
fi
echo "the three files equal the pinned values and are unchanged since $prereg"

step "H5: the oracle's self-test, unchanged (12 cases)"
bash oracle/selftest.sh > out/selftest.log 2>&1 || { cat out/selftest.log; echo "H5 incomplete: the self-test fails" >&2; exit 1; }
cat out/selftest.log
cases=$(grep -c ' of 65536 inputs of the need meet ' out/selftest.log)
if [ "$cases" -ne 12 ] || [ "$(tail -n 1 out/selftest.log)" != "SELFTEST OK" ]; then
  echo "H5 incomplete: the self-test ran $cases cases, not 12, or did not end with SELFTEST OK" >&2
  exit 1
fi
echo "self-test: $cases cases, SELFTEST OK"

step "N7: a copy of oracle.py with one byte changed fails the hash check"
python3 -I -c '
import sys
b = bytearray(open(sys.argv[1], "rb").read())
b[100] ^= 1
open(sys.argv[2], "wb").write(bytes(b))' oracle/oracle.py "$tmp/oracle_n7.py"
cmp -s oracle/oracle.py "$tmp/oracle_n7.py" && { echo "the change did not apply" >&2; exit 1; }
if hash_ok "$tmp/oracle_n7.py" 4266ad42039f5e671dbf194e1c4406b1625fa05bb801b2943728bcd867158cad; then
  echo "N7 not caught: the changed copy passes the hash check" >&2
  exit 1
fi
echo "the changed copy fails the hash check, as expected ($(sha256sum "$tmp/oracle_n7.py" | cut -d' ' -f1))"

step "R2: the Lean sources and build files of the second trial, unchanged since $trial2_run"
trial2_files="ProductPath ProductPath.lean Axioms.lean lakefile.toml lake-manifest.json lean-toolchain"
# shellcheck disable=SC2086
(cd ../realization-product-path && git diff --quiet "$trial2_run" HEAD -- $trial2_files \
  && git diff --quiet HEAD -- $trial2_files) || { echo "R2 fails: the second trial's sources changed since $trial2_run" >&2; exit 1; }
echo "unchanged: $trial2_files"

step "R3: the committed log results/f685c4d.log of the second trial reports the build and the axiom check as passed"
git show HEAD:experiments/realization-product-path/results/f685c4d.log > "$tmp/f685c4d.log"
git diff --quiet HEAD -- ../realization-product-path/results/f685c4d.log || { echo "R3 fails: the log is changed in the working tree" >&2; exit 1; }
grep -n "^==> lake[ ]build (the theorems\|^Build completed successfully\|^check-axioms: 30 reports accepted\|^All realization-product-path checks passed" "$tmp/f685c4d.log"
build_line=$(grep -n "^==> lake[ ]build (the theorems" "$tmp/f685c4d.log" | cut -d: -f1)
next_step=$(awk -v s="$build_line" 'NR > s && /^==> / { print NR; exit }' "$tmp/f685c4d.log")
[ "$(sed -n "$((next_step - 1))p" "$tmp/f685c4d.log")" = "Build completed successfully (128 jobs)." ] \
  || { echo "R3 fails: the log does not report the trial's build as passed" >&2; exit 1; }
grep -q "^check-axioms: 30 reports accepted; allowed axioms: propext, Classical.choice, Quot.sound$" "$tmp/f685c4d.log" \
  || { echo "R3 fails: the log does not report the axiom check (--count 30) as passed" >&2; exit 1; }
reused="fixed_not_fit_exact fixed_not_fit_rustOnly pD_no_claim pD_tested pD_narrow pD_further_missing pD_further_narrow pD_site_unavailable pD_invalidName"
for t in $reused; do
  grep -n "^accepted: 'ProductPath\.$t': " "$tmp/f685c4d.log" | sed 's/^/results\/f685c4d.log:/' \
    || { echo "R3 fails: $t is not accepted in the log" >&2; exit 1; }
done

step "R4: the second trial's check.sh, unchanged, at the run commit (outputs in its ignored out/ and .lake/)"
status_before=$(git status --porcelain)
set +e
bash ../realization-product-path/check.sh > out/r4.log 2>&1
rc=$?
set -e
echo "exit code: $rc (full output in out/r4.log, $(wc -l < out/r4.log) lines)"
grep '^==> \|^commit: \|^Build completed\|^check-axioms: \|^All realization-product-path\|^FAIL' out/r4.log | sed 's/^/  r4: /'
[ "$rc" -eq 0 ] || { echo "R4 fails: the second trial's check.sh exits with $rc; every reused row is incomplete" >&2; exit 1; }
for t in $reused; do
  line=$(grep -n "^accepted: 'ProductPath\.$t': " out/r4.log) \
    || { echo "R4 fails: $t is missing from the re-run's axiom report" >&2; exit 1; }
  echo "  r4 out/r4.log:$line"
  axioms=${line#*\': }
  if [ "$axioms" != "no axioms" ]; then
    for a in ${axioms//,/ }; do
      case "$a" in
        propext|Classical.choice|Quot.sound) ;;
        *) echo "R4 fails: $t depends on $a" >&2; exit 1 ;;
      esac
    done
  fi
done
status_after=$(git status --porcelain)
if [ "$status_before" != "$status_after" ] || [ -n "$(git status --porcelain -- ../realization-product-path)" ]; then
  diff <(echo "$status_before") <(echo "$status_after") || true
  echo "R4 fails: the re-run changed a file that git sees" >&2
  exit 1
fi
echo "git status is the same before and after; ignored outputs of the re-run:"
git status --porcelain --ignored -- ../realization-product-path | sed 's/^/  /'

step "H13: the files edited since $prereg are under experiments/realization-plan-check/ or its unit"
outside=$( (cd ../.. && { git diff --name-only "$prereg"; git ls-files --others --exclude-standard; }) \
  | sort -u | grep -v '^experiments/realization-plan-check/' \
  | grep -vx 'governance/units/realization-plan-check/package\.json' || true)
if [ -n "$outside" ]; then
  echo "$outside" >&2
  echo "H13 refuted: files outside the trial are edited" >&2
  exit 1
fi
git diff --quiet "$prereg" -- ../realization-product-path || { echo "H13 refuted: experiments/realization-product-path changed" >&2; exit 1; }
echo "no file outside experiments/realization-plan-check/ and governance/units/realization-plan-check/package.json is edited"

step "lake build of evident-std alone (std/, Lean core only)"
(cd ../../std && lake build)

# The memory bound of every Lean process: resident memory, in KiB (scripts/lean-mem.py).
rss_kib=3145728
vm_kib=67108864
lean_mem="python3 -I $PWD/../../scripts/lean-mem.py"
step "lake build of the shared evidentc library alone (repository root, no mathlib), every process under $((rss_kib / 1048576)) GiB of resident memory"
(cd ../.. && $lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake build)

step "lake build (the theorems, and every #guard of the trial), every process under $((rss_kib / 1048576)) GiB of resident memory"
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake build

step "scan of the Lean sources, and lint-experiments.py"
lean_sources="PlanCheck PlanCheck.lean Main.lean Axioms.lean controls"
# shellcheck disable=SC2086
if grep -rnE "native_decide|decide \+native|bv_decide|debug\.skipKernelTC|implemented_by|@\[extern|\bunsafe\b|\bsorry\b|\badmit\b|(^|[^#[:alnum:]_.])axiom\b|^import Mathlib" \
    --include='*.lean' $lean_sources; then
  echo "the sources hold a forbidden word (see PREREGISTRATION.md, Scan of the sources)" >&2
  exit 1
fi
echo "no forbidden word in: $lean_sources"
python3 -I ../../scripts/lint-experiments.py ../.. > out/lint.log
findings=$(grep -E '^\s*E-[a-z-]+ realization-plan-check:' out/lint.log || true)
if [ -n "$findings" ]; then
  echo "$findings" >&2
  echo "lint-experiments.py reports an inconsistency (E) for realization-plan-check" >&2
  exit 1
fi
grep -E '^\s*[A-Z]-[a-z-]+ realization-plan-check:' out/lint.log || true
echo "lint-experiments.py: no finding of code E for realization-plan-check"

step "axioms of the registered theorems"
declared=$(grep -h '^theorem ' PlanCheck/*.lean | awk '{ print $2 }' | sort)
printed=$(grep '^#print axioms ' Axioms.lean | sed 's/^#print axioms PlanCheck\.//' | sort)
n=$(echo "$declared" | wc -l)
echo "theorems declared in the registered files: $n; printed by Axioms.lean: $(echo "$printed" | wc -l)"
if [ "$declared" != "$printed" ]; then
  diff <(echo "$declared") <(echo "$printed") || true
  echo "Axioms.lean does not print exactly the theorems of the registered files" >&2
  exit 1
fi
for t in fitD fitS fitF fitDexact fitSexact pD_rust_meets pS_rust_meets pF_wgsl_meets \
    pDexact_rust_meets pSexact_rust_meets pS_no_claim pS_tested pS_narrow pF_no_claim \
    pF_tested pF_narrow p0_profile; do
  echo "$declared" | grep -qx "$t" || { echo "the registered theorem $t is missing" >&2; exit 1; }
done
[ "$n" -eq 21 ] || { echo "expected 21 theorems (the --count below), found $n" >&2; exit 1; }
axioms=$($lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean Axioms.lean)
echo "$axioms"
python3 -I ../../scripts/check-axioms.py check --count 21 <<<"$axioms"
echo "post hoc theorems: none (no PostHoc.lean), so no second call"

step "N5: the term of pD_rust_meets at the exact statement fails to elaborate"
set +e
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean controls/N5.lean > out/n5.log 2>&1
rc=$?
set -e
sed 's/^/  /' out/n5.log | head -n 12
if [ "$rc" -eq 0 ] || [ "$(grep -c 'error' out/n5.log)" -ne 1 ] || ! grep -q 'error: Type mismatch' out/n5.log; then
  echo "N5 not caught: the exact statement for pD elaborated, or failed for another reason (exit code $rc)" >&2
  exit 1
fi
echo "fails with one type mismatch (exit code $rc), as expected"

step "N4: each guard of H1, H2, H8-H11 with its expected value changed fails on its own"
python3 -I controls/n4.py out/n4
caught=0
for f in out/n4/*.lean; do
  set +e
  $lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean "$f" > "$tmp/n4.log" 2>&1
  rc=$?
  set -e
  if [ "$rc" -eq 0 ] || [ "$(grep -c 'error' "$tmp/n4.log")" -ne 1 ] \
      || ! grep -q 'did not evaluate to `true`' "$tmp/n4.log"; then
    cat "$tmp/n4.log" >&2
    echo "N4 not caught: $(basename "$f" .lean) (exit code $rc)" >&2
    exit 1
  fi
  caught=$((caught + 1))
done
echo "N4: $caught controls, each failed with one failed guard"
[ "$caught" -eq 58 ] || { echo "expected 58 controls, ran $caught" >&2; exit 1; }

step "H1, H2: the literal texts and the five texts of the checked plans, against the pinned SHA-256"
emit() {
  $lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean --run Main.lean "$@"
}
emit literal direct > out/L_direct.txt
emit literal split > out/L_split.txt
emit literal fixed > out/L_fixed.txt
for plan in pD pS pDexact pSexact; do
  emit "$plan" > "out/$plan.rs"
done
emit pF > out/pF.wgsl
# The values of PREREGISTRATION.md (Fixture, Literal texts), each of a literal with one final
# newline.
sha256sum -c - <<'SUMS'
f1a53c952cd3e61fcfea6bb5c5edaa633ea2eb2d958b130d587151f63b35e43b  out/L_direct.txt
a993ce48a65d77467576ff549671d0beb91a0817357d1d9c60cbd7242c7da20b  out/L_split.txt
35a9de966286c41573b35d379906ebd29defff63415cdea5a3bf31f05e167475  out/L_fixed.txt
f1a53c952cd3e61fcfea6bb5c5edaa633ea2eb2d958b130d587151f63b35e43b  out/pD.rs
f1a53c952cd3e61fcfea6bb5c5edaa633ea2eb2d958b130d587151f63b35e43b  out/pDexact.rs
a993ce48a65d77467576ff549671d0beb91a0817357d1d9c60cbd7242c7da20b  out/pS.rs
a993ce48a65d77467576ff549671d0beb91a0817357d1d9c60cbd7242c7da20b  out/pSexact.rs
35a9de966286c41573b35d379906ebd29defff63415cdea5a3bf31f05e167475  out/pF.wgsl
SUMS

# judge <run> <accuracy> <label>: runs the oracle, unchanged, and sets `verdict` to accepted
# (exit 0, last line `<label>: PASS`), rejected (exit 1, last line `<label>: FAIL`) or
# malfunction (anything else).
judge() {
  set +e
  python3 -I oracle/oracle.py --accuracy "$2" --name "$3" < "$1" > "$tmp/judge.log" 2>&1
  local code=$?
  set -e
  local last
  last=$(tail -n 1 "$tmp/judge.log")
  if [ "$code" -eq 0 ] && [ "$last" = "$3: PASS" ]; then
    verdict=accepted
  elif [ "$code" -eq 1 ] && [ "$last" = "$3: FAIL" ]; then
    verdict=rejected
  else
    verdict=malfunction
  fi
  sed 's/^/  /' "$tmp/judge.log"
  echo "  $3: oracle exit code $code, $verdict"
}

# run_rust <text> <dir>: compiles the text with the driver in <dir> and runs it into <dir>/run.txt.
run_rust() {
  mkdir -p "$2"
  cp driver.rs "$2/driver.rs"
  cp "$1" "$2/scale.rs"
  rustc --edition=2021 -Dwarnings -O "$2/driver.rs" -o "$2/driver"
  "$2/driver" > "$2/run.txt"
  rm -f "$2/driver"
  echo "  $(basename "$2"): $(wc -l < "$2/run.txt") lines, sha256 $(sha256sum "$2/run.txt" | cut -d' ' -f1)"
}

step "H6: rustc compiles each Rust text with the driver; each run judged by the oracle at its need's accuracy"
for pair in "pD within:2" "pS within:2" "pDexact exact" "pSexact exact"; do
  set -- $pair
  run_rust "out/$1.rs" "$tmp/$1"
  judge "$tmp/$1/run.txt" "$2" "$1"
  case "$verdict" in
    accepted) ;;
    rejected) echo "H6 refuted: the oracle rejects the run of the text of $1 at $2" >&2; exit 1 ;;
    *) echo "H6 incomplete: the oracle malfunctions on the run of $1" >&2; exit 1 ;;
  esac
  grep -qx "$1: 65536 of 65536 inputs of the need meet $2" "$tmp/judge.log" \
    || { echo "H6 refuted: not every input of the need meets $2 for $1" >&2; exit 1; }
  if grep -qx "$1: x=65536 y=45875 (scale(65536)=45875, equal) -- outside the need, not judged" "$tmp/judge.log"; then
    echo "  $1: at 65536 (outside the need) the value is 45875, equal, as expected"
  else
    echo "  $1: FINDING: at 65536 (outside the need) the value is not 45875 (not judged)"
  fi
done
cp "$tmp/pD/run.txt" "$tmp/run_pD.txt"
for plan in pS pDexact pSexact; do rm -rf "${tmp:?}/$plan"; done

step "N1: the oracle on changed copies of the run of pD (verdicts that oracle/SPEC.md fixes)"
python3 -I controls/n1.py "$tmp/run_pD.txt" "$tmp/n1"
n1="missing32768 within:2 rejected
dup100 within:2 rejected
swap10_11 within:2 rejected
extra65537 within:2 rejected
drop65536 within:2 rejected
plus3at1000 within:2 rejected
plus1at1000 exact rejected
zeroat65536 within:2 accepted
plus2at1000 within:2 accepted
plus1at1000 within:2 accepted"
count=0
while read -r name acc want; do
  judge "$tmp/n1/$name.txt" "$acc" "$name"
  if [ "$verdict" != "$want" ]; then
    echo "H6 incomplete: the oracle gives $verdict on the N1 case $name ($acc), not $want: it does not do what SPEC.md states" >&2
    exit 1
  fi
  if [ "$name" = zeroat65536 ] && ! grep -q '^zeroat65536: x=65536 y=0 (scale(65536)=45875, differs)' "$tmp/judge.log"; then
    echo "H6 incomplete: the value at 65536 is not reported as differs" >&2
    exit 1
  fi
  echo "  N1 $name ($acc): $verdict, as expected"
  count=$((count + 1))
done <<<"$n1"
[ "$count" -eq 10 ] || { echo "expected 10 N1 cases, ran $count" >&2; exit 1; }
rm -rf "$tmp/n1"

step "N2: the direct text with 7u32 changed to 6u32, and the formula of fixed in Rust, compiled and judged"
sed 's/7u32/6u32/' out/pD.rs > "$tmp/six.rs"
cmp -s out/pD.rs "$tmp/six.rs" && { echo "the change did not apply" >&2; exit 1; }
run_rust "$tmp/six.rs" "$tmp/six"
run_rust controls/fixed_formula.rs "$tmp/fixedrs"
n2="six within:2 rejected
six exact rejected
fixedrs within:2 accepted
fixedrs exact rejected"
while read -r name acc want; do
  judge "$tmp/$name/run.txt" "$acc" "$name"
  if [ "$verdict" != "$want" ]; then
    echo "N2 not caught: the oracle gives $verdict on $name at $acc, not $want" >&2
    exit 1
  fi
  echo "  N2 $name ($acc): $verdict, as expected"
done <<<"$n2"
rm -rf "$tmp"

step "H7: naga validates the WGSL text of pF (validated, not executed)"
naga out/pF.wgsl

step "N6: the WGSL text with 45875u changed to 45875.0 is rejected by naga"
sed 's/45875u/45875.0/' out/pF.wgsl > out/pF_n6.wgsl
cmp -s out/pF.wgsl out/pF_n6.wgsl && { echo "the change did not apply" >&2; exit 1; }
set +e
naga out/pF_n6.wgsl > out/n6.log 2>&1
rc=$?
set -e
cat out/n6.log
[ "$rc" -ne 0 ] || { echo "N6 not caught: naga accepted the changed WGSL" >&2; exit 1; }
echo "rejected (exit code $rc), as expected"

current=""
echo "All realization-plan-check checks passed."
