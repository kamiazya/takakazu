#!/usr/bin/env bash
# Run the checks of the realization-product-path trial (PREREGISTRATION.md).
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the tool versions; evident-std and the shared evidentc library each on its own; the
# trial (Lean core, Evident and Evidentc only, no mathlib; every Lean process under a bound of
# 3 GiB of resident memory), whose build checks the theorems and evaluates every #guard; no
# mathlib import and no native_decide; the axioms of the theorems; a guard that must fail
# (a pinned record with its decision changed), so that a passing build is known to evaluate
# the guards; the texts that the product path gives (lake exe generate), with their SHA-256
# against the texts that the guards pin; rustc on the two Rust texts with a driver, run on
# every input 0..=65535 and on 65536, against the oracle (oracle.py, P19); the negative
# controls of the oracle and of the Rust text (NC1, NC2); naga on the WGSL text and on a
# changed copy (P20, NC7). The WGSL is validated, not executed.
#
# Usage: RUSTUP_TOOLCHAIN=1.97.1 LEAN_NUM_THREADS=1 bash experiments/realization-product-path/check.sh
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
tmp=out/rust-tmp
rm -rf "$tmp"
mkdir -p "$tmp"

step "versions"
echo "commit: $(git rev-parse HEAD)"
if [ -n "$(git status --porcelain -- . ../../governance/units/realization-product-path)" ]; then
  echo "working tree: changes under experiments/realization-product-path or its unit (not committed)"
else
  echo "working tree: clean for experiments/realization-product-path and its unit"
fi
lean --version
rustc --version
naga --version
python3 -I --version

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

step "no mathlib import and no native_decide in the sources"
if grep -rn '^import Mathlib' ProductPath ProductPath.lean Main.lean; then
  echo "mathlib is not allowed in this package" >&2
  exit 1
fi
if grep -rn "native_decide\|bv_decide" ProductPath ProductPath.lean Main.lean; then
  echo "native evaluation is not allowed (the kernel must decide concrete statements)" >&2
  exit 1
fi

step "axioms of the theorems"
axioms=$($lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean Axioms.lean)
echo "$axioms"
python3 -I ../../scripts/check-axioms.py check --count 30 <<<"$axioms"

step "control: a guard with a changed record fails the elaboration (NC5)"
cat > out/GuardControl.lean <<'LEAN'
import ProductPath
open ProductPath
#guard pinned (Evidentc.Realization.selectWith Pcommon Q1 cands) { recP2 with decision := .refused }
LEAN
set +e
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean out/GuardControl.lean > out/guard_control.log 2>&1
rc=$?
set -e
if [ "$rc" -eq 0 ] || ! grep -q "error" out/guard_control.log; then
  cat out/guard_control.log >&2
  echo "the changed guard did not fail (exit code $rc)" >&2
  exit 1
fi
echo "the changed guard fails (exit code $rc), as expected"

step "the texts of the product path, and their SHA-256 against the texts the guards pin"
lake exe generate direct > out/direct.rs
lake exe generate split > out/split.rs
lake exe generate fixed > out/fixed.wgsl
# SHA-256 of directText, splitText and fixedText of ProductPath/Fixture.lean, each with the
# final newline of IO.println. The guards of ProductPath/Plans.lean pin that the path returns
# these texts, and that they equal those of Evidentc.Realization.Examples.
sha256sum -c - <<'SUMS'
f1a53c952cd3e61fcfea6bb5c5edaa633ea2eb2d958b130d587151f63b35e43b  out/direct.rs
a993ce48a65d77467576ff549671d0beb91a0817357d1d9c60cbd7242c7da20b  out/split.rs
35a9de966286c41573b35d379906ebd29defff63415cdea5a3bf31f05e167475  out/fixed.wgsl
SUMS

step "rustc compiles the Rust texts with the driver; run on 0..=65536 against the oracle (P19)"
cp driver.rs out/direct.rs out/split.rs "$tmp"/
rustc --edition=2021 -Dwarnings -O "$tmp/driver.rs" -o "$tmp/driver"
"$tmp/driver" > "$tmp/run.txt"
sha256sum "$tmp/run.txt"
python3 -I oracle.py "$tmp/run.txt" | tee out/oracle.log

step "controls of the oracle: 8x/10, one more at 65535, a run one line short (NC1)"
head -n 65536 "$tmp/run.txt" > "$tmp/run_short.txt"
controls=0
for args in "$tmp/run.txt --variant eight" "$tmp/run.txt --variant off-at-max" "$tmp/run_short.txt"; do
  set +e
  # shellcheck disable=SC2086
  python3 -I oracle.py $args > "$tmp/control.log" 2>&1
  rc=$?
  set -e
  if [ "$rc" -ne 1 ] || ! grep -qx "oracle: FAIL" "$tmp/control.log"; then
    cat "$tmp/control.log" >&2
    echo "the oracle did not reject: $args (exit code $rc)" >&2
    exit 1
  fi
  grep -v '^oracle: FAIL$' "$tmp/control.log" | sed 's/^/  /'
  echo "rejected (exit code 1), as expected: oracle.py ${args#"$tmp"/}"
  controls=$((controls + 1))
done
[ "$controls" -eq 3 ] || { echo "expected 3 controls of the oracle, ran $controls" >&2; exit 1; }

step "control: the direct text with 7u32 changed to 6u32, compiled and run, is rejected (NC2)"
sed 's/7u32/6u32/' out/direct.rs > "$tmp/direct.rs"
if cmp -s out/direct.rs "$tmp/direct.rs"; then
  echo "the change did not apply" >&2
  exit 1
fi
rustc --edition=2021 -Dwarnings -O "$tmp/driver.rs" -o "$tmp/driver_nc2"
"$tmp/driver_nc2" > "$tmp/run_nc2.txt"
set +e
python3 -I oracle.py "$tmp/run_nc2.txt" > "$tmp/nc2.log" 2>&1
rc=$?
set -e
cat "$tmp/nc2.log"
if [ "$rc" -ne 1 ] || ! grep -q '^direct: x = ' "$tmp/nc2.log" || grep -q '^split: x = ' "$tmp/nc2.log"; then
  echo "the oracle did not reject exactly the changed direct (exit code $rc)" >&2
  exit 1
fi
echo "rejected (exit code 1), as expected"
rm -rf "$tmp"

step "naga validates the WGSL text (P20; validated, not executed)"
naga out/fixed.wgsl

step "control: the WGSL text with 45875u changed to 45875.0 is rejected by naga (NC7)"
sed 's/45875u/45875.0/' out/fixed.wgsl > out/fixed_nc7.wgsl
if cmp -s out/fixed.wgsl out/fixed_nc7.wgsl; then
  echo "the change did not apply" >&2
  exit 1
fi
set +e
naga out/fixed_nc7.wgsl > out/nc7.log 2>&1
rc=$?
set -e
cat out/nc7.log
if [ "$rc" -eq 0 ]; then
  echo "naga accepted the changed WGSL" >&2
  exit 1
fi
echo "rejected (exit code $rc), as expected"

current=""
echo "All realization-product-path checks passed."
