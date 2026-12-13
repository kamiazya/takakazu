#!/usr/bin/env bash
# Run the checks of the f32-neg-print experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: evident-std and the shared evidentc library each on its own; the proofs (Lean core
# and evidentc, no mathlib, every Lean process under a bound of 3 GiB of resident memory); no
# native_decide; the axioms of the theorems (none may trust Lean.ofReduceBool); the printed
# Rust and WGSL of the cases (F32NegPrint.cases), parsed back with syn and with naga (which
# also validates the WGSL), have the trees they were printed from (parse-check), naga-cli
# validates the WGSL, and the Rust compiles with rustc -D warnings; teeth: the same text with the parentheses around a negated
# receiver dropped and with `-(n as f32)` written `-n as f32` must differ in tree, and with
# `-(-x)` written `--x` must not parse as WGSL nor compile as Rust under -D warnings.
#
# Requires lake, python3, cargo and rustc 1.97.1 (with rustup, for example
# RUSTUP_TOOLCHAIN=1.97.1), and naga-cli; cargo builds parse-check with --locked (the versions of Cargo.lock),
# the crates that experiments/evident-kernels/printer-check uses.
#
# Usage: bash experiments/f32-neg-print/check.sh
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

for tool in lake python3 cargo rustc naga sed cmp; do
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

step "lake build (checks the proofs), every process under $((rss_kib / 1048576)) GiB of resident memory"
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
python3 -I ../../scripts/check-axioms.py check --count 1 <<<"$axioms"

step "the printed Rust and WGSL parse back (syn, naga) to the trees they were printed from"
lake exe cases rust > out/cases.rs
lake exe cases wgsl > out/cases.wgsl
lake exe cases forms > out/forms.txt
echo "$(wc -l < out/forms.txt) functions (Rust and WGSL)"
RUSTFLAGS=-Dwarnings cargo build --locked --manifest-path parse-check/Cargo.toml --target-dir out/cargo-target
parse_check=out/cargo-target/debug/f32-neg-print-parse-check
"$parse_check" out/forms.txt out/cases.rs out/cases.wgsl

step "naga-cli validates the printed WGSL"
naga --version
naga out/cases.wgsl

step "the printed Rust compiles with rustc -D warnings"
rustc --version
rustc --edition 2021 --crate-type lib -D warnings --out-dir out out/cases.rs

step "teeth: dropped parentheses around a negation must fail"
# A negated receiver of .sqrt(), .trunc() or .floor() without its parentheses.
sed -E 's/\((-[a-z]+)\)\.(sqrt|trunc|floor)\(/\1.\2(/g' out/cases.rs > out/teeth-receiver.rs
# A negated conversion without its parentheses, where it is not a receiver (`-n as f32.trunc()`
# would not parse at all).
sed -E 's/-\(n as f32\)($|\))/-n as f32\1/' out/cases.rs > out/teeth-cast.rs
# A double negation `-(-x)` written `--x`.
sed -E 's/-\(-([a-z]+)\)/--\1/g' out/cases.wgsl > out/teeth-double.wgsl
sed -E 's/-\(-([a-z]+)\)/--\1/g' out/cases.rs > out/teeth-double.rs
# The two Rust teeth still parse: each is caught by the comparison of trees, not by syn.
for t in teeth-receiver teeth-cast; do
  cmp -s out/cases.rs "out/$t.rs" && { echo "$t changed nothing" >&2; exit 1; }
  if "$parse_check" out/forms.txt "out/$t.rs" out/cases.wgsl > "out/$t.txt"; then
    echo "$t was not detected" >&2; exit 1
  fi
  if grep '^ERROR' "out/$t.txt"; then echo "$t did not parse" >&2; exit 1; fi
  echo "$t: $(grep -c '^MISMATCH rust' "out/$t.txt") Rust functions differ"
done
cmp -s out/cases.wgsl out/teeth-double.wgsl && { echo "teeth-double changed nothing" >&2; exit 1; }
if "$parse_check" out/forms.txt out/cases.rs out/teeth-double.wgsl > out/teeth-double.txt; then
  echo "WGSL with -- was not detected" >&2; exit 1
fi
grep '^ERROR wgsl' out/teeth-double.txt
# rustc parses `--x` as a double negation and rejects it by the lint double_negations.
if rustc --edition 2021 --crate-type lib -D warnings --out-dir out/teeth out/teeth-double.rs 2> out/teeth-double-rustc.txt; then
  echo "Rust with -- compiled without warnings" >&2; exit 1
fi
grep -m1 '^error: use of a double negation' out/teeth-double-rustc.txt

current=""
echo "All f32-neg-print checks passed."
