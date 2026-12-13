#!/usr/bin/env bash
# Run the checks of the third-target-probe experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: evident-std and the shared evidentc library each on its own; the proofs (Lean core,
# evidentc, target-capabilities, xoshiro128-output and tile-pattern, no mathlib, every Lean
# process under a bound of 3 GiB of resident memory); no native_decide; the axioms of the
# theorems (none may trust Lean.ofReduceBool); the report and the diagnostics of the Go
# legality; then, only where the pinned Go toolchain is installed, the Go steps: go build and
# go vet on the emitted models, the emitted functions against the vectors of the models, the
# programs legal for Go outside the IR validity against the IR's values, the negative controls
# that the Go compiler must reject, and the zero-value bypass; likewise, only where the pinned
# Kotlin compiler is found (the variable KOTLINC, or kotlinc on the PATH), the Kotlin steps:
# the printed models against the same vectors, the printed shifts against the masking that the
# Kotlin library documents, and the Kotlin negative controls; and the tested claims of the
# manifest. Each run of the Go or the Kotlin steps writes what it observed to a record
# (out/go-record.json, out/kotlin-record.json) and fails unless it equals the committed record
# (records/go.json, records/kotlin.json), the date apart; the tested claims are verified
# against the committed records, so a run without the tools (CI) still checks that the
# manifest says what the recorded run observed. When a run observes something else (a new
# version, a changed count), replace the committed record with the fresh one, update the
# claims and their run date in Main.lean, and run again. Without the pinned tool its steps are
# skipped, and the check says so.
#
# Neither Go nor Kotlin is a tool of the default CI (ci.json selects none), and nothing is
# fetched: Go runs with GOTOOLCHAIN=local and GOPROXY=off, both on their standard libraries only.
#
# Usage: bash experiments/third-target-probe/check.sh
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
python3 -I ../../scripts/check-axioms.py check --count 37 <<<"$axioms"

# What the checks observe, for the tested claims of the manifest (scripts/tested-claims.py).
tc=../../scripts/tested-claims.py
rec=out/tested-claims.json
rm -f "$rec"

step "report: the Go files, the vectors, the rejected programs, the diagnostics, the manifest"
for c in go-models go-difference kotlin-models kotlin-difference vectors-models vectors-difference vectors-difference-masked rejected-overflow \
    rejected-zero-divisor rejected-unused diagnostics manifest; do
  lake exe report "$c" > "out/$c.txt"
  [ -s "out/$c.txt" ] || { echo "empty output: report $c" >&2; exit 1; }
done

step "diagnostics: each program the Go legality rejects names the operation and the reason"
for line in \
  'div_by_param: rejected' \
  'const_overflow: rejected' \
  'const_zero_divisor: rejected' \
  'unused: rejected' \
  'reason := TargetCapabilities.Reason.divisorNotNonZero' \
  'reason := ThirdTargetProbe.GoReason.constOverflow' \
  'reason := ThirdTargetProbe.GoReason.unusedVariable' \
  'shift_far: accepted'; do
  grep -qF -- "$line" out/diagnostics.txt || { cat out/diagnostics.txt >&2; echo "missing: $line" >&2; exit 1; }
done

# The Go toolchain the tested claims name. Another version, or none, skips the Go steps.
go_pinned="go1.24.7 linux/amd64"
go_found=""
if command -v go >/dev/null; then
  go_found=$(GOTOOLCHAIN=local go version | sed 's/^go version //')
fi

# expect_rejected LOG PATTERN COMMAND...: COMMAND must fail, not for a missing tool (exit code
# 127), and write PATTERN to LOG.
expect_rejected() {
  local log="$1" pattern="$2" rc=0
  shift 2
  "$@" > "$log" 2>&1 || rc=$?
  if [ "$rc" -eq 0 ] || [ "$rc" -eq 127 ] || ! grep -q -- "$pattern" "$log"; then
    cat "$log" >&2
    echo "not rejected as expected (exit code $rc, expected the message: $pattern): $*" >&2
    exit 1
  fi
}

if [ "$go_found" = "$go_pinned" ]; then
  export GOTOOLCHAIN=local GOPROXY=off GOFLAGS= GOCACHE="$PWD/out/go-cache"
  gorec=out/go-record.json
  rm -f "$gorec"
  python3 "$tc" set "$gorec" date "$(date -u +%F)"
  python3 "$tc" set "$gorec" host "$(uname -m) $(uname -s)"
  python3 "$tc" set "$gorec" version "$go_found"
  rm -rf out/go
  mkdir -p out/go/models out/go/difference out/go/rejected

  step "go build and go vet on the emitted models, with the runner"
  cp out/go-models.txt out/go/models/kernels.go
  cp runner/harness.go runner/table_models.go out/go/models/
  (cd out/go/models && go vet kernels.go harness.go table_models.go)
  (cd out/go/models && go build -o ../models-runner kernels.go harness.go table_models.go)

  step "the emitted Go functions against the vectors of the models"
  out/go/models-runner out/vectors-models.txt | tee out/go/models.log
  python3 "$tc" grab-all "$gorec" models. out/go/models.log \
    '^function (?P<key>\S+) inputs (?P<inputs>\d+) mismatches (?P<mismatches>\d+)$'
  python3 "$tc" grab "$gorec" handwritten.inputs out/go/models.log '^handwritten inputs (\d+) '
  python3 "$tc" grab "$gorec" handwritten.mismatches out/go/models.log '^handwritten inputs \d+ mismatches (\d+)$'

  step "the programs legal for Go outside the IR validity: go build, the IR's values, go vet reports the shift by 40"
  cp out/go-difference.txt out/go/difference/difference.go
  cp runner/harness.go runner/table_difference.go out/go/difference/
  (cd out/go/difference && go build -o ../difference-runner difference.go harness.go table_difference.go)
  out/go/difference-runner out/vectors-difference.txt | tee out/go/difference.log
  python3 "$tc" grab-all "$gorec" difference. out/go/difference.log \
    '^function (?P<key>\S+) inputs (?P<inputs>\d+) mismatches (?P<mismatches>\d+)$'
  expect_rejected out/go/difference-vet.log "too small for shift of 40" \
    bash -c 'cd out/go/difference && go vet difference.go harness.go table_difference.go'

  step "negative control: the programs the Go legality rejects, printed through the unchecked lowering, fail go build"
  cp out/rejected-overflow.txt out/go/rejected/overflow.go
  cp out/rejected-zero-divisor.txt out/go/rejected/zero_divisor.go
  cp out/rejected-unused.txt out/go/rejected/unused.go
  expect_rejected out/go/overflow.log "overflows uint32" \
    bash -c 'cd out/go/rejected && go build -o /dev/null overflow.go'
  expect_rejected out/go/zero_divisor.log "division by zero" \
    bash -c 'cd out/go/rejected && go build -o /dev/null zero_divisor.go'
  expect_rejected out/go/unused.log "declared and not used: t" \
    bash -c 'cd out/go/rejected && go build -o /dev/null unused.go'

  step "negative control: the zero value of a refined type bypasses its constructor, and the division that trusts it panics"
  (cd runner/zerovalue && go vet ./refined . && go run .) | tee out/go/zerovalue.log
  for line in 'constructor refuses 0: true' 'zero value holds: 0' \
    'recovered: runtime error: integer divide by zero'; do
    grep -qxF -- "$line" out/go/zerovalue.log || { echo "missing: $line" >&2; exit 1; }
  done
  expect_rejected out/go/literal.log "unexported field v" \
    bash -c 'cd runner/zerovalue && go build -o /dev/null ./literal'
  python3 "$tc" set "$gorec" controls "passed"

  step "the Go run observed what records/go.json records (the date apart)"
  python3 "$tc" same records/go.json "$gorec"
else
  step "Go steps skipped"
  echo "SKIPPED: the Go steps need the Go toolchain $go_pinned (found: ${go_found:-none}); the tested claims about them are verified against records/go.json only, not run again"
fi

# The Kotlin compiler the tested claims name. Another version, or none, skips the Kotlin steps.
kotlinc_pinned="kotlinc-jvm 2.1.0 (JRE 21.0.13.1+2-1-24.04.1-Ubuntu)"
kotlinc_bin="${KOTLINC:-$(command -v kotlinc || true)}"
kotlinc_found=""
if [ -n "$kotlinc_bin" ] && [ -x "$kotlinc_bin" ] && command -v java >/dev/null; then
  kotlinc_found=$("$kotlinc_bin" -version 2>&1 | sed -n 's/^info: \(kotlinc-jvm .*\)$/\1/p' | head -n 1)
fi

if [ "$kotlinc_found" = "$kotlinc_pinned" ]; then
  ktrec=out/kotlin-record.json
  rm -f "$ktrec"
  python3 "$tc" set "$ktrec" date "$(date -u +%F)"
  python3 "$tc" set "$ktrec" host "$(uname -m) $(uname -s)"
  python3 "$tc" set "$ktrec" version "$kotlinc_found"
  rm -rf out/kotlin
  mkdir -p out/kotlin/models out/kotlin/difference

  step "kotlinc on the printed models, with the runner; the Kotlin functions against the vectors of the models"
  cp out/kotlin-models.txt out/kotlin/models/Kernels.kt
  cp runner/kotlin/Harness.kt runner/kotlin/TableModels.kt out/kotlin/models/
  "$kotlinc_bin" -nowarn out/kotlin/models/Kernels.kt out/kotlin/models/Harness.kt \
    out/kotlin/models/TableModels.kt -include-runtime -d out/kotlin/models.jar
  java -cp out/kotlin/models.jar HarnessKt out/vectors-models.txt | tee out/kotlin/models.log
  python3 "$tc" grab-all "$ktrec" models. out/kotlin/models.log \
    '^function (?P<key>\S+) inputs (?P<inputs>\d+) mismatches (?P<mismatches>\d+)$'

  step "the printed shifts mask their count: the Kotlin difference programs against the IR's values"
  cp out/kotlin-difference.txt out/kotlin/difference/Difference.kt
  cp runner/kotlin/Harness.kt runner/kotlin/TableDifference.kt out/kotlin/difference/
  "$kotlinc_bin" -nowarn out/kotlin/difference/Difference.kt out/kotlin/difference/Harness.kt \
    out/kotlin/difference/TableDifference.kt -include-runtime -d out/kotlin/difference.jar
  java -cp out/kotlin/difference.jar HarnessKt out/vectors-difference.txt --count-mismatches \
    | tee out/kotlin/difference.log
  python3 "$tc" grab-all "$ktrec" difference. out/kotlin/difference.log \
    '^function (?P<key>\S+) inputs (?P<inputs>\d+) mismatches (?P<mismatches>\d+)$'
  java -cp out/kotlin/difference.jar HarnessKt out/vectors-difference-masked.txt \
    | tee out/kotlin/masked.log
  python3 "$tc" grab-all "$ktrec" masked. out/kotlin/masked.log \
    '^function (?P<key>\S+) inputs (?P<inputs>\d+) mismatches (?P<mismatches>\d+)$'

  step "Kotlin negative controls: division by zero, a refused value class, a wrapping constant"
  "$kotlinc_bin" -nowarn runner/kotlin/Controls.kt -include-runtime -d out/kotlin/controls.jar
  java -cp out/kotlin/controls.jar ControlsKt | tee out/kotlin/controls.log
  for line in 'division by zero: ArithmeticException' 'refined zero: IllegalArgumentException' \
    'constant overflow: 0'; do
    grep -qxF -- "$line" out/kotlin/controls.log || { echo "missing: $line" >&2; exit 1; }
  done
  python3 "$tc" set "$ktrec" controls "passed"

  step "the Kotlin run observed what records/kotlin.json records (the date apart)"
  python3 "$tc" same records/kotlin.json "$ktrec"
else
  step "Kotlin steps skipped"
  echo "SKIPPED: the Kotlin steps need $kotlinc_pinned and java (found: ${kotlinc_found:-none}); the tested claims about them are verified against records/kotlin.json only, not run again"
fi

step "tested claims: the manifest states what the checks above observed"
cp out/manifest.txt out/manifest.json
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with one mismatch more must fail.
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json go_difference_runs \
  "with 0 mismatches; go vet" "with 1 mismatches; go vet"
# Teeth: the manifest with another number of masked mismatches must fail.
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json kotlin_shift_masks \
  "differs from the IR on " "differs from the IR on 1"

current=""
echo "All third-target-probe checks passed."
