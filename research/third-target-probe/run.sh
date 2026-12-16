#!/usr/bin/env bash
# Regenerate the probe's results: build, axiom inventory, generated Go, Go tests (amd64),
# cross-compiled assembly, negative control 7, and the Kotlin/JVM contrast.
#
#   research/third-target-probe/run.sh [OUT_DIR]
#
# Environment: KOTLINC=/path/to/kotlinc/bin/kotlinc (optional; see README.md),
# N (random records per u32 function, default 1000000), NF32 (per binary32 file, default 1000000).
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$HERE/../.." && pwd)"
OUT="${1:-$(mktemp -d)}"
N="${N:-1000000}"
NF32="${NF32:-1000000}"
mkdir -p "$OUT"
export PATH="$HOME/.elan/bin:$PATH"
export GOTOOLCHAIN=local GOFLAGS=-mod=mod
GODIR="$HERE/go"
cd "$ROOT"

section() { printf '\n== %s\n' "$*"; }

section "versions"
echo "lean-toolchain: $(cat lean-toolchain)"
lean --version
go version
go version | grep -q "go1.24.7 " || echo "WARNING: the pre-registration pins Go 1.24.7"
java -version 2>&1 | grep -v '^Picked up'
if [[ -n "${KOTLINC:-}" ]]; then "$KOTLINC" -version 2>&1 | grep -v '^Picked up'; else echo "kotlinc: not given (KOTLINC unset)"; fi
echo "git: $(git rev-parse HEAD)"

section "lean build (Probe)"
start=$(date +%s)
lake build Probe 2>&1 | grep -E '^(error|Build completed)' || true
echo "lake build Probe: $(( $(date +%s) - start )) s"

section "axiom inventory"
lake env lean Probe/Axioms.lean | tee "$OUT/axioms.txt"
if grep -E 'sorryAx|ofReduceBool|ofReduceNat' "$OUT/axioms.txt"; then
  echo "FAIL: sorry or native evaluation in the axioms"; exit 1
fi
extra=$(grep -o '\[.*\]' "$OUT/axioms.txt" | tr -d '[]' | tr ',' '\n' | sed 's/ //g' | sort -u |
  grep -v -E '^(propext|Classical.choice|Quot.sound|)$' || true)
if [[ -n "$extra" ]]; then echo "FAIL: other axioms: $extra"; exit 1; fi
echo "axioms: only propext, Classical.choice, Quot.sound ($(grep -c "depends on\|does not depend" "$OUT/axioms.txt") declarations)"

section "generate Go and vectors"
start=$(date +%s)
lake env lean --run Probe/Go/Gen.lean "$GODIR" "$OUT/vectors" "$N" "$NF32"
echo "generation: $(( $(date +%s) - start )) s"
( cd "$GODIR" && sha256sum ir_gen.go divnz_gen.go testdata/vectors.txt )
git diff --stat -- "$GODIR" || true

section "go build / vet / test (amd64)"
( cd "$GODIR" && go build ./... && echo "go build: ok" && go vet ./... && echo "go vet: ok" )
( cd "$GODIR" && PROBE_VECTORS="$OUT/vectors" go test -count=1 -v ./... ) > "$OUT/go-test.txt" 2>&1 \
  && echo "go test: ok" || { echo "go test: FAILED"; cat "$OUT/go-test.txt"; exit 1; }
grep -E 'AGREEMENT|OBSERVATION|CONTROL|fixed vectors|^(ok|FAIL)' "$OUT/go-test.txt"

section "control 3: a constant shift of 40 in Go (build accepts, vet reports)"
mkdir -p "$OUT/c3go"
printf 'module c3\n\ngo 1.24\n' > "$OUT/c3go/go.mod"
printf 'package c3\n\nfunc F(x uint32) uint32 {\n\treturn x << 40\n}\n' > "$OUT/c3go/c3.go"
( cd "$OUT/c3go" && go build ./... && echo "go build: accepts x << 40" )
( cd "$OUT/c3go" && go vet ./... ) 2>&1 && echo "go vet: no report" || echo "go vet: reports it (above)"

section "assembly (H3, control 1)"
mkdir -p "$OUT/asm"
for target in arm64 riscv64 ppc64le s390x amd64:v1 amd64:v3; do
  arch=${target%%:*}; level=${target#*:}
  file="$OUT/asm/asm-${target/:/-}.txt"
  if [[ "$arch" == amd64 ]]; then
    ( cd "$GODIR" && GOARCH=amd64 GOAMD64="$level" go build -a -gcflags=-S -o /dev/null . ) 2> "$file"
  else
    ( cd "$GODIR" && GOARCH="$arch" go build -a -gcflags=-S -o /dev/null . ) 2> "$file"
  fi
  echo "-- $target"
  python3 -I "$HERE/asm_scan.py" "$file" example.com/probe MulAddPlain MulAddConv
done

section "control 7: >> printed as << (printer), agreement test must fail"
backup="$OUT/Print.lean.orig"
cp Probe/Go/Print.lean "$backup"
restore() { cp "$backup" Probe/Go/Print.lean; }
trap restore EXIT
sed -i 's/^def shrSym : String := ">>"/def shrSym : String := "<<"/' Probe/Go/Print.lean
grep -q '^def shrSym : String := "<<"' Probe/Go/Print.lean || { echo "FAIL: mutation not applied"; exit 1; }
lake build Probe.Go.Gen 2>&1 | grep -E '^(error|Build completed)' || true
rm -rf "$OUT/c7go" && mkdir -p "$OUT/c7go" && cp "$GODIR"/go.mod "$GODIR"/*.go "$OUT/c7go/"
mkdir -p "$OUT/c7go/testdata"
lake env lean --run Probe/Go/Gen.lean "$OUT/c7go" "$OUT/c7vec" 10 10 > /dev/null
grep -n '<< 17' "$OUT/c7go/ir_gen.go"
if ( cd "$OUT/c7go" && go build ./... && go vet ./... && \
     PROBE_VECTORS="$OUT/vectors" go test -count=1 -v -run 'TestFixedVectors|TestRandomAgreement' ./... ) \
     > "$OUT/control7.txt" 2>&1; then
  echo "FAIL: control 7 was not caught"; exit 1
fi
grep -E 'AGREEMENT|^(ok|FAIL|--- FAIL)' "$OUT/control7.txt" | head -8
echo "control 7 (printer): caught by the agreement test"
restore
lake build Probe.Go.Gen 2>&1 | grep -E '^(error|Build completed)' || true

section "control 7': .shr lowered as a left shift (lowering), the proof must fail"
cp Probe/Go/Lower.lean "$OUT/Lower.lean.orig"
sed -i 's/  | .shr a k => .shrK (lowerExpr a) k/  | .shr a k => .shlK (lowerExpr a) k/' Probe/Go/Lower.lean
if lake env lean Probe/Go/Lower.lean > "$OUT/control7-lower.txt" 2>&1; then
  cp "$OUT/Lower.lean.orig" Probe/Go/Lower.lean; echo "FAIL: control 7' was not caught"; exit 1
fi
cp "$OUT/Lower.lean.orig" Probe/Go/Lower.lean
grep -m3 'error' "$OUT/control7-lower.txt" || true
echo "control 7' (lowering): rejected by Lean"

section "Kotlin/JVM contrast"
if [[ -n "${KOTLINC:-}" ]]; then
  "$KOTLINC" "$HERE/jvm/Contrast.kt" -include-runtime -d "$OUT/contrast.jar" 2>&1 | grep -v '^Picked up' || true
  java -jar "$OUT/contrast.jar" "$GODIR/testdata/vectors.txt" "$OUT/vectors" 2>&1 | grep -v '^Picked up'
else
  echo "not run: KOTLINC is not set"
fi

section "done: results in $OUT"
