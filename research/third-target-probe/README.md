# Third-target probe: lowering the `u32` IR to Go

A research probe on the branch `research/third-target-probe`. The branch is not meant to be
merged. It tests the hypotheses H1 to H3 and the seven negative controls that were registered
before the work began (takakazu issue #378, the pre-registration comment). The results are in
[RESULTS.md](RESULTS.md).

## What is where

| Path | What |
| --- | --- |
| `Probe/Go/Ast.lean` | Go AST for straight-line `uint32` functions, and its semantics (the assumed reading of the Go specification is in the module header) |
| `Probe/Go/Print.lean` | printer (no theorem covers it) |
| `Probe/Go/Lower.lean` | lowering of `Evidentc.Ir.Program` / `Ir.ArrayProgram` to the Go AST, and `toGo_eval` / `toGoArray_eval` |
| `Probe/Go/Checked.lean` | `goCheckedE`, `goChecked`, `goArrayChecked` (instances of the unchanged `Evidentc.Transform.CheckedE` / `Checked`), `goChain` (with the existing rewrite), `goOpenAdapter` |
| `Probe/Go/Models.lean` | models 1 and 2 in the IR, and controls 3, 5 and 6 decided by the kernel |
| `Probe/Go/Boundary.lean` | model 3 (H2): `NonZero` with and without the boundary check |
| `Probe/Go/Float.lean` | model 4 (H3): two roundings, the fused reference, control 1 |
| `Probe/Go/Gen.lean` | generator: Go source and test vectors |
| `Probe/Axioms.lean` | `#print axioms` of every theorem of the probe |
| `research/third-target-probe/go/` | Go package: generated `ir_gen.go`, `divnz_gen.go`, `testdata/vectors.txt`; handwritten `muladd.go` (model 4) and the tests |
| `research/third-target-probe/jvm/Contrast.kt` | handwritten Kotlin/JVM contrast |
| `research/third-target-probe/asm_scan.py` | counts fused multiply-add mnemonics per function in `go build -gcflags=-S` output |
| `research/third-target-probe/run.sh` | regenerates everything and prints the axiom inventory |
| `research/third-target-probe/logs/` | a second, independent run of `run.sh` (without `KOTLINC`): the full log, the axiom inventory, the Go test output and control 7 |

The root `lakefile.toml` has one more `lean_lib`, `Probe`; nothing under `Evidentc/` changes.

## Tool versions used for RESULTS.md

| Tool | Version |
| --- | --- |
| Lean | `leanprover/lean4:v4.36.0` (`lean-toolchain`); no mathlib |
| Go | go1.24.7 linux/amd64 (`GOTOOLCHAIN=local`) |
| JDK | OpenJDK 21.0.13.1+2-1-24.04.1-Ubuntu |
| Kotlin | kotlinc-jvm 2.1.0, from `https://github.com/JetBrains/kotlin/releases/download/v2.1.0/kotlin-compiler-2.1.0.zip`, SHA-256 `b6698d5728ad8f9edcdd01617d638073191d8a03139cc538a391b4e3759ad297` (equal to the release's published `.sha256`) |
| Python | python3 (only for `asm_scan.py`) |

## Run

```sh
export PATH="$HOME/.elan/bin:$PATH"
# optional, for the Kotlin rows:
#   curl -LO https://github.com/JetBrains/kotlin/releases/download/v2.1.0/kotlin-compiler-2.1.0.zip
#   echo "b6698d5728ad8f9edcdd01617d638073191d8a03139cc538a391b4e3759ad297  kotlin-compiler-2.1.0.zip" | sha256sum -c
#   unzip -q kotlin-compiler-2.1.0.zip -d /some/dir
KOTLINC=/some/dir/kotlinc/bin/kotlinc research/third-target-probe/run.sh /tmp/probe-results
```

`run.sh` does, in order:

1. prints the tool versions and the commit;
2. `lake build Probe` (builds the needed part of evidentc first; about 3 minutes from nothing);
3. `lake env lean Probe/Axioms.lean`, and fails if any theorem depends on `sorryAx`, on native
   evaluation (`Lean.ofReduceBool`) or on an axiom other than `propext`, `Classical.choice`,
   `Quot.sound`;
4. runs the generator, which rewrites `go/ir_gen.go`, `go/divnz_gen.go`, `go/testdata/vectors.txt`
   and writes the random vectors (`N`, default 10^6 records per `u32` function; `NF32`, default
   10^6 per binary32 file) to `OUT/vectors`; prints the SHA-256 of the generated files and
   `git diff --stat` of `go/`;
5. `go build`, `go vet`, `go test -count=1 -v` on amd64, with `PROBE_VECTORS=OUT/vectors`;
6. `GOARCH=arm64|riscv64|ppc64le|s390x go build -a -gcflags=-S` and, as an observation, amd64 with
   `GOAMD64=v1` and `v3`; the assembly goes to `OUT/asm/`, outside the package directory, and
   `asm_scan.py` reports the mnemonics of `MulAddPlain` and `MulAddConv`;
7. control 7: edits the printer rule of `>>` to print `<<` (`Probe/Go/Print.lean`, line
   `def shrSym`), regenerates into a copy of the package, requires the agreement test to fail,
   and restores the file (also on exit); then edits the lowering rule of `.shr` to a left shift and
   requires Lean to reject `Probe/Go/Lower.lean`, and restores it;
8. compiles and runs `jvm/Contrast.kt` if `KOTLINC` is set; otherwise prints that the Kotlin rows
   were not run.

The Go test needs `PROBE_VECTORS`; without it the random-vector tests fail rather than skip.
`TestExistingRustVectors` reads `tests/generation/expected/src/random/xorshift32/vectors.txt` of
this repository.

The `.go` files in `go/` are committed as generated; `run.sh` regenerates them in place, so
`git diff` after a run shows whether the generator still writes the same text.
