# Results of the third-target probe

Pre-registered hypotheses, criteria and controls: takakazu issue #378, the pre-registration
comment. They were not changed. Where one could not be carried out as written, this file says so.
Tool versions and the run steps are in [README.md](README.md). Every number below is from one run
of `run.sh` on linux/amd64 (Go 1.24.7, Lean v4.36.0, OpenJDK 21.0.13.1, kotlinc 2.1.0). A second
run on the same machine without `KOTLINC` reproduced every Lean, Go and assembly result and both
parts of control 7 ([logs/](logs/)). The Kotlin rows come from the first run only; its log was
not kept.

Labels: **proven** (a Lean theorem, named; relative to the stated model), **tested** (a run, with
its environment and inputs; finitely many inputs, not a guarantee), **assumed** (a reading of a
specification that nothing here checks), **unknown**, **refuted**. Source and AST proofs, Go
compiler validation (`go build`, `go vet`) and execution are kept apart.

## Decision and scope of the claims

The maintainer reviewed these results and decided (2026-12-16) that neither Go nor Kotlin/JVM is
adopted as a supported target now; adoption is reconsidered after the shared compiler gains the
missing abstractions. Read every claim below within these limits:

* **H1 is only partly established.** Model 1 meets the support criteria; the pre-registered H1 as
  a whole stays **unknown**, because model 2 as registered could not be built. It is to be
  re-tested as registered once the IR can express a declared failure.
* **Proof, execution and specification are separate.** A *proven* claim is a Lean theorem about
  the Go AST under an *assumed* reading of the Go specification. No theorem covers the printer,
  the emitted `.go` text, the Go compiler or the runtime; those are *tested* on finitely many
  inputs, or *assumed*.
* **Other architectures were not executed.** For arm64, riscv64, ppc64le and s390x the evidence is
  the compiler's assembly output only (`go build -gcflags=-S`); no binary ran on them.
* **Kotlin/JVM is a limited contrast.** A handwritten Kotlin file, one kotlinc version (2.1.0) on
  one JVM (OpenJDK 21, amd64, C2). Nothing here supports a conclusion about Kotlin in general,
  other Kotlin platforms (Native, JS, Wasm) or a generated Kotlin backend.

## Summary

| | Verdict | Short reason |
| --- | --- | --- |
| H1 | **unknown** as pre-registered (not refuted); model 1 alone meets the criteria | model 1 meets every criterion; model 2 as written ("returns a declared failure") cannot be expressed in `Evidentc.Ir`, which has no declared failure. The IR's existing `[value, ok]` encoding of model 2 meets the criteria |
| H2 | **supported** | with the boundary check the zero value is refused with `ErrZeroDivisor`; without it the same zero value reaches `a / d.v` and panics |
| H3 | **supported** | `FMADDS` in the plain form on arm64 (and riscv64, ppc64le, s390x), none in the converted form; the constructed input gives `+0` with two roundings and `2^-24` fused; the converted form equals `Binary32.rne` on amd64 on 2 x 10^6 random inputs and the constructed one |

## H1: the `u32` fragment through `Checked`

**Criteria (pre-registered).** Supported when a `Checked` instance for the Go lowering is proven
with no new axioms, and the emitted Go agrees with the Lean `eval` on the test vectors and on 10^6
random inputs per function. Refuted when the instance needs a change to `Checked`, `Relation` or
`Refusal.Kind`, or any run disagrees. Same test vectors and comparison as the existing Rust
lowering; no hand-edited emitted code.

| Claim | Label | Evidence |
| --- | --- | --- |
| For every program with `Ir.Program.checked` and `goOk` (no rotation, no loop, no Go reserved word), and every argument list, the Go AST returns what the IR returns, `none` included | proven, relative to the Go AST semantics | `Probe.Go.toGo_eval`; for several results `toGoArray_eval` |
| `goCheckedE name : CheckedE irU32 goU32 (Refusal.Kind × String)`, `goChecked`, `goArrayChecked : Checked irArray goArray`, equality of inputs and observations (`Checked.Exact`) | proven | `goCheckedE`, `goChecked_exact`, `goArrayChecked_exact`. `Checked`, `CheckedE`, `Lang`, `Refusal.Kind`, `Backend.Relation` are used unchanged (no file under `Evidentc/` is modified) |
| Composition with the existing rewrite, from the composition alone | proven | `goChain`, `rewrite_toGo_eval` (`Checked.ofTotal_exact`, `Checked.Exact.comp`, `Checked.Exact.eval_eq`) |
| The Go lowering is an `Evidentc.Backend.OpenAdapter` offering `exact` | proven | `goOpenAdapter` |
| Axioms | proven | all 33 declarations of `Probe/Axioms.lean`: only `propext`, `Classical.choice`, `Quot.sound` (some fewer); no `sorryAx`, no `Lean.ofReduceBool`; no `native_decide` |
| The Go AST semantics is Go's (wrapping `+ - *`, shifts by 32 or more give 0, `/ %` by 0 panic, eager call arguments, every variable assignable) | assumed | header of `Probe/Go/Ast.lean`, with the clauses of the go1.24 specification |
| The printer prints the AST's meaning; the `selEq`/`selLt` helpers mean `select` | assumed; tested on the emitted files only | below |
| Generated `ir_gen.go` compiles and passes vet | tested | `go build`, `go vet` (go1.24.7, linux/amd64): no output |
| Model 1 (`Xorshift`) agrees with `Ir.Program.eval` | tested | 10 fixed vectors, 10^6 random (splitmix64 seed 1): 0 mismatches |
| Model 1 agrees with the existing Rust lowering's oracle | tested | `tests/generation/expected/src/random/xorshift32/vectors.txt` (64 boundary + 1024 random rows, `Reference.step`), compared as `rust_matches_lean_vectors` does (u32 equality per row): 1088 rows, 0 mismatches |
| Model 2 as the IR's `[value, ok]` words (`AddWords`) agrees with `Ir.ArrayProgram.eval` | tested | 100 fixed pairs, 10^6 random (seed 2): 0 mismatches |
| Model 2 as pre-registered (a declared failure) | **not carried out** | `Evidentc.Ir` has no declared failure (`docs/compiler-architecture-inventory.md`: "declared failure, precedence: not in the IR"). The `[value, ok]` encoding is a value, not a declared failure; a Go `(uint32, error)` wrapper would be handwritten, which the pre-registration does not count |

**Verdict: unknown as pre-registered.** For model 1 every support criterion holds and no
refutation criterion does. For model 2 the hypothesis cannot be tested as written, so H1 as a
whole is not decided. What can be said: no change to `Checked`, `Relation` or `Refusal.Kind` was
needed for the `u32` fragment the IR has, and no run disagreed.

Weaker than it may look:

* The theorem is about the Go AST under an assumed semantics; it says nothing about the Go
  compiler. The printer has no theorem.
* The Go lowering reuses `Ir.Program.checked` unchanged as its precondition. That check carries
  Rust's and WGSL's rules (names, shift bounds below 32, unused values), so the lowering refuses
  programs that Go would run (for example a shift by 40, which Go defines as 0). The instance is
  sound but narrower than Go.
* Only three programs (models 1, 2 and the controls) went through `go build`. There is no fuzz of
  the Go printer as `tests/ir-fuzz` does for Rust and WGSL, so "every checked program compiles in
  Go" is **unknown** (the constant-expression argument in `Ast.lean` is by hand).

## H2: a refined `nonzero` input and the Go type

**Criteria (pre-registered).** Supported when, with the boundary check, the zero-value control is
refused with a declared failure, and without it the same control reaches the division. Refuted
when the variant without the check refuses the zero value anyway.

| Claim | Label | Evidence |
| --- | --- | --- |
| `a / d` with a parameter divisor is refused by the IR lowering (`precondition`): the IR has no refined parameter | proven | `divPlain_refused` |
| With the check: never panics; `d.v = 0` gives the declared failure `ErrZeroDivisor`; otherwise the IR's `a / d` | proven, relative to the model | `checked_never_panics`, `checked_zero_refused`, `checked_agrees` |
| Without the check: `d.v = 0` reaches the division, which panics; otherwise the IR's value | proven, relative to the model | `unchecked_zero_reaches_division`, `unchecked_agrees` |
| A Go value of type `NonZero` can hold `v = 0` without `NewNonZero` (zero value, field omitted in a literal) | assumed (Go spec, "The zero value", "Composite literals"); tested | control 2 below |
| Emitted `divnz_gen.go` builds, vets, and agrees with the IR on `d != 0` | tested | 200 fixed rows (100 per variant, 20 of them with `d = 0`), 10^6 random with `d != 0` (`d = 0` drawn again): 0 mismatches for both variants |
| Zero-value control | tested | inside the package `var d NonZero`; from another package `var d probe.NonZero` and `probe.NonZero{}`: checked variant returns `ErrZeroDivisor`, unchecked variant panics (`runtime error: integer divide by zero`) |

**Verdict: supported** (tested), for the emitted design (a struct with an unexported field and a
constructor). That no other Go type design can carry the refinement is not tested; it rests on
the specification's rule that every type has a zero value (assumed).

Kotlin/JVM contrast (tested, kotlinc 2.1.0 on JDK 21): a `@JvmInline value class NonZero private
constructor(val v: UInt)` with `init { require(v != 0u) }` cannot be made with `v = 0` from Kotlin
source; `NonZero.of(0u)` returns `null`; 10^6 random rows agree. Through Java reflection on the
boxing constructor, a `NonZero` with `v = 0` was made (the `init` check did not run) and the
division threw `ArithmeticException`. So on the JVM too the type does not carry the refinement
against code outside the language's rules.

## H3: binary32 multiply-add and contraction

**Criteria (pre-registered).** Supported when the arm64 assembly shows `FMADDS` for the plain form
and none for the converted form, a constructed input gives results that differ between FMA and
two roundings, and the converted form matches `Binary32.rne` on amd64. Refuted when the plain form
is never fused on any of arm64, riscv64, ppc64le, s390x, or the converted form differs from
`Binary32.rne`.

| Claim | Label | Evidence |
| --- | --- | --- |
| `GOARCH=arm64 go build -a -gcflags=-S`: `MulAddPlain` is `FMADDS`, `MulAddConv` is `FMULS` + `FADDS` | tested (compiler output, not executed) | `asm_scan.py` on `OUT/asm/asm-arm64.txt` |
| riscv64, ppc64le, s390x: the same (plain `FMADDS`, converted none) | tested (not executed) | `asm-riscv64.txt`, `asm-ppc64le.txt`, `asm-s390x.txt` |
| amd64 (`GOAMD64=v1` and `v3`): neither form fused (`MULSS` + `ADDSS`) | tested (observation, not pre-registered) | `asm-amd64-v1.txt`, `asm-amd64-v3.txt` |
| Constructed input `a = b = 0x3F800800` (1 + 2^-12), `c = 0xBF801000` (-(1 + 2^-11)): two roundings give `0x00000000`, the fused operation `0x33800000` (2^-24) | proven | `twoRound_constructed`, `fmaFinite_constructed`, `constructed_differs` (kernel evaluation of `Binary32.rne` and of the exact sum rounded once) |
| The same input on amd64: `MulAddConv` gives `0x00000000`; `float32(math.FMA(...))` gives `0x33800000` | tested | fixed vectors `muladd_tworound`, `muladd_fused` |
| `MulAddConv` equals `Binary32.rne` two roundings on amd64 | tested | 10^6 uniform bit patterns (11461 expected NaN, compared up to NaN) and 10^6 values near 1 (exponent field 126 to 128, 0 NaN): 0 mismatches |
| `MulAddPlain` on amd64 equals the two-rounding result too | tested (observation) | same 2 x 10^6 inputs: 0 mismatches (amd64 does not fuse, see the assembly) |
| The plain form on arm64 returns the fused result at run time | **unknown** (not executed; inferred from `FMADDS`) | — |
| Go permits fusing the plain form and forbids it across an explicit conversion | assumed (go1.24 spec, "Arithmetic operators", floating-point paragraph) | `Probe/Go/Float.lean` header |

**Verdict: supported.** The plain form is fused on all four listed architectures, so the
refutation criterion does not hold.

JVM contrast (tested): Kotlin `a * b + c` on `Float` gives `0x00000000` on the constructed input
after 2 x 10^5 iterations (C2 JIT on amd64), `Math.fma` gives `0x33800000`. Not run on other
architectures.

## Negative controls

| # | Control | How it was run | Observed | Caught? |
| --- | --- | --- | --- | --- |
| 1 | False "no contraction" declaration for the plain form of model 4 | `NoContraction` in `Float.lean`; the arm64 assembly; the constructed input | `noContraction_refuted` (proven, in the modelled reading of the Go spec); `FMADDS` in `MulAddPlain` on arm64, riscv64, ppc64le, s390x (tested); the constructed input separates the two results (proven) | yes |
| 2 | Zero-value bypass for model 3 (`var d NonZero`, `NonZero{}`) | `TestZeroValueBypassInside`, `TestZeroValueBypassOutside` (another package) | both compile; checked variant: `ErrZeroDivisor`; unchecked variant: run-time panic | yes (the check refuses it; without the check it reaches the division, as H2 predicts) |
| 3 | Shift count >= 32 in model 1 | Lean: `xorshift40` (`x << 40`), `shiftByVar` (`x << k`); Go run time; `go vet`; Kotlin/JVM | refused with `precondition` (`xorshift40_refused`, `shiftByVar_refused`, proven); Go: `x << 40 == 0` at run time (tested; `go_shift40_zero` in the Go AST, proven); `go build` accepts a constant `x << 40` on `uint32`, `go vet` reports "x (32 bits) too small for shift of 40" (tested); Kotlin `UInt shl 40` and JVM `int << 40` equal `<< 8` (masked, tested) | yes: refused, and the target behaviours documented |
| 4 | `MIN / -1` on a signed carrier (Kotlin/JVM) | `Contrast.kt` | `Int.MIN_VALUE / -1` gives `0x80000000` without an exception; the IR's `0x80000000 / 0xFFFFFFFF` (Lean vector) is `0`; Kotlin `UInt` division gives `0` | yes (the signed result differs from the IR's and the row reports it) |
| 5 | Divide by zero without the refinement | Lean `divPlain`; Go run time; Kotlin | refused with `precondition` (`divPlain_refused`, proven); Go `7 / d` with `d = 0` panics; Kotlin `7u / 0u` throws `ArithmeticException` (tested) | yes |
| 6 | Unsupported capability | `rotProg` (`rotl x 7`), `loopProg` (a loop) | refused with `Refusal.Kind.capability` (`rotProg_capability`, `loopProg_capability`, proven); `rotProg` itself passes the IR check (`rotProg_checked`), so the refusal is the Go lowering's | yes |
| 7 | Wrong generator rule, `>>` emitted as `<<` | `run.sh`: the printer rule `shrSym` edited, regenerated into a copy, restored after | `var b uint32 = (a ^ (a << 17))` builds and vets; `TestFixedVectors` fails; `TestRandomAgreement`: xorshift 10^6 records, 10^6 mismatches | yes, by the agreement test. The same mistake in the lowering (`.shr` lowered to `.shlK`) makes Lean reject `Lower.lean` (unsolved goals in `lowerExpr_eval`) |

## Gaps in the Evidentc abstractions

| Gap | Found by | Minimal interface change it would need |
| --- | --- | --- |
| No declared failure in `Evidentc.Ir`: `Ir.Program.eval` returns `Option`, where `none` is "no value" (also a trap), and there is no failure with a name. Model 2 as registered has no IR program | H1, model 2 | An IR result type with declared failures, e.g. observations `Except Failure (BitVec 32)` (or `Evidentc.Outcomes.Outcome`), with its own `Lang`. `Checked`/`Pass` are generic in the observation type and need no change |
| No refined input: `Ir.Expr.nonZero` is a rule on the divisor expression, and a parameter is never `nonZero`, so `a / d` with a refined `d` is refused; the refinement had to be stated outside the IR (`Boundary.lean`) | H2, control 5 | A precondition on the arguments that the check can use (e.g. a per-parameter predicate in `Program`, and `nonZero` accepting a parameter that carries it), plus, for a target whose type cannot carry it, a lowering obligation that turns the precondition into a boundary check with a declared failure (which needs the first gap) |
| Float contraction is not expressible: `Binary32Ops` is a function per operation, so a target that may fuse `a*b+c` (one result or another) is not an instance; `Backend.Capability` covers only the `u32` operations (`Op`) | H3, control 1 | A set-valued (relational) semantics for `f32` expressions of a target, as `Evidentc.Assumed` already has for assumed calls, or a declared per-target rule "every rounded operation is printed with an explicit conversion"; an `f32` entry in `Op`/`Capability` for "may contract" |
| `Backend.Target`, `Reason` and `Scope` are closed (Rust, WGSL), so Go cannot be a `Backend`/`Adapter` with a capability table and requests; only `OpenAdapter` (no capability table, no requests) fits | H1 | Parameterize `Backend`/`Adapter`/`Diagnostic` over the target and reason types, as `OpenAdapter` does for issues |
| `Ir.Program.checked` mixes the portable domain with Rust's and WGSL's rules (names, `below32`, constant shift bounds); a Go lowering that reuses it is narrower than Go, and still needs Go's own name check (`goNamesOk`) | H1, control 3 | Split the check by target (as `Evidentc.Backend.Split` does for Rust and WGSL), with a target-supplied name predicate |
| Unsigned on a signed carrier (JVM): no lowering was attempted; the contrast only shows the signed division differs. `Evidentc.Transform.Repr` already relates different representations (`u64Native`), so no interface change is known to be needed | control 4 | None known; untested |

## Size, reuse and times

* **Adapter size (Lean, lines including comments):** `Ast.lean` 140, `Print.lean` 57,
  `Lower.lean` 288, `Checked.lean` 170: 655 lines for the AST, printer, lowering, its proof and the
  instances. Models and controls 100, `Boundary.lean` 126, `Float.lean` 63, `Gen.lean` 135.
  Go: generated 60 lines; handwritten `muladd.go` 13, tests 314. Kotlin 141.
* **Proof obligations reused from evidentc:** `Ir.Expr.nonZero_eval` (divisors),
  `Ir.not_eq_xor_allOnes`, `Ir.Program.checked_eq` and `Ir.ArrayProgram.checked_eq` (to read the
  scope analysis `Ir.inScope`, used as the invariant that every assignment targets a declared,
  hence mutable, variable), `Transform.CheckedE.toChecked`, `Checked.ofTotal_exact`,
  `Checked.Exact.comp`, `Checked.Exact.eval_eq`, `Ir.Program.rewrite_eval` (through
  `rewriteChecked`), `Backend.Relation.relates_exact_iff`. Not needed for Go:
  `Ir.Expr.below32_eval` and `Ir.shiftAmount` (Go defines large shifts), the `Ir.Let` machinery
  (Go has one kind of `var`). New: the assignment invariant (`lookup_set_mut`,
  `execStmts_lower`), since Go lets every variable be assigned while the IR gives an assignment
  to a parameter no value.
* **Times (this machine):** building the needed part of evidentc from nothing: about 75 s plus
  95 s. `lake build Probe` from a clean `Probe` build: 39 s, of which `Probe.Go.Models` 34 s (the
  `decide +kernel` of `checked` and of the refusals), `Lower` 1.5 s, the rest under 1 s each.
  Generation of 3 x 10^6 `u32` records and 2 x 10^6 binary32 records with `lake env lean --run`:
  71 s and 84 s in two runs. `go test`: 0.7 s. The whole `run.sh` with `Probe` already built
  (including the two rebuilds of control 7 and the Kotlin compile): 183 s.
* A Lean v4.36.0 pitfall met on the way: `rfl` on goals whose two sides differ under a binder by
  `x ^^^ 0xFFFFFFFF` vs `~~~x` (in the `none` case of an `Option.bind`) sent the kernel into a
  deterministic timeout; so did letting `simp` unfold `BinOp.apply`. The proofs use rewriting
  lemmas instead.

## Not done

* Nothing was executed on arm64, riscv64, ppc64le or s390x.
* No fuzz of the Go printer over many IR programs.
* The Lean side does not model Go's constant expressions; that the checked programs never form
  an overflowing or division-by-zero constant expression is argued by hand in `Ast.lean`.
