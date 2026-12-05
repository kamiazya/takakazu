# third-target-probe

A third target can show which boundaries of the shared compiler are accidental. This
experiment probes Go and Kotlin/JVM as an architectural falsification experiment: a bounded Go
adapter for the shared `u32` `Ir.Program`, built on the reason codes of
`experiments/target-capabilities`, with a lowering theorem, and a smaller Kotlin printer
without a semantics, as a contrast, both run on the programs of `experiments/xoshiro128-output`
and `experiments/tile-pattern`. It does not propose a Go or Kotlin backend.
[PREREGISTRATION.md](PREREGISTRATION.md) fixes the hypotheses, acceptance criteria and
negative controls.

Neither toolchain is part of the default CI and nothing is fetched: `check.sh` runs its Go
steps only with the pinned Go (go1.24.7 linux/amd64, with `GOTOOLCHAIN=local` and
`GOPROXY=off`), and its Kotlin steps only with the pinned compiler (kotlinc-jvm 2.1.0 on the
JRE that its tested claims name, found through the variable `KOTLINC` or on the `PATH`), both on
their standard libraries only. Otherwise it says that it skipped those steps. Each run of those
steps is recorded: it fails unless what it observes equals the committed record
(`records/go.json`, `records/kotlin.json`), the date apart, and the tested claims are verified
against the committed records on every run, also where the tools are not installed, as in CI.
When a run observes something else, the record is replaced and the claims updated.

## Semantics and capabilities compared

Sources. Go: The Go Programming Language Specification, "Language version go1.24 (Dec 30,
2024)", and The Go Memory Model, "Version of June 6, 2022", both as shipped with go1.24.7
(sections named below), and `math/bits/bits.go` of go1.24.7. Rust and WGSL: only what this
repository already states, mainly the table "What each target needs that the other does not" of
[docs/compiler-architecture-inventory.md](../../docs/compiler-architecture-inventory.md)
(section 2.6, with its references into `Evidentc/`), the refinement rows of
[docs/type-realization.md](../../docs/type-realization.md), and the WGSL sections that
[docs/division-by-constant.md](../../docs/division-by-constant.md) cites (W3C Candidate
Recommendation Draft of 28 November 2026). A cell marked "not examined" has no such source here.
Kotlin/JVM: the
documentation comments of the kotlin-stdlib 2.1.0 sources shipped with kotlinc 2.1.0
(`commonMain/kotlin/UInt.kt`, `commonMain/kotlin/UNumbers.kt`), and runs of kotlinc 2.1.0 on the
JVM (tested); the Kotlin specification was not read. Nothing here concerns Kotlin/Native or
Kotlin/JS.

| Point | Go (go1.24) | Rust | WGSL | Kotlin/JVM |
| --- | --- | --- | --- | --- |
| `u32` `+ - *` | modulo `2^32` for unsigned types, "programs may rely on wrap around" (§ Integer overflow) | `wrapping_add`/`_sub`/`_mul`, receiver must be typed | native, modulo `2^32`; const-expressions must not overflow | wraps: `UInt` is a value class over `Int` (`UInt.kt`); the documentation does not state the overflow, observed on the vectors and on `4294967295u + 1u` (tested) |
| `u64` | `uint64`, same rule (§ Integer overflow, § Numeric types) | native, unused by the IR | absent | `ULong` (kotlin-stdlib), not run |
| constant expressions | evaluated exactly at compile time; a typed constant must be representable, so `uint32(4294967295) + uint32(1)` is a compile-time error (§ Constant expressions, § Representability) | not examined | must not overflow | an overflowing unsigned constant expression compiles and wraps: `4294967295u + 1u` is `0` (tested) |
| shift by a constant `k` | defined for every `k`: "There is no upper limit on the shift count"; `k` must be representable by `uint` (§ Arithmetic operators, Integer operators) | rejected at 32 or more by the shared check | a const shift of 32 is an error | only the five lowest-order bits of the count are used (`UInt.kt`, `shl`, `shr`); a shift by 40 is a shift by 8 (tested) |
| shift by an expression | defined for every count; a negative signed count panics (§ Integer operators) | panics (debug) or masks (release) at 32 or more | taken modulo 32 at run time | the count is an `Int`, masked the same way (tested) |
| rotation | `math/bits.RotateLeft32(x, k)` rotates by `k mod 32` (`bits.go`); a rotation by 0 is defined | `rotate_left` | none; two shifts and an xor, so not by 0 | `rotateLeft(n)` equals `rotateLeft(n % 32)` (`UNumbers.kt`); a rotation by 40 agrees with the IR (tested) |
| division by zero | a constant zero divisor is a compile-time error; at run time a run-time panic (§ Integer operators, § Run-time panics) | panics; a constant zero is rejected by a lint | shader-creation error for a constant; `a` or `0` at run time | `ArithmeticException` on the JVM (tested) |
| typed failures | run-time panics of the interface type `runtime.Error`, recoverable with `recover`; the exact error values are unspecified (§ Run-time panics); `math/bits.Add32`, `Sub32` and `Mul32` return carries, `Div32` panics on a zero divisor or a quotient overflow (`bits.go`) | panics on a zero divisor and an out-of-range index; other failure types not examined | not examined | exceptions: `ArithmeticException`, and `IllegalArgumentException` from `require` (tested); other failure types not examined |
| out-of-range index | a constant index must be in range; at run time a run-time panic (§ Index expressions) | panics | an outcome set left open (§ 6.5.7 Out-of-Bounds Access) | not examined |
| zero value and refinement | every variable declared without an initializer holds the zero value of its type, recursively for structs (§ The zero value); a struct with an unexported field and a checked constructor is still bypassed by `var d T`, also from another package (tested, `runner/zerovalue`) | `NonZero::new` returns an `Option`; private fields | struct types without visibility; anyone can construct one | a value class whose `init` block refuses 0 throws when constructed with 0 (tested); boxing, generic positions and Java interop, which might construct it without the check, not examined |
| binary32 rounding | a `float32` variable "may be stored using additional precision"; only an explicit conversion rounds to 32 bits (§ Conversions, Conversions between numeric types) | IEEE binary32, round to nearest even assumed | no rounding mode required | not examined |
| FMA | an implementation may fuse `x*y + z`, also across statements (`t = x*y; r = t + z`); only an explicit conversion `float32(x*y)` prevents it (§ Floating-point operators) | no contraction | reassociation and fusion allowed (§ 15.7.5) | not examined |
| NaN and infinities | comparisons as defined by IEEE 754 (§ Comparison operators); a floating-point division by zero is not specified beyond IEEE 754, a panic is implementation-specific (§ Floating-point operators); an out-of-range float-to-integer conversion gives an implementation-dependent value (§ Conversions between numeric types) | not examined | an indeterminate value on overflow, infinity or NaN at run time (§ 15.7.2, § 15.7.3) | not examined |
| unused names | a variable declared and never used is rejected by gc (the implementation restriction of § Variable declarations); an assignment is not a use | unused-value and mutability lints under `-D warnings` | not examined | not examined (the check compiles with `-nowarn`) |
| redeclaration | no identifier twice in one block; parameters are in the body's block (§ Declarations and scope, § Short variable declarations) | not examined | a second declaration in one scope is rejected | not examined |
| garbage collection | the fragment allocates nothing (only `uint32` values); the collector and escape analysis are not examined | no collector | no collector | the JVM's collector; not examined |
| concurrency | only data-race-free programs are sequentially consistent (DRF-SC); a racy program may be reported and terminated, and otherwise a read observes some written value (The Go Memory Model, Informal Overview); goroutines give no race or deadlock freedom | not examined | invocations and uniformity | not examined (coroutines, the JVM memory model) |

## The Go adapter

`ThirdTargetProbe.Go` is a Go AST for `uint32` functions (short variable declarations,
assignments, a counting `for` loop, one result), its semantics and its printer.
`ThirdTargetProbe.lowerProgram` lowers `Ir.Program` to it: `not a` as `a ^ uint32(4294967295)`,
a rotation as `mathBits.RotateLeft32`, `select` as a call of a helper `selectU32` (Go has no
conditional expression; a call evaluates every argument, as the IR does), a loop as
`for i := uint32(0); i < N; i++`. For example, the emitted xoshiro128** output function:

```go
func xoshiro128ss_output(s1 uint32) uint32 {
	return (mathBits.RotateLeft32((s1 * uint32(5)), 7) * uint32(9))
}
```

Go's legality reuses the issue lists of target-capabilities and keeps only the reasons Go
needs, then adds Go's own:

| Reason | Origin | Needed by the lowering theorem |
| --- | --- | --- |
| `divisorNotNonZero` | shared | yes (a zero divisor panics) |
| `loopCountRange` | shared | yes (the bound must be a `uint32` constant) |
| `nameNotLowerSnake`, `nameOutOfScope` | shared | no |
| `constOverflow` | Go | yes: `+`, `-`, `*`, `<<` or a shift by an expression with both operands constant |
| `countRange` | Go | yes: a shift count of `2^32` or more, a rotation count of `2^31` or more |
| `reservedName` | Go | no: keywords and predeclared identifiers |
| `redeclaration` | Go | no |
| `unusedVariable` | Go | no |

Not needed by Go: `shiftAmountRange`, `rotationAmountRange` and `shiftByAmountRange`, which
target-capabilities files under `Scope.rustAndWgsl` (Rust's and WGSL's, not `Scope.ir`), and
every Rust and WGSL reason. The Go AST semantics
does not evaluate constant expressions (it gives a constant `+` no value), which
under-approximates Go; `constOverflow` is therefore stricter than Go (a constant `3 + 4` is
legal Go).

## Claims

Proven (theorems listed in `Axioms.lean`, depending on `propext`, `Classical.choice` and
`Quot.sound` only):

- `go_lowering_exact`: `lowerProgram_eval_of` and `lowerProgram_eval_of_legal`: for every
  program with no issue that the Go AST semantics needs, and every argument list, the Go
  function returns what the program returns. No bound on a shift or rotation amount below 32
  is used.
- `amount_bounds_not_every_target`: `Difference.go_legal_rust_wgsl_illegal`,
  `Difference.go_values`: `x << 40`, `x` rotated by 40 and `x << y` are legal for Go and valid
  for the IR of target-capabilities, each with the single amount-bound reason, of scope
  `Scope.rustAndWgsl`, which Go's legality does not include and which makes each illegal for
  Rust and WGSL.
- `open_adapter_interface`: `OpenAdapter` takes the legality as a field; the Rust and WGSL
  adapters of target-capabilities become open adapters with their own proofs
  (`OpenAdapter.ofAdapter`, `ofAdapter_rust_emit`), and `goAdapter` is one;
  `OpenAdapter.emit_eval`.
- `go_legalize_sound`: `goLegalize_ok`, `goLegalize_error_ne_nil`.
- `models_go`: the programs of xoshiro128-output and tile-pattern are legal for Go
  (`Models.models_goLegal`), emitted (`Models.models_emit`), and the Go functions return the
  xoshiro128 references on every input (`Models.plusPlusGo_eval`, `Models.starStarGo_eval`)
  and what the tile-pattern program returns (`Models.tileGo_eval`).
- `negative_controls_lean`: the theorems of `ThirdTargetProbe.Negative` (below).

- `closed_adapter_carries_wgsl_legality`: an `Adapter` of target-capabilities with the Go
  lowering and semantics exists without changing that package: `goViaWgsl` copies the WGSL
  backend, and its proof obligation holds because every program legal for WGSL is ready for
  the Go lowering theorem (`goReady_of_wgslLegal`). No `Adapter` carries Go's own legality:
  every `Adapter`, whatever its target, rejects `x << 40`, which Go defines
  (`adapter_rejects_shiftFar`), and `goViaWgsl` emits a program with an unused declaration,
  which Go rejects (`goViaWgsl_emits_unused`); `Diagnostic` has no constructor for a Go reason.

Tested by `check.sh` with the pinned Go toolchain, recorded in `records/go.json` (the counts
are verified against the record by `scripts/tested-claims.py`): `go_output_builds` (go build and go vet
accept the emitted models), `go_models_match_vectors` (the emitted functions and hand-written
Go references against vectors computed in Lean from the models' references),
`go_difference_runs` (the difference programs against the IR's values; go vet reports the
shift by 40, which the compiler accepts), `go_negative_controls_run`.

Assumed: `go_semantics_faithful` (the Go AST semantics agrees with the Go compiler on the
emitted subset), `go_printer_faithful`, `go_tool_only_reasons`.

Kotlin: `ThirdTargetProbe.Kotlin` prints an `Ir.Program` as Kotlin on `UInt` (an `if`
expression for `select`, `rotateLeft`, `for (i in 0u until Nu)`), with a legality `Kotlin.legal`
on the same reason codes, plus a rotation count below `2^31` (a valid `Int` literal); there is
no Kotlin AST semantics and no lowering theorem. Proven: `kotlin_legality`
(`Difference.kotlin_legal`: the shifts by 40 and by an unbounded expression and the rotation by
`2^31` are illegal for Kotlin, the rotation by 40 and the models legal). Assumed:
`kotlin_semantics_documented`. Tested, recorded in `records/kotlin.json`:
`kotlin_models_match_vectors` (the printed models against the same vectors as Go),
`kotlin_shift_masks` (the printed shifts, without the legality, against the IR's values, and
input by input against the values of a count masked to five bits, computed in Lean, with no
difference; the rotation agrees with the IR), `kotlin_negative_controls_run`.

Refuted: `scope_ir_not_target_independent`, that the three programs above fail the IR validity
of target-capabilities with the single `Scope.ir` reason of the amount bound. It held when the
probe was made; target-capabilities later filed the amount bounds under `Scope.rustAndWgsl`, and
`Difference.go_legal_rust_wgsl_illegal` proves that the three programs are IR-valid. Its
finding is kept as `amount_bounds_not_every_target`.

Unknown: `kotlin_unexamined` (Kotlin floating point, array bounds, boxing and Java interop of
value classes, coroutines, Kotlin/Native and Kotlin/JS), `go_target_wide` (acceptance by the Go
compiler of every program the legality accepts, other versions, platforms, gccgo, TinyGo).

## Negative controls

| Control | Result |
| --- | --- |
| Zero-value bypass | `x / d` for a parameter `d` is rejected with `divisorNotNonZero` only, and the lowering is not exact on it at `d = 0` (Go: a panic, the IR: `0`) (`zeroValue_bypass_refuted`); this theorem does not model a refined type. That trusting a refined divisor type fails rests on the Go run: in Go, `var z refined.NonZeroU32` in another package holds 0 past the checked constructor and the division panics with "integer divide by zero"; a composite literal writing the unexported field is rejected by the compiler |
| Dropping the zero-divisor reason | the proof obligation of an adapter with that legality is false (`no_adapter_without_divisor`) |
| Constant overflow | rejected with `constOverflow`; the Go compiler rejects the unchecked output ("overflows uint32") |
| Division by zero | a constant zero divisor is rejected with `divisorNotNonZero`; the compiler rejects the unchecked output ("division by zero"); the run-time panic is the zero-value control |
| A tool-only reason | an unused declaration is rejected with `unusedVariable`; the compiler rejects the unchecked output ("declared and not used") |
| Kotlin: shift masking | the shifts by 40 and by an expression, printed without `Kotlin.legal`, differ from the IR, and agree input by input with a count masked to five bits (`kotlin_shift_masks`); `Kotlin.legal` rejects both |
| Kotlin: division by zero, refinement, constant overflow | `ArithmeticException`; a value class refusing 0 throws `IllegalArgumentException`; `4294967295u + 1u` compiles to `0`, where Go rejects it |
| Unsupported capabilities | an exact binary32 multiply-add without conversions and a parallel loop are rejected as unsupported; the multiply-add with `float32(x*y)` is rejected for `proven` (its relation is only assumed); a rotation is accepted for `proven` (`requests`) |

## What the probe found

- **The amount bounds are not every target's.** The zero divisor and the loop count are needed
  by every target here; the amount bounds of shifts and rotations are restrictions that Rust and
  WGSL share and Go does not have. Kotlin keeps the shift bounds (its library masks the count)
  and drops the rotation bound, so each target needs a different subset. When the probe was
  made, target-capabilities filed the amount bounds under `Scope.ir`; a target-independent IR
  validity keeps only the first and leaves the amount bounds to the targets that need them, which
  target-capabilities did after the probe, with `Scope.rustAndWgsl`.
- **The adapter interface carries only the existing targets' legality.** A Go lowering fits an
  unchanged `Adapter` by borrowing WGSL's legality, which is stricter than Go's in some places
  (`x << 40`) and weaker in others (unused declarations, Go keywords), and no diagnostic can name
  a Go reason. Carrying Go's own legality needs a new `Target`, new `Reason` values and cases of
  `Reason.appliesTo`, or an interface with the legality as a field (as `OpenAdapter` does), which
  is enough for the `u32` family: the existing Rust and WGSL proofs fit unchanged. Diagnostics and capability tables would need the same
  change: a reason type per target, or an extensible one.
- **Go reuses the IR's proof obligations.** The Go lowering theorem needs two shared reasons
  and two of its own; the proofs follow the Rust and WGSL ones and reuse `Ir.Expr.nonZero_eval`
  and `Ir.not_eq_xor_allOnes`. The models' theorems carry over by composition, with no change
  to the models.
- **Refinement by type does not hold in Go.** Every type has a zero value that no constructor
  sees, so a refinement must be established by the IR (as `Expr.nonZero` does) or validated at
  every use, never trusted from the type. A Kotlin value class checks its `init` block on every
  construction from Kotlin; whether Java interop or boxing can bypass it is not examined.
- **Overflow of constants differs.** Go rejects an overflowing typed constant; Kotlin wraps it
  silently, as WGSL forbids and Rust's lowering avoids. A shared rule for constant arithmetic
  is a per-target decision, not an IR property.
- **binary32 is the expensive part.** Go may keep extra precision in `float32` variables and
  fuse multiply-adds across statements; only explicit conversions pin the rounding. An
  `F32Program` lowering would have to wrap every intermediate in `float32(...)` and prove that
  the printer never omits one; nothing of that is done here.
- **A cost of the IR's semantics.** `Ir.Expr.eval` computes `x << k` through a natural number of
  about `k` bits, so a vector with `k` near `2^32` needs half a gigabyte; the vectors of the
  difference programs stop at an amount of 4096.

## Recommendation

Do not admit Go or Kotlin/JVM as a target now. Go fits the `u32` family cheaply: one AST module
and one lowering module, with no change to the models.
Its value is as a falsification probe, and the two architectural changes it exposes are worth
making before any third target: split the amount bounds out of `Scope.ir`, and make an
adapter's legality and reason type its own. Go's floating-point freedoms (extra precision,
fusion) and its zero values make a binary32 or refinement-carrying Go backend considerably more
expensive than the `u32` probe suggests. Kotlin/JVM, as far as it was examined, behaves like the
existing targets (masked shifts, exceptions on a zero divisor) and needs the same amount bounds,
so it exposes less of the architecture than Go; it was not given a semantics or a proof, and its
floating point, interop and concurrency are unexamined, so this experiment gives no grounds to
prefer it.

## Retained record

- **Question:** whether a third target fits the shared IR and its interfaces, and which
  boundaries it exposes.
- **What was tried:** the Go adapter above, the Kotlin printer, two models, the difference
  programs, the negative controls.
- **Result:** the claims above, with their statuses; `closed_adapter_carries_wgsl_legality` and
  `amount_bounds_not_every_target` are the findings; `scope_ir_not_target_independent`, refuted
  by the later change of target-capabilities, is kept with its status.
- **Why it stays:** a probe of a target that is not to be supported; its proofs are about an
  AST that no release emits, and the changes it motivates belong in target-capabilities and the
  shared IR, not here.
- **What would change that:** a decision to support a third target, after the shared
  interfaces are opened; the Go AST, lowering and theorem would then be the starting point.

## Deviations from the pre-registration

- H3 expected that the `Adapter` of target-capabilities cannot take a Go lowering at all. It
  can, by borrowing WGSL's legality (`goViaWgsl`); what it cannot do is carry Go's own legality
  (`closed_adapter_carries_wgsl_legality`).
- H4: the Go tile-pattern function is compared with vectors of the model's reference, but its
  Lean theorem is about the program's value (`tileGo_eval`): that the program returns the
  reference on every input is not proven by tile-pattern itself.
- H5 expected no Kotlin compiler. One became available during the experiment, so a Kotlin
  printer, its legality, vectors and negative controls were added after the pre-registration;
  they are not a full adapter (no semantics, no theorem). The Kotlin specification was not read;
  the Kotlin cells cite the standard library's documentation or a run.
- The vectors of the difference programs stop at an amount of 4096 (see What the probe found).
- H1 was shown first against a `Scope.ir` that held the amount bounds: the programs failed the
  IR validity (`go_legal_not_irValid`). target-capabilities then moved the amount bounds to
  `Scope.rustAndWgsl`, which made that statement false; it is restated as
  `go_legal_rust_wgsl_illegal` (IR-valid, legal for Go, illegal for Rust and WGSL by the amount
  bound alone). The claim `scope_ir_not_target_independent` is kept with the status refuted,
  and its finding is stated as `amount_bounds_not_every_target`.

## Running

```sh
bash experiments/third-target-probe/check.sh
```

The proofs build under a bound of 4 GiB of virtual memory per Lean process. The Go steps run
only with go1.24.7 linux/amd64 installed, and the Kotlin steps only with kotlinc 2.1.0 (set
`KOTLINC` to its `bin/kotlinc`, or put it on the `PATH`) and java.
