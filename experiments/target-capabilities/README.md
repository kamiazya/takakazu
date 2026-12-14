# target-capabilities

The check of the shared `u32` IR, `Evidentc.Ir.Expr.checked` and `Evidentc.Ir.Program.checked`,
is the conjunction of the restrictions of both targets the shared library emits: the amount
of a shift below 32 and a non-zero divisor, which both need, but also a variable in the left
operand of `+`, `-`, `*` and a rotation (the Rust AST's rule for a method receiver, after
rustc's E0689, and WGSL's rule against overflowing const-expressions), a comparison rule for
rustc's `unused_comparisons` lint, and names that are keywords, reserved words or predeclared
identifiers of neither language. A third target would have to shrink the fragment for every
target, or the check has to be split.

This experiment splits it. Every conjunct becomes an issue with a reason code; each reason
says whose restriction it is (every target's, Rust's and WGSL's, Rust's or WGSL's) and whether
a lowering theorem needs it or only the tool. On top of that it defines a small capability interface (what a
backend realizes, with which relation to the IR and which assurance), a legalization that
accepts a program with a proof of the target's legality or rejects it with explicit
diagnostics, and Rust and WGSL adapters that reuse the shared lowerings unchanged. Nothing
under `Evidentc/` changes, and the package depends on evidentc only; the demonstration on two
existing models (xoshiro128-output and tile-pattern) is the separate experiment
[target-capabilities-models](https://github.com/kamiazya/takakazu-retained/blob/c83e8d50299b44ff106c917db5e833c1234125a4/target-capabilities-models/README.md). The same split is applied
to a second family, `Ir.ArrayProgram` (see [The second family](#the-second-family)), and the
adapters are given a form whose legality and issue type are their own (see
[Open adapters](#open-adapters)). [PREREGISTRATION.md](PREREGISTRATION.md) fixes the
hypotheses, acceptance criteria and negative controls, with an addendum for each later phase.

## The split

`TargetCapabilities.Expr.issues`, `stmtsIssues` and `Program.issues` list the issues of a term,
in the order of the conjuncts of the existing check. The scope "IR" is every target's, "Rust and
WGSL" both of these targets' but not every target's. The reasons:

| Reason | Scope | Assumed by the lowering theorem | Restriction |
| --- | --- | --- | --- |
| `shiftAmountRange` | Rust and WGSL | yes | a constant shift amount of 32 or more |
| `rotationAmountRange` | Rust and WGSL | yes | a rotation amount of 32 or more |
| `divisorNotNonZero` | IR | yes | a divisor of `/` or `%` not shown non-zero |
| `shiftByAmountRange` | Rust and WGSL | yes | the amount of a shift by an expression not shown below 32 |
| `loopCountRange` | IR | yes | a loop count of `2^32` or more |
| `nameNotLowerSnake` | IR | no | a name that is not lower snake case ASCII |
| `nameOutOfScope` | IR | no | a read out of scope, an assignment to a non-variable |
| `rustUntypedReceiver` | Rust | yes | a method receiver that reads no variable |
| `rustUselessComparison` | Rust | no | `a < 0` or `0xFFFFFFFF < b` (`unused_comparisons`) |
| `rustKeyword` | Rust | no | a Rust keyword |
| `rustUnusedValue` | Rust | no | a value nothing reads (unused-value lints) |
| `wgslConstArith` | WGSL | yes | `+`, `-`, `*`, `/` that may be a const-expression |
| `wgslConstShift` | WGSL | no | a shift or rotation that may be a const-expression |
| `wgslRotationEmulation` | WGSL | yes | a rotation by 0, emulated by a shift by 32 |
| `wgslLoopRedeclaresCounter` | WGSL | yes | a loop body that declares the counter |
| `wgslReservedName` | WGSL | no | a WGSL keyword, reserved word or predeclared name |
| `wgslRedeclaration` | WGSL | no (yes for `ArrayProgram`) | a name declared twice or with a parameter's name |
| `wgslEmptyArray` | WGSL | yes | a program of several result words with none (`ArrayProgram`) |
| `stateArity` | IR | yes | an update in place with not as many results as parameters |
| `stateNameCaptured` | IR | yes | a state array name that is a parameter or declared |

The third column says which reasons the lowering theorems of the target take as hypotheses
(`Reason.semantic`). Only sufficiency is proven: the theorems hold under these reasons, and the
reasons marked "no" are not used. That a reason marked "yes" is necessary is shown only for
`wgslRotationEmulation`, by the counterexample `Negative.wgsl_rotation_zero_refuted`; for the
others it is not shown.

`Scope.ir` is not a property of the IR's semantics, which gives every operation a value
(`BitVec` shifts by 32 or more give 0, `x % 0 = x`); it is the portable domain of the
operations, with the naming and scope rules of the IR. The amount bounds of shifts and
rotations are not in it: a target can define a shift by 40 (Go does, with every count), so they
are `Scope.rustAndWgsl`, a restriction of each of the two targets, and `Scope.is` counts it as
Rust's own and as WGSL's own. The Rust legality and the WGSL legality both include them, and
`x << 40` is IR-valid and legal for neither (`Difference.shiftFar_irValid`).

`rustUntypedReceiver` is a rule of the Rust AST's semantics, not of rustc on the printed
text: the printer writes every literal with the suffix `u32`, so rustc would accept
`5u32.wrapping_add(x)`, but the semantics gives a method call a value only when its receiver
reads a variable, and the lowering theorem uses that.

## The second family

`Ir.ArrayProgram` returns several words, as `[u32; N]` and `array<u32, N>` or by updating a
state array in place. Its two checks, `ArrayProgram.checked` and `ArrayProgram.inPlaceChecked`,
are split in `TargetCapabilities.Array` in the same way: the issues of the body and of every
result are those of the first family, and the family adds `wgslEmptyArray`, `stateArity` and
`stateNameCaptured`, raised by the operations `results` and `state`.

Whether a lowering theorem needs a reason depends on the family, not on the reason alone. The
WGSL AST semantics of the array functions gives no value to a function that declares a name
twice or with a parameter's name; that of the one-word functions does. So `wgslRedeclaration`
is tool-only for `Ir.Program` and needed for `Ir.ArrayProgram` (`Reason.arraySemFor`).

The family has a capability difference of its own. A program of no result word is legal for
Rust, where `[u32; 0]` is a type, and not for WGSL, whose array type needs an element.
`lake exe report array-diagnostics` prints, through the per-target checked lowerings
`ArrayProgram.rustLower?` and `ArrayProgram.wgslLower?`:

```text
empty_results, Rust: accepted
empty_results, WGSL: rejected: { op := TargetCapabilities.Op.results, reason := TargetCapabilities.Reason.wgslEmptyArray }
shadow_param, Rust: accepted
shadow_param, WGSL: rejected: { op := TargetCapabilities.Op.bindings, reason := TargetCapabilities.Reason.wgslRedeclaration }
```

The existing check rejects `empty_results` for both targets. `shadow_param` declares `a`
again as `a + 1`; it is the program that shows that the WGSL lowering of this family needs
`wgslRedeclaration`.

## Open adapters

An `Adapter` (below) states its proof obligation over `Program.legalFor backend.target`, where
`Target` and `Reason` are closed types, so it cannot carry the legality or the reasons of a
target other than Rust and WGSL. An `OpenAdapter` takes them as fields: its own issue type, the
issues of a program, the legality, the proof that a program is legal exactly when it has no
issue, the AST, the lowering, the AST's semantics, the printer and the proof obligation `sound`
over its own legality. Its definition names neither `Target` nor `Reason`.
`OpenAdapter.emit` returns the lowering of a legal program or its issues.

`Adapter.toOpen` gives every adapter that form, with the issues of `Program.issues` that apply
to its target and its own `sound`, not reproved; `rustOpenAdapter` and `wgslOpenAdapter` are the
Rust and WGSL adapters so, carried by `Program.toRust_eval_of_legal` and
`Program.toWgsl_eval_of_legal`. The capability interface (`Backend`, `legalize`, `Diagnostic`)
stays on the closed types: an open adapter has no capability table, no requests and no
assumptions. So the open form emits every AST the adapter emits (`Adapter.toOpen_emit`), but
not conversely: it drops the declaration check and the checks of unsupported operations,
assumptions and requests, and accepts more. The WGSL adapter over the backend without rotation
rejects `rotl(x, 7) + x` as unsupported, and its open form emits it
(`Difference.toOpen_accepts_more`).

An open adapter also declares the relation it offers (`offers`, a `Relation`), with the proof
obligation `offers_sound`: on every legal program, the program's result and the AST's are
related by `offers` (`Relation.relates`: both have no value, or both have one and
`Relation.accepts` holds of their bit patterns). `sound`, equality of results, stays a field,
so the relations an open adapter can offer are those that `exact` satisfies: `exact` and
`upToNaN` (see Scope). `OpenAdapter.emitFor required` rejects every program with
`relationTooWeak`, naming the required and the offered relation, when the offered one does not
satisfy `required`; otherwise it decides as `emit`, and what it emits has results related to
the program's by `required` (`OpenAdapter.emitFor_relates`). `Adapter.toOpen` offers `exact`,
derived from the adapter's own `sound`, so the open Rust and WGSL adapters offer `exact`.

They therefore reject every required `boundedUlps n`, as the table below says: `exact` does not
satisfy `boundedUlps n`. That is not only a conservative reading for `u32` results. A
relation compares results as binary32 bit patterns, and a `u32` word can be the pattern of a
NaN: the identity program returns `0x7fc00000` when given it, and no `boundedUlps` relates two
NaN patterns, so the obligation of `boundedUlps n` is false for the open Rust adapter
(`Offered.boundedUlps_offer_refuted`). A rule that accepts `boundedUlps` for result types
without NaNs is not added: the decision follows `Relation.satisfies` and nothing else.

## The interface

A `Backend` declares a `Capability` per operation: a `Level` (native, emulated, library-backed,
conditional, unsupported), a `Relation` to the IR (exact, up to NaN, bounded error), the
reasons that condition it (its prerequisites), an `Assurance` (none, assumed, tested, proven),
evidence, and the target assumptions it relies on. Availability and assurance are separate:
a realized operation can still be refused for a request that needs more assurance.

`legalize backend env requests program` returns a `LegalProgram` of the backend's target (the
program with a proof of `Program.legalFor`) or every `Diagnostic`: an IR issue, a target issue,
an unsupported operation, a relation or an assurance below a request's (with both), an
assumption the environment does not grant, or a declaration that omits a reason of the target
(`Backend.declarationDiagnostics`). There is no fallback to another target's rules and no
weaker profile. An `Adapter` adds the AST, the lowering, the AST's semantics, the printer and
the proof obligation `sound`, so an adapter cannot be built without the proof that its
lowering preserves the value of every legal program.

A relation is a set of accepted pairs of binary32 results (`Relation.accepts`): `exact` accepts
equal bits; `upToNaN` equal bits when neither is a NaN, and any two NaNs; `boundedUlps n` two
results that are not NaNs and at most `n` units in the last place apart (`+0` and `-0` are 0
apart). These are the comparator contracts `exact-bits`, `nan-equal` and `ulps:K` of
experiments/conformance-harness, with its definitions of NaN and distance repeated here. A
provided relation satisfies a required one exactly when it accepts no pair the required one
rejects (`Relation.satisfies_iff_accepts`):

| provided \ required | `exact` | `upToNaN` | `boundedUlps m` |
| --- | --- | --- | --- |
| `exact` | yes | yes | no |
| `upToNaN` | no | yes | no |
| `boundedUlps n` | no | no | `n ≤ m`, or `m` at least the distance from `-∞` to `+∞` |

Each "no" has a pair that the provided relation accepts and the required one rejects: two equal
NaNs for `exact` and `upToNaN` against `boundedUlps`, as the harness's `ulps:K` rejects a NaN
(`Relation.exact_nan_not_boundedUlps` for `exact`); two NaNs with different bits for `upToNaN` against
`exact` (`Relation.upToNaN_nan_bits`); `+0` and `-0` for `boundedUlps` against `exact` and
`upToNaN` (`Relation.boundedUlps_signed_zeros`). A tolerance at least the distance from `-∞` to
`+∞` accepts every pair of non-NaN results, so it is satisfied by every `boundedUlps`. The order
is that of binary32 results, whatever the type of the operation a request names.

For example, `lake exe report diagnostics` prints:

```text
rotl_zero, Rust: accepted
rotl_zero, WGSL: rejected: TargetCapabilities.Diagnostic.illegal
  (TargetCapabilities.Target.wgsl)
  { op := TargetCapabilities.Op.rotl, reason := TargetCapabilities.Reason.wgslRotationEmulation }
useless_comparison, Rust: rejected: TargetCapabilities.Diagnostic.illegal
  (TargetCapabilities.Target.rust)
  { op := TargetCapabilities.Op.select, reason := TargetCapabilities.Reason.rustUselessComparison }
useless_comparison, WGSL: accepted
```

`rotl_zero` is `x.rotate_left(0)`, which Rust defines and WGSL's emulation
`(x << 0u) ^ (x >> 32u)` does not; `useless_comparison` is `if x < 0 { x } else { 1 }`, which
WGSL accepts and rustc's lint rejects under `-D warnings`. The existing check rejects both for
both targets.

## What is proven, tested and assumed

Proven (theorems, listed in `Axioms.lean`, depending on `propext`, `Classical.choice` and
`Quot.sound` only):

- The split is exact: `Expr.checked_iff_split` and `Program.checked_iff_split`
  (`checked = true ↔ irValid ∧ rustLegal ∧ wgslLegal`). This equivalence would hold for any
  assignment of scopes to the reasons (it follows from `eq_nil_iff_clear`, since every reason
  has a scope that `Scope.is` counts as one of `ir`, `rust` and `wgsl`); that the scopes are
  the right ones is supported by the per-target lowering theorems below and by the capability
  difference, not by the equivalence.
- The Rust lowering needs no WGSL reason, and the WGSL lowering no Rust reason:
  `Program.toRust_eval_of`, `Program.toWgsl_eval_of` and `Program.toWgsl_noConstArith_of`, under
  the hypothesis that no reason applies to the target and is needed by its AST semantics; the
  corollaries `Program.toRust_eval_of_legal` and `Program.toWgsl_eval_of_legal` for
  `Program.legalFor`, which is `irValid ∧ rustLegal` (`Program.legalFor_rust`) or
  `irValid ∧ wgslLegal` (`Program.legalFor_wgsl`). The tool-only reasons are not used by any of
  these proofs.
- `legalize`: acceptance implies legality and no diagnostic (`legalize_ok`,
  `legalize_isOk_iff`); a rejection carries a diagnostic (`legalize_error_ne_nil`); a request
  for more assurance or a stronger relation than declared is rejected naming both
  (`legalize_rejects_assurance`, `legalize_rejects_relation`); a missing assumption is named
  (`legalize_rejects_missing_assumption`); a backend without an operation rejects every program
  that uses it and decides every other one as the full backend (`legalize_without_rejects`,
  `legalize_without_eq`, `legalize_without_ok`); a backend that passes the declaration check
  declares every reason its target raises (`consistent_prerequisites`, through
  `Program.issues_table`).
- A relation satisfies another exactly when every pair of binary32 results it accepts, the other
  accepts (`Relation.satisfies_iff_accepts`); the counterexamples are two equal NaNs for
  `exact` against `boundedUlps` (`Relation.exact_nan_not_boundedUlps`), two NaNs with different
  bits for `upToNaN` against `exact` (`Relation.upToNaN_nan_bits`), and `+0` against `-0` for
  `boundedUlps` against `exact` and `upToNaN` (`Relation.boundedUlps_signed_zeros`). That the
  definitions equal those of experiments/conformance-harness is checked by reading, not proven.
- The adapters emit, for every checked program, the AST of the shared lowering
  (`rustAdapter_emit_checked`, `wgslAdapter_emit_checked`), and only the shared lowering of a
  legal program (`Adapter.emit_eq_lower`, `Adapter.emit_eval`).
- The capability difference (`Difference.rotlZero_rust`, `Difference.rotlZero_wgsl`,
  `Difference.uselessComparison_wgsl`, `Difference.uselessComparison_rust`,
  `Difference.difference_not_checked`).
- The negative controls of `TargetCapabilities.Negative`: a WGSL backend that declares rotation
  native is flagged and the claim behind it refuted on `x` rotated by 0; a WGSL backend that
  declares the shift by an expression without its amount bound is flagged with
  `falseDeclaration .shlBy .shiftByAmountRange` and rejects every program
  (`wgslShiftByUnbounded_flagged`, `wgslShiftByUnbounded_rejects`); separately, a hand-written
  numeric semantics of WGSL's run-time shift, the amount taken modulo 32 as the WGSL
  specification says (the AST semantics of `Evidentc.Wgsl` instead gives a shift by 32 or more
  no value), declared exact without the amount bound is refuted and holds with it
  (`wgslShiftBy_unconditional_refuted`, `wgslShiftBy_below32_exact`); this numeric declaration
  is not part of `Capability`; a relation up to NaN
  is refused for a request of exact; a missing assumption is named; a tested library-backed
  rotation is refused for a request of proven and accepted for tested.
- The split of the second family is exact: `ArrayProgram.checked_iff_split` and
  `ArrayProgram.inPlaceChecked_iff_split`.
- Its lowerings need only the IR validity and their own target's legality:
  `ArrayProgram.toRust_eval_of`, `ArrayProgram.toRustInPlace_run_of`,
  `ArrayProgram.toWgsl_eval_of`, `ArrayProgram.toWgslInPlace_run_of` and
  `ArrayProgram.toWgsl_noConstArith_of`, under the absence of the reasons that
  `Reason.arraySemFor` selects, with the corollaries `_of_legal` for `ArrayProgram.legalFor`
  (`ArrayProgram.legalFor_rust`, `ArrayProgram.legalFor_wgsl`) and `inPlaceLegalFor`.
- The WGSL lowering of the family needs `wgslEmptyArray` and `wgslRedeclaration`
  (`ArrayDifference.wgslEmptyArray_needed`, `ArrayDifference.wgslRedeclaration_needed`), and
  the one-word WGSL AST does not need the second (`ArrayDifference.shadowParamU32_wgsl_value`).
- The capability difference of the family (`ArrayDifference.emptyResults_rust`,
  `ArrayDifference.emptyResults_wgsl`, `ArrayDifference.emptyResults_not_checked`), and the
  per-target lowerings (`ArrayProgram.rustLower?_eval`, `ArrayProgram.wgslLower?_eval`,
  `ArrayProgram.issuesFor_ne_nil`, `ArrayProgram.lower?_of_checked`); every issue of the family
  is in the table of the declaration check (`ArrayProgram.inPlaceIssues_table`).
- A backend that passes the declaration check and `Backend.extraDiagnostics` declares for every
  realized operation exactly the reasons of the table that apply to its target
  (`prerequisites_exact`); the Rust and WGSL backends pass both (`rustBackend_noExtra`,
  `wgslBackend_noExtra`), and a WGSL backend that lists `rustUselessComparison` passes the first
  and is flagged by the second (`Negative.wgslRustReason_flagged`).
- Every issue that a per-target lowering of the second family names applies to its target
  (`ArrayProgram.issuesFor_appliesTo`).
- The IR validity has no amount bound: `x << 40` is IR-valid, with the single issue
  `(shl, shiftAmountRange)`, and both adapters reject it with that issue as their target's own
  (`Difference.shiftFar_irValid`, `Difference.shiftFar_rejected`).
- Open adapters: what an open adapter emits is the lowering of a legal program and returns what
  the program returns, and a rejection carries an issue (`OpenAdapter.emit_eq_lower`,
  `OpenAdapter.emit_eval`, `OpenAdapter.emit_error_ne_nil`); an adapter's open form emits every
  AST the adapter emits (`Adapter.toOpen_emit`), and not conversely
  (`Difference.toOpen_accepts_more`); the open Rust and WGSL adapters have their
  targets' legality and issues (`openAdapters_legal`), emit the shared lowering of every checked
  program (`rustOpenAdapter_emit_checked`, `wgslOpenAdapter_emit_checked`), and the WGSL one no
  const-expression arithmetic (`wgslOpenAdapter_noConstArith`); they decide the difference
  programs and `x << 40` with the single expected issue (`Difference.rotlZero_open`,
  `Difference.uselessComparison_open`, `Difference.shiftFar_open_rejected`).
- The relation an open adapter offers: `exact` relates two results exactly when they are equal,
  and a relation that another satisfies relates every pair the other relates
  (`Relation.relates_exact_iff`, `Relation.relates_of_satisfies`, `Relation.relates_self`);
  `emitFor` rejects, naming both relations, when the offered relation does not satisfy the
  required one, decides as `emit` otherwise, emits only what `emit` emits, with results related
  by the required relation, and a rejection is the relation's or has an issue
  (`OpenAdapter.emitFor_of_not_satisfies`, `OpenAdapter.emitFor_of_satisfies`,
  `OpenAdapter.emitFor_ok`, `OpenAdapter.emitFor_relates`, `OpenAdapter.emitFor_error`); the
  open forms of adapters offer `exact` (`Adapter.toOpen_offers`, `openAdapters_offer`), emit the
  shared lowering of every checked program under a required `exact` or `upToNaN`
  (`openAdapters_emitFor_checked`) and reject every required `boundedUlps n`
  (`openAdapters_reject_boundedUlps`). Controls: the open Rust adapter offering `upToNaN` is
  rejected under a required `exact` (`Offered.weak_offer_rejected`); the obligation of
  `boundedUlps n` for the open Rust adapter, and that of `exact` for the WGSL lowering under
  Rust's legality, are refuted (`Offered.boundedUlps_offer_refuted`,
  `Offered.wgsl_exact_under_rust_refuted`).

Tested by `check.sh` (the values in the manifest are verified against what it observed by
`scripts/tested-claims.py`): rustc (`-Dwarnings`) accepts what the Rust adapter emits for
`rotl_zero` and naga what the WGSL adapter emits for `useless_comparison`; and, as the negative
control on emitted source, naga rejects `x` rotated by 0 printed through the unchecked WGSL
lowering ("Shift amount exceeds the bit width") and rustc rejects `x < 0 ? x : 1` printed
through the unchecked Rust lowering ("comparison is useless due to type limits"). For the
second family: rustc accepts what the Rust lowering emits for the program of no result word,
and naga rejects its WGSL printed through the unchecked lowering ("array element count must be
positive"). For the amount bounds: rustc rejects `x << 40u32` printed through the unchecked
Rust lowering (the lint `arithmetic_overflow`, deny by default: "attempt to shift left by `40_u32`, which would overflow") and naga rejects
`x << 40u` printed through the unchecked WGSL lowering ("Shift amount exceeds the bit width"):
on this program, valid for the IR, both targets need the bound that `Scope.rustAndWgsl` files
as theirs.

Assumed: that the Rust and WGSL AST semantics and printers agree with rustc and WGSL on the
emitted subset (named in every capability as `rust_semantics_faithful`,
`rust_printer_faithful`, `wgsl_semantics_faithful`, `wgsl_printer_faithful`), and that the
tool-only reasons are what the tools require.

Not shown: that rustc or naga accepts every program an adapter accepts, on any version or
other target. Conformance on the difference programs here and on two models in
target-capabilities-models is not a target-wide guarantee, nor are the two programs of the
second family. The declared `Level` is not checked against anything except `unsupported`. The interface records evidence by name only: whether a
theorem or a check still exists and still holds (stale evidence) is not checked.

The legality that `legalize` enforces is fixed by the target (`Program.legalFor b.target`), not
by the backend's declarations: `legalize` checks the declarations only for missing
prerequisites, and declaring fewer reasons cannot make a target accept more. A declaration
that names an extra reason, for example a WGSL backend that lists a Rust reason, is detected by
`Backend.extraDiagnostics`, which `legalize` does not call. `Target` is a
closed type with two values: an `OpenAdapter` of a third target brings its own legality and
issue type, but a backend with a capability table, `legalize` and its diagnostics still need an
edit of `Target`, of `Reason.appliesTo` and of the reasons.

## Scope

The families are `Ir.Program` and `Ir.ArrayProgram`. `F32Program` and the indexed families have
their own checks, which share `Expr.checked` and add their own conjuncts; they are not split
here. `legalize` and the adapters are typed on `Ir.Program`; the second family has per-target
checked lowerings only. ABI, execution profile, cost and toolchain identity
appear only as fields that the diagnostics do not inspect.

An `OpenAdapter` keeps `sound`, equality of `u32` results, beside `offers`, so it can offer only
`exact` or `upToNaN`; an adapter whose results differ from the program's, such as one of the
`f32` families with a bounded error, needs another type, which is not defined here. The relation
an open adapter offers is not related to the per-operation relations of a capability table.

## Deviations from the pre-registration

- H4 (the adapters on xoshiro128-output and tile-pattern) is shown in the separate experiment
  target-capabilities-models, so that this package depends on evidentc only, as a shared core
  requires. The negative controls of `Negative` that need a checked program with a rotation use
  `Difference.rotAdd` (`rotl(x, 7) + x`), defined here, rather than a program of one of those
  models.
- `rustUntypedReceiver` turned out to be a restriction of the Rust AST's semantics rather than
  of rustc on the printed text (see The split).
- Third phase: the amount bounds left `Scope.ir` by a new scope and a wider `Scope.is`, so the
  statements of the earlier theorems are unchanged, but `Program.irValid`, `Program.rustLegal`
  and `Program.wgslLegal` (and their `Expr` and `ArrayProgram` versions) now mean something
  else: the IR validity no longer includes the amount bounds, and each target's legality does.
  The claim `split_exact` says so; the diagnostic of a program with an amount issue is now
  `illegal` of the target rather than `invalidIr`.

## Checks

```sh
bash experiments/target-capabilities/check.sh
```

The proofs build under a bound of 3 GiB of resident memory per Lean process
(`scripts/lean-mem.py`). The check needs rustc and naga-cli at the versions CI pins
(`RUSTUP_TOOLCHAIN=1.97.1`).
