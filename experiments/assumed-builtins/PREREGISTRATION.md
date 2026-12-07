# assumed-builtins: pre-registration

This document was written before any definition, proof, script or code of the experiment it
describes, and is committed alone. It fixes the question, the definitions, the hypotheses with
their planned statuses, the controls, what would refute each hypothesis, the stopping rule and
the records, so that the results in `README.md` can be read against it. It is not updated as the
work changes; a later deviation is recorded in `README.md` with its reason. The skeleton of the
experiment (`scripts/new-experiment.py assumed-builtins`) and its unit file are committed after
this document, not with it.

Notation: `rne` is `Evidentc.Binary32.rne`. "Kernel-decided" means proven by `decide` or `rfl` in
the Lean kernel, without `Lean.ofReduceBool` (`native_decide`). Names from
`experiments/assumed-ops` (`AssumedOp`, `Decl`, `AProgram`, `Contract`, `Contract.Sub`,
`ExecDecls`, `AProgram.Permits`, `permits_mono`) are written without their namespace. A
**prediction** is marked "Prediction (made now)"; a prediction is not an acceptance condition,
and a different outcome is reported as a failed prediction only.

## 1. Question

Issue #454 asks that a function which needs one target built-in the `f32` IR does not have (a
`pow` with a non-integer exponent, a `sin`) can still be generated as one program. Today such a
function is cut into several `F32Program`s, and the composition with the target's `pow` and `sin`
is written by hand outside every proof. #454 proposes an `FExpr` node evaluated through a
function supplied with the interface, with no accuracy stated, reported as an assumption.

The experiment `experiments/assumed-ops` already admits one target operation, `exp`, as an
*assumed operation*: a call is a declaration, not an `FExpr` node, and its semantics is a
relation under a *contract*, each call independently
(`experiments/assumed-ops/AssumedOps/Contract.lean:62`–`65`, `:155`–`163`).

This experiment asks: can the mechanism of assumed-ops, generalized to calls of more than one
argument and to a closed table of built-ins, with a contract `top` that permits every result,
make the function of #454 one checked program whose composition around the calls of `pow` and
`sin` is proven correct in the Rust and WGSL lowerings, with no change to `FExpr`, its semantics,
`Binary32Ops` or any existing theorem; and does every claim that rests on a `top` call come out
`unknown` and get refused by the requirement check, at every level that check accepts?

Out of scope: any change to `Evidentc/`, `std/`, `docs/` or another experiment; a new
constructor of `FExpr`; built-ins other than `pow` and `sin` (`cos`, `log`, `atan2`, `cbrt` are
left to #340, #440 and #475); any accuracy contract stronger than `top`; a stated Rust accuracy
for `pow` or `sin`; a model's choice between a proven program and a native call (#81); sharing of
subexpressions across outputs (#425); a GPU tolerance or a GPU composition test.

## 2. Searched before writing

- `Evidentc/Ir.lean:1269`: `FExpr` has `var`, `lit`, the four operations, `neg`, `ofU32`, `pow`
  with a constant natural exponent (`:1741`: `2 ≤ n ≤ 16`), `sqrt`, `trunc`, `floor`, `ofBits`,
  `selectLt`; no call of a target built-in. Its semantics `FExpr.evalWith` (`Evidentc/Ir.lean:1419`)
  is a function over `Binary32Ops` (`Evidentc/Target/Binary32.lean:114`), which has no table of
  built-ins. The check requires a `sqrt`, `trunc` or `floor` to read a variable
  (`Evidentc/Ir.lean:1742`) and a binary operation to have an operand that reads one (`:1738`).
- The lowering theorems state equality of the target AST's value and the IR's value over every
  binary32 interface: `Ir.F32Program.toRust_evalF32` (`Evidentc/Ir/RustLower.lean:743`) and
  `Ir.F32Program.toWgsl_evalF32` (`Evidentc/Ir/WgslLower.lean:959`), on the per-expression
  theorems (`RustLower.lean:668`, `WgslLower.lean:880`).
- `docs/transcendentals.md`: Rust states no precision for `powf` or `sin` and its result may
  differ "between two calls in one run" (`:20`, `:27`, `:28`); as paraphrased in
  `docs/transcendentals.md` (not checked here against the specification's text), WGSL's `pow` is
  as accurate as
  `exp2(y * log2(x))`, with a domain that excludes `x < 0`, `x = 1` with infinite `y`, and
  infinite `x` with `y = 0` (`:27`); WGSL's `sin` is within `2^-11` absolute on `[-π, π]` and
  undefined outside (`:28`). Principle 2 admits a platform function only with a stated accuracy
  (`:36`); `pow` with a real exponent is decided (c), not a primitive (`:87`–`90`); `sin` is
  decided (b), a proven IR program on `[-π, π]` (`:92`–`98`). The maintainer has since allowed a
  contract that promises nothing about accuracy (section 3.3); the document is not changed by
  this experiment (section 7.3).
- `experiments/assumed-ops`:
  - `AssumedOp` is a record with name, arity, reference, domain, Rust method and WGSL function
    (`AssumedOps/Contract.lean:41`–`48`). The data is already n-ary: `Decl.call` takes a list of
    argument names (`:64`), a contract is `allowed : AssumedOp → List F → F → Prop` (`:141`–`142`),
    and `ExecDecls` looks up every argument (`:160`–`163`). What restricts it to one argument is
    the check (`Decl.shape` reads a call as `sqrt (var x)`, `:83`–`86`; `Decl.arityOk` requires
    arity 1, `:90`–`92`) and the printers, which use the first argument only
    (`AssumedOps/Target.lean:79`–`81`, `:164`–`166`).
  - The lowering theorems are generic in the contract: the target ASTs' results under a contract
    `B` equal the IR's permitted results under `B` (`AssumedOps/Lower.lean:88`–`90`,
    `:183`–`185`), and are sound under `B.Sub C` (`:121`–`123`, `:216`–`218`); a program without
    calls permits exactly the library value (`Contract.lean:206`); `permits_mono`
    (`Contract.lean:231`). Their proofs use the check only through `checked_core`,
    `checked_body` and `checked_result` (`Contract.lean:126`–`136`).
  - The manifest's `assumed_operations` record is hard-wired to `expOp`
    (`AssumedOps/Claims.lean:150`–`154`). A claim about generated code is derived with
    `EvidentStd.Assurance.deriveFrom` (`Claims.lean:110`–`117`), and the requirement check refuses
    the derived `assumed` claim at `proven` (`Claims.lean:130`–`134`).
  - The package requires mathlib and `experiments/binary32-real` for its bound layer
    (`experiments/assumed-ops/lakefile.toml:10`–`24`); its unit `assumed-ops/package` is proposed
    for `evidentc-core` with that gap stated (`governance/units/assumed-ops/package.json:7`). Its
    build of mathlib ran without the 4 GiB bound (`experiments/assumed-ops/README.md:182`–`185`).
  - H6 of assumed-ops was refuted on one driver (`README.md:31`); its Rust bound was stated by
    the experiment, not by Rust (`README.md:160`–`165`).
- The assurance model: statuses `proven`, `tested`, `assumed`, `unknown`, `refuted`
  (`std/EvidentStd/Assurance.lean:87`–`92`); the meet of `unknown` with `proven`, `tested` or
  `assumed` is `unknown` (`:137`–`144`); a derived claim's status is the meet of its premises'
  (`:185`–`186`). The requirement check accepts two levels only, `proven` and `tested`
  (`Evidentc/Claim.lean:131`–`134`), and a level is met by a status at least as strong
  (`:152`–`153`), so an `unknown` claim meets neither.
- No experiment of the repository calls `powf`, `pow`, `.sin()` or `sin(` through the IR
  (searched under `experiments/` in `.lean` files: the only uses of a target built-in are `f32::max`
  and `f32::min` in `experiments/posterize-f32/PosterizeF32/Mutant.lean:16` and
  `experiments/f32-maxnum/Main.lean:8`, and WGSL's `@builtin` attribute).

## 3. Definitions fixed now

### 3.1 The table of built-ins

Two `AssumedOp` records, and no others:

| Record | Name | Arity | Reference | Rust | WGSL |
|---|---|---|---|---|---|
| `powOp` | `pow` | 2 | `Real.rpow` (a string) | `x.powf(y)` | `pow(x, y)` |
| `sinOp` | `sin` | 1 | `Real.sin` (a string) | `x.sin()` | `sin(x)` |

The table is the list `[powOp, sinOp]`. Arguments are in the IR's order, and both targets print
them in that order: in Rust the first argument is the receiver and the rest are the method's
arguments. A record's `domain` field reads "no accuracy stated" for both.

### 3.2 The check

`checkedB p` is the library's `F32Program.checked` of the program's *shape*, and, for every call,
the operation is in the table and the number of arguments equals its arity. The shape of a call
`y = op(x₁, …, xₙ)` is the declaration `y = sqrt (var x₁) + … + sqrt (var xₙ)` (for `n = 1`,
`sqrt (var x₁)`, which is assumed-ops' shape, `Contract.lean:85`), so that names, scope and reads
of every argument are checked as those of `sqrt` (`Evidentc/Ir.lean:1738`, `:1742`). An argument
is a variable name; a literal cannot be written as an argument, and a string that names no
variable in scope is refused by the library check. If the library check refuses this shape for
a reason not stated here, the form used instead is recorded as a departure.

The semantics is assumed-ops' `AProgram.Permits`, `ExecDecls` and `Contract`, unchanged: each call
returns *some* value its contract permits on the values of its arguments, chosen independently
at each call. There is no "same argument, same value": two calls of `sin` on equal arguments may
return different values (`Contract.lean:14`–`17`; `docs/transcendentals.md:20`).

### 3.3 The contract `top` and the statuses

- `top : Contract F` permits every result of every operation: `top.allowed _ _ _ = True`.
- This experiment states no accuracy for `pow` or `sin` on either target. The contract of each
  (operation, target) pair is `top`. For WGSL, the accuracy stated by the specification, as
  paraphrased in `docs/transcendentals.md` (`:27`–`28`), is recorded in the table as information,
  not as a contract.
  For Rust, an accuracy may be stated only with a measurement and a cited basis for that built-in;
  this experiment has neither, so none is stated.
- **A claim rests on a `top` call** when a contract claim whose contract is `top` is among its
  premises, directly or through a derived claim. Each contract claim of a `top` contract has the
  status `unknown`. A claim that rests on one is derived with `EvidentStd.Assurance.deriveFrom`,
  so its status is the meet of its premises' and comes out `unknown`; it is never written by hand
  with another status. Such a claim is neither proven nor tested, and the requirement check
  refuses it at `proven` and at `tested`.
- A theorem that holds *for every contract* (the lowerings, the permitted results of the program
  of section 3.4) does not rest on a `top` call, and keeps the status `proven`. A tested claim
  that compares two computations through the same platform call, and states nothing about that
  call's value (H4's composition test), does not rest on a `top` call either.

### 3.4 The program of #454

A stand-in for the function described in #454, written for this experiment (`stroke`), with:

1. exactly one call of `pow`, `p = pow(along, e)`, where `along` is a parameter and
   `e = 1.2 - 0.5 * speed` is an IR declaration (a `mix(1.2, 0.7, speed)` without a negative
   literal);
2. exactly one call of `sin`, `s = sin(t)`, where `t = v * k + h * 6.0` is an IR declaration;
3. at least 40 IR operations besides the two calls (counted as the static cost of the emitted
   code), at least one declaration that reads both `p` and `s`, and a result that depends on both.

The remaining declarations are fixed when `Stroke.lean` is first written, before any vector is
run, and are logged with their operation count in `README.md`.

### 3.5 The special-value lists

For each built-in in the table, a fixed list of inputs whose behaviour is recorded per target
(Rust, WGSL) before the built-in is admitted:

- `sin`: `+0`, `-0`, `+∞`, `-∞`, the quiet NaN `0x7FC00000`, the negative NaN `0xFFC00000`, the
  signalling NaN `0x7F800001`, the smallest subnormal `0x00000001` and its negative, the largest
  finite `0x7F7FFFFF` (outside `[-π, π]`), `π` rounded to `f32` (`0x40490FDB`, which is greater than π and so
  outside `[-π, π]`), and the largest binary32 below π (`0x40490FDA`, inside `[-π, π]`). 12 inputs.
- `pow`: every pair of `x` in {`+0`, `-0`, `+∞`, `-∞`, `0x7FC00000`, `1.0`, `-1.0`, `-2.0`,
  `0.5`, `2.0`, `0x00000001`} and `y` in {`+0`, `-0`, `+∞`, `-∞`, `0x7FC00000`, `1.0`, `-1.0`,
  `0.5`, `-0.5`, `2.0`, `-2.0`, `3.0`, `-3.0`}: 143 pairs. They include the special cases of
  `pow`'s arguments: `y = ±0` with every `x`, NaN included; `x = 1` with every `y`, NaN included;
  `x = -1` with `y = ±∞`; a negative `x` with a non-integer `y`; `x = ±0` with a negative odd and a
  negative even integer `y`; and the pairs outside WGSL's domain.

A **record entry** for an (operation, target, input) is either a statement of the target's source
that covers that input, cited by section, or "not stated by the source" together with the value
observed and where it was observed. For Rust the source is the documentation of Rust 1.97.1 and
the observation is a compiled run on the CI platform with its C library. For WGSL the source is
the specification cited in `docs/transcendentals.md:13`, read for this record; where it says the
result may be an indeterminate value (§ 15.7.2, as paraphrased in `docs/transcendentals.md`) the
entry is a statement of the first form that says so. A built-in is *admitted* when its record has
an entry for every input of its list and both targets. A built-in's records are committed before
or with the commit that adds it to the table; for WGSL the second form is "not stated by the
specification", without an observation.

## 4. Hypotheses

Each hypothesis states its planned status: **proven** (a Lean theorem, named in `README.md`),
**tested** (a run with stated tools, platform and counts), **assumed**, or **unknown**.

- **H1 (conservative extension; proven).** For every library program `q`, the program
  `AProgram.ofCore q` (no calls) passes `checkedB` exactly when `q.checked`; it permits under every
  contract exactly `q`'s value (assumed-ops' `permits_ofCore`, reused); and the n-ary printers of
  section 3.1 print exactly the library's Rust and WGSL text. On a program whose calls all have
  one argument, the n-ary printers print what assumed-ops' printers print.
- **H2 (n-ary relative lowering; proven).** For every program with `checkedB p`, every binary32
  interface, every contract `B` and every argument list: the Rust AST's results under `B` are
  exactly the results the IR permits under `B`, and the same for the WGSL AST; under `B.Sub C`
  every result of either AST under `B` is permitted by the IR under `C`; the WGSL has no
  const-expression arithmetic. The printed spellings of section 3.1 are checked by `decide`
  theorems, one per call, with the arguments in IR order. Prediction (made now): the proofs are those of
  `AssumedOps/Lower.lean:51`–`124` and `:146`–`219` with the check replaced, since they use it only
  through the three facts of section 2; no new reasoning about `FExpr` is needed.
- **H3 (the contract `top`; proven).** `top` is the greatest contract: `C.Sub top` for every `C`
  (so the `exp` contracts of assumed-ops, `rustExp` and `wgslExp`, are below it without importing
  them); every result a program permits under any contract it permits under `top`
  (`permits_mono`); and `top` is not vacuous: for every checked program, every interface, every
  argument list and every function `f : AssumedOp → List F → F`, if the run in which each call
  returns `f op xs` has a result `z`, then `z` is permitted under `top`.
- **H4 (the program of #454; proven and tested).**
  - proven: `stroke` passes `checkedB` (kernel-decided); over every binary32 interface and every
    contract `C`, `z` is permitted on given arguments exactly when `z` is the IR's arithmetic of
    section 3.4 around some `p` with `C.allowed powOp [along, e] p` and some `s` with
    `C.allowed sinOp [t] s`, where `e` and `t` are the IR's values;
  - tested: the emitted Rust compiles with `rustc -Dwarnings` and the emitted WGSL validates with
    naga; and the **composition test**: for every row of the vector grid (section 6), the compiled
    Rust `stroke` returns the same bits, up to NaN, as an independent Python implementation of the
    arithmetic after the calls, fed with the values `powf` and `sin` return in the same binary
    (through emitted one-call functions `pow_native`, `sin_native`) on the arguments that the Lean
    vectors give for `e` and `t`; Lean's `e` and `t` equal Python's.
  - Prediction (made now): 0 mismatches; the swapped-argument control (C1) is detected on most
    rows where `along ≠ e`.
- **H5 (special-value records of `pow` and `sin`; tested, with a kernel-decided part).**
  - tested: `check_special.py` finds, for each of `pow` and `sin`, an entry for every input of
    section 3.5 and both targets, each entry of one of the two forms of section 3.5; every
    built-in that the generator's `table` command lists has a record that passes; and the Rust values that `check.sh`
    observes on CI's platform equal the recorded Rust observations (bit equality, a NaN equal to
    any NaN, the sign of a zero compared).
  - kernel-decided: the lists of section 3.5 have 12 and 143 entries, without repeats.
  - WGSL observations on Mesa lavapipe, run by hand, are recorded as information only: under
    § 15.7.2 (as paraphrased in `docs/transcendentals.md`) an infinity or NaN may give an
    indeterminate value, so no observation is a claim about WGSL.
  - Prediction (made now): Rust on x86_64 Linux with glibc follows C99 Annex F on these inputs:
    `powf(x, ±0) = 1` for every `x`, NaN included; `powf(1, y) = 1` for every `y`, NaN included;
    `powf(-1, ±∞) = 1`; `powf(-2, 0.5)` is a NaN; `powf(±0, -3) = ±∞` and `powf(±0, -2) = +∞`;
    `sin(±0) = ±0`; `sin(±∞)` is a NaN. Lavapipe, computing `exp2(y * log2(x))`, returns a NaN
    for every negative `x`, also with an integer `y` (`pow(-2, 2)`), where Rust returns `4`.
- **H6 (manifest and refusal; proven, kernel-decided).** The manifest lists in
  `assumed_operations` one record per (operation, target) with its contract `top`, its status
  `unknown` and the paths of its special-value records (section 11); its contract claims are `unknown`; the derived claim
  that the compiled `stroke` returns a result the IR permits under the target's contract
  (`stroke_rust_result_permitted`, and the WGSL one) is `unknown`; the requirement check refuses
  it at `proven` and at `tested`, the two levels it accepts (kernel-decided:
  `Level.satisfiedBy l c.status = false` for both levels; the `unmetRequirements` refusal is a
  `#guard` (evaluated, not kernel)); a consistency check `claimsHonest`
  holds of the claims (every contract claim of a `top` contract is `unknown`, and every claim with
  such a premise is derived, not written); and, as positive control, the check accepts
  `rust_lowering_relative=proven`.

## 5. Controls

Each control must be detected; a control that is not detected fails the experiment.

- **C1 (swapped arguments of `pow`).** A printer mutant that prints `y.powf(x)` and `pow(y, x)`:
  the mutant changes `stroke` only; `pow_native` and `sin_native` are printed by the unmutated
  printer into the same binary, and the composition test must report at least one mismatch.
- **C2 (a neighbouring argument).** A mutant whose `sin` call reads the next `f32` above `t`:
  the mutant changes `stroke` only; `pow_native` and `sin_native` are printed by the unmutated
  printer into the same binary, and the composition test must report at least one mismatch.
- **C3 (a literal argument).** A call of `powOp` with the arguments `["along", "2.0"]`: refused by
  `checkedB` (kernel-decided).
- **C4 (a name not in the table).** A call of a record `tanOp` (name `tan`, arity 1, Rust `tan`,
  WGSL `tan`), and a call of a record equal to `powOp` but with arity 1: each refused by `checkedB`
  (kernel-decided).
- **C5 (a wrong arity).** `pow` with one argument and `sin` with two: each refused (kernel-decided).
- **C6 (an incomplete record).** A copy of a record of section 3.5 with one entry removed:
  `check_special.py` fails and names the entry; a recorded Rust observation changed in one bit:
  `check_special.py` fails.
- **C7 (a `top`-resting claim marked tested).** A copy of the claims in which
  `stroke_rust_result_permitted` is written by hand as `tested` instead of derived, and one in
  which the contract claim of Rust's `pow` is `tested`: `claimsHonest` is false on each
  (kernel-decided), and `check.sh` fails on the manifest of each.
- **C8 (tested claims).** `scripts/tested-claims.py teeth` on the manifest.
- **C9 (the Python reference).** `check_vectors.py` rejects a copy of the vectors with one `e`
  changed by one unit in the last place.

## 6. Tests

- **Vector grid (fixed now).** `along` in {`+0`, `-0`, `0x00000001`, `0.5`, `1.0`, `2.0`, `7.25`,
  `-2.0`, `+∞`, `-∞`, `0x7FC00000`}; `speed` in {`0.0`, `0.5`, `1.0`, `2.4` (which gives `e = +0`
  in `rne`), `10.0`, `+∞`, `0x7FC00000`}; `v`, `k`, `h` each in {`0.0`, `0.75`, `3.0`}, which make
  `t` take values inside and outside `[-π, π]`; every other parameter of `stroke` takes two values
  fixed when `Stroke.lean` is written. The row count is logged.
- **Composition (H4).** `vectors_cpu.rs` (no crates, `rustc` 1.97.1, `-O`, the repository's pinned
  toolchain, offline) reads the Lean vectors, prints per row the inputs, `pow_native(along, e)`,
  `sin_native(t)` and `stroke(...)`; `check_vectors.py` (Python, each `+`, `−`, `×`, `÷` of two `f32`
  values computed in binary64 then one rounding (innocuous for + − × ÷)) checks Lean's `e` and `t`, recomputes the arithmetic
  after the calls from the printed `pow_native` and `sin_native` values, and compares with
  `stroke`'s bits, a NaN equal to any NaN. The expected values come from Python and from the
  platform's calls, not from the Lean model of the arithmetic after the calls. The binary's
  imported symbols (`powf`, `sinf`) and the C library's version are recorded.
- **Special values (H5).** `special_cpu.rs` prints `powf` and `sin` on the inputs of section 3.5
  in the same build; `check_special.py` checks the records against it.
- **Tools (H4).** `rustc -Dwarnings` on `generate rust`; naga-cli 30.0.2 on `generate wesl`.
- **GPU (information).** `run-gpu.sh`, by hand, on Mesa lavapipe through wgpu 30.0.2, with a host
  adapted from `experiments/assumed-ops/gpu` (its `Cargo.lock`, `cargo --offline --locked`, no new
  crate): the WGSL `pow` and `sin` on the inputs of section 3.5, written to
  `records/gpu-special.json`. No composition test runs on the GPU: WGSL's arithmetic may round
  either way and reassociate (`experiments/assumed-ops/README.md:88`–`91`).

## 7. Design and placement

### 7.1 Premise: assumed-ops is placed first

The maintainer has decided that `experiments/assumed-ops` is placed in the core first, and that
this experiment builds on it. The design below assumes that its core modules (`Contract`,
`Target`, `Lower`; not the bound layer) are in `evidentc` when the work starts, and imports them
from there. Its package then requires `evidentc` only.

The work does not start before that placement unless the maintainer allows it. If allowed:

- the package requires `experiments/assumed-ops` by Lake path, as an experiment; the closure then
  contains mathlib and `experiments/binary32-real` (`experiments/assumed-ops/lakefile.toml:10`–`24`),
  so `core.dependency-closure` fails, and the placement of this experiment's unit waits until
  assumed-ops is placed and the import is switched to the core;
- the switch changes the import lines and namespaces only; it is recorded as a departure, with the
  line counts before and after;
- the statements of H1 to H6, their planned statuses, the controls, the tests and the records:
  if the placed definitions differ beyond names, H1–H3 are restated as a departure;
- every Lean process, the package's `lake build` included, runs under 4 GiB; only modules of
  assumed-ops that need no mathlib are imported; a build that needs more is at the cap of
  section 9.

### 7.2 Package and modules

A new experiment `experiments/assumed-builtins` (library `AssumedBuiltins`). Lean core,
evident-std and evidentc only (under 7.1's premise). Modules, with the hypothesis each is written
for:

| Module | Content | Hypothesis |
|---|---|---|
| `AssumedBuiltins.lean` | the root: imports only | every hypothesis, by its own lines |
| `AssumedBuiltins/Check.lean` | the table (3.1), the shape and `checkedB` (3.2), H1 for the check | H1 |
| `AssumedBuiltins/Print.lean` | the n-ary Rust and WGSL printers, H1 for the printers | H1 |
| `AssumedBuiltins/Lower.lean` | H2's theorems, the spelling `decide` theorems | H2 |
| `AssumedBuiltins/Top.lean` | `top` (3.3) and H3 | H3 |
| `AssumedBuiltins/Stroke.lean` | `stroke` (3.4), its check and permitted results | H4 |
| `AssumedBuiltins/Special.lean` | the lists of section 3.5 and their kernel-decided sizes | H5 |
| `AssumedBuiltins/Claims.lean` | the claims, `assumed_operations`, `claimsHonest`, the refusals, C7 | H6 |
| `AssumedBuiltins/Controls.lean` | C3, C4, C5 | H2 |
| `Main.lean` | the generator: `rust`, `wesl`, `rust-mutant`, `vectors`, `special`, `table`, `manifest`, `check` | H4, H5, H6 |
| `Axioms.lean` | `#print axioms` of every theorem | not counted |

Scripts: `check.sh` builds under the 4 GiB bound, searches for `native_decide`, runs the shared
axiom check (allowed: `propext`, `Classical.choice`, `Quot.sound`), the generator, the tools,
the composition test with C1, C2 and C9, the special-value check with C6, `tested-claims.py verify`
and `teeth`. The checks written for this experiment are `vectors_cpu.rs`, `special_cpu.rs`,
`check_vectors.py`, `check_special.py` and the GPU host `gpu/src/main.rs`.

### 7.3 Placement (proposed, not decided)

One unit, `assumed-builtins/core`, is **proposed for** `evidentc-core` with the modules `Check`,
`Print`, `Lower` and `Top`: n-ary assumed calls of a closed table of target built-ins, the
contract `top`, and the lowerings relative to a contract. `Stroke`, `Special`, `Claims`, the
generator and the checks stay in the experiment. The assessment follows
`docs/placement-policy.md`:

- `evidentc-core` admits by incubation only (`docs/placement-policy.md:33`, `:41`). The unit is not
  a "small addition" (`:41`: exactly one new operation, or definitions on what the core already
  has): it adds a table, a check, printers and theorems, so it needs the full incubation.
- `core.dependency-closure` (`:58`) holds only under 7.1's premise; otherwise it is a gap and the
  placement waits.
- `common.semantic-assurance` requires `proven` for `evidentc-core` (`:138`); the unit's claims
  (H1, H2, H3) are planned `proven`. The `unknown` claims of H6 are about the model and are not
  in the unit.
- Under Before 0.1 (`:208`–`233`) an agent may approve with CI green, an independent review and the
  CI placement report, and the pull request adds exactly one unit file
  `governance/units/assumed-builtins/core.json` (`:220`).
- `common.boundaries` (`:54`): `docs/transcendentals.md` still reads that a platform function needs
  a stated accuracy, that `pow` is not a primitive and that `sin` is decided (b), a proven IR
  program on `[-π, π]` (`:36`, `:87`–`90` and `:92`–`98`). Bringing the document in line with the
  maintainer's decisions of section 3.3 is a separate change, not made by this experiment; until
  it is made, the placement pull request lists the disagreement as a gap. The placement pull
  request is not opened until a change to `docs/transcendentals.md` that resolves the tension has
  been approved by the maintainer; the README records the tension as assumed-ops did
  (`experiments/assumed-ops/README.md:160`–`165`).

## 8. What would refute

- **H1**: a program without calls that `checkedB` judges differently from `checked`, or whose
  printed text differs from the library's. Found by the proof failing; the weaker statement that
  is proven is reported, with the reason.
- **H2**: no proof of the equality of result sets for a checked n-ary program, or a spelling
  (`x.powf(y)`, `pow(x, y)`) whose AST semantics cannot be stated with the arguments in IR order.
- **H3**: a contract not below `top`, or a run with a result that `top` does not permit.
- **H4**: `checkedB` refusing `stroke`; no proof of its permitted results; `rustc` or naga
  rejecting the output; one row of the grid where the compiled `stroke` and the Python
  composition differ by more than NaN bits. A mismatch is not explained away: if it comes from
  the platform's call returning different values in `pow_native` and inside `stroke` (which Rust's
  documentation allows), that is recorded as such, and H4's tested part is refuted on this
  platform.
- **H5**: a built-in in the table without a complete record for both targets; a Rust value
  observed in CI that differs from the record; a list of section 3.5 with a repeat or another
  size. A different Rust value refutes the record on that platform; the record is not changed to
  pass without recording a deviation.
- **H6**: a `top`-resting claim whose derived status is not `unknown`, a refusal that does not
  happen at `proven` or at `tested`, `claimsHonest` false on the real claims or true on a C7
  mutant, or the positive control refused.
- **A control not detected** (section 5): the corresponding check is too weak, which invalidates
  the tested claim it supports until it is fixed.

## 9. Stopping rule

**Counting convention (the narrow reading).** Counted: the physical lines, comments and blank
lines included, of the `.lean` files written for this experiment under
`experiments/assumed-builtins/`, except `Axioms.lean` and `lakefile.toml`. Each hypothesis counts
only the lines of the modules written for it, which are, fixed now:

| Hypothesis | Modules counted |
|---|---|
| H1 | `AssumedBuiltins.lean`, `AssumedBuiltins/Check.lean`, `AssumedBuiltins/Print.lean` |
| H2 | `AssumedBuiltins.lean`, `AssumedBuiltins/Lower.lean`, `AssumedBuiltins/Controls.lean` |
| H3 | `AssumedBuiltins.lean`, `AssumedBuiltins/Top.lean` |
| H4 | `AssumedBuiltins.lean`, `AssumedBuiltins/Stroke.lean`, `Main.lean` |
| H5 | `AssumedBuiltins.lean`, `AssumedBuiltins/Special.lean`, `Main.lean` |
| H6 | `AssumedBuiltins.lean`, `AssumedBuiltins/Claims.lean`, `Main.lean` |

- A hypothesis does **not** count the modules it imports, whether of this experiment, of
  assumed-ops (in the core or as an experiment) or of any other package.
- The root module `AssumedBuiltins.lean` counts toward every hypothesis by its own lines only; its
  imports are not followed.
- A module serving two or more hypotheses (`Main.lean`) counts in full toward each. For the rule
  below, a definition that `Main.lean` uses is used by the hypothesis of the command that uses it:
  `rust`, `wesl`, `rust-mutant`, `vectors` by H4; `special`, `table` by H5; `manifest`, `check`
  by H6.
- A definition goes in the module of the first hypothesis, in the order H1 to H6, that uses it.
  If that rule is broken, the whole file that holds the definition counts toward every hypothesis
  that uses anything in that file. This overrides the bullet on imports.
- Lines are counted and logged in `README.md` when each module is first written, before the next
  module is started, not after the build.

There is no clause that takes "the larger reading where the counting is ambiguous": the reading
is fixed above. If a case arises that this convention does not cover, it is recorded in
`README.md` as a departure with the count under each reading the case allows, and the hypothesis is
recorded `unknown` if any such count passes its cap.

**Caps.** Guide about 1,100 Lean lines in all (`Check` 120, `Print` 120, `Lower` 200, `Controls`
50, `Top` 60, `Stroke` 150, `Special` 80, `Claims` 200, `Main` 150, root 10). Caps, each including
the root module and, for H4 to H6, `Main.lean`:

| Hypothesis | Cap (Lean lines) |
|---|---|
| H1 | 450 |
| H2 | 450 |
| H3 | 150 |
| H4 | 550 |
| H5 | 400 |
| H6 | 600 |

Package cap 2,200 Lean lines (each file counted once), twice the guide, the same ratio as earlier
pre-registrations (`experiments/f32-maxnum/PREREGISTRATION.md:212`–`216`). Checks in Rust and
Python: at most 250 lines for each of `vectors_cpu.rs`, `special_cpu.rs`, `check_vectors.py`,
`check_special.py` and `gpu/src/main.rs`, and at most 900 lines for all of them together; a
check counts toward the hypothesis whose tested part it serves (H4: `vectors_cpu.rs`,
`check_vectors.py`; H5: the others). Any Lean process that needs more than 4 GiB is a cap too,
the package's `lake build` and the build of its dependencies included, with no exception for a
dependency.

**At a cap.** Work on that hypothesis stops at once; its statement stays as written and is
recorded `unknown`; what is proven or tested of it is reported. At a cap of a Rust or Python
check, the tested part it serves stops and is recorded `unknown`. A hypothesis that depends on one
at a cap (H2 on H1's check; H4 on H1 and H2; H6 on H3's `top` and H4's claims) is stated with the
unknown one as an explicit premise, or recorded `unknown` with it. At the package cap, the
remaining hypotheses are recorded "not done". No cap is raised after the work starts.

## 10. Claims and status (planned)

| Claim | Planned status | Basis |
|---|---|---|
| `conservative_extension` (H1) | proven | Lean theorems |
| `rust_lowering_relative`, `wgsl_lowering_relative` (H2) | proven | Lean theorems, for every contract; the spellings by `decide` theorems, one per call |
| `check_refusals` (C3–C5) | proven | kernel-decided |
| `top_contract` (H3) | proven | Lean theorems |
| `stroke_checked`, `stroke_permits` (H4) | proven | kernel-decided; Lean theorem, for every contract |
| `rust_output_parses`, `wesl_output_validates` (H4) | tested | `rustc -Dwarnings`, naga-cli 30.0.2 |
| `stroke_cpu_composition` (H4) | tested | the grid, one binary, one machine (section 6) |
| `reference_matches_python` (H4) | tested | `check_vectors.py` against the Lean vectors |
| `rust_pow_contract`, `rust_sin_contract`, `wgsl_pow_contract`, `wgsl_sin_contract` | unknown | contract `top`: no accuracy stated |
| `stroke_rust_result_permitted`, `stroke_wgsl_result_permitted` (H6) | unknown, derived | rests on `top` calls; refused at `proven` and `tested` |
| `special_records_complete` (H5) | tested | `check_special.py` on the records |
| `special_lists` (H5) | proven | kernel-decided |
| `rust_pow_special_observed`, `rust_sin_special_observed` (H5) | tested | one binary, the C library of CI, one machine |
| `lavapipe_special_observed` (H5) | unknown | information only, run by hand |
| `claims_refusal` (H6) | proven | kernel-decided on the claims (`Level.satisfiedBy l c.status = false` for both levels); the `unmetRequirements` refusal is a `#guard` (evaluated, not kernel) |
| `rust_f32_is_ieee_binary32`, `target_semantics_faithful` | assumed | as in the library and assumed-ops |
| an accuracy of `pow`, `sin` or `stroke` on either target | not claimed | no contract stronger than `top` |
| a GPU tolerance or composition | not claimed | section 6 |

`scripts/tested-claims.py` checks that each tested claim states what the check observed.

Whether the composition test's claim rests on a `top` call is read here as "no" (section 3.3):
it states that two computations through the same platform call agree, not what the call
returns. It is `tested`: its scope states that on the grid, in one binary, the calls returned in
`pow_native`/`sin_native` the values used inside `stroke`, which Rust does not promise
(each call is independent, section 3.2); it is premise of no claim about a call's value.

## 11. Records

- `records/build.json`: for each package that `check.sh` builds, one run from a state with no
  build output, committed once (wall time, peak resident set size and its method, exit code,
  toolchain, CPU, date, revision).
- `records/special-rust.json`: for each input of section 3.5, the entry of the Rust record (the
  documentation's statement with its section, or "not stated" and the observed bits), with the
  Rust version, the target, the C library's version and the imported symbols.
- `records/special-wgsl.json`: the entry of the WGSL record for each input (the specification's
  statement with its section, "indeterminate value permitted" under § 15.7.2, as paraphrased in
  `docs/transcendentals.md`, among them, or "not
  stated by the specification", without an observation), committed before or with the commit
  that adds the built-in to the table.
- `records/gpu-special.json`: the lavapipe observations (driver and wgpu versions, date),
  information only.
- `check.sh` writes its own measurements to `out/`, which is not tracked, and does not change a
  committed record.
- `README.md`: the line counts of section 9 as each module is written, the outcome against each
  hypothesis and prediction, and every departure.
