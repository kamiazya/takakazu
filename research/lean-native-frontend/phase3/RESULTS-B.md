# Phase 3, approach B: a direct walker from `Lean.Expr` to `Ir.Program` (results)

Results of approach B as pre-registered in `PHASE3.md` (sections 3 and 4.1, 4.2, 4.4, 4.5, 4.6).
`PHASE3.md` is not changed. Nothing here compares B with A (A was not available to this run).
C numbers are cited from `PHASE2.md` only. No approach is adopted.

Markers as in `PHASE1.md`:

- **Fact**: from a cited file and line, or checked by the build of this package (a `theorem`, a
  `#guard_msgs` or a `run_meta`/`run_elab` check fails the build if it no longer holds), or by a
  recorded, re-runnable script or file of this directory (`phase3/faults/run-B.sh`, and
  `phase3/C-addOdd-axiom.lean`, run with `lake env lean`; it is not built by the package).
- **Observed**: seen in a scratch run that this package does not record.
- **Judgement**: the author's reading.

## Pins

| Item | Pin |
| --- | --- |
| Repository | `research/lean-native-frontend` at `201805a`, plus the files below |
| Lean | `leanprover/lean4:v4.36.0`, x86_64 Linux |
| Changed existing file | none (the root module's glob `LeanNativeFrontend.+` builds `B/` without imports; tested, see section 9) |

| File | sha256 (first 12) | Lines (total / code*) | Content |
| --- | --- | --- | --- |
| `LeanNativeFrontend/B/Walk.lean` | `94911128468b` | 269 / 186 | reference operations, carriers, walker, law step, command `b_frontend` |
| `LeanNativeFrontend/B/Models.lean` | `a40307b80617` | 434 / 153 | M1, M2, N1–N4, N6–N8, N10, P1–P6, K6 |
| `LeanNativeFrontend/B/Axioms.lean` | `57dca5b3296b` | 124 / 27 | axioms of 32 theorems pinned; N5 |
| `phase3/faults/B-F1.diff` … `B-F6.diff` | see files | 1 changed line each | the faults of K2 |
| `phase3/faults/run-B.sh`, `B-eval.lean` | `5a07e3cb256a`, `33ff6953e9c4` | 24, 15 | fault runner, fixed-input evaluation |
| `phase3/B-K6.diff` | | | the K6 change (base of B → final B) |
| `phase3/C-addOdd-axiom.lean` | `e8e4af994e8a` | 14 | check of the phase-2 package (section 7, deviation 1); not built by the package |

\* Code lines: not blank, not a comment or docstring, not a pinned message (counted as in
`PHASE2.md`). B has **366** code lines in Lean (186 + 153 + 27), within the budget of about
400 (4.6). The base used for K6 has 289 (149 + 116 + 24). That count includes changes made after
the first base snapshot that are not K6 (see K6). The first snapshot itself had 278
(149 + 105 + 24). After K6, B had 359; the exact pin of section 2 (M2) added 7. The fault
runner and the evaluation block are outside the module code.

No `sorry`, `native_decide` or `bv_decide` occurs in the Lean files of `LeanNativeFrontend/B/` or
`phase3/` (Fact: `grep -rn "sorry\|native_decide\|bv_decide" --include=*.lean` returns nothing).

## 1. What B does (Fact, `B/Walk.lean`)

- `b_frontend M from spec [reassociating]` elaborates `spec` (`:215`–`:217`), takes its head
  constant (`:220`), unfolds it once and beta-reduces with the arguments (`:227`–`:230`).
- It walks the value directly to `Ir.Expr`/`Ir.Stmt` terms (`walk` `:135`–`:166`, `walkBody`
  `:168`–`:188`) and adds `M : Evidentc.Ir.Program` (`:245`–`:247`, `:261`). There is no term
  language in between: the output is the existing `Ir.Program`.
- It adds `M.eval_eq` with the template (`:248`–`:252`)
  `∀ xs, M.eval [toBv xs] = some (toBv (spec xs))`, where `toBv` is the identity on `BitVec 32`
  and `UInt32.toBitVec` on `UInt32` (`:101`–`:102`).
- The proof is `Eq.refl` (`:254`) when nothing else is needed. Two steps are not `rfl`:
  - `reassociating` (`:190`–`:205`) proves `x ∘ (y ∘ z) = (x ∘ y) ∘ z` with
    `Std.Associative.assoc` and the witness that `synthInstance?` finds for the exact operation
    `∘` (`:201`); the proof is `congrArg (fun z => some (toBv z)) law` (`:255`).
  - A conditional `if a < b then t else f` becomes `select .lt a b t f`. The IR evaluates it to
    `selectLt a b t f` (`:56`), which is not definitionally equal to Lean's `ite (a < b)`
    (Fact: `Models.lean` would not build otherwise; the bridge `selectLt_eq` `:58`–`:59` is
    needed). The walker carries `selectLt_eq` up the term by congruence (`congrN` `:111`–`:116`,
    `mkCongr`; `let_congr` for a `let`, `:182`–`:183`).
- An operation is accepted only if it is identical as an `Expr` (L1) to a reference definition
  elaborated by Lean (`Ref.*`, `:39`–`:53`), with the operands put in (`Op.match?`
  `:128`–`:133`). The operands are found by walking the reference body and the term in step
  (`at?` `:121`–`:124`), so one matcher serves binary operations and the conditional.
- An instance argument of the specialization must be written, by position or by name. It is
  refused if elaboration filled it with a metavariable (`:222`–`:226`), read from the elaborated
  term before its metavariables are instantiated (L4).
- Refusals are `b_frontend [<Refusal.Kind>]: …` and name the subject. Declarations are added
  with `Elab.async` off (`:258`–`:264`), so a kernel error reaches the rollback (`:265`–`:267`);
  see section 7, deviation 1.

## 2. Models

**M1 (Fact).** `sub2`, `masked` and `shiftBy` of `Evidentc.Frontend.Negative` give the program
that `model_frontend` and `Model.toProgram` give: `m1_sub2`, `m1_masked`, `m1_shiftBy`
(`Models.lean:38`–`:40`, by `rfl`). `shadow` is refused with the message of
`boundTwiceMessage "x"` (`:53`), as the existing translation refuses `shadowModel`.
`masked_rust` and `masked_wgsl` (`:57`–`:63`) reach Rust and WGSL through the existing
`Ir.Program.toRust?_eval`/`toWgsl?_eval`.

**M2 (Fact).** `@sum4 (BitVec 32) BitVec.instAdd` with `reassociating` (`:77`) gives
`(a + b) + (c + d)` (`sum4Re_program` `:96`). The info message names
`@BitVec.instAssociativeHAdd 32`. The statement is the same template as M1 (`#check` pin `:80`). The
`run_elab` at `:86` compares the elaborated statement with the instance written out
(`@sum4 (BitVec 32) BitVec.instAdd`) as an `Expr` (`==`), not up to definitional equality. It
also checks that the unfolded sum `((a + b) + c) + d`, which is equal by `rfl`, does not pass.
A scratch copy with `⟨BitVec.add⟩` in place of `BitVec.instAdd` fails it (Observed). The
earlier pin, `example … := rfl`, compared only up to defeq (independent review). `rfl` does not prove it (`:109`, pinned `Type mismatch`). The
`run_meta` at `:125` requires `BitVec.instAssociativeHAdd` to be a constant of the value of
`sum4Re.eval_eq` and not of `sum4B.eval_eq`. `sum4_rust`/`sum4_wgsl` (`:114`–`:123`) reach Rust
and WGSL.

**Axioms (Fact, `Axioms.lean:91`).** All 32 listed theorems depend on a subset of `propext`,
`Classical.choice`, `Quot.sound`. The generated `eval_eq` theorems depend on all three (C's
`denote_eq` depended on `[propext, Quot.sound]`, `PHASE2.md` section 2). Judgement: the
difference comes from the definitions of `Ir.Program.eval` and its decidability instances, which
`collectAxioms` traverses; it was not traced further.

## 3. Criteria K1–K10 (B only)

### K1. Trusted computing base, by role (as in H3-4)

| Role | Component (`B/Walk.lean`) | Layer | Trusted for |
| --- | --- | --- | --- |
| Statement template | `:248`–`:252` (`some_`, `lhs`, `type`); `toBv` of the carriers `:101`–`:102` | L3 statement | the statement itself (F5 hits it) |
| Resolution of the source definition | `:215`–`:217` (Lean's elaboration of `spec`), `:220` (head constant) | L1 | which definition the statement names (F6 hits it) |
| Choice of the theorem or law for a node | table `:70`–`:76`, row choice `:150`–`:152`; law witness `:201`; bridge per row `:57`–`:59` | L1 (naming), L3 (value) | only what a refusal or an info message names; the value is checked by the kernel (F1, F3 give kernel or meta errors) |
| Identification of an instance | L1: `:133` (`==` with the reference); L4: `:222`–`:226` (metavariable = not written) | L1, L4 | which instances are accepted and named; never a kernel fact (F2) |
| Other code whose output enters a type | carrier choice `:235` (selects template 1 or 2); the declaration name `:213`; the parameters `xs` from the unfolded value `:231` | L3 statement | which template applies |
| Refusal naming | `:89`, `:163`–`:166`, `:202`, `:226`, `:229`, `:236`, `:241`–`:242` | meta | the subject of a diagnostic |

Code whose output the kernel checks counts zero (`PHASE1.md` 4.4): the walker's IR output, the
proof assembly (`congrN`, `trans?`, `let_congr`, the law step's proof).

Auxiliary line count under `PHASE1.md` 4.4 (Judgement, counted by hand as in `PHASE2.md`
section 5): statement and resolution only, 8 lines (`:101`, `:102`, `:217`, `:220`, `:235`,
`:250`–`:252`); with the refusal-naming lines, 16; with instance identification (`:133`,
`:223`–`:225`), 20; with the matcher (`:121`–`:132`) and the law step's naming (`:193`–`:200`,
`:203`), about 40. Baseline (today's reifier) 4; C 6 / 22 / 28 / 68 (`PHASE2.md` section 5).
Per D1 these counts are auxiliary.

### K2. Effect of a meta-program error (fault injection)

Each fault is one changed line of `B/Walk.lean` (`phase3/faults/B-F<k>.diff`), applied by
`run-B.sh` to a scratch copy, joined with `B/Models.lean` (with all its pins) and
`B-eval.lean`, and run with `lean` (Fact: re-runnable; the module code is unchanged). "Wrong" is
judged at L3 by evaluating the accepted program on two fixed inputs against the source
definition (`B-eval.lean`), and by reading the accepted statement.

| Fault (line) | M1 (`sub2`, `masked`, `shiftBy`) | M2 (`sum4` reassociated) | N3 (`addOdd`) |
| --- | --- | --- | --- |
| F1 operands exchanged in the IR node (`:154`) | kernel error, nothing left | kernel error, nothing left | meta refusal (unchanged: the instance is refused first) |
| F2 instance check removed (`:133`) | unaffected: accepted, correct at L3 | unaffected: accepted, correct at L3 | kernel error, nothing left |
| F3 witness for `*` instead of `∘` (`:201`) | unaffected (no law step) | meta refusal: an exception of Lean's `mkAppOptM` ("Application type mismatch"), not a designed diagnostic; nothing left; the `#guard_msgs` on the command also fails | unaffected (meta refusal) |
| F4 variable `i` mapped to name `i+1` (`:146`) | kernel error, nothing left | kernel error, nothing left | meta refusal (unchanged) |
| F5 template weakened to `True` (`:264`) | caught by a pinned test: the kernel accepts `∀ xs, True`; the program is correct at L3; the `#check` pins fail, and so do the theorems that use `eval_eq` | caught by a pinned test: as M1, and `sum4_witness` fails (the witness is no longer in the proof) | meta refusal (unchanged) |
| F6 resolution redirected (`:217`; `sub2`→`shiftBy`, `sum4`→`sum4Dup`, `addOdd`→`shiftBy`) | `sub2`: caught by a pinned test; the program is **wrong** at L3 (`B-eval`: `false, false`); the statement names `shiftBy`; `m1_sub2` and the `#check` pin fail. `masked`, `shiftBy`: not redirected | caught by a pinned test; the program is **wrong** at L3 (`false, false`); the info message and statement name `sum4Dup` | caught by a pinned test; the program is **wrong** at L3; the refusal pin and `absentAll` fail |

Notes (Fact unless marked):

- "Unaffected" is not one of the five pre-registered classes; it is the case `PHASE3.md`
  section 3 calls "not wrong" (an accepted program correct at L3). See deviation 3.
- Under F2, P5 (`inferInstanceAs`, `AddViaMethod`) is accepted, correct at L3, and caught by its
  pins and by `absentAll`. P4 and P6 give kernel errors.
- No outcome under F1–F6 is *wrong result accepted* when the pinned tests are counted. Without
  the pinned tests, F6 would be *wrong result accepted* on all three inputs, and F5 would
  accept vacuous theorems (Judgement, from the evaluations above).
- **Kernel errors leave nothing**: after each kernel error above, the program and its theorem
  are absent (`B-eval` gives unknown-identifier errors for them). This holds only since the fix
  of deviation 1.

### K3. Kernel checkability, per claim

| Claim | Layer | Checked by the kernel? |
| --- | --- | --- |
| `M.eval [xs] = some (spec xs)` (and via `toBitVec` for `UInt32`) | L3 | yes, every generated `eval_eq` (synchronous `addDecl`) |
| The `rfl` parts of a proof | L2 | yes (kernel defeq) |
| The reassociation uses the law of the exact operation | L3 | the law's application is checked; that the witness is "for the operation of the source" is checked only through the types (a witness for `*` does not typecheck, F3) |
| The node is the standard operation (operation identity) | L1 | no: `Op.match?` in meta code. Under F2, `AddViaMethod` is accepted and the kernel agrees, because it checks values |
| The instance argument was written | L4 | no: the metavariable record, read in meta code; the observation is pinned by `run_elab` (`Models.lean:299`) |
| The IR program realizes the value in Rust and WGSL | L5 | yes for checked programs, through the existing lowering theorems (`masked_rust`, `sum4_rust`); not run for the K6 programs |
| `UInt32 +` is realized by the 32-bit IR addition | L5 | yes, stated in template 2 (`addU32B.eval_eq`) |

### K4. Safety of the statement template

- Fact: two templates, one per carrier: `BitVec 32` and `UInt32`, the second through
  `UInt32.toBitVec`. In the code they are one code path with the carrier's `toBv`
  (`:248`–`:252`). M1 and M2 use only the first.
- Fact: every generated theorem without an axiom is pinned by `#guard_msgs` on `#check`. That is
  12: `sub2B`, `maskedB`, `shiftByB`, `sum4B`, `sum4Re`, `addVarP1`, `addVarP2`, `ltSelB`,
  `condB`, `clampIncB`, `addU32B`, `sum4U`. `sub4Fake` (N5) is not pinned.
- Fact: the pinned `#check`s catch F5 (12 `#guard_msgs` failures in the F5 run).

### K5. Reuse

Used, not duplicated (Fact): from Lean core, `Std.Associative` and `Std.Associative.assoc`,
`BitVec.instAssociativeHAdd`, `instAssociativeUInt32HAdd`, `let_congr`, `BitVec.ult_iff_lt`,
`UInt32.toBitVec` (and `UInt32.add` reducing to `BitVec` addition, so that template 2 is proved
by `rfl`), and `Meta` (`mkCongr`, `mkCongrArg`, `mkEqTrans`, `mkEqSymm`, `mkAppOptM`,
`getFunInfo`, `lambdaTelescope`, `synthInstance?`, `Expr.replaceFVars`). From evidentc,
`Ir.Program` with `eval`, `checked`, `toRust?_eval`, `toWgsl?_eval`, and `boundTwiceMessage`,
`duplicateParamMessage`, `Refusal.Kind`, `Model.toChecked_checked`.

Duplicated (Fact): B copies from C (`Hybrid.lean`) the law step (`reassociate`, 14 lines),
`kindName`, `refuse`, `showRef`, and from C's `Axioms.lean` the `#standard_axioms` command (as
`#b_standard_axioms`). From `Reify.lean` it copies the literal recognizer. Judgement: the copies
keep B independent of C's registry (an `initialize`d extension), so that K1 and K10 measure B
alone. The reference definitions `Ref.*` are not copies of Lean's operations; they are what Lean
elaborates `x + y` to.

Not checked: the reuse results recorded in issue comment 7778792641 were not read in this run.
No new dependency (Fact: `lakefile.toml` and `lake-manifest.json` unchanged).

### K6. Scope of change to add an operation and a type

Measured as the diff from B before K6 to B after K6 (`phase3/B-K6.diff`; the exact M2 pin was
added later and is not part of it). The base is the snapshot taken after the base build, with
the later changes that are not K6 (the F6 target `sum4Dup`, the 4.2 pin, the P1/P2 pins, the
`Elab.async` fix) put in. The independent review built this base (deviation 7).

| File | Existing lines removed or changed | Lines added | Code lines before → after |
| --- | --- | --- | --- |
| `B/Walk.lean` | 36 | 93 | 149 → 186 |
| `B/Models.lean` | 11 | 73 | 116 → 146 |
| `B/Axioms.lean` | 1 | 26 (pins) | 24 → 27 |
| new files | — | 0 | — |
| outside this directory | — | 0 | — |

- Fact: no IR definition and no file outside B changed. The IR's `select` is emitted directly.
- Fact: both additions were edits of B's existing files. The conditional needed proof threading
  in the walker: `walk` and `walkBody` now also return the term the IR evaluates to and an
  optional proof, plus `congrN`, `trans?`, `let_congr` and the bridge lemma. `UInt32` needed
  the `Carrier` structure and replaced the five `isBv32` checks. The table's eleven rows were
  rewritten because the anonymous constructor needs the two new fields.
- Fact: `Negative.cond` (`if x < 5 then x else 0`), refused before K6, is accepted after
  (`condB_program`). The N7 control for a conditional became `if x ≤ 5 …` (deviation 4).
- For comparison only (`PHASE3.md` K6): C would need `Term.lean`, outside this directory, for the
  conditional. That edit was not made or measured here.

### K7. Ambiguity and local instances

- N6 (Fact, `Models.lean:203`): B has no registry. Two rows of the table for `+`, given to
  `walk` as an argument, are refused `[internal]`, naming both rows `(Ref.add, Ir.Expr.add)`
  and `(Ref.add, Ir.Expr.or)`. Judgement: in B an ambiguity can only come from editing the
  table, which is code review, not a registration.
- N10 and P1–P6: see K8 and section 4.

### K8. Refusing bad input, and diagnostics

| # | Control | Result (Fact) | Kind | Subject named |
| --- | --- | --- | --- | --- |
| N1 | `shadow` | refused, `boundTwiceMessage "x"` (`:53`); parameter order fixed by `m1_sub2`; the existing `sub2Swapped_refuted` stays | precondition | the name `x` |
| N2 | `Bool` parameter, `Nat` let, `BitVec 16` | refused (`:139`, `:145`, `:152`) | precondition | `b`, `k`, `b16` |
| N3 | `SubAsAdd` through `+` | refused before the kernel (`:169`) | capability | the operation printed with `SubAsAdd`, and `Ref.add` |
| N4 | reassociating `-` on `BitVec 32`, `+` on `Float` | refused (`:184`, `:189`) | evidence | the operation and its instance |
| N5 | `fakeSubAssoc` (axiom, local instance) | accepted; `#b_standard_axioms` fails naming `fakeSubAssoc` (`Axioms.lean:111`). `fakeFloatAssoc`: the law step passes, the carrier is refused (`:121`) | — (axiom check) / precondition | `fakeSubAssoc`; `fsum4` |
| N6 | two rows for `+` | refused (`:203`) | internal | both rows |
| N7 | `condLe` (`≤`), `callsRotl`, `innerLet`, `pointFree`, `secret` (opaque), `callsSecret`, `x <<< 3` | refused (`:228`–`:274`) | capability (`pointFree`: precondition) | the term or the definition; for `≤` and `<<< 3`, also the reference it differs from |
| N8 | `shiftBy`; the mask | accepted as written; the IR check refuses it (`shiftByB_unchecked`, `shiftByB_refused` `:278`–`:280`); `m1_masked` shows no mask was inserted | — (IR check's message) | — |
| N9 | stale registry entry | not applicable: B has no registry; the reference definitions are read at each use, and a constant cannot be redefined | — | — |
| N10 | `local instance`, section variable | see P3, P4, P6; `@sum4 (BitVec 32) _` refused (`:328`) | precondition / capability | the instance argument or the operation |

No declaration is left (Fact): `absentAll` (`Models.lean:430`) checks all 21 refused controls,
and `Axioms.lean` checks `fsum4Fake`. Refusals without a `Refusal.Kind`: N8 (the IR check's
message, as in C) and N5 (the axiom check). N1, which had no kind in C, carries `[precondition]`.

### K9. Boundary with the stable IR

Fact: the output is the existing `Evidentc.Ir.Program`. No IR definition is edited
(`git diff` is empty; only new files). M1 gives identical programs (`rfl`, K8 N1).

### K10. Maintenance, dependencies, compile cost

- Build (Observed, one run each; not reproduced, see section 8; after the evidentc modules were built): `lake build` of the
  package with the B modules removed from the build directory took 14.6 s; the largest child
  peak RSS was 1750 MiB (`resource.getrusage(RUSAGE_CHILDREN)`). Per module, by `lake`:
  `B.Walk` 1.2 s, `B.Models` 12–14 s, `B.Axioms` 0.4–0.6 s. Run alone with `lake env lean`:
  `Walk` 802 MiB, `Models` 1752 MiB, `Axioms` 776 MiB. Judgement: most of `Models` is the
  `decide`s on `Ir.Program.checked` (`sum4Re_checked`, `shiftByB_unchecked`), as in C.
- The first build of the package from an empty build directory, before B existed (evidentc's
  modules and C), took 61 s (Observed).
- Fault runs: about 14 s per fault.
- Dependencies: Lean core and evidentc only, as in C.
- Lean internals relied on (Fact unless marked): none of the APIs used is marked experimental in
  its source (`grep -i "experimental\|unstable"` on `AddDecl.lean`, `Meta/AppBuilder.lean`,
  `Meta/FunInfo.lean`, `Elab/SyntheticMVars.lean`, `CoreM.lean`, `Meta/Basic.lean` finds
  nothing). Two behaviours are not API contracts:
  - The elaborator leaves a metavariable for an instance argument that was not written. This is
    pinned (`Models.lean:299`); Judgement: it could change with the toolchain.
  - `Elab.async`: "defaults to `false` but … is overridden to `true` in the Lean language server
    and cmdline" (`Lean/CoreM.lean:35`–`:45`; `Lean/Elab/Frontend.lean:292`). Under it,
    `addDecl` checks a theorem in a background task (`Lean/AddDecl.lean`). B depends on turning
    it off locally.

## 4. P1–P6 (PHASE3.md 4.2), run on B

| # | Input | Expected | Result (Fact, `Models.lean`) |
| --- | --- | --- | --- |
| P1 | `@addVar BitVec.instAdd` | accepted | accepted (`:308`); program `p1_program` |
| P2 | `addVar (inst := BitVec.instAdd)` | accepted, same program | accepted (`:309`); `p2_same : addVarP2 = addVarP1 := rfl` |
| P3 | `addVar` | refused, naming the instance argument | refused `[precondition]`: "the instance argument 0 of …addVar, BitVec.instAdd, is not written" (`:324`) |
| P4 | `addVar (inst := SubAsAdd)` | refused, naming `SubAsAdd` | refused `[capability]` by the walker; the operation is printed with `SubAsAdd` (`:337`) |
| P5 | `inferInstanceAs (Add (BitVec 32))`; `AddViaMethod` by name | refused, naming the term | refused `[capability]`, printing `@Add.mk (BitVec 32) (@BitVec.add 32)` (`:349`) and `AddViaMethod` (`:358`). B has no way to register a theorem for them |
| P6 | `local instance` used by `+` | refused, naming it | refused `[capability]`, naming `localSub` (`:367`) |

The pre-condition of 4.2 is pinned (`run_elab`, `Models.lean:299`). The three spellings of P1,
P2 and P3 elaborate to one term after instantiation. Before instantiation only P3 has a
metavariable as the argument. B's rule reads this record, not the syntax: positional and named
arguments are treated alike (D3).

## 5. Hypotheses, as they bear on B

- **H3-1: holds for B.** Fact: under F1–F4, no *wrong result accepted* on M1, M2 or N3 (K2
  table). F1 and F4 give kernel errors. F2 gives a kernel error on N3 and leaves M1 and M2
  correct. F3 gives a meta exception. F5 and F6 hit trusted components as expected. The kernel
  accepted them, and only the pinned tests caught them; F6 produced programs that are wrong at
  L3.
- **H3-2: not applicable to B.** It compares C and A. B's K6 numbers are above for reference.
- **H3-3: refuted for B.** The pre-registered condition is "B proves M2 with one template and the
  law witness in the dependency closure". Fact: `sum4Re.eval_eq` has the same template as M1
  (pin `Models.lean:80`, exact `Expr` comparison `:86`); it is kernel-checked with standard axioms
  (`Axioms.lean:91`); `BitVec.instAssociativeHAdd` is a constant of its proof and not of
  `sum4B.eval_eq` (`run_meta` `:125`). The template is not changed for M2. The extra step is
  one `congrArg` around the law (`Walk.lean:255`). The second template (`UInt32`) belongs to K6,
  not to M2.
- **H3-4: not refuted by B.** Fact: B meets AC1–AC5 of `PHASE1.md` 4.3, as far as they apply
  to B:
  - AC1: no existing module is edited.
  - AC2: kernel-checked, standard axioms, inventory in `B/Axioms.lean`.
  - AC3: each carrier's template is pinned. AC3 asks for one fixed template; B has one per
    carrier (deviation 8). M1 and M2 use only the first.
  - AC4: Kinds and subjects named, with the exceptions of N8 and N5 as for C; no declaration
    left for any refused control.
  - AC5: Rust and WGSL for M1 and M2.

  Judgement, by role: C's K1 has components in the roles statement template, resolution,
  choice of theorem (registry and `shapeOf`), and instance identification (`Shape.match?`). B
  has a component in each of these roles (K1 table). So C has no component in a role where B
  has none, and the refutation condition is not met. B has one role that C (BitVec only) does
  not exercise: the carrier choice that selects the template.
- **H3-5: concerns C′; B's arm of the controls satisfies the analogous condition.** Fact: the
  record of elaboration (the metavariable of an unwritten instance argument) is reachable from
  B's command elaborator. B accepts P1 and P2 and refuses P3–P6 with no rule on surface syntax.
  H3-5 itself is not decided here.

## 6. Checks before implementing (4.5)

- Matching an elaborated term against a pattern: Qq's `~q` (reducible defeq, `PHASE1.md`
  section 2) is not a dependency and was not added. B uses a reference definition elaborated
  by Lean and `Expr` identity (`Op.match?`), so the standard operation comes from Lean's own
  elaboration rather than a hand-written pattern.
- Provenance of an instance argument: the info tree and `synthInstance?` were considered. B
  reads the metavariable left in the elaborated term (`Term.elabTerm` before
  `instantiateMVars`). This needs no info-tree traversal. Observed in a scratch probe first;
  now pinned (`Models.lean:299`).
- Congruence and `let`: core `mkCongr`, `mkCongrArg` and `let_congr` (`Init/SimpLemmas.lean:133`)
  were used; nothing was re-proved.
- The comparison lemma: core `BitVec.ult_iff_lt` (`Init/Data/BitVec/Lemmas.lean:853`); the
  `UInt32` addition lemma `UInt32.toBitVec_add` is `rfl` in core
  (`Init/Data/UInt/Lemmas.lean:207`), so template 2 needs no lemma.
- `Int`/`BitVec` correspondence lemmas: not needed by B (M3 is not part of B).

## 7. Deviations from the pre-registration

1. **Rollback after a kernel error (fixed in B).**
   - Observed: in the first fault run of B (F1, scratch, not recorded), the kernel error left
     the program and the rejected theorem in the file's environment. `#print axioms` listed the
     theorem as its own axiom, and an `example : False` built from it elaborated without an
     error later in the same file.
   - Fact, cause (`Lean/AddDecl.lean`): under `Elab.async` (on by default for `lean` and
     `lake build`, `Lean/CoreM.lean:35`–`:45`), a theorem is added at once and checked in a
     background task. `addDecl` does not throw, so a `catch … setEnv` rollback never runs. On a
     kernel error the theorem is kept as an axiom of its stated type.
   - Fact, from the independent review (repro in the review's scratch directory `revB/async/`:
     `Probe.lean`, `G.lean`, `pkg/`; this run re-ran `G.lean`, exit 0):
     - When that kernel error is pinned by `#guard_msgs`, `lean` exits 0.
     - `lake build` then succeeds, and the `.olean` exports the rejected theorem as an axiom
       (`axiom badAsync : 1 = 2`).
     - A downstream module proves `False` from it with exit 0. Only `#print axioms` shows the
       axiom.
     - With `Elab.async false` around `addDecl`, the rollback runs and nothing is left.
   - **Why B is not exposed (Fact).**
     - B adds its declarations with `Elab.async` off (`Walk.lean:258`–`:264`), so a kernel error
       is thrown, rolled back and fails the command. The recorded fault runs show that nothing
       is left.
     - No pinned message in B expects a kernel error.
     - Every generated theorem B lists passes `#b_standard_axioms`, which would name a theorem
       that is its own axiom.
   - **C, Observed by the independent review.** Fault `ts.reverse` at `Hybrid.lean:166`, in a
     copy (`revB/cpkg`), with async at its default:
     - The rollback did not run, and `bad : False` was accepted in the same file.
     - That file exits 1, but it exits 0 when the error is wrapped in `#guard_msgs (drop error)`.
     - With `Elab.async false`, the rollback works.
     - No kernel failure was found in unmodified C's `hybrid_frontend`.
   - **The phase-2 package itself (Fact, `phase3/C-addOdd-axiom.lean`, run with
     `lake env lean` after `lake build`, exit 0).** C's `Models.lean` pins the kernel error of
     `model_frontend addOddModel from addOdd` with `#guard_msgs`, with async at its default.
     The built package exports `LeanNativeFrontend.Models.addOddModel.denote_eq` as an
     **axiom** (`isAxiom` true). The theorem `bad : False := absurd (addOddModel.denote_eq 5 3)
     (by decide)` is accepted. `#print axioms bad` gives
     `[propext, Quot.sound, addOddModel.denote_eq]`. Phase 2's `Axioms.lean` does not list
     `addOddModel.denote_eq`, so its axiom check does not see it. This is today's
     `model_frontend`, which `Models.lean` runs as a recorded comparison. It is not a failure
     of `hybrid_frontend`. `PHASE3.md` 4.4 lists the rollback of `hybrid_frontend` as not run.
2. **F6 needs a target per input.** "Another definition of the same type" must be named per
   input. The faulty line maps `sub2` and `addOdd` to `Negative.shiftBy`, and `sum4` to
   `sum4Dup`, a definition added to `Models.lean` (`:70`) for this fault only. `masked` and
   `shiftBy` are not redirected.
3. **A sixth outcome.** Some inputs are unaffected by a fault: they are accepted and correct at
   L3, which section 3 calls "not wrong". They are recorded as "unaffected". The F3 outcome on M2
   is an undesigned exception of Lean's `mkAppOptM`, and is classed as a meta refusal.
4. **N7's conditional.** After K6, `Negative.cond` (`<`) is in B's fragment, so the N7 control
   for a conditional is `condLe` (`≤`). `cond` is accepted, and its program is checked by
   `condB_program`.
5. **N9** does not apply to B (no registry).
6. **N5 as pre-registered** (a `Float` axiom reaching the axiom check) stays open for B as for C:
   `fakeFloatAssoc` passes the law step and the carrier is refused.
7. **K6 base.** The K6 diff is taken against a snapshot of B with the later non-K6 changes put
   in. The independent review built that reconstructed base (exit 0). It reproduced code lines
   149/116/24 → 186/146/27 and diff counts 36/93, 11/73, 1/26 (Observed, in the reviewer's scratch run).
8. **One template per carrier.** `PHASE1.md` AC3 asks for "one fixed template". B has two:
   `BitVec 32` and `UInt32` (through `UInt32.toBitVec`), one code path parameterized by the
   carrier's `toBv` (`Walk.lean:248`–`:252`). `PHASE3.md` K4 anticipates the second for K6. M1
   and M2 use only the first.

## 8. Not established

- Comparison with A, and any verdict that needs A (H3-2; H3-4 for A).
- Faults beyond F1–F6, and inputs beyond M1, M2 and N3. Two fixed inputs per program decide
  "wrong" only where the evaluation differs. Agreement on two inputs is not a proof, and the
  kernel theorem was the evidence for accepted programs.
- Rust/WGSL for the K6 programs (`ltSelB`, `condB`, `clampIncB`, `addU32B`). Only `clampIncB`
  is evaluated on fixed inputs (`clampIncB_values`).
- A conditional with comparisons other than unsigned `<`, `UInt32` literals and operations
  other than `+`, and shifts by a constant `Nat` (refused, as in C).
- Proof size and kernel time of the congruence proofs against `rfl`; behaviour on large models.
- Stability of the metavariable record and of `Elab.async` across toolchains; only `v4.36.0`.
- That every generated theorem is listed: the list in `Axioms.lean` is written by hand.
- The reuse comparison with issue comment 7778792641.
- An independent review accepted B on condition of the fixes recorded here (layout, the exact
  M2 pin, deviations 1, 7 and 8, the runner's default list). Those fixes were re-reviewed and accepted, apart from wording, which was then fixed.
- Build times: the independent review measured `B.Walk` at 7.2 s in one run, against 1.1–1.2 s
  here, so the times of K10 are not reproduced.

## 9. Commands run

From `research/lean-native-frontend`, with `PATH=$HOME/.elan/bin:$PATH`:

- `lake build`: succeeds, 68 jobs.
- `phase3/faults/run-B.sh <scratch dir>`, which runs 0–6 by default (the first version's default
  list expanded to one word, a bug found by the review). The baseline (0) has exactly the two
  expected errors, `addOddB` unknown in `B-eval.lean` (N3 is refused). The outcomes are in K2.
- `lake env lean LeanNativeFrontend/B/<module>.lean`, for the per-module time and RSS.
- `grep -rn "sorry\|native_decide\|bv_decide" --include=*.lean LeanNativeFrontend/B phase3`: no match.
- `git checkout -- LeanNativeFrontend.lean`, then a `lake build` with B's build outputs removed.
  `B.Walk`, `B.Models` and `B.Axioms` are built by the glob, so the three imports were removed.
- `lake env lean phase3/C-addOdd-axiom.lean`: exit 0, output as in deviation 1.
