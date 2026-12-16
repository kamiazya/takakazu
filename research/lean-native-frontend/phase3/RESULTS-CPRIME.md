# Phase 3, C′: named and positional instance arguments (results)

Results of C′ as pre-registered in `PHASE3.md` (sections 2, 4.1, 4.2, 4.5 and 4.6). `PHASE3.md`,
C (`Hybrid.lean`, `Entries.lean`, `Models.lean`) and every other existing file are not changed.
No approach is adopted. This version includes the fixes from two rounds of independent review
(section 7). After the second round, the work stops here.

Markers as in `PHASE1.md`:

- **Fact**: from a cited file and line, or checked by the build of this package (a `theorem`, a
  `#guard_msgs` or a `run_meta`/`run_elab` check fails the build if it no longer holds), or by a
  recorded, re-runnable file of this directory (`phase3/CPrime-bypass.lean` with
  `phase3/CPrime-gate.diff` and `phase3/CPrime-gate2.diff`, run with `lake env lean`; not built
  by the package).
- **Observed**: seen in a scratch run that this package does not record.
- **Judgement**: the author's reading.

## Pins

| Item | Pin |
| --- | --- |
| Repository | `research/lean-native-frontend` at `32a91bc`, plus the files below |
| Lean | `leanprover/lean4:v4.36.0`, x86_64 Linux |
| Changed existing file | none (`git status` lists only the new files below) |
| Root module | `LeanNativeFrontend.lean` does **not** import the new modules, as for A and B. The glob `LeanNativeFrontend.+` of `lakefile.toml` builds them |

| File | sha256 (first 12) | Lines (total / code*) | Content |
| --- | --- | --- | --- |
| `LeanNativeFrontend/CPrime.lean` | `51d2ffa15fec` | 125 / 79 | the form gate `checkForm`, the L4 rule `checkWritten`, the command `cprime_frontend` |
| `LeanNativeFrontend/CPrimeModels.lean` | `3e144e55a1fc` | 307 / 119 | P1–P6, the review probes, macros, default instances, the review findings, M2, rollback, absence and axiom checks |
| `phase3/CPrime-bypass.lean` | `49a59f3d5d31` | 39 / 31 | the bypass probe (section 3a); not built |
| `phase3/CPrime-gate.diff` | `fe844f6d5ab6` | 72 | first fix: version 1 of `CPrime.lean` (`fca6c24af1bd`) → version 2 (`d97e90341b36`) |
| `phase3/CPrime-gate2.diff` | `94d0ca7d494a` | 57 | second fix: version 2 → this version 3 |

\* Code lines: not blank, not a `--` comment, not inside `/- … -/` (so pinned messages are not
counted), by a scratch script. The package modules have **198** code lines, against the budget of
about 150 (4.6), an overrun of 48. Version 1 had 151 and version 2 had 183. The review fixes added
47: 15 in `CPrime.lean` and 32 in the tests. About 38 lines of `CPrime.lean` are C's command body
(`Hybrid.lean:236`–`:262`), copied unchanged, because C's command cannot be called without its
syntax rule and C is not edited.

No `sorry`, `native_decide` or `bv_decide` occurs in these files (Fact: `grep` returns nothing).

## 1. What C′ does (Fact, `CPrime.lean`)

- `cprime_frontend M from spec [reassociating]` is C's `hybrid_frontend` with three changes. The
  walker, the registry (`@[hybrid_realizes]`, `Entries.lean`), the law step and the statement
  template are C's, imported from `Hybrid.lean` and called unchanged (`:104`, `:94`, `:112`).
- **The form gate** (`checkForm` `:45`–`:53`, called at `:83`).
  - It reads the specification **after macro expansion** (`expandMacros`, `:46`).
  - The specification must be `f` or `@f`, possibly applied to positional or named arguments.
    The identifier must resolve to the head constant `f` of the elaborated term, and no macro may
    apply to it (`expandMacro?`, `:50`). `expandMacros` does not expand identifiers.
  - Any other form is refused `[precondition]` as "cannot be identified", naming `f`: `haveI`,
    `letI`, `by`, `show`, an ascription, `fun`, `..`, or a macro on `f`.
  - The gate decides only which forms are read. It does not decide whether an argument was
    written. Arguments themselves are not restricted.
- **The instance rule (L4)** (`checkWritten` `:57`–`:70`, called at `:85`, before the closedness
  check). It reads the term that `Term.elabTerm` returns before its metavariables are instantiated
  (`:78`). Every argument whose parameter type is a class is checked:
  - A class-typed parameter with a default value (`optParam`, `autoParam`) is refused, because
    the default is inserted as a term, not as a metavariable (`:66`–`:68`).
  - An argument that is a metavariable at its own position in that term was filled by elaboration,
    so it is refused as "not written", naming its position, the function and its value after
    instantiation (`:69`–`:70`).
  - The rule is B's (`B/Walk.lean:222`–`:226`), extended from instance-implicit binders to every
    class-typed binder. It is meta code and never a kernel fact.
- If the elaborated term does not keep the head constant and the argument count, the provenance
  cannot be read, and C′ refuses (`:59`–`:61`). With the gate in place, no recorded input reaches
  this refusal. Without the gate, `(by exact addVar : …)` reaches it (Observed, mutation M-g in
  section 5).
- Whether a written instance is the standard one is decided afterwards by C's walker (L1,
  `Shape.match?` against the registry), as in C.
- **Declarations are added with `Elab.async` off, inside `tryCatchRuntimeEx`** (`:117`–`:123`).
  If `addAndCompile` or `addDecl` throws, the environment is restored with `setEnv` and the error
  is re-thrown.
- Refusals of C′ itself are `cprime_frontend [<Refusal.Kind>]: …` (`:40`–`:41`). Refusals of C's
  walker keep C's prefix `hybrid_frontend` (deviation 1).

## 2. Checks before implementing (`PHASE3.md` 4.5)

| Mechanism | Checked | Used? Why |
| --- | --- | --- |
| Qq `~q` | Judgement from `PHASE1.md` section 2: it matches at reducible transparency | No. Qq is not a dependency (`lakefile.toml`), and none is added. It matches the term, and the term is the same for P1, P2 and P3 (pinned `run_elab` `CPrimeModels.lean:38`), so no term matcher can recover provenance |
| `Meta.synthInstance?` | its role in C's law step (`Hybrid.lean:204`) | No. It answers which instance would be synthesized, not whether one was written |
| The info tree | A reads it (`A/Reify.lean`). It is reachable from the command elaborator (Fact in `RESULTS-A.md`) | No. A's rule counts a recorded term anywhere in the command, and it accepts t1, t2 and t7 (Fact in `RESULTS-A.md` section 3, `A/Models.lean:330`–`:366`). A rule tying the info tree to each argument's syntax was not built |
| B's rule: a metavariable at the argument's position (`B/Walk.lean:216`–`:226`) | Fact here: it refuses t1, t2, t3, t6 and t7 | Yes, extended. It ties provenance to the position. It is bypassed on its own (section 3a), hence the gate and the class-typed rule |
| C's rule: positional syntax of `@f` (`Hybrid.lean:227`–`:235`) | phase 2 | No. It refuses P2, against D3 |
| A per-argument record kept by core after synthesis (for example the pending synthetic metavariables) | not checked | — |

`PHASE3.md` 4.2 allows "the info tree (or another record of elaboration)". The metavariable
context is such a record (Judgement).

## 3. P1–P6 (`PHASE3.md` 4.2)

| # | Input | Expected | C′ (Fact, `CPrimeModels.lean`) |
| --- | --- | --- | --- |
| — | the three spellings elaborate to the same term | to be pinned | `run_elab` (`:38`): the instantiated terms are equal as `Expr`; only `addVar` leaves a metavariable at argument 0 before instantiation |
| P1 | `@addVar BitVec.instAdd` | accepted | accepted (`:49`); `p1_program` (`:52`), statement pinned (`:56`) |
| P2 | `addVar (inst := BitVec.instAdd)` | accepted, same program as P1 | accepted (`:50`); `p2_same : addVarP2 = addVarP1 := rfl` (`:51`), statement pinned (`:60`) |
| P3 | `addVar` | refused, naming the instance argument | refused `[precondition]`: "the instance argument 0 of …addVar, BitVec.instAdd, is not written" (`:65`) |
| P4 | `addVar (inst := SubAsAdd)` | refused, naming `SubAsAdd` | refused `[capability]` by C's walker: "no realization is registered for" the operation printed with `SubAsAdd` (`:73`) |
| P5 | `inferInstanceAs (Add (BitVec 32))`; `AddViaMethod` by name | refused, naming the term | refused `[capability]`, printing `@Add.mk … (@BitVec.add …)` (`:84`) and `AddViaMethod` (`:92`) |
| P6 | `local instance` used by `+` | refused, naming it | refused `[capability]`, naming `localSub` (`:100`) |

P3 is refused by the L4 rule. P4–P6 pass the gate and the L4 rule, because the instance was written
or `addLocal` has no instance argument. The walker refuses them at L1, since no theorem is
registered for those instances (Fact). Acceptance of P5 after a theorem is registered for it was
not run on C′ (section 8).

## 3a. Finding: three rules, each bypassed (Fact, on the earlier versions)

History of the provenance rules in this phase. Each bypass was found by an independent review,
not by the implementer. Completeness is **not established** for the current rule either.

1. **The info tree (A).** A recorded term anywhere in the command counts as written, which
   accepts t1, t2 and t7 (Fact in `RESULTS-A.md` section 3).
2. **The metavariable at the argument's position (B, and C′ version 1).** The bypasses are
   `haveI`/`letI` and class-typed defaults (below).
3. **A syntax gate read before macro expansion (C′ version 2).** A `macro_rules` on the head
   identifier, or on its application, hides a `haveI` (below).
4. **C′ version 3** (this version): the gate reads the expanded syntax and refuses a macro on the
   head identifier. No bypass of it is known. `elab_rules` on the head name is untested and may
   be the same kind of hole.

Details:

- Version 1 of `CPrime.lean` (`fca6c24af1bd`; both diffs reversed) had no gate and checked only
  instance-implicit binders.
- `phase3/CPrime-bypass.lean` was run with `lake env lean` against it. It **accepted** six inputs,
  each with an instance argument for which nothing is written, plus g8 and g9 (below). The probe's
  last line was `left: [g8, g9, hv, lv, h0, l0, o1, au1]`:
  - `haveI _x : Nat := 0; addVar`, `letI _x : Nat := 0; addVar`, `haveI := (); addVar` and
    `letI := (); addVar`;
  - `addOpt` and `addAuto`, explicit `Add (BitVec 32)` binders with an `optParam` or `autoParam`
    default.
- Version 2 (`d97e90341b36`; `CPrime-gate2.diff` reversed) gives `left: [g8, g9]`:
  - g8: `macro_rules | `(addVar2) => `(haveI := (); @addVar2 _)`, then `addVar2`;
  - g9: `macro_rules | `(addVar3 $args*) => `(haveI := (); @addVar3 _ $args*)`, then
    `addVar3 (a := 1)`.

  The gate read the syntax before expansion, so both looked like plain `f` and `f (a := 1)`.
- Version 3 gives `left: []`. g8 and g9 are pinned as refused (`CPrimeModels.lean:225`, `:229`).
- Cause for `haveI`/`letI` (Fact, `run_elab` `CPrimeModels.lean:161`): these forms instantiate
  metavariables before they return. The record is `@addVar (@BitVec.instAdd 32)`, with no
  metavariable at argument 0.
- Cause for the defaults (Judgement, from reading the probe's results): the elaborator inserts
  the default value as a term, not as a metavariable, and the first version did not look at
  explicit binders.
- So "not written ⇔ a metavariable at that position" is false in general. On the forms that
  version 3's gate admits, no counterexample is known. That is not a soundness claim: version 2's
  gate was also believed adequate until review.
- **B (Observed, scratch run against `B/Walk.lean` as committed at `96fa10b`, unchanged since;
  not recorded by the package).** `b_frontend` **accepts** all five of
  `haveI _x : Nat := 0; addVar`, `letI _x : Nat := 0; addVar`, `haveI := (); addVar`,
  `letI := (); addVar` and `addOpt`. `#print axioms` on the accepted theorems gives only the
  standard axioms: the values are correct at L3, but the L4 claim is wrong. B refuses `addVar` as
  before. `RESULTS-B.md` is not changed.

## 4. Review probes and further cases

Unless stated, each input has an instance argument for which nothing is written.

| # | Input | C′ (Fact, `CPrimeModels.lean`) | A (`RESULTS-A.md`) |
| --- | --- | --- | --- |
| t1 | `@addMix (BitVec.instAdd : Add (BitVec 32)) _` | refused `[precondition]`, argument **1** not written (`:114`) | accepted |
| t2 | `h (BitVec.instAdd, 0)` | refused `[precondition]`, argument **1** of `h` not written (`:118`) | accepted |
| t3 | `addVar (inst := _)` | refused `[precondition]`, argument **0** not written; value printed as `?m.1` (`:122`) | refused as "not closed" |
| t6 | `@addMix _ BitVec.instAdd` | refused `[precondition]`, argument **0** not written (`:126`) | names argument 1 |
| t7 | `(addVar : (let _x := (BitVec.instAdd : …); …))` | refused by the **gate** (an ascription) (`:131`). Version 1 refused it by the L4 rule, argument 0 | accepted |
| — | `@addMix BitVec.instAdd BitVec.instAdd` (both written) | accepted (`:134`) | — |
| mac1 | `addVar (inst := stdAdd)`, `@addVar stdAdd`; `stdAdd` a macro for `BitVec.instAdd` | accepted, same program as P1 (`macro_same` `:142`) | not tested |
| mac2 | `addVar (inst := autoAdd)`; `autoAdd` a macro for `inferInstance` | passes L4 (the argument is `@inferInstance _ ?m`, not a metavariable); refused `[capability]` by the walker, printing `@inferInstance … BitVec.instAdd` (`:155`) | not tested |
| hv, h0, lv, l0 | `haveI`/`letI` around `addVar` | refused by the gate (`:168`, `:172`, `:176`, `:180`) | — |
| byAsc | `(by exact addVar : …)` | refused by the gate (`:184`) | — |
| opt, auto | `addOpt`, `addAuto` | refused `[precondition]`: argument 0 "has a default value" (`:193`, `:197`) | — |
| g8, g9 | `macro_rules` on the head hiding `haveI` (section 3a) | refused by the gate (`:225`, `:229`) | — |
| paren | `(addVar)` | passes the gate after expansion; refused by L4, argument 0 not written (`:234`). Version 2's gate refused it as a form (Observed in review) | — |
| gatedW | `gatedW`, a macro for `addVar (inst := BitVec.instAdd)` | accepted after expansion; same program as P1 (`gatedW_same` `:237`). Version 2's gate refused it (over-refusal, Observed in review) | — |
| def0 | `addG` (`{α} [Add α]`), no default instance | refused by Lean's elaborator: "typeclass instance problem is stuck" (`:273`) | — |
| def1 | `addG`, `@addG _ _`, with `@[default_instance] instance std32` | the default instance fills `α` and the instance (`run_elab` `:278`); refused `[precondition]`, argument 1 (`std32`) not written (`:288`, `:292`) | not tested |

**Over-refusal** (Fact: written instances that C′ refuses):

| # | Input | Refused by |
| --- | --- | --- |
| optW | `addOpt BitVec.instAdd` | the class-typed rule: the parameter has a default value (`:202`) |
| tacN | `addVar (inst := by exact BitVec.instAdd)` | the L4 rule: a tactic block is elaborated later, so the record holds a metavariable (`:207`) |
| tacP | `@addVar (by exact BitVec.instAdd)` | the same (`:211`) |

The gate admits tacN and tacP, because `by` is inside an argument, not the specification's form.
Version 2's gate also refused two written forms, `(addVar)` and the macro `gatedW` (Observed in
review). In version 3, expansion admits both: `(addVar)` is then refused by L4, correctly, and
`gatedW` is accepted (table above).

Notes:

- Fact: L4 judges only the term **at** the argument's position. A written term that contains a
  synthesized instance (mac2) counts as written. Its value is then caught by L1 only because
  `inferInstance` stays in the term and no theorem is registered for it.
- Fact: a macro that expands to the standard instance (mac1) counts as written. Judgement: this
  is consistent with D3. It also means that C′ does not tell a user-written instance from one a
  macro inserted.
- Observed: `attribute [default_instance] BitVec.instAdd` leaves the width open
  (`@BitVec.instAdd ?n`), so def1 uses a new instance `std32` (deviation 3).
- Observed (scratch runs, not recorded): wrappers **inside an argument** were tried:
  - `@addVar (haveI _x : Nat := 0; _)` and `addVar (inst := haveI _x : Nat := 0; _)` are refused
    as "not closed".
  - `addVar (inst := letI _x : Nat := 0; inferInstance)` is refused at L1.
  - `@addVar (haveI := (); BitVec.instAdd)` is accepted. The instance is written there.

  An argument wrapper that hides a synthesized instance was not found, and none is ruled out.

## 5. Rollback, "no declaration is left", and the tests' sensitivity

- Fact (`:254`–`:261`): `clash.denote_eq` is declared first. In `cprime_frontend clash …` the
  model is added, and `addDecl` of the theorem then fails with `(kernel) constant has already been
  declared`. The `run_meta` at `:259` checks that the model `clash` is absent. The pin runs with
  `set_option Elab.async false`, so no kernel error is pinned while async is on.
- Judgement: rollback after a kernel **type** error is not tested. No control reaches one, and
  mutation M-c below is not caught. That `Elab.async` off makes such an error synchronous follows
  from reading `Lean/AddDecl.lean` and from B's recorded fault runs (`RESULTS-B.md`
  deviation 1). It is not shown for C′.
- Fact: `absentAll` (`:296`) checks that neither `M` nor `M.denote_eq` is left for each of the 27
  other refused controls. These are P3, P4, P5 (both), P6, t1, t2, t3, t6, t7, mac2, def0,
  def1 (both), hv, h0, lv, l0, byAsc, opt, auto, optW, tacN, tacP, g8, g9 and paren.
- Fact (`:300`): the seven accepted theorems depend only on a subset of `propext`,
  `Classical.choice` and `Quot.sound`: `addVarP1`, `addVarP2`, `addMixBoth`, `macroStd`,
  `macroStdPos`, `gatedWP` and `sum4Re`.
- Fact: M2 runs through C′ with C's law step (`:246`). The witness
  `@BitVec.instAssociativeHAdd 32` is named, and the statement is pinned (`:250`).

Mutations of `CPrime.lean` (Observed: scratch runs on version 2; each was restored from a copy,
`cmp` was checked, and the package was rebuilt; not repeated on version 3):

| Mutation | Effect on `CPrimeModels.lean` |
| --- | --- |
| M-g: `checkForm` not called | `hv` accepted (`absentAll` fails). The pins of t7 (now refused by L4), hv, h0, lv, l0 and byAsc fail. byAsc reaches the alignment refusal |
| M-a: `checkWritten` not called | P3 accepted. The pins of P3, t1, t2, t3, t6, opt, auto, optW, tacN, tacP and def1 fail |
| M-b (first version): no `setEnv` in the handler | the `clash` check fails |
| M-c (first version): `Elab.async` set to `true` | **no test fails** |

## 6. H3-5

Pre-registered: "The provenance that elaboration records lets C′ accept P1 and P2 and refuse
P3–P6. It does this without a rule on surface syntax. Refuted if the elaboration record is readable
from the frontend's command elaborator but C′ cannot accept P2 without accepting one of P3–P6.
Unknown if no record of elaboration is reachable from a command elaborator at all (an absent API,
not a failed rule); then the fallback (refusing P2) is recorded."

- **The Unknown clause does not apply (Fact).** A record of elaboration is reachable from the
  command elaborator: the metavariable before instantiation (`CPrime.lean:78`, pin `:38`). The
  info tree is reachable too (Fact in `RESULTS-A.md`).
- **The refutation condition is not met (Fact).** C′ accepts P2 with the same program as P1
  (`p2_same`). It refuses each of P3–P6 (section 3). This holds for all three versions. M-g
  shows that P1–P6 are separated without the gate.
- **Verdict: not refuted.**
- **Qualifications:**
  - Fact: version 1 used no rule on surface syntax. It met P1–P6, but it accepted unwritten
    instances outside P1–P6 (section 3a). Its record was the only input.
  - Fact: versions 2 and 3 add a rule on surface syntax, the form gate. The gate does not decide
    whether an argument is written, which is still read from the record (D3). But it is a
    syntactic restriction. This is a **deviation** from the wording of H3-5, not a refutation
    (deviation 6; the reviewer agrees).
  - Fact: the gate itself was bypassed by a macro on the head until version 3 (section 3a).
  - Judgement: the clause "without a rule on surface syntax" therefore holds only for the
    pre-registered controls. It does not hold for the versions that refuse the known review
    bypasses. None of the versions is shown to be complete. The refutation condition does not
    test this clause.
  - Fact: the provenance is L4, decided in meta code. It is not kernel-checked: the kernel sees
    the same term for P1, P2 and P3.
  - Fact: of P3–P6, only P3 is refused by the L4 rule. P4–P6 are refused at L1 by C's registry.
  - Judgement: all of this is finite tests, not a proof that every unwritten instance is refused.

## 7. Changes after the independent reviews

First review:

- **Severe:** `haveI`/`letI` bypass. The form gate was added, the probes are pinned (section 4),
  and the bypass is recorded on the first version (section 3a). B was run as well (Observed,
  section 3a).
- **Medium:**
  - The rule now covers every class-typed binder, and class-typed defaults are refused (opt,
    auto, optW).
  - The 4.5 record was added (section 2).
- **Small:**
  - Over-refusal is pinned (tacN, tacP, optW).
  - The "no input reaches the alignment refusal" claim is corrected (section 1).
  - Rollback after a kernel error is now marked Judgement (section 5).
  - Deviation 5 is extended.
  - The root module is noted in the pins.

Second review (the last round):

- **Severe:** the gate read the syntax before macro expansion (g8, g9). It now reads the expanded
  syntax and refuses a macro on the head identifier (`CPrime-gate2.diff`). g8 and g9 are pinned
  and checked by `absentAll`, and they are added to the bypass probe.
- The gate's former over-refusals, `(addVar)` and `gatedW`, were re-checked and recorded
  (section 4).
- The module doc of `CPrime.lean` was corrected: it lists three changes, and the kernel-error
  rollback is stated as expected, not tested.
- The soundness wording was corrected (sections 3a and 6), and the bypass history was added
  (section 3a).

## 8. Deviations and not established

Deviations:

1. Refusals from C's walker say `hybrid_frontend [capability]` under `cprime_frontend`, because C's
   `refuse` is reused unchanged (`Hybrid.lean:58`–`:59`).
2. Budget: 198 code lines against about 150. The overrun is the review fixes, and about 38 lines
   are C's command body copied.
3. The default-instance case uses a new instance `std32`, not `BitVec.instAdd`, so L1 would also
   refuse it. An unwritten **standard** instance filled by a default instance was not tested with
   a closed specification. Judgement: the L4 rule does not depend on which instance it is.
4. The rollback is exercised by a name clash, not by a kernel type error (section 5).
5. Pins contain toolchain-dependent text: the metavariable name `?m.1` in t3 (`:122`) and def0
   (`:265`–`:273`), and Lean's own hint text in def0 (`:265`–`:272`).
6. The final C′ has a rule on surface syntax (the gate), which H3-5 says it does without
   (section 6).

Not established:

- P5 accepted after a theorem is registered for it. This is shown for `hybrid_frontend` in
  phase 2 (H-C2, `Extension.lean`), but not run on C′.
- Completeness of the gate and the L4 rule: every earlier rule was bypassed (section 3a).
- `elab_rules` that take over the head name or its application (not run). Judgement: likely the
  same kind of hole as g8 and g9, because `expandMacro?` does not see elaborators.
- Wrappers inside arguments, beyond the scratch inputs of section 4.
- Coercions, `outParam`s, class-typed arguments of functions other than the head, and
  postponed elaboration other than `by`.
- An info-tree rule tied to each argument's syntax (`RESULTS-A.md` section 6).
- Whether core keeps a per-argument record of synthesis that would make the gate unnecessary.
- Stability of the metavariable record across toolchains; only v4.36.0 was used.
- Fault injection (F1–F6), and K1–K10 for C′: C′ is measured only for 4.2.
- A re-review of these fixes.

## 9. Commands run

From `research/lean-native-frontend`, with `PATH=$HOME/.elan/bin:$PATH`:

- `lake build`: succeeds, 84 jobs. Observed: `CPrime` 0.6–1.1 s, `CPrimeModels` about 0.8 s.
- `lake env lean LeanNativeFrontend/CPrimeModels.lean`: exit 0.
- `lake env lean phase3/CPrime-bypass.lean` on version 3 (`51d2ffa15fec`): `left: []`.
- `patch -R -p1 < phase3/CPrime-gate2.diff` (version 2, `d97e90341b36`), `lake build
  LeanNativeFrontend.CPrime`, same run: `left: [g8, g9]`.
- `patch -R -p1 < phase3/CPrime-gate.diff` (version 1, `fca6c24af1bd`), rebuild, same run:
  `left: [g8, g9, hv, lv, h0, l0, o1, au1]`.
- Then both patches were applied again, `cmp` was checked against version 3, and `lake build`
  succeeded (84 jobs).
- B: a scratch file importing `LeanNativeFrontend.B.Walk`, run with `lake env lean` (section 3a).
- The mutations of section 5: `sed` on `CPrime.lean`, rebuild, run the test module, restore.
- `grep -rn "sorry\|native_decide\|bv_decide"` on the new files: no match.
