# A Lean-native semantic frontend: phase 3 (decisions on phase 2, and pre-registration)

Research for issue [#689](https://github.com/kamiazya/takakazu/issues/689). This document is
written **before** any phase-3 code. It records the maintainer's decisions on the questions of
PHASE2.md section 8, and pre-registers the next studies. PHASE1.md and PHASE2.md are not edited:
their verdicts, deviations and the correction of the public summary stay as written. Nothing here
is an adopted design, a public API, or a new dependency; those are decided separately.

Markers as in PHASE1.md: **Fact**, **Observed**, **Judgement**.

## 1. Decisions on phase 2 (maintainer, 2026-12-16)

| # | Question (PHASE2.md 8) | Decision |
| --- | --- | --- |
| D1 | Which refutation rule governs | The pre-registered rule of PHASE1.md 4.1 is the formal verdict of phase 2. **H-C stays refuted.** The mismatch with the public summary (issue comment 7777685978) and its correction (7778792641) stay recorded. Under the public summary's rule the verdict is **Unknown**, because A and B were not implemented. No criterion of an earlier phase is rewritten after its results. A count of trusted lines is **not** a permanent criterion for adopting an architecture; phase 3 compares trust boundaries more directly (section 3) and keeps line counts as an auxiliary measure |
| D2 | Must instance identity be kernel-checkable | **No.** Declaration identity of an instance is not required to be a kernel guarantee. The kernel must still check the mathematical correspondence and every law that is applied. Provenance and the resolution path may be handled in meta code, but must never be claimed as kernel-guaranteed. Instances that are definitionally equal must not, for that reason alone, be treated as the same **realization requirement** (method, precision, resources). Section 2 names the layers to keep apart; section 5 gives the effect on neighbouring issues |
| D3 | Does a named `(inst := …)` count as written | Positional and named arguments are to be treated alike where their meaning does not differ. A blanket refusal of named arguments is not a premise of a final design. Explicitness must be decided on the elaborated term, the instance arguments and the resolution path, not on surface syntax. Whatever cannot be identified or guaranteed is refused explicitly (section 4.2) |
| D4 | Continue M3, A, B | Yes: A and B are implemented and compared with C as a **new phase** (section 4.1). M3 continues, as a study of separating the mathematical type from its machine representation, not as evidence for C (section 4.3) |
| D5 | The leftover model of today's frontend | Tracked as its own issue, [#701](https://github.com/kamiazya/takakazu/issues/701). Its fix does not depend on the outcome of this research |
| D6 | Deviations and controls not run | The difference between N5 as pre-registered and what phase 2 checked stays recorded, and every negative control that was not run is listed explicitly (section 4.4) |
| D7 | Operation of the research | #692 stays a research record and is not merged. Existing results and refutations are not overwritten. Questions are split into issues where needed. Each part is reviewed independently. Adopting an architecture, changing a public API, or adding a dependency are decided separately. Research and ordinary development do not block each other without need |

## 2. Layers of "the same operation" (Judgement, from D2)

Each claim about an operation in this research names its layer. A claim at one layer is never
reported as a claim at another.

| Layer | Meaning | Checked by |
| --- | --- | --- |
| L1 | Declaration and syntactic identity: the same constant and the same instance constant | meta code (a comparison of `Expr`) |
| L2 | Definitional equality, at a stated transparency | the kernel (and `isDefEq` in meta code, at its transparency) |
| L3 | Proven mathematical or semantic equivalence | the kernel, as a theorem |
| L4 | Provenance and resolution path: where an instance came from (written, synthesized, local, section variable) | meta code only (the elaborated term, the info tree); never reported as kernel-checked |
| L5 | Semantics of the realization in the target representation (word width, domain, failure, precision, cost) | a realization theorem per representation (`Realization`/`Preserves₂`-style), not L2 |

Consequence (Judgement): `addSame_by_std` (PHASE2.md section 4) is an L2/L3 fact. It says the
value of `addSame` equals the standard addition. It says nothing at L4 or L5: two requirements
that are definitionally equal may still need different realizations.

## 3. Comparison criteria for A, B and C (fixed now)

Each criterion is reported per approach, with its evidence marker. No single score is computed.
Line counts are recorded as in PHASE1.md 4.4 and are auxiliary.

| # | Criterion | How it is measured |
| --- | --- | --- |
| K1 | Trusted computing base | List each component whose error could produce an accepted wrong result without a kernel error: the statement template, name resolution, the matcher that chooses a law or theorem, any code whose output enters a declaration's type unchecked. Per component: file, lines, layer (section 2) |
| K2 | Effect of a meta-program error | Fault injection: the faults F1–F6 below are put into each approach's meta code, one at a time. Each outcome is classified in one of the five classes listed below the table |
| K3 | Kernel checkability | For each claim the approach makes (layers L1–L5), whether the kernel checks it |
| K4 | Safety of the statement template | The number of statement templates (one per carrier; `UInt32` in K6 is a second one), each pinned by `#guard_msgs` on `#check`; and whether that pinned check catches F5 (a weakened template, which the kernel accepts) |
| K5 | Reuse of Lean core, Std, Batteries, Mathlib, Qq | Which existing definitions, laws and instances are used; which are duplicated. Checked against the reuse results already recorded on #689 (issue comment 7778792641). No new dependency is added |
| K6 | Scope of change to add an operation and a type | Two additions that the IR already supports, so that no IR definition changes: the operation, a conditional `if a < b then t else f` on `BitVec 32` (unsigned comparison; the IR's `select`, which no approach reads today); the type, `UInt32` with `+`, realized through `UInt32.toBitVec` on the `BitVec 32` IR. Each approach adds them in its own copies inside this directory. Lines changed in a copy of an existing file count as edits of existing files; lines in new files count separately. A change an approach would need outside this directory (for C, `Term.lean` has no conditional constructor) is counted and described, not made. `UInt32` changes the statement template (it goes through `UInt32.toBitVec`), so it is recorded as a second template under K4. (`*` and `BitVec 64` were rejected when this was reviewed: `*` is already read, and the IR has no 64-bit carrier) |
| K7 | Ambiguity and local instances | N6 and N10 of PHASE1.md 4.5, plus the controls of section 4.2 |
| K8 | Refusing bad input, and diagnostics | N1–N10, with `Refusal.Kind` and the named subject; **for every refused control**, a check that no declaration is left (not only N3) |
| K9 | Boundary with the stable IR | The output is the existing `Ir.Program`; no IR definition is edited; M1 produces identical programs (`rfl`) |
| K10 | Maintenance, dependencies, compile cost | Build time and peak memory per module, dependency list, and a list of Lean internals used that are marked experimental or unstable |

Faults for K2. Each is a one-line change, recorded as a diff, applied alone, and run against the
same inputs: M1, M2 and N3. A result is **wrong** when the produced program's denotation differs
from the source definition's value at L3 (checked by evaluation on fixed inputs and, where the
kernel accepted a theorem, by reading its statement). An accepted program that is correct at L3
(for example `AddViaMethod` under F2) is not wrong. Each outcome is one of: *kernel error*, *meta
refusal*, *caught by a pinned test* (`#guard_msgs` or a `run_meta` check), *wrong result
accepted*, *not applicable* (the approach has no code for that fault).

- F1: operands of a binary node exchanged.
- F2: the instance check removed (the matcher ignores the instance argument).
- F3: the law witness replaced by another witness of the same class for a different operation.
- F4: a parameter mapped to the wrong variable index.
- F5: the statement template weakened to `True` or to an implication with an unused hypothesis.
- F6: name resolution of the source definition pointed at another definition of the same type.

## 4. Pre-registration

All work runs on `research/lean-native-frontend` (draft pull request #692, not merged), under
`research/lean-native-frontend/`. No file outside that directory is edited, no dependency is
added, and the phase-2 files are not changed. Phase-3 code goes in new modules.

### 4.1 A and B against C

- **A.** Extend a **copy** of the current deep embedding (`Exp`) with an instance tag and a
  law-tagged constructor, as in PHASE1.md 4.1 H-A. Today's `Exp` is not edited.
- **B.** A direct walker over `Lean.Expr` to `Ir.Program`, with a per-model theorem. Where `rfl`
  cannot prove M2, B adds the smallest law-using proof step.
- **C.** The phase-2 prototype as it is, measured again under section 3 without changes. The new
  rules of section 4.2 go in a separate module, called C′ here; C itself is not edited.

Each of A and B covers M1, M2, N1–N10, F1–F6 and P1–P6 (section 4.2).

Hypotheses (each may hold, fail, or stay Unknown):

- **H3-1.** F1–F4 change code whose output the kernel checks at L3: the walker, and the choice of
  theorem or law for a node. (The matcher stays in K1 for what refusals name and for L1/L4
  claims, not for the value.) Under F1–F4, no approach accepts a wrong result. Refuted for an
  approach by any *wrong result accepted* under F1–F4. F5 and F6 hit the
  trusted components (K1) by construction and are expected to pass the kernel. They are run to
  measure each approach's exposure (whether a pinned test catches them), not to test H3-1.
- **H3-2.** C needs fewer edits of existing files for K6 than A. Refuted if A needs no more edits
  of existing files than C.
- **H3-3.** B cannot reach M2 with one fixed statement template. Refuted if B proves M2 with one
  template and the law witness in the dependency closure.
- **H3-4.** K1 of C contains no component that A or B avoids. Components are compared by role:
  statement template; resolution of the source definition; choice of the theorem or law for a
  node; identification of an instance; any other code whose output enters a declaration's type.
  Refuted if A or B meets AC1–AC5 of PHASE1.md 4.3 and C has a component in a role where that
  approach has none.

The outcome is reported per criterion. No approach is adopted by this phase.

### 4.2 Named and positional instance arguments

The question: which instance arguments can be identified safely, and with what provenance (L4)?

Observed (a `#check` with `pp.explicit` during review, not yet recorded; phase 3 pins it with `#guard_msgs` before relying on it): `@addVar BitVec.instAdd`,
`addVar (inst := BitVec.instAdd)` and `addVar` with nothing written elaborate to the **same
term**. So the elaborated term alone cannot tell a written instance from a synthesized one. Whether
an argument was written, and how, is L4 information. C′ reads it from the info tree (or another
record of elaboration), and never reports it as kernel-checked. `inferInstanceAs (Add (BitVec 32))`
elaborates to `Add.mk BitVec.add`, which is an L2-equal, different term.

Controls, run on C′, and on A and B once they exist. The expected result is fixed now:

| # | Input | Expected |
| --- | --- | --- |
| P1 | `@addVar BitVec.instAdd` (positional, global standard) | accepted |
| P2 | `addVar (inst := BitVec.instAdd)` (named, same instance) | accepted, with the same program as P1 |
| P3 | `addVar`, with the instance synthesized (outside a section: the global `BitVec.instAdd`) | refused, naming the instance argument, because nothing was written. This keeps N10 of PHASE1.md 4.5 (never map an unwritten instance to the global standard one); D3 does not change it |
| P4 | `addVar (inst := SubAsAdd)` | refused, naming `SubAsAdd` |
| P5 | `addVar (inst := inferInstanceAs (Add (BitVec 32)))`, and an instance defined as `⟨BitVec.add⟩` passed by name | refused, naming the term, until a theorem is registered for it (as `AddViaMethod` in phase 2) |
| P6 | a `local instance` used by `+` | refused, naming it |

**H3-5.** The provenance that elaboration records lets C′ accept P1 and P2 and refuse P3–P6. It
does this without a rule on surface syntax. Refuted if the elaboration record is readable from the
frontend's command elaborator but C′ cannot accept P2 without accepting one of P3–P6. Unknown if no
record of elaboration is reachable from a command elaborator at all (an absent API, not a failed
rule); then the fallback (refusing P2) is recorded.

### 4.3 M3: the mathematical type and its representation

M3 keeps the model on `Int` with no machine detail in it, and studies its realizations apart from
the model:

- R1: the `Int` model of `sum4` (the mathematical meaning): the Lean definition `sum4` at
  `α := Int` itself. M3 does not go through any frontend: C refuses carriers other than
  `BitVec 32` (N2), and which frontend could carry `Int` is a separate question, not established
  here.
- R2: a realization in one 32-bit word, valid on a stated domain (the inputs and every
  intermediate value fit), with a refusal or declared failure outside it.
- R3: a realization in two 32-bit words, exact on a larger stated domain.
- For R2 and R3: a theorem that the realization agrees with R1 on its domain, reusing Lean core's
  correspondence lemmas (`BitVec.toInt`, `BitVec.ofInt`). The repository's `Realization` and
  `Preserves₂` live in another Lake package (`experiments/realization-relations`). Depending on it
  would be a new dependency, and copying it would duplicate definitions, so neither is done. M3
  states its agreement theorems directly, and records how they relate to those notions.
- The choice between R2 and R3 is stated as a requirement (the domain), not inferred from the
  model.

**H3-6.** Each of R2 and R3 has a kernel-checked agreement theorem with R1 that assumes only its
stated domain. (R1 is the Lean definition, so it holds no machine type by construction; that part
is not tested.) Refuted if an agreement theorem is false as stated, or needs a hypothesis stronger
than its stated domain. Unknown if it is not proven within the budget. R2 is also lowered to an
`Ir.Program`. R3 returns two words and `Ir.Program` returns one, so R3 stops at a Lean function;
lowering it is not established.

Ownership, so that no other study's work is repeated (Judgement):

- Representation selection, and keeping mathematical types abstract in generated APIs, belong to
  [#302](https://github.com/kamiazya/takakazu/issues/302). M3 only produces a bounded instance
  for it.
- Specialization and optimization of realized code belong to
  [#567](https://github.com/kamiazya/takakazu/issues/567). M3 does not optimize.
- The predicate vocabulary of contracts beyond `BitVec 32` belongs to
  [#180](https://github.com/kamiazya/takakazu/issues/180). M3 states its domains as plain
  hypotheses.

### 4.4 Carried over from phase 2

Not run:

- N5 as pre-registered (a law axiom on `Float` reaching the axiom check). With `fakeFloatAssoc`,
  the `Float` carrier is refused after the law step, so no theorem reaches the axiom check. Phase 2
  checked a `BitVec 32` axiom (`fakeSubAssoc`) instead. N5 as written needs a carrier that is
  accepted, and stays open.
- A kernel failure inside `hybrid_frontend` that exercises its rollback: no control reaches it.
- "No declaration is left": checked for N3 only (now part of K8).
- Whether a semireducible instance could pass `Shape.match?` through `consumeMData` or
  instantiation differences.
- Stability of declaration names across toolchains, and proof size.

Run differently from the pre-registration:

- N9: Lean does not allow a constant to be redefined, so the "redefined in a later module" case
  was replaced by a shape check at registration and at use (`Ambiguous.lean`, module doc).

Run, but not recorded:

- The first run of N10, which accepted `from addVar`.
- The certificate-cost probe (50 and 200 `let`s).

Refusals without a `Refusal.Kind` (PHASE2.md 6a, AC4): the `local`/`scoped` registration, the
redefinition, N1, N8 and N5. K8 reports them again.

### 4.5 Checks before implementing

Before adding a mechanism, check whether Lean core, Std, Batteries, Mathlib or Qq already
provides it: matching an elaborated term against a pattern (Qq's `~q`, which compares at
reducible transparency, PHASE1.md section 2), reading the provenance of an instance argument (the
info tree, `Lean.Meta.synthInstance?`), and the `Int`/`BitVec` correspondence lemmas. Record what
was checked and why it was or was not used. Nothing is added as a dependency.

### 4.6 Budget and stopping

About 400 lines each for A and B, 150 for section 4.2, 300 for M3. If an approach cannot reach
M2 within its budget, stop it and record it as Unknown with the attempt kept. An implementer is
never its own reviewer: each part is reviewed independently before it is reported.

## 5. Effect of D2 on neighbouring issues (Judgement)

- [#302](https://github.com/kamiazya/takakazu/issues/302): a realization is chosen per
  requirement (L5), not per definitional class (L2). Two instances that the kernel identifies may
  still need different representations, so a key for representation choice cannot be the
  instance's value alone.
- [#567](https://github.com/kamiazya/takakazu/issues/567): a rewrite that is justified by L3
  (a proven law) is sound for the value. Whether it is allowed for a given realization (precision,
  failure, cost) is an L5 question and needs its own condition.
- [#375](https://github.com/kamiazya/takakazu/issues/375): today's frontend identifies operations
  at L1 by head constant and ignores the instance argument, and the leftover model of #701
  follows from that.

## 6. What this phase does not establish

- No architecture is chosen, and no public API is changed.
- Fault injection covers the six faults above, not all meta-program errors.
- No claim is made about toolchains other than `v4.36.0`.
