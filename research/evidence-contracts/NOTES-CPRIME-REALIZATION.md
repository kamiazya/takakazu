# How the C′ evidence model should connect to the product's `Realization`

Read-only design analysis. No build, no experiment, no git or GitHub write. Every Lean signature
below is a **proposal, not compiled** ([hyp]). Everything else is from reading the code at the stated
commits ([code]).

## 0. Inputs and status

| input | commit | status |
|---|---|---|
| `main` | `fee578ce` | product |
| PR #881 "Add evidence contracts with a structural check and an alternative weakest-record rule" | `e222d6fc` (= PR head) | Draft; adds only `std/Evident/Verification/EvidenceContract.lean` |
| #871 "Split a realization into an implementation, a contract and its proof" (`claude/realization-contract`) | `3ac5a7df` | Draft, base main |
| #872 "Index a lowering by the implementation function" (`claude/plan-site`) | `b71f1056` (on #871) | Draft |
| #873 "Add an input range form and a three-way fit decision" (`claude/range-form`) | `e3aea6d0` (on #872) | Draft |
| #869 "Design notes on the integrated architecture and on placing refuted research" (`claude/integrated-architecture`) | `dd7e70cf` | Draft, notes only; holds the rebuild plan, §5 |
| #867 "Research: separate a realization from the evidence about it" (`research/realization-evidence`) | `8884eb34` | Draft research; origin of C′ (`DesignC2.lean`) |
| #828 "Derive selection candidates from realizations" (`claude/realization-offers`) | `eb2b02f8` | Draft, on the old `Realization` |
| #851 "Define the realization metrics maxError and divisions once" (`claude/realization-metrics`) | `f33f1d83` | Draft, base #828 |
| C′ research | `research/evidence-contracts/RealizationEvidence/DesignC2.lean`, `EvidenceContracts/Adapters.lean`, `p1/builds/Y/*.lean.txt` | research. `DesignC2.lean` there is byte-identical to #867's (diff empty) |

The author kept C′ as the first candidate by design judgement (separating implementation,
property and evidence; extensibility). P1-b does **not** show that C′ is better than B
(`README-P1B.md` §9). Nothing below relies on such a claim.

Two facts frame the whole answer [code]:

1. **#871 already does C′'s split of implementation and property.** `Implementation I`
   (#871 `Realization.lean:126-130`), `Contract m I` (`:135-139`), `Contract.Holds` (`:143-145`) and
   `Realization m I = ⟨impl, contract, realizes⟩` (`:151-158`), with no site and no claim id. `Fit
   need c s` is over a contract and a site (`:172-179`). This is C′'s `Impl'` / `Contract'` /
   `realizationOf` / `T2_fit_iff`, minus `subject`, `site` and `claim`.
2. **#869's plan already holds the third leg as a paired entry.** O1 proposes
   `Entry = (contract, fit, proof : Option (contract.Holds impl.impl))` and `Offer.asks`
   (#869 README §5.2 O1). That is C′'s `Link'` without its evidence fields. What main has **not**
   designed is the evidence record itself; #869 §3.3 cites the evidence-contracts research as
   "research, not adopted".

So the connection is only **evidence ↔ the use of an implementation**. It is not a new
implementation or contract type.

## 1. What C′ needs from `Realization`, and what is already there

"main" = `fee578ce`. "#871" = `3ac5a7df`. "EC" = #881's `EvidenceContract.lean`.

| C′ piece (research) | what it needs | main gives | #871 / #872 / #873 / #869 give | verdict |
|---|---|---|---|---|
| `Impl'.run` (`DesignC2.lean:24-28`) | the function | `Realization.impl` (`Realization.lean:136`), but only together with a proof | `Implementation.impl` (#871 `:128`) | **use #871** |
| `Impl'.name` | a report label | `Realization.name` (`:122`) | `Implementation.label` (#871 `:130`) | use #871 |
| `Impl'.site` | the compute site | `Realization.site` (`:124`) | removed from `Realization`; `Plan.site` (#871 `Plan.lean`), later `Offer.site` (#869 O1) | **drop from C′**; read the plan's or offer's site |
| `Impl'.subject` | what the evidence is about | not a field. `Plan.claimRequirement` computes `subject site code.print` (`Plan.lean:165`, `:367-372`) | the same; #869 §2.4 derives it from the CandidateId | **drop the hand-written string**. C′'s is weaker than the product's computed subject; P2 had to re-check it by equality (`emit`, `README-P2.md` §1.1) |
| `Contract'.domain`, `.accuracy`, `.Holds` | the property | fields `:132`, `:134`; `Realizes` `:100-103` | `Contract`, `Contract.Holds` (#871 `:135-145`) | **use #871** |
| `Contract'.claim` | a claim id | `Realization.claim`, free text (`:130`) | removed from the realization; `Plan.claim`, free text, "planned to leave the plan in the next step" (#871 body); #869 keeps it "until Q-i3" | **drop**; EC's computed `claimId` (EC `:350`) is the candidate for the key |
| `Link'.covers`, `.accuracy`, `.site` | fit against the need | `Fit` over a realization (`:153-160`) | `Fit need c s` (#871 `:172-179`), `Fit.of_le` (`:203-213`) | use #871 |
| `Link'.proof : level = .proven → Holds` | a proof only at `proven` | none: `Realization` always has its proof | `Entry.proof : Option …` (#869 O1, proposed) | wait for O1 |
| `Link'.bounds`, `conv` | the use's range and convention | `Bounds` (`Plan.lean:293`), `Convention` (`:264`), `Within` over `BitVec 32` (`:284`) | `RangeForm` / `DomainForm` (#873 `Range.lean:66`, `:91`) | use as is |
| `Link'.params` | parameter names | free in C′; the product takes them from the lowering (`Lowering.range`, `Plan.lean:314`) | `Lowering conv impl` indexed by the function (#872 `Plan.lean:314-321`) | **drop the free list**; use `l.model.params` |
| `Link'.level` | `proven` / `tested` | `Evidentc.Level` (`Claim.lean:716`), `Request.evidence` (`Plan.lean:229`) | same | use as is |
| `Link'.allowed` | allowed names | `Plan.check` uses plain `check`, with nothing allowed (`Plan.lean:386`) | same | EC's `env`; `[]` for a plan |
| `Ask`, `adopts`, `Assured'` (`Common.lean`, `DesignC2.lean:57-70`) | an adoption judgement | `Assurance.checkAllowing` | — | **replace** by EC `Admits` (`:411`); `adopts` is research only |
| P0 `EContract`, `Evid`, `Admit`, adapter `reqOfLink` / `LinkE` (`Adapters.lean:23-37`) | the evidence record and the required contract | — | EC `EvidenceContract` (`:131-149`), `Evidence` (`:368-378`), `claimId` (`:350`), `requirement` (`:362`), `Admits` (`:411`) | EC gives the record. **The required-contract function (`reqOfLink`) has no product counterpart; it is the gap** |
| `LinkE.meets_of_proven` (`Adapters.lean:41-48`) | `Fit.meets`' conclusion from admitted evidence | `Fit.meets` (`:167`), from a proof only | EC `holds_of_admits_proven` (`:673`) | needs one lemma: `Plan.Within` ↔ EC `Within` |

**Two differences between EC and P0's core that the connection must bridge** [code]:

- EC replaced P0's `conv : Convention` with `coords : I.ρ → List Int` (EC `:136`). This keeps
  Evident free of Evidentc's `Convention`. So the connection needs `coords := convCoords conv`.
- EC's ids are computed (`claimId` = subject, error definition and parameters, EC `:350`).
  `Plan.claimRequirement` uses the plan's free-text `p.claim`. The two meet only when the plan's
  author writes `p.claim = claimId`.

In the C′ build, `Contract'`, `Link'` and `Assured'` are not reached at all
(`p1/builds/Y/Basics.lean.txt` SPEC READING; `Adapters.lean` docstring; `README-P0.md:371`).
C′ through the core used only `Impl'`'s subject and function, the need, the convention, `Bounds`,
the parameters and the allowed names. So the parts that are specific to C′ and still needed shrink
to `reqOfLink`.

## 2. The smallest connection [hyp, not compiled]

Constraints:

- no edit to `Realization.lean`, `Plan.lean` or `Assurance.lean`;
- `Plan.check` stays the verdict;
- EC's current rule `Admits` is the rule used, and `AdmitsW2o` stays opt-in (Q-w);
- it is built on #871 and #872 (`Implementation`, `Contract`, `Lowering conv impl`).

### 2a. Evident level: three lines of meaning, in EC or beside it (after #871)

```lean
namespace Evident.Verification.EvidenceContract
variable {α : Type} {m : α → Nat} {I : Interface α}

/-- The contract an implementation provides, with a contract's accuracy, over a range of coordinates. -/
def provided (subject : String) (f : Implementation I) (c : Contract m I) (coords : I.ρ → List Int)
    (convName : String) (params : List String) (range : List Interval) (env : List String := []) :
    EvidenceContract m I :=
  ⟨subject, f.impl, coords, convName, modelError, c.accuracy, params, range, env⟩

/-- A realization gives what such a contract states, when the range lies in the contract's domain
(the hypothesis is #873's `DomainForm.sound`, stated over coordinates). -/
theorem Realization.holds_provided (r : Realization m I) {coords : I.ρ → List Int}
    {range : List Interval} (hd : ∀ x, Within range (coords x) → r.contract.domain (I.readIn x))
    (s cn ps env) : (provided s r.impl r.contract coords cn ps range env).Holds
```

This is the only place a `Realization` meets EC. It reads the realization and writes nothing into
it. A `proven` `Evidence` built from it is exactly what #869 §3.2 calls the issuing path C7. The
*constructor* of such an `Evidence` belongs to main (C7), not here.

### 2b. Evidentc level: the use's required contract (after #872)

This is `reqOfLink` ported. It is indexed by the implementation, not by a realization, so a
candidate with tested evidence only can use it (O1's `Entry` with `proof = none`).

```lean
namespace Evidentc.Realization
open Evident.Verification

def convCoords (conv : Convention I) : I.ρ → List Int :=
  fun x => (conv.args x).map fun w => (w.toNat : Int)

theorem within_convCoords {is : List Assurance.Interval} {x : I.ρ} :
    Within is (conv.args x) ↔ EvidenceContract.Within is (convCoords conv x)

/-- What a use requires of evidence about `impl` at `site`, for the generated `code`: subject and
parameters computed as `Plan.claimRequirement` computes them, the need's accuracy, the bounds'
intervals, no allowed name. -/
def useContract (need : Need Site α) (conv : Convention need.interface)
    (impl : Implementation need.interface) (l : Lowering conv impl.impl) (b : Bounds need conv)
    (site : Site) (code : Code) (convName : String) : EvidenceContract m need.interface :=
  { subject := subject site code.print, impl := impl.impl, coords := convCoords conv, convName,
    errorDef := EvidenceContract.modelError, accuracy := need.accuracy,
    params := l.model.params, range := b.intervals, env := [] }

abbrev Plan.evidenceContract (p : Plan m need) (l : Lowering conv p.chosen.impl.impl)
    (b : Bounds need conv) (code : Code) (cn : String) :=
  useContract need conv p.chosen.impl l b p.site code cn
```

### 2c. The bridge theorems (the assurance rule unchanged)

```lean
-- (B1) The plan's requirement on its claim IS the EC requirement, once the id is the computed one.
theorem Plan.claimRequirement_eq (h : p.claim = (p.evidenceContract l b code cn).claimId) :
    p.claimRequirement req l b code =
      (p.evidenceContract l b code cn).requirement req.evidence.toStatus
-- by unfolding: claim (h), required, subject and domain (`Lowering.range` = `zipDomain`) agree.

-- (B2) EC admission (current rule) gives the unchanged assurance verdict on that requirement.
theorem Plan.claim_satisfied_of_admits (h : p.claim = (p.evidenceContract l b code cn).claimId)
    (ha : EvidenceContract.Admits evs (p.evidenceContract l b code cn) req.evidence.toStatus) :
    (p.claimRequirement req l b code).Satisfied (EvidenceContract.claims evs)
-- via B1, the third conjunct of `Admits` with env = [], and
-- `Requirement.satisfied_iff_satisfiedAllowing_nil` (Assurance.lean:4191).

-- (B3) So admission plus the other conjuncts of `Plan.check_ok_iff` makes the plan pass.
theorem Plan.check_ok_of_admits (hc : p.code? l name = .ok code) (hs : p.site ∈ available)
    (h : p.claim = (p.evidenceContract l b code cn).claimId)
    (ha : EvidenceContract.Admits evs (p.evidenceContract l b code cn) req.evidence.toStatus)
    (hf : ∀ f ∈ req.further, f.requirement.Satisfied (EvidenceContract.claims evs)) :
    Plan.check req (EvidenceContract.claims evs) available p l b name = .ok code

-- (B4) C′'s EC8 without a Realization: admitted proven evidence gives Fit.meets' conclusion.
theorem useContract_meets_of_admits_proven
    (ha : EvidenceContract.Admits evs (useContract need conv impl l b site code cn) .proven)
    (x : need.interface.ρ) (hx : need.space (need.interface.readIn x)) :
    need.accuracy.Holds (m (need.interface.readIn x)) (need.interface.readOut (impl.impl x))
-- holds_of_admits_proven (EC:673) + b.inside + within_convCoords.
```

How each piece keeps the constraints:

- **`Realization` keeps its meaning.** `useContract` reads an `Implementation`. 2a reads a
  `Realization` and adds no field to it.
- **The assurance rule is unchanged.** B2 and B3 only state that EC's `Admits` is *at least as
  strict as* the plan's own claim check. Nothing replaces `Plan.check` or `Assurance.check`.
- **`claimId` is used where it fits:** as the id of the plan's requirement (B1), via an explicit
  hypothesis rather than by changing `Plan.claim`.
- **`env := []` is forced** because `Plan.check` uses the plain `check`. A non-empty `env` would
  break B2 (control N5 below).

Two things are deliberately **not** in the smallest connection:

- **A tested route to code.** `Plan` needs a `Realization`. A tested-only route is O1's
  `Entry.proof = none`, which per `plan?_some_iff` never becomes code. That matches Rs-4 and P2-2.
- **`AdmitsW2o`.** It is Q-w (#869 §6 item 24) and needs the maintainer.

## 3. Overlaps and conflicts: who owns what

| item | owner | the C′ connection should |
|---|---|---|
| Implementation / contract / proof split; no site or claim in `Realization`; `Fit need c s`; `Fit.of_le` | **#871** (placed unit `computation-realization/relation`, maintainer) | not duplicate it. Drop `Impl'`, `Contract'`, `implOf'`, `contractOf`, `realizationOf`, T1 and T2 |
| `Lowering conv impl`, indexed by the function (= P2's `ImplLowering`) | **#872** | build `useContract` on it. Do not keep `ImplLowering` |
| `RangeForm`, `DomainForm`, `Cover`, `coverCheck`; its own `intervalsSub` over `BitVec` (#873 `Range.lean:113`) | **#873** | use `DomainForm.sound` as 2a's hypothesis. **Conflict:** this is a third `intervalsSub` / `Within` beside `Plan.Within` and EC's (EC `:159`, `:188`). Reconcile with main; do not add a fourth |
| `Entry`, `Offer.asks`, CandidateId / ImplId / EvidenceId, the issuing path C7, Q-i3 / Q-i4 / Q-w | **#869 plan, steps 5–8** (maintainer approval of the public names) | not define `Entry` or `Offer`. Offer `useContract` as what `Offer.asks` could compute, and wait |
| Removing `Plan.claim` | **main** (#871 body: "next step"; #869: kept "until Q-i3") | state B1 with the hypothesis `p.claim = claimId`, and not change `Plan` |
| `EvidenceContract`, `Evidence`, `claimId`, `Admits`, `AdmitsW2o` | **#881** | own 2a (it is in Evident, beside EC), after #871 lands |
| C′ origin (`DesignC2`), P10, `contractId`, the "C′ with S2" recommendation | **#867** (research, post hoc) | cite, not port. #867 is on `fee578ce`'s `Realization` with site and claim, so it goes stale under #871 |
| `Offer` on the old `Realization` | #828 | ignore. It is superseded by #869 steps 5–8 (#869 §5.4) |
| `Metrics.maxError` / `divisions` | #851 | no overlap with the evidence model. Rs-3 concerns `Offer.values`, not the metrics |

**Conflicts, stated plainly** [code]:

1. **Id scheme.** C′ keeps a free-text `Contract'.claim`. #871 removes the claim from the
   contract. EC computes `claimId` from (subject, error definition, parameters). #869 §2.4 proposes
   an EvidenceId key of (subject, *contract kind*), with the contract compared after lookup. EC's
   key has parameters and no kind. #869's has a kind and no parameters. One must give way, and that
   is a decision for the maintainers of #869 (Q-i3).
2. **One subject vs two.** #869 rule 6 attaches environment-independent proofs to an *ImplId* and
   requires a separate code link per CandidateId. An EC contract has one `subject`. A proof keyed to
   the ImplId would be a second `useContract`-like contract whose subject is an ImplId, plus the
   link requirement. 2b covers the CandidateId (printed text) half only.
3. **Site.** C′ puts the site on the implementation. #871 puts it on the plan, and #869 on the offer.
   C′ must follow main.

**What should wait for main:**

- **Everything in §2.** It is stated on #871 and #872 types. Writing it against `fee578ce` means
  rewriting it when #871 merges.
- **The `Entry` / `Offer.asks` use** waits for O1.
- **Choosing `claimId` as the plan's key** waits for Q-i3.
- **`AdmitsW2o` as the rule** waits for Q-w.

**What can be done now without waiting:** a research prototype of 2b and 2c against the #873 head
`e3aea6d0` (which contains #871 and #872), in a research directory.

## 4. Properties and negative controls for a later pre-registration

Properties. Each should be [proof], with axioms limited to `propext`, `Classical.choice` and
`Quot.sound`:

| id | statement | refuted if |
|---|---|---|
| C1 | `within_convCoords` (iff) | either direction fails for some list of words |
| C2 | B1 `claimRequirement_eq` | it needs anything beyond the id hypothesis, for example free `params` |
| C3 | B2 and B3: `Admits` at `req.evidence.toStatus` ⇒ `Plan.check … = .ok code` (with the other conjuncts) | not provable without an extra assumption on the claims |
| C4 | B4: admitted `proven` evidence gives `Fit.meets`' conclusion, with no `Realization` | it needs a `Realization` |
| C5 | 2a: a `Realization` with `DomainForm.sound` gives `provided … .Holds`. Then a single `proven` `Evidence` admits `useContract` when the bounds lie in its range and the accuracy implies the need's | the single-record admission fails on a fixture where `Fit` holds |
| C6 | tested never gives the statement: an `Admits … .tested` of a false `useContract` exists (P2-2 / P9 restated) | no such fixture can be built |
| C7 | nothing changed: `git diff` of `Realization.lean`, `Plan.lean` and `Assurance.lean` is empty; their axiom shards are unchanged | non-empty [code] |

Negative controls. Each needs a fixture where the truth is proved, not inferred from a rule:

| id | fixture | expected |
|---|---|---|
| N1 | another implementation under the **same subject** (EC already has this kind of control) | `Plan.check` passes and `Admits` refuses. So the converse of B3 is false, and EC is strictly stricter |
| N2 | the right evidence, but `p.claim ≠ claimId` | `Admits` holds and `Plan.check` refuses. The id hypothesis is necessary |
| N3 | `coords` from another convention | `Admits` refuses (`Serves.coords`) |
| N4 | bounds wider than the evidence range; the subject at the other site; parameters not `l.model.params` | refused; and C2 must fail for the free-parameter mutant |
| N5 | `env ≠ []` with an assumed-carrying claim | `Admits` (allowing) holds and `Plan.check` refuses. That is why `env := []` |
| N6 | weakest record decides: a true tested record of a weaker contract beside a proof | `Admits` refuses and `AdmitsW2o` admits. This records Rs-2 / Q-w rather than hiding it |
| N7 | a refuted record of an implied contract | both rules refuse |

Mutants, each to be killed:

- `claimId` that includes the accuracy (P10 returns or is masked);
- `useContract.accuracy := c.accuracy` (the provided accuracy instead of the need's);
- `convCoords` that drops a word;
- B2 with `Admits` replaced by `Witness` only (no weakest-record test).

## 5. Risks

1. **Two id sources.** `Plan.claim` (free text) and `claimId` meet only through a hypothesis
   that the plan's author must satisfy. They can drift silently until main removes `Plan.claim`.
2. **Churn.** #871, #872 and #873 are unmerged Drafts against a placed unit. Building now costs
   rebases. Building on `fee578ce` is wasted work.
3. **Triplicated range code.** `Within` and `intervalsSub` exist in `Plan`, EC and #873.
4. **Evidence is in-Lean only.** `Serves` compares functions by proof (EC `:307-310`). Records read
   from files cannot carry `impl` and `coords`. Persistent records need the ImplId digest
   (#869 Q-i1, Q-i2), which is not proved injective.
5. **The subject is the printed text.** `claimId` embeds it, so ids are long. A printer change
   invalidates every record. This is the same as `Plan` today, but now it also changes the id.
6. **Rs-2 stays.** With `Admits`, weaker same-range records still defeat stronger ones
   (over-refusal). Fixing it is Q-w, which the maintainer has not decided.
7. **The bridge assumes `claims = claims evs`.** Real `Plan.check` input can hold claims that come
   from no `Evidence`. Then B3 does not apply, and nothing says what EC would decide.
8. **Misreading.** Readers may take `Admits` as replacing `Plan.check`, or cite P1-b as showing C′
   is better. Neither holds.
9. **Placement.** `Realization` is a placed unit. Any temptation to "just add a field" (for
   example `subject` or `claim` back) reverses #871 and needs the maintainer.

## 6. Questions

**For the author:**

1. Do you accept that, after #871, C′ reduces to `Implementation` + `Contract` (from #871) +
   `useContract` + EC? That means dropping `Impl'.subject`, `Impl'.site`, `Link'.params` and
   `Contract'.claim` in favour of computed values.
2. Should the connection use EC's current rule `Admits`, keeping the assurance rule unchanged,
   with `AdmitsW2o` left as Q-w?
3. Is the tested-only candidate (no `Realization`) in scope now, or does it wait for O1's
   `Entry.proof : Option`?
4. Where should 2a live: in #881, or in a separate Draft after #871? And 2b/2c: a research
   prototype on `e3aea6d0` first?
5. Which concrete extensions motivate C′? This decides whether `errorDef` stays a `String` label
   and whether `env` is the place for execution conditions (Q-i5). Candidates: relative error,
   other error definitions, environments.

**For the authors of #869 and #871:**

1. When `Plan.claim` leaves (#871's "next step"), is a computed key acceptable? Is it EC's
   `claimId` (subject, error definition, parameters) or #869's EvidenceId (subject, contract kind)?
   This is Q-i3.
2. Will `Offer.asks` (O1) produce an `EvidenceContract`, such as `useContract`, or only an
   `Assurance.Requirement`?
3. Should `convCoords` and one shared `Within` / `intervalsSub` live in `Plan`, in #873's
   `Range`, or in EC?
4. How should an ImplId-keyed proof (#869 rule 6) be expressed as evidence: an EC contract whose
   subject is an ImplId, plus a CandidateId link requirement?
5. Does the issuing path C7 construct `EvidenceContract.Evidence` (with `sound` from 2a), or plain
   `Assurance.Claim`s?
