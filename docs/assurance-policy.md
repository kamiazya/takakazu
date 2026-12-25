# One assurance policy from candidate to generated code

This document describes the design that makes one explicit assurance policy apply at every step
from a realization offered as a candidate to the code generated for it: the evaluation of each
candidate, the selection, the check of the plan and the generation. It is design (C) of
[A selection that allows assumptions can choose a plan that `Plan.check` refuses](https://github.com/kamiazya/takakazu/issues/849).
The preregistration of the research that tests it is
[`research/assurance-policy/PREREGISTRATION.md`](../research/assurance-policy/PREREGISTRATION.md);
the state of the code it starts from is in
[`research/assurance-policy/CONTEXT.md`](../research/assurance-policy/CONTEXT.md).

## 1. The problem

A requirement of the assurance model asks two independent things of a claim: that its status
reach a level, and that it carry no assumption outside a list the requirement allows
(`Assurance.Requirement.SatisfiedAllowing`). `Assurance.check` allows none.
`Assurance.checkAllowing` allows the names that each `AllowingRequirement` lists.

The steps from a candidate to code read evidence under different rules:

- `Plan.check` (`Evidentc/Realization/Plan.lean`) checks `Plan.requirements`, the requirement on
  the chosen realization's own claim followed by the request's further requirements, with
  `Assurance.check`. Nothing is allowed.
- The selection with allowed assumptions (`selectWithAllowing`) checks a caller's
  `AllowingProfile` with `Assurance.checkAllowing`. A candidate's own requirements allow nothing
  there, but a requirement of the caller's profile may allow a name.
- The paths from a selection to a plan (`Offer.select`, `Offer.selectFeasible`) take a caller
  profile `p` that is separate from the request, and that `Plan.check` never reads.

**The counterexample.** A request has one further requirement: a claim `scale.reviewed` at
`proven` about the subject `review`. The only claim with that id is `proven`, about `review`,
and names the assumption `reviewModel`. Three realizations are offered: `direct`, `split` and
`fixed`, where `direct` ranks first.

- A selection whose caller profile asks the request's requirements and allows `reviewModel` on
  the further one chooses `direct`.
- The plan of `direct` is then refused by `Plan.check` on that further requirement, since
  `Plan.check` allows nothing.

The same requirement, on the same claims, is met at selection time and unmet at plan time. The
example as code is in
[`research/assurance-policy/CONTEXT.md`](../research/assurance-policy/CONTEXT.md).

**The silent case.** If the requirement that allows `reviewModel` is only in the caller's
selection profile and not in the request, `Plan.check` never reads it. The plan passes and code
is generated, while the choice rested on `reviewModel`. `AllowingRecord.adopted` records the
name, but `Plan.check`, `Plan.toRust?` and `Plan.toWgsl?` return only `Code`, so nothing beside
the generated function carries it.

## 2. Principles

1. **One judgement.** Whether evidence meets a requirement is decided only by
   `Evident.Verification.Assurance.checkAllowing`. `Assurance.check` is reached as its case with
   every list empty (`Assurance.checkAllowing_nil`, `Assurance.check_met_iff_checkAllowing_nil`).
   Evidentc calls these functions and defines no second test.
2. **One policy value.** The policy is written once, as an explicit argument. Candidate
   evaluation, selection, the plan check and generation read the same value. It is never a
   typeclass instance, and no argument has a default other than the empty lists.
3. **Nothing allowed by default.** Every allowed list is empty unless written. There is no
   wildcard.
4. **Allowances are scoped to one requirement.** A name allowed for one requirement is not
   allowed for another. The own claim of the realization is allowed an assumption only when the
   policy names it for the own claim.
5. **Mandatory requirements are shared; preferences are not.** The mandatory assurance
   requirements (the level of the own claim, the further requirements, and what each allows)
   are read by selection and by the plan check alike. Preferences and ranking (objectives, hard
   constraints on metrics, the tie rule) are the selection's `Quality.Requirement` and do not
   reach the plan.
6. **Strict entries stay strict.** `Plan.check`, `Plan.toRust?`, `Plan.toWgsl?` and `selectWith`
   keep their meaning. Each is the policy entry applied to the empty policy, so there is one body
   and their theorems become corollaries.
7. **What code rests on is recorded with the code.** The result of generation carries the policy
   it was checked under and, per requirement, the assumptions adopted.

## 3. Existing pieces and where each is reused

| Piece | Where it lives | Role in this design |
| --- | --- | --- |
| `Assurance.Requirement`, `Claim`, `Claim.carried`, `Domain` | `std/Evident/Verification/Assurance.lean` | unchanged; every requirement on the path is one of these with an allowed list |
| `AllowingRequirement`, `AllowingProfile` | same | the form of every requirement asked from evaluation to generation, own and further |
| `checkAllowing`, `mem_checkAllowing`, `checkAllowing_eq_nil_iff` | same | the one judgement, at selection and at plan time |
| `check`, `checkAllowing_nil`, `check_met_iff_checkAllowing_nil` | same | the strict entries are proved equal to the policy entries under the empty policy |
| `Requirement.SatisfiedAllowing` and its theorems: `.satisfiedLevel`, `.mono_allowed`, `not_satisfiedAllowing_of_not_allowed`, `_of_refuted`, `_of_assumed`, `_of_no_claim_about` | same | the proofs of properties 2, 5 and 6 |
| `Requirement.refusals`, `Refusal` | same | reasons that a refused plan or excluded candidate may carry |
| `checkAllowingComplete` | same | not used; named as the premise that closes one counterexample to property 6 |
| `Evidentc.Level`, `Further`, `Further.asks_guarantee` | `Evidentc/Claim.lean`, `Plan.lean` | mandatory levels are `proven` or `tested`; property 6 rests on this |
| `parseAllowingRequirement` (`claim@subject=level/a+b`) | `Evidentc/Claim.lean` | the printed form of an allowed list |
| `Plan.claimRequirement`, `Plan.requirements`, `Plan.code?`, `Lowering.range`, `subject` | `Plan.lean` | reused verbatim; the policy only adds a list to each requirement |
| `Plan.check`, `toRust?`, `toWgsl?` and their theorems | `Plan.lean` | kept as the strict entries, defined through `Plan.checkUnder`; theorems kept as corollaries |
| `Plan.admits`, `Plan.check_admits` | `Plan.lean` | generalised to `Plan.admitsUnder`; `admits` is its strict case |
| `Selection.Candidate`, `retarget`, the private `select`, `Record` | `Evidentc/Realization/Select.lean` | reused unchanged |
| `Candidate.own : Assurance.Profile` | `Select.lean` | reused unchanged: a candidate states its own requirements and no allowance |
| `Candidate.asked` | `Select.lean` | reused by the entries with a caller profile; it puts each own requirement in its form with one function `ofOwn`, so it cannot give the own requirements the lists of a policy by position. `Candidate.allowingProfileWith` (section 4.5) is the general form, and `asked ofOwn retargetAllowing p c` equals `c.allowingProfileWith (·.own.map ofOwn) p`. Its docstring, which calls it "the one construction of what a candidate is asked", is updated to say so in stage 2 |
| `selectWithAllowing`, `Candidate.allowingProfile`, `Candidate.factsAllowing`, `allowingVerdict`, `AllowingRecord`, `selectRecordAllowing_nil` | `Select.lean` | the selection body is shared with the policy path (section 4.5); `selectWith` is its strict case |
| `Candidate.adopted` | `Select.lean` | its list is computed by one shared function, `adoptedBy`, read by selection and generation |
| `Offer`, `Offer.toCandidate`, `Offer.ownRequirement_eq` | `Evidentc/Realization/Offer.lean` | reused unchanged |
| `Offer.chosen_supported_allowing` | `Offer.lean` | reused; the policy form is a new theorem beside it |
| `Offer.feasibleCandidate` | `Evidentc/Realization/Feasible.lean` | the one candidate builder, used by the policy path as `Offer.feasibleCandidate pol.request` |
| `Offer.selectFeasible`, `Offer.selectFeasible_ok` | `Feasible.lean` | kept with its caller profile and strict meaning; its body is shared with the policy path |

## 4. The policy type and where it goes

All of this is in `namespace Evidentc.Realization`, with `Evident.Verification` open.

### 4.1 The policy

```lean
/-- A further requirement of a use, with the assumptions it allows. -/
structure AllowingFurther extends Further where
  /-- The assumptions a claim read for this requirement may carry. Empty unless written. -/
  allowed : List String := []

/-- **The assurance policy of a use.** The mandatory assurance requirements and, for each, the
assumptions it allows. It is passed explicitly; it is not an instance, and its lists have no
default but `[]`. -/
structure Policy where
  /-- The level asked of the chosen realization's own claim. -/
  evidence : Level
  /-- The assumptions the chosen realization's own claim may carry. Empty unless written. -/
  ownAllowed : List String := []
  /-- The further requirements, each with what it allows. -/
  further : List AllowingFurther

/-- The request of the policy: its requirements without the allowed lists. -/
def Policy.request (pol : Policy) : Request :=
  { evidence := pol.evidence, further := pol.further.map (·.toFurther) }

/-- The strict policy of a request: every allowed list empty. The only policy obtained without
writing a name. -/
def Request.strict (req : Request) : Policy :=
  { evidence := req.evidence, further := req.further.map fun f => { toFurther := f } }

/-- Every allowed list of the policy is empty. -/
def Policy.Strict (pol : Policy) : Prop :=
  pol.ownAllowed = [] ∧ ∀ f ∈ pol.further, f.allowed = []

theorem Request.strict_request (req : Request) : req.strict.request = req
theorem Request.strict_Strict (req : Request) : req.strict.Strict
theorem Policy.eq_strict_of_Strict {pol : Policy} (h : pol.Strict) : pol = pol.request.strict
```

`Request` and `Further` are unchanged, so every value of the current code keeps its type and
meaning. A `Policy` adds nothing but lists, as issue #849 asks of (C). The type is a separate
name so that the value threaded through the pipeline is visibly the policy, and so that the
strict case (`Request.strict`) is a function that can be stated and tested.

### 4.2 Requirements of a plan under the policy

```lean
/-- What a plan requires under the policy: the own-claim requirement with `pol.ownAllowed`,
then each further requirement with its own list. -/
def Plan.policyRequirements (pol : Policy) (p : Plan m need) (l : Lowering conv p.chosen)
    (b : Bounds need conv) (code : Code) : Assurance.AllowingProfile :=
  { toRequirement := p.claimRequirement pol.request l b code, allowed := pol.ownAllowed } ::
    pol.further.map fun f => { toRequirement := f.requirement, allowed := f.allowed }

theorem Plan.policyRequirements_toRequirement :
    (p.policyRequirements pol l b code).map (·.toRequirement) =
      p.requirements pol.request l b code

theorem Plan.policyRequirements_strict (req : Request) :
    p.policyRequirements req.strict l b code =
      (p.requirements req l b code).map fun r => { toRequirement := r }
```

The second theorem is what lets `Assurance.checkAllowing_nil` turn every policy statement into
the current strict one.

### 4.3 What was adopted

One function computes the assumptions adopted, per requirement. It moves out of `Select` (where
`Candidate.adopted` is defined) into a small module that imports only the assurance
model, so that selection and generation read the same function.

```lean
/-- For each requirement of `p`, the assumptions that a claim it reads carries and that it
allows, each once. An over-approximation: it may list a name the verdict does not need, never
fewer than it needs. -/
def adoptedBy (cs : List Assurance.Claim) (p : Assurance.AllowingProfile) :
    List (Assurance.AllowingRequirement × List String) :=
  p.map fun r => (r, ((cs.filter r.toRequirement.reads).flatMap fun k =>
    k.carried.filter (r.allowed.contains ·)).eraseDups)

/-- All adopted names, each once. -/
def adoptedNames (a : List (Assurance.AllowingRequirement × List String)) : List String :=
  (a.flatMap (·.2)).eraseDups

-- After the move, the selection's list is the flat view of the same function:
theorem Candidate.adopted_eq (p : Assurance.AllowingProfile) (c : Candidate) :
    c.adopted p = adoptedNames (adoptedBy c.claims (c.allowingProfile p))
```

### 4.4 The plan check and generation

```lean
/-- The result of a plan that passed: the code, the policy it was checked under, and the
assumptions adopted for each requirement. -/
structure Generated where
  code : Code
  policy : Policy
  adopted : List (Assurance.AllowingRequirement × List String)

/-- **Check a plan under a policy.** As the current `Plan.check`, with `Assurance.checkAllowing`
on `Plan.policyRequirements` in place of `Assurance.check` on `Plan.requirements`. -/
def Plan.checkUnder (pol : Policy) (claims : List Assurance.Claim) (available : List Site)
    (p : Plan m need) (l : Lowering conv p.chosen) (b : Bounds need conv) (name : String) :
    Except (List Refusal) Generated :=
  let site := if available.contains p.chosen.site then [] else [.siteUnavailable p.chosen.site]
  match p.code? l name with
  | .error r => .error (site ++ [r])
  | .ok code =>
    let asked := p.policyRequirements pol l b code
    match site ++ (Assurance.checkAllowing claims asked).map (.unmetAssurance ·.toRequirement) with
    | [] => .ok { code, policy := pol, adopted := adoptedBy claims asked }
    | refusals => .error refusals

/-- The strict entry, kept: the policy entry under the strict policy of the request. -/
def Plan.check (req : Request) (claims : List Assurance.Claim) (available : List Site)
    (p : Plan m need) (l : Lowering conv p.chosen) (b : Bounds need conv) (name : String) :
    Except (List Refusal) Code :=
  (Plan.checkUnder req.strict claims available p l b name).map (·.code)

def Plan.toRustUnder? (pol : Policy) … : Except (List Refusal) (Rust.U32FnDef × Generated)
def Plan.toWgslUnder? (pol : Policy) … : Except (List Refusal) (Wgsl.U32FnDef × Generated)
-- `Plan.toRust?` and `Plan.toWgsl?` keep their signatures and are the strict cases.

/-- The test of a claim that does not depend on the printed text, under a policy. -/
def Plan.admitsUnder (pol : Policy) (p : Plan m need) (l : Lowering conv p.chosen)
    (b : Bounds need conv) (claim : Assurance.Claim) : Bool :=
  claim.id == p.chosen.claim && claim.subject.any (aboutSite p.chosen.site) &&
    pol.evidence.satisfiedBy claim.status && claim.carried.all (pol.ownAllowed.contains ·) &&
    match claim.domain with
    | some E => (l.range b.intervals).sub E
    | none => false
-- `Plan.admits req = Plan.admitsUnder req.strict`, and `Plan.check_admits` holds for both.
```

`Plan.check` has one body, that of `Plan.checkUnder`. This is not design (B): no second
judgement and no twin of the check exists. Every current theorem about `Plan.check`,
`Plan.toRust?` and `Plan.toWgsl?` is proved again, with its statement unchanged, from the
general theorem and `Plan.policyRequirements_strict` with `Assurance.checkAllowing_nil`.

### 4.5 Evaluation and selection

A candidate keeps `own : Assurance.Profile`: a candidate states requirements and no allowance.
Allowances enter the selection only through the `Policy` argument, so the policy is the one
place where a name is allowed. A hand-written `Candidate` cannot allow an assumption on its own
claims.

The functions that read the policy for the selection are private to `Feasible.lean`, the module
of `Offer.selectUnder`, and are used only there, on candidates built there by
`Offer.feasibleCandidate pol.request`.

```lean
/-- The allowed lists of the policy, in the order of the plan's requirements: the own claim's,
then each further requirement's. -/
private def Policy.lists (pol : Policy) : List (List String) :=
  pol.ownAllowed :: pol.further.map (·.allowed)

/-- `c.own` has the shape of the plan's requirements under `pol`: a first requirement about
`c.subject`, at `pol.evidence`, over a range; then exactly the further requirements of `pol`. -/
private def Policy.shaped (pol : Policy) (c : Candidate) : Bool :=
  match c.own with
  | r :: rs => r.subject == some c.subject && r.required == pol.evidence.toStatus &&
      r.domain.isSome && rs == pol.further.map (·.requirement)
  | [] => false

/-- Every list of the policy is empty, computed (`Policy.strict?_iff : pol.strict? ↔ pol.Strict`). -/
def Policy.strict? (pol : Policy) : Bool :=
  pol.ownAllowed.isEmpty && pol.further.all (·.allowed.isEmpty)

/-- The own requirements of `c` with the allowed lists of `pol`, when `c.own` has the shape of
the plan's requirements under `pol`; otherwise every list is empty. -/
private def Policy.allowOwn (pol : Policy) (c : Candidate) : Assurance.AllowingProfile :=
  if Policy.shaped pol c then
    (c.own.zip pol.lists).map fun (r, a) => { toRequirement := r, allowed := a }
  else c.own.map fun r => { toRequirement := r }

/-- What a candidate is asked, with its own requirements in the form `ownAllowing` gives them.
`Candidate.allowingProfile p c` is `c.allowingProfileWith (·.own.map lift) p`. -/
def Candidate.allowingProfileWith (ownAllowing : Candidate → Assurance.AllowingProfile)
    (p : Assurance.AllowingProfile) (c : Candidate) : Assurance.AllowingProfile :=
  ownAllowing c ++ p.map (retargetAllowing c.subject)

/-- Whether `ownAllowing` allows a name on some candidate's own requirements. Computed, never
passed in. -/
def allowsOwn (ownAllowing : Candidate → Assurance.AllowingProfile) (cs : List Candidate) : Bool :=
  cs.any fun c => (ownAllowing c).any (!·.allowed.isEmpty)

/-- **The one body of the selection with allowed assumptions.** `ownAllowing` puts the own
requirements in their allowing form. The record's strict view (`Record.profile`) is `some` only
when neither `p` nor `ownAllowing` on any candidate allows a name (`allowsOwn`). -/
def selectRecordWith (ownAllowing : Candidate → Assurance.AllowingProfile)
    (p : Assurance.AllowingProfile) (q : Quality.Requirement) (cs : List Candidate) : Record

def selectWithAllowingWith (ownAllowing : Candidate → Assurance.AllowingProfile)
    (p : Assurance.AllowingProfile) (q : Quality.Requirement) (cs : List Candidate) :
    AllowingRecord

-- The entries with a caller profile become the strict-own case, with their statements
-- unchanged, since `allowsOwn (·.own.map lift) cs = false` for every `cs`:
--   selectRecordAllowing p q cs = selectRecordWith (·.own.map lift) p q cs
--   selectWithAllowing  p q cs = selectWithAllowingWith (·.own.map lift) p q cs
--   selectWith p q cs = (selectWithAllowing (p.map lift) q cs).record   (selectRecordAllowing_nil)

/-- The derived candidates of the offers have the shape that `Policy.allowOwn` asks
(private, in `Feasible.lean`). -/
private theorem Offer.feasibleCandidate_allowOwn
    (hc : o.feasibleCandidate pol.request b claims available name = some c) :
    ∃ (hf : Fit need o.chosen) (code : Code),
      Plan.code? ⟨o.chosen, hf⟩ o.lowering name = .ok code ∧ c.claims = claims ∧
      pol.allowOwn c = Plan.policyRequirements pol ⟨o.chosen, hf⟩ o.lowering b code

/-- The result of a selection under a policy. -/
structure Offer.PolicySelected (m : α → Nat) (need : Need Site α)
    (conv : Convention need.interface) where
  offer : Offer m need conv
  policy : Policy
  record : Selection.AllowingRecord
  tieRule : Option TieRule

/-- One body for choosing an offer from a selection: the offer whose feasible candidate the
decision names, with the tie rule if one was applied. `Offer.selectFeasible` is it with
`selectWith p q`; `Offer.selectUnder` with the policy's record. -/
def Offer.selectFrom (decide : List Candidate → Selection.Decision) …

/-- **Select under the policy.** The candidates are `Offer.feasibleCandidate pol.request`; the
record is `selectWithAllowingWith (Policy.allowOwn pol) [] q`, with no caller profile, so
every requirement it asks is one that `Plan.checkUnder pol` asks, with the same list. `q` holds
the preferences and ranking only. -/
def Offer.selectUnder (pol : Policy) (q : Quality.Requirement) (b : Bounds need conv)
    (claims : List Assurance.Claim) (available : List Site) (name : String)
    (offers : List (Offer m need conv)) :
    Except Selection.Decision (Offer.PolicySelected m need conv)

/-- **From the offers to code, under one policy.** One policy, one claim list, one name, one
set of bounds and sites for both steps. -/
def Offer.generateUnder (pol : Policy) (q : Quality.Requirement) (b : Bounds need conv)
    (claims : List Assurance.Claim) (available : List Site) (name : String)
    (offers : List (Offer m need conv)) :
    Except (Selection.Decision ⊕ List Refusal) (Offer.PolicySelected m need conv × Generated)
```

There is one candidate builder (`Offer.feasibleCandidate`), one body for the selection with
allowed assumptions (`selectRecordWith`), and one body for taking a decision to an offer
(`Offer.selectFrom`). `Offer.select` and `Offer.selectFeasible` keep their caller profile and
their strict meaning; they are not the policy path. On the policy path there is no caller
profile: a requirement that must hold is put in the policy, and a preference goes in `q`.

**What remains open to a caller.** A selection can be built in other ways:
`selectWithAllowingWith` is public and takes any `ownAllowing`, `Offer.selectFrom` is public and
takes any `decide`, and `Offer.PolicySelected` is a public structure that anyone can build. So
an `Offer`, or an `Offer.PolicySelected`, can come from any `AllowingRecord`, with any names
allowed. What is guarded is code: the only entries that return `Code` or `Generated` are
`Plan.check`, `Plan.toRust?` and `Plan.toWgsl?`, which allow nothing, and `Plan.checkUnder pol`
and the `…Under` entries built on it, which allow exactly the lists of `pol`. An allowance
therefore reaches generated code only when it is written in the `Policy` that the plan is
checked under, whatever the selection that chose the offer allowed. `Offer.generateUnder`
checks under the same `pol` that it selected with, which is what P3 states.

**Statements that change: none.** This is a prediction that the trial tests, and any changed
statement falsifies it (prediction P1b of the preregistration). The definitions that may be
redefined through the shared bodies, and no others, are `Plan.check`, `Plan.admits`,
`Plan.toRust?`, `Plan.toWgsl?`,
`selectWith`, `Candidate.allowingProfile`, `Candidate.factsAllowing`, `Candidate.refusals`,
`Candidate.adopted`, `selectRecordAllowing`, `selectWithAllowing` and `Offer.selectFeasible`;
`recordProfile` is kept and is used inside `selectRecordWith`. Their proofs may change; the
statements of their theorems and every `#guard` that reads them do not. A theorem proved by
`rfl` whose statement repeats the old definition text is re-proved by unfolding the new one. If
a statement must change, that is a change of meaning, and it is put to the maintainer as such.

### 4.6 Where the policy goes, in one table

| Step | Entry | Reads the policy through |
| --- | --- | --- |
| Candidate evaluation | `Offer.feasibleCandidate pol.request` | `own` is `Plan.requirements pol.request`, the requirements of `Plan.policyRequirements pol` |
| Selection | `selectWithAllowingWith (Policy.allowOwn pol) [] q` inside `Offer.selectUnder pol` | `Policy.allowOwn pol`, equal to `Plan.policyRequirements pol` on derived candidates |
| Plan check | `Plan.checkUnder pol` | `Plan.policyRequirements pol` |
| Generation | `Plan.toRustUnder? pol`, `Plan.toWgslUnder? pol`, `Offer.generateUnder pol` | the `Generated` of `Plan.checkUnder pol` |

Every row asks the requirements of `Plan.policyRequirements pol`, each with the list the policy
gives it (`Offer.feasibleCandidate_allowOwn` for the first two rows), and judges them with
`Assurance.checkAllowing`.

## 5. Transition, keeping the meaning of (A)

**Stage 1 (meaning of A).** No entry honours an allowance on a path to code.

- `Plan.check` stays strict. `Offer.select` and `Offer.selectFeasible` keep the plain
  `Assurance.Profile`.
- `selectWithAllowing` is documented as a diagnostic: "what would be chosen if these names were
  allowed". No function takes an `AllowingRecord` to an `Offer`, a `Plan` or `Code`.
- The #849 example is kept as a pinned limit: a `#guard` that the hand composition is refused at
  plan time, with a twin that must fail.
- Selection allows an assumption only when the caller writes it in an `AllowingProfile`.
- The silent case is pinned as a limit too: a `#guard` that a selection whose caller profile
  alone allows `reviewModel`, on a requirement the request does not have, chooses `direct`, and
  that the strict `Plan.check` then returns code with nothing recorded; with a twin that must
  fail. No function composes the two in stage 1.

**Stage 2 (C), one change of meaning.** Stage 2 is a separate decision of the maintainer, taken
after stage 1 and after the trial of the preregistration. Stage 1 does not commit to it.

Stage 2 changes the placed units `realization-plan/check` and `realization-selection/select`.
Each change goes through [Updating a placed unit](placement-policy.md#updating-a-placed-unit):
the pull request states the change kind of each change, declaration by declaration, against
the responsibility of reference of each unit. The new public declarations are of kind 4 only
where they stay within that responsibility, and the redefinitions of kind 5a only where every
input accepted before keeps its meaning. A change that extends a unit's responsibility (kind
5b), such as a plan check that adopts allowed assumptions if the responsibility of reference
does not include it, is not an update: it is a change to the policy, put to the maintainer and
approved on its own before the code that relies on it. An update changes the files of one
unit only (placement policy, "Updating a placed unit"), so stage 2 is two update pull
requests, one per unit, the plan check first.

1. Add `AllowingFurther`, `Policy`, `Request.strict`, `Plan.policyRequirements`, `adoptedBy`,
   `Generated`, `Plan.checkUnder`, `Plan.admitsUnder`.
2. Redefine `Plan.check`, `Plan.admits`, `Plan.toRust?` and `Plan.toWgsl?` as their strict
   cases. Re-prove every current theorem with its statement unchanged.
3. Add `Policy.allowOwn`, `Candidate.allowingProfileWith`, `allowsOwn`, `selectRecordWith`,
   `selectWithAllowingWith` and `Offer.selectFrom`, and redefine the selection entries with
   allowed assumptions and `Offer.selectFeasible` through them. `Candidate.own` keeps its type.
4. Redefine `selectWith` as the strict case of `selectWithAllowing`.
5. Add `Offer.PolicySelected`, `Offer.selectUnder`, `Offer.generateUnder`, with the theorems of
   section 7.
6. Turn the #849 example into a positive one under `Offer.generateUnder`: `direct` is chosen
   and its code is returned, with `reviewModel` adopted for `reviewedAbout`. The stage 1 guard
   stays, since the hand composition through the strict `Plan.check` is still refused.

After stage 2 a caller who writes no `Policy` gets exactly the meaning of stage 1. Allowances
reach code only through an explicitly written `Policy` on the `…Under` entries.

## 6. The record

The selection record (`Selection.AllowingRecord`) and the generation result
(`Generated`) state the same two things, so that a reader can trace both what was allowed and
what was used:

| Field | Selection (`AllowingRecord`) | Generation (`Generated`) | Meaning |
| --- | --- | --- | --- |
| policy | `Offer.PolicySelected.policy`; `AllowingRecord.profile` is the caller profile, empty on the policy path | `policy` | what each requirement allowed, as written |
| adopted | `adopted : Option (String × List String)` | `adopted : List (AllowingRequirement × List String)` | per requirement, the allowed names that a claim it reads carries |
| strict view | `record.profile`, `none` when the caller profile or the policy allows a name (`selectRecordAllowing_profile_eq_none_iff`; `Offer.selectUnder_profile`) | none; a strict `Generated` has every adopted list empty | a reader of the strict view alone never sees a conditional result as unconditional |

The record keeps the adopted names per requirement, not only as one flat list, so a name allowed
for a further requirement is never read as allowed for the own claim.

On the policy path the caller profile is empty, so `recordProfile` alone would state `some []`,
"nothing allowed", while the own requirements allow names. `selectRecordWith` therefore also
reads `allowsOwn ownAllowing cs`, computed from the own requirements it asks. On the policy
path the chosen candidate is a derived one, whose lists are the policy's
(`Offer.feasibleCandidate_allowOwn`), so the strict view is `some []` exactly when the policy is
strict. The statement needs the selection to succeed, since only then is a candidate known to
be derived and shaped:

```lean
theorem Offer.selectUnder_profile
    (h : Offer.selectUnder pol q b claims available name offers = .ok s) :
    s.record.record.profile = some [] ↔ pol.Strict
theorem Offer.selectUnder_policy
    (h : Offer.selectUnder pol q b claims available name offers = .ok s) : s.policy = pol
```

**Printed form.** When a record is printed, an allowed list is written as in
`parseAllowingRequirement` (`claim@subject=level/a+b`) and the adopted names under the key
`assumptions`, the key that the derived claim of `experiments/assumed-ops` already prints.
Which of the options of
[Assumptions are lost when a claim's status is read alone](https://github.com/kamiazya/takakazu/issues/804)
a manifest uses is decided there. This design gives that question one source (`Generated.adopted`)
and asks of any format what #804 already requires of option (a): the key is always written, an
empty list included, and its absence is read as "not known" and refused, so that deleting it
cannot make a result look unconditional.

## 7. Properties

Below, `pol` is a policy, `claims` one list of claims, `available` one list of sites, `b` one
set of bounds and `name` one function name, the same at every step. Each property is a
candidate for a proof; where a statement cannot hold in general, the counterexample and the
premise it needs follow it.

### P1. The empty policy is the existing strict check

```lean
theorem Plan.checkUnder_strict (req : Request) :
    (Plan.checkUnder req.strict claims available p l b name).map (·.code) =
      PlanV0.check req claims available p l b name
-- `PlanV0.check` is the strict check as it is before this change, copied verbatim into the
-- research package of the trial as a reference. It is never added to the library.

theorem Plan.checkUnder_strict_adopted (req : Request)
    (h : Plan.checkUnder req.strict claims available p l b name = .ok g) :
    ∀ e ∈ g.adopted, e.2 = []

theorem selectWith_eq (p : Assurance.Profile) (q : Quality.Requirement) (ks : List Candidate) :
    selectWith p q ks = (selectWithAllowing (p.map fun r => { toRequirement := r }) q ks).record

theorem Offer.selectUnder_strict (req : Request) :
    (Offer.selectUnder req.strict q b claims available name offers).map (·.offer) =
      (Offer.selectFeasible req b claims available name [] q offers).map (·.offer)
```

Every theorem of the modules `Plan`, `Select`, `SelectControls`, `Offer`, `Feasible`,
`Examples`, `OfferExamples`, `FeasibleExamples`, `Negative` and `SelectChecks` holds with its
statement unchanged, and every `#guard` of them holds (section 4.5 lists the
redefined definitions). Since `allowsOwn` is false for lifted own requirements, the strict
view of every record on the existing entries is unchanged too.

### P2. No assumption outside the policy is adopted

```lean
theorem Plan.checkUnder_adopted_allowed
    (h : Plan.checkUnder pol claims available p l b name = .ok g) :
    (∀ e ∈ g.adopted, e.1 ∈ p.policyRequirements pol l b g.code ∧ ∀ a ∈ e.2, a ∈ e.1.allowed) ∧
    ∀ r ∈ p.policyRequirements pol l b g.code, r.toRequirement.SatisfiedAllowing r.allowed claims

-- Scope: the own claim adopts only names of `pol.ownAllowed`.
theorem Plan.checkUnder_own_adopted
    (h : Plan.checkUnder pol claims available p l b name = .ok g) :
    ∀ a ∈ (g.adopted.head?.map (·.2)).getD [], a ∈ pol.ownAllowed
```

Holds relative to `Claim.carried`. Counterexample to a reading beyond it: a claim written by
hand as `proven` with `assumptions := []` whose evidence in fact rests on `h`. Nothing reads its
premises, so `h` is used and never adopted. Premise: the assumption list of each claim is
complete, and so, recursively, is that of every claim it rests on, as each issuer states; or each
claim on the way was made by `derive` or `deriveUnder` from claims that meet this premise.

### P3. Selected under a policy is not refused at plan time on assurance

```lean
theorem Offer.selectUnder_check
    (h : Offer.selectUnder pol q b claims available name offers = .ok s) :
    s.policy = pol ∧ s.offer ∈ offers ∧
    ∃ (hf : Fit need s.offer.chosen) (g : Generated), s.offer.fit = .fits hf ∧
      Plan.checkUnder pol claims available ⟨s.offer.chosen, hf⟩ s.offer.lowering b name = .ok g

-- The per-requirement form, for a candidate admitted without being chosen. By the private
-- `Offer.feasibleCandidate_allowOwn`, `hm` is the verdict the selection gives `c`:
theorem Offer.feasibleCandidate_no_unmetAssurance
    (hc : o.feasibleCandidate pol.request b claims available name = some c)
    (hcode : Plan.code? ⟨o.chosen, f⟩ o.lowering name = .ok code)
    (hm : Assurance.checkAllowing claims
      (Plan.policyRequirements pol ⟨o.chosen, f⟩ o.lowering b code) = []) (hf : o.fit = .fits f) :
    ∀ rs, Plan.checkUnder pol claims available ⟨o.chosen, f⟩ o.lowering b name = .error rs →
      ∀ r ∈ rs, ∀ q, r ≠ .unmetAssurance q
```

Holds under its premises, which are the counterexamples when dropped:

- the #849 example: `selectWithAllowing` under one profile, then the strict `Plan.check`. Two
  policies, not one;
- the silent case: a caller profile that `Plan.check` does not read. `Offer.selectUnder` has no
  caller profile;
- different claim lists at the two steps (the problem of
  [Selection and plan need different claim sets](https://github.com/kamiazya/takakazu/issues/843));
- a hand-written candidate with `own = []`: chosen on a claim about another realization's code,
  refused at plan time. Premise: the candidates are those of
  `Offer.feasibleCandidate pol.request`;
- a different `name` or `b` at plan time: the subject or the range of the own requirement
  differs.

### P4. The adopted assumptions reach the generated result

```lean
theorem Offer.generateUnder_adopted
    (h : Offer.generateUnder pol q b claims available name offers = .ok (s, g)) :
    g.policy = pol ∧ g.policy = s.policy ∧
    s.record.adopted = some (s.offer.chosen.name, adoptedNames g.adopted) ∧
    (∀ e ∈ g.adopted, e.1.toRequirement.SatisfiedAllowing e.2 claims) ∧
    ((∀ e ∈ g.adopted, e.2 = []) →
      Assurance.check claims (g.adopted.map (·.1.toRequirement)) = .met)

theorem Plan.toRustUnder?_adopted
    (h : Plan.toRustUnder? pol claims available p l b name = .ok (f, g)) :
    g.code = .rust f ∧ Plan.checkUnder pol claims available p l b name = .ok g
```

The converse of the last conjunct of the first theorem does not hold: `adoptedBy` is an
over-approximation, so a claim over another range than the serving one can put a name in the
record although the plain check is met. The record never lists fewer names than the verdict
needs. Beyond `Generated`, the property depends on the printed form (section 6) and is not a
theorem of this design.

### P5. No evidence of another realization or another input range

```lean
theorem Plan.checkUnder_evidence
    (h : Plan.checkUnder pol claims available p l b name = .ok g) :
    ∃ k ∈ claims, k.id = p.chosen.claim ∧
      k.subject = some (subject p.chosen.site g.code.print) ∧
      pol.evidence.toStatus ≤ k.status ∧ (∀ a ∈ k.carried, a ∈ pol.ownAllowed) ∧
      (k.status = .proven ∨ k.status = .tested) ∧
      ∃ E, k.domain = some E ∧ (l.range b.intervals).sub E = true ∧
        ∀ x : need.interface.ρ, need.space (need.interface.readIn x) →
          E.Holds (assignment l.model.params (conv.args x))

theorem Plan.checkUnder_foreign {code : Code}
    (h : ∀ k ∈ claims, k.id = p.chosen.claim →
      k.subject ≠ some (subject p.chosen.site code.print) ∨
      (p.claimRequirement pol.request l b code).covers k = false) :
    ∀ g, Plan.checkUnder pol claims available p l b name = .ok g → g.code ≠ code
```

Counterexamples, with the premise each needs:

- *The id is a convention.* A claim issued with `split`'s id about the text generated for
  another realization lets that plan pass (the impostor of `OfferExamples`). Premise: the issuer
  binds the id to the realization. The subject still fixes the text.
- *The range of an allowed assumption is not read.* A claim over `[0, 10]` carrying an allowed
  `h` meets a requirement over `[0, 10]` when `h` is only established over `[0, 5]`.
  `checkAllowing` reads no record of `h`. Premise: the caller's contract of the selection with
  allowed assumptions (the assumption holds on the requirement's subject and whole range), or a
  stricter check such as
  [a stricter check of the allowed assumptions](https://github.com/kamiazya/takakazu/pull/816).
- *Further requirements are not bound to the code.* A further requirement about the subject
  `review` is met by any claim about `review`, whichever realization is chosen. This is the
  requirer's statement and is out of the property's scope.

### P6. A refutation or missing evidence is never assurance

```lean
theorem Plan.checkUnder_not_refuted
    (h : Plan.checkUnder pol claims available p l b name = .ok g) :
    ∀ r ∈ p.policyRequirements pol l b g.code, ∀ k ∈ claims,
      r.toRequirement.Refutes k → False

theorem Plan.checkUnder_no_claim {code : Code}
    (h : ∀ k ∈ claims, ¬ (p.claimRequirement pol.request l b code).Reads k) :
    ∀ g, Plan.checkUnder pol claims available p l b name = .ok g → g.code ≠ code

theorem Plan.checkUnder_level
    (h : Plan.checkUnder pol claims available p l b name = .ok g) :
    ∀ r ∈ p.policyRequirements pol l b g.code, r.toRequirement.SatisfiedLevel claims
```

The first follows from `Further.asks_guarantee` and `Level`: no mandatory requirement asks
`refuted`. The third says that allowing names never lowers the level
(`Requirement.SatisfiedAllowing.satisfiedLevel`). Counterexamples, with their premises:

- *A requirement for `refuted` or `unknown`.* Met by a `refuted` or an `unknown` claim (the
  table in the module documentation of `Assurance`). A caller's `Assurance.Profile` can ask it;
  `Policy` cannot. Premise: every mandatory level is an `Evidentc.Level`.
- *A refuted record is left out.* Deleting it turns unmet into met
  (`Requirement.satisfied_of_refutation_deleted`). Premise: the claims are complete, or the check
  is against an inventory (`checkAllowingComplete`), which this design does not use.
- *An allowed name with no record at all.* A `proven` claim carrying an allowed `h` is accepted
  when no claim in the list has the id `h` (case 5 of #816). `checkAllowing` reads no record of
  an allowed name. Premise: the caller's contract, or the stricter check of #816.
- *A refutation of the allowed assumption itself.* A `proven` claim carrying an allowed `h` is
  accepted while a `refuted` record with id `h` is in the same list; `checkAllowing` does not
  look up `h`. Premise: the caller's contract, or the stricter check of #816.
- A refuted claim over a range that is provably disjoint from the asked one does not apply. It
  is about other inputs, and is not a counterexample.

## 8. Out of scope

- What a policy contains beyond allowed lists: status floors per requirement, axioms,
  provenance (the wider question of
  [There is no single assurance policy](https://github.com/kamiazya/takakazu/issues/784)).
- Preferences that read evidence, such as "prefer `proven` to `tested`". Ranking by evidence
  would be a second reading of claims; such a preference needs its own design.
- Whether an allowed assumption holds, which proposition its name denotes, and over which
  subject and range it was established. These stay the caller's obligation.
- The stricter check of #816, inventories of claims, and refutations read by range.
- The manifest format (#804) and how claims are issued and read from files.
- Capabilities other than the site, and claim sets that differ between selection and plan
  (#843).

## 9. Relation to other work

- **#849.** This is its design (C), with the decisions: no twin path (B), one body per step
  through `Assurance.check` and `checkAllowing`, the default allows nothing, own-claim
  allowances only when written, mandatory requirements shared, `Plan.check` kept as the strict
  entry, and the stage of (A) first.
- **#829** (selection with allowed assumptions). Its selection body becomes
  `selectRecordWith`, shared with the policy path; `selectWithAllowing` and
  `Candidate.allowingProfile` keep their statements as its strict-own case, and
  `Candidate.adopted` becomes the flat view of `adoptedBy`. Its caller's contract stays the
  premise of P5 and P6.
- **#816** (stricter check). Not a dependency. Stage 2 makes a generation path
  that uses allowed assumptions part of the product, which is the first of its re-evaluation
  conditions. Since there is one call of `checkAllowing` per step, a later change to the
  check is one change.
- **#797** recorded that a plan adopting a proof under named assumptions must carry the allowed
  assumptions and call `checkAllowing`. This design puts them in the policy instead of the
  `Need`, which states no assurance.
- **#804.** `Generated.adopted` is the single source of the names that a printed record must keep.
  The format stays its decision; section 6 states what any format must keep.
- **#828**, **#847** and **#848** give the candidates derived from offers, the feasible
  selection and the own requirements asked on every selection path. The policy path is built on
  them.
