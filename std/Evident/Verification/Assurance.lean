-- SPDX-License-Identifier: MIT OR Apache-2.0

/-!
# Assurance: claims, their statuses, and requirement profiles

A claim is one property of a generated artifact, with a status that records the evidence
for it. A user rarely needs one claim: they need a conclusion built from several claims,
and they need to know whether a set of claims meets their requirements. This module
defines:

* `Status`, the statuses, and the precedence `a ≤ b` ("`b` is at least as strong as
  `a`"), a partial order that is not total (`Status.not_total`);
* `Claim`, a claim with the ids of its premises and its named assumptions;
* `combineStatus`, `combineAssumptions` and `derive`, the conclusion of a step from
  premise claims;
* `Requirement`, `Profile` and `check`, the check of a set of claims against a profile. The
  check is strict: a requirement states a level, and `check` allows no assumption, so a claim
  that carries one (`Claim.carried`: a named assumption, or its own id when it is `assumed`)
  meets no requirement under it (the section "The level and the allowed assumptions" below);
* `Inventory` and `checkComplete`, the same check against the issuer's count of the records
  for each id, which detects a removed record (the section "Completeness against an
  inventory" below);
* `Support` and `Conclusion`, a conclusion with several independent supports (a proof
  under named assumptions, a test on a stated range), `deriveSupports`, and
  `SupportRequirement` and `checkSupports`, the check of conclusions against a profile
  (the section "Supports" below, with its own list of theorems), and `checkSupportsComplete`,
  that check against an inventory of supports;
* `Requirement.SatisfiedAllowing`, `AllowingRequirement` and `checkAllowing`, the check of
  claims against requirements that each state which assumptions a claim may carry (the section
  "Requirements with allowed assumptions" below, with its own list of theorems), and
  `Requirement.refusals`, the reasons why a requirement is not met, which tell a level that is
  not reached from an assumption that is not allowed;
* `combineStatusUnder`, `deriveUnder` and `Claim.flatStatus`, the conclusion of a step whose
  `assumed` premises are read as names and not as a level (the section "Derivation under named
  assumptions" below, with its own list of theorems and limits).

## Derivation under named assumptions, in short

`derive` counts an `assumed` premise twice: in the status of the conclusion, by the meet, and
as a named assumption. Tested evidence that relies on a named assumption is then `unknown`.
`deriveUnder` counts it once, as a name: the status is the meet of the statuses of the other
premises, and the assumptions are those of `derive`. `derive` is unchanged, and it is the
flattened view of `deriveUnder`: never stronger (`combineStatus_le_combineStatusUnder`), and
what `Claim.flatStatus` reads from the conclusion of `deriveUnder` when every premise that names
an assumption is `assumed` (`flatStatus_deriveUnder`; without that, at most it:
`flatStatus_deriveUnder_le`). Two properties are proven:

* the assumptions are kept while the level is handled: the conclusion carries exactly what its
  premises carry (`mem_deriveUnder_carried`), and, with at least one premise, its status is the
  strongest that no premise other than an `assumed` one is below (`le_combineStatusUnder_iff`);
  for no premise it is `unknown`;
* an assumption that is not allowed is never an unconditional guarantee: the plain `check`
  refuses the conclusion when a premise carries an assumption
  (`Requirement.not_satisfied_deriveUnder`), `checkAllowing` refuses it when a premise carries
  one outside the allowed list (`Requirement.not_satisfiedAllowing_deriveUnder`), and what is
  allowed never raises the level (`Requirement.SatisfiedAllowing.le_premise_of_deriveUnder`,
  `Requirement.satisfiedAllowing_deriveUnder_iff`).

Limits. The status of a conclusion of `deriveUnder`, read alone, is not a guarantee: the
level-only reading (`Requirement.SatisfiedLevel`, `Requirement.holdsLevel`) accepts the
conclusion "`proven`, under `h`" at the level `proven`, and `derive` applied to such a
conclusion keeps `proven` or `tested` with the names. `check` and `checkAllowing` are the
readings that are guarantees. A manifest of evidentc has no field for assumptions, so a claim
built with `deriveUnder` must not be written to a manifest by its status alone: write
`Claim.flatStatus`, or check the claim with `checkAllowing`; nothing here enforces that.
`deriveFromUnder` reads every claim with a named id, so a refuted record of a premise is not
hidden by another record with its id; `deriveFrom` still reads the first. An assumption is a
string, and nothing checks that an allowed name denotes the assumption that the reader has in
mind. Removing a refuted premise raises the status of the conclusion, as for `derive`.

## The level and the allowed assumptions

A requirement asks two independent things of every claim with its id: that its status reach a
level, and that it carry no assumption outside a list that the requirement allows. `check`
allows none; `checkAllowing` allows exactly the names that each requirement lists. Asking for
the level `assumed` allows no assumption: under `check`, a claim whose status is `assumed`
carries its own id, so it meets no requirement, one for `assumed`, `unknown` or `refuted`
included (`Requirement.not_satisfied_of_assumed`).

The table below is computed (the `#guard`s on `tableRow` at the end of this file). A row is one
claim with the id `x`: its status, and whether it names the assumption `h`. A column is the
level required. Each cell has four marks, for the allowed lists `[]` (the plain `check`), `[h]`,
`[x]` and `[h, x]` in this order: `+` met, `-` not met.

| claim `x`            | `proven` | `tested` | `assumed` | `unknown` | `refuted` |
| -------------------- | -------- | -------- | --------- | --------- | --------- |
| `proven`, no name    | `++++`   | `++++`   | `++++`    | `++++`    | `++++`    |
| `proven`, names `h`  | `-+-+`   | `-+-+`   | `-+-+`    | `-+-+`    | `-+-+`    |
| `tested`, no name    | `----`   | `++++`   | `----`    | `++++`    | `++++`    |
| `tested`, names `h`  | `----`   | `-+-+`   | `----`    | `-+-+`    | `-+-+`    |
| `assumed`, no name   | `----`   | `----`   | `--++`    | `--++`    | `--++`    |
| `assumed`, names `h` | `----`   | `----`   | `---+`    | `---+`    | `---+`    |
| `unknown`, no name   | `----`   | `----`   | `----`    | `++++`    | `++++`    |
| `unknown`, names `h` | `----`   | `----`   | `----`    | `-+-+`    | `-+-+`    |
| `refuted`, no name   | `----`   | `----`   | `----`    | `----`    | `++++`    |
| `refuted`, names `h` | `----`   | `----`   | `----`    | `----`    | `-+-+`    |

The last two columns follow from the order of the levels, which has `refuted` at the bottom, and
they can surprise. Under the plain `check`, a requirement of the level `refuted` is met by every
claim that carries nothing, a `refuted` claim that names no assumption included: it asks for no
evidence. A requirement of the level `unknown` is met by the `proven`, `tested` and `unknown`
claims that name no assumption. An `assumed` claim meets neither: it carries its own id.

Three readings of the table:

* *level `assumed`, allowed `[x]`* is how a named assumption is accepted. The claim
  `rust_f32_is_ieee_binary32`, taken from a language reference, has the status `assumed`; the
  requirement that accepts it names it: level `assumed`, allowed `[rust_f32_is_ieee_binary32]`;
* *level `proven`, allowed `[h]`* is a proof that rests on `h`: an error bound proven under the
  assumption `rust_f32_is_ieee_binary32` meets "`proven`, allowing
  `rust_f32_is_ieee_binary32`", and does not meet "`proven`" alone;
* *level `assumed`, nothing allowed* accepts only what needs no assumption: a `proven` claim
  that names none. It does not accept an `assumed` claim.

The level alone, without the assumptions, is `Requirement.SatisfiedLevel`. No check uses it; it
states what `check` adds to it (`Requirement.Satisfied.satisfiedLevel`) and when the two agree
(`Requirement.satisfied_iff_satisfiedLevel`). It is not a guarantee on its own: it accepts a
claim that is `proven` or `tested` under a named assumption, as a conclusion of `deriveUnder`
can be.

Migration from a `check` that compared statuses only. These uses change verdict, from met to
unmet: a requirement for the level `assumed`, `unknown` or `refuted` that an `assumed` claim
met (an `assumed` claim now meets no level under `check`), and a requirement, at any level, met
by a claim that names assumptions. Each is written with `checkAllowing`, naming what is
accepted. The theorem `Requirement.SatisfiedAllowing.satisfied` is removed, since it is false
for the strict `Requirement.Satisfied`; its replacement is
`Requirement.SatisfiedAllowing.satisfiedLevel`.

What is proven, by theorem:

* the precedence is a partial order and not total: `Status.le_refl`, `Status.le_trans`,
  `Status.le_antisymm`, `Status.not_total`;
* a conclusion is never stronger than any premise, and it is the strongest status with
  that property: `combineStatus_le`, `le_combineStatus`;
* a conclusion carries every assumption of its premises, and the id of every `assumed`
  premise: `combineAssumptions_superset`, `combineAssumptions_assumed`;
* a refuted premise makes the conclusion refuted: `combineStatus_refuted`;
* the check is sound and complete: `check_met_iff`, `check_unmet_iff`;
* the check allows no assumption: a claim with the id of a requirement that is `assumed`, or
  that names an assumption, fails it whatever the level required
  (`Requirement.not_satisfied_of_assumed`, `Requirement.not_satisfied_of_assumptions`); it is
  `checkAllowing` with nothing allowed (`Requirement.satisfied_iff_satisfiedAllowing_nil`,
  `checkAllowing_nil`, `check_met_iff_checkAllowing_nil`), so what it accepts is accepted under
  every allowed list (`Requirement.Satisfied.satisfiedAllowing`); it is at most as permissive as
  the level alone (`Requirement.Satisfied.satisfiedLevel`), and the same when no claim with the
  id carries an assumption (`Requirement.satisfied_iff_satisfiedLevel`);
* strengthening evidence never turns "met" into "unmet": `check_mono`, `checkAllowing_mono`,
  where a stronger claim has a status at least as strong and carries no assumption that the
  weaker did not (`Strengthened`). The plain check needs less: only of a claim that carries
  nothing, that what replaces it carries nothing and is at least as strong
  (`StrengthenedPlain`, `check_mono_plain`; implied by `Strengthened`: `Strengthened.plain`),
  and for one claim that is necessary (`StrengthenedPlain.of_satisfied_imp`). It is not enough
  for `checkAllowing` (an `example` at the end of this file);
* a requirement reads every claim with its id, so the verdict does not depend on the order of
  the claims (`Requirement.satisfied_perm`, `check_perm`) and a refuted claim with the id
  fails the requirement (`Requirement.not_satisfied_of_refuted`); this is at most as
  permissive as reading the first claim with the id
  (`Requirement.Satisfied.satisfiedFirst`), and the same when ids are pairwise distinct
  (`Requirement.satisfied_iff_satisfiedFirst`);
* the check against an inventory is sound and complete (`checkComplete_met_iff`,
  `checkSupportsComplete_eq_nil_iff`), and against an inventory that the full records match,
  removing claims or supports never turns "unmet" into "met"
  (`Requirement.SatisfiedComplete.of_sublist`, `checkComplete_of_sublist`,
  `SupportRequirement.SatisfiedComplete.of_sublist`);
* a requirement read with its allowed assumptions is at most as permissive as its level alone
  (`Requirement.SatisfiedAllowing.satisfiedLevel`), and a claim that carries an assumption
  outside the list fails it whatever its status
  (`Requirement.not_satisfiedAllowing_of_not_allowed`);
* a requirement has no reason of refusal exactly when it is met
  (`Requirement.refusals_eq_nil_iff`, `Requirement.refusals_nil_eq_nil_iff`), the reasons
  do not depend on the order of the claims, up to their own order (`Requirement.refusals_perm`),
  and each reason is reported exactly when it applies (`Requirement.noClaim_mem_refusals`,
  `Requirement.level_mem_refusals`, `Requirement.assumptions_mem_refusals`): a level that is
  not reached is reported also when the assumptions of that claim are not allowed;
* the check against an inventory does not depend on the order of the claims
  (`checkComplete_perm`), and the check with allowed assumptions has an inventory form
  (`checkAllowingComplete`) under which removing claims never turns "unmet" into "met"
  (`Requirement.SatisfiedAllowingComplete.of_sublist`, `checkAllowingComplete_of_sublist`).

What is not proven, and is false without an inventory: that removing claims never turns
"unmet" into "met" (`Requirement.satisfied_of_refutation_deleted`).

Security propositions (threats and the propositions that rule them out inside the model):

* *Silent weakening of a requirement.* `check` takes the profile as data and has no
  default: each requirement is compared with its own `required` status
  (`Requirement.Satisfied`), and every requirement that is not satisfied is reported
  (`check_unmet_of_not_satisfied`). A conclusion with a premise below a required status
  is itself below it (`no_silent_weakening`), so it cannot meet that requirement.
* *A guarantee accepted without its conditions.* `check` accepts no claim that carries an
  assumption (`Requirement.not_satisfied_of_assumed`,
  `Requirement.not_satisfied_of_assumptions`); an assumption is accepted only by a requirement
  that names it (`Requirement.not_satisfiedAllowing_of_not_allowed`).
* *An assumption disappearing on the way to a conclusion.* `combineAssumptions_superset`
  and `combineAssumptions_assumed`.
* *A refuted premise hidden behind a conclusion.* `combineStatus_refuted`.
* *A refuted claim hidden behind another claim with the same id.*
  `Requirement.not_satisfied_of_refuted`, `Requirement.satisfied_perm`.
* *A refuted claim or support removed from the records.* Detected only against an inventory
  that the issuer issued with the records: `Requirement.SatisfiedComplete.of_sublist`,
  `SupportRequirement.SatisfiedComplete.of_sublist`.

What the model does not contain: whether a claim's evidence is what its status says
(that a theorem exists, that a test ran) is outside it, and so is the meaning of a
claim's scope. A tested claim's range is text in its scope and is not combined. The integrity
of an inventory (that it was not changed together with the records) is outside it too. A
conclusion is still read as the first with its id: that the ids of conclusions are unique is
a convention that the check of supports does not verify, so with two conclusions under one id
the verdict depends on their order, and removing the first can turn "unmet" into "met" even
against an inventory. `deriveFrom` and `Conclusion.deriveFrom` also look a premise up as the
first claim or conclusion with its id, and a premise that is not passed to `derive` at all is
not missed by it. An inventory counts records: a refuted record replaced by a copy of another
record keeps the count. `check`, `checkComplete` and `checkAllowing` read the assumptions of the
claims they are given, and a `Claim` has no way to say that its assumptions are not known:
`assumptions = []` reads as "rests on no named assumption", so a claim built with an assumption
left out is read as resting on none, and no inventory counts assumptions. This is the one way
left to have `check` accept a conditional guarantee: to state the claim without its condition.
A caller that may not know the assumptions of a claim keeps that state outside `Claim` and
refuses such a claim before this check, as evidentc's requirement checker does: there,
forgetting what is known about a claim never turns "unmet" into "met". What remains there too
is a caller that states "no assumption" falsely. An assumption is a name, a string compared
exactly with the names a requirement allows; names have no canonical form. No check decides
whether an allowed assumption holds. A conclusion of `derive` that rests on a tested claim and
on an assumed claim together is `unknown` under every check; `deriveUnder` is the derivation
that reads it as `tested` under the name of the assumption. The reasons of refusal
(`Requirement.refusals`) are per claim: they do not say which claim each reason is about.

The namespace is `Evident.Verification.Assurance`, the name of this module, so that its names
(`Claim`, `check`) do not collide with a model's own when `Evident` is opened. The entry module
`Evident.Assurance` exports the main ones under shorter names.
-/

namespace Evident.Verification.Assurance

/-- The status of a claim: the generator's record of the evidence, not a guarantee.

* `proven`: a theorem in the model proves it;
* `tested`: checked on finitely many inputs, or for an external implementation;
* `assumed`: relies on a documented specification or tool behaviour;
* `unknown`: not established;
* `refuted`: a counterexample was found.

The precedence `a ≤ b` reads "`b` is at least as strong as `a`":

```
          proven
         /      \
     tested    assumed
         \      /
          unknown
             |
          refuted
```

`proven` is the top. `tested` and `assumed` are incomparable, because a test covers a
stated range of inputs and an assumption covers what a specification promises; neither
range contains the other. `unknown` is below both: it establishes nothing, and any
established status is at least that. `refuted` is the bottom: a counterexample is less
support than no evidence at all. Placing `refuted` at the bottom makes the status of a
conclusion the greatest lower bound of its premises' statuses (`Status.meet`), so a
refuted premise yields a refuted conclusion without a special case. A refuted conclusion
here means that this derivation is refuted (one of its premises is false), not that the
negation of the conclusion is proven.

The level `unknown` is therefore reached by every status except `refuted`, and the level
`refuted` by every status. Reaching the level is one of the two things a requirement asks: a
claim that carries an assumption that the requirement does not allow fails it at any level
(`Requirement.Satisfied`, `Requirement.SatisfiedAllowing`). -/
inductive Status where
  | proven
  | tested
  | assumed
  | unknown
  | refuted
  deriving DecidableEq, Repr

namespace Status

/-- `a.ble b`: `b` is at least as strong as `a` (the diagram on `Status`). -/
def ble : Status → Status → Bool
  | .refuted, _ => true
  | .unknown, .refuted => false
  | .unknown, _ => true
  | .tested, .tested => true
  | .tested, .proven => true
  | .assumed, .assumed => true
  | .assumed, .proven => true
  | .proven, .proven => true
  | _, _ => false

instance : LE Status := ⟨fun a b => a.ble b = true⟩

instance (a b : Status) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.ble b = true))

theorem le_refl (a : Status) : a ≤ a := by cases a <;> decide

theorem le_trans {a b c : Status} : a ≤ b → b ≤ c → a ≤ c := by
  cases a <;> cases b <;> cases c <;> decide

theorem le_antisymm {a b : Status} : a ≤ b → b ≤ a → a = b := by
  cases a <;> cases b <;> decide

/-- Tested and assumed are incomparable. -/
theorem tested_assumed_incomparable :
    ¬ Status.tested ≤ .assumed ∧ ¬ Status.assumed ≤ .tested := by
  decide

/-- The precedence is not total. -/
theorem not_total : ¬ ∀ a b : Status, a ≤ b ∨ b ≤ a := fun h => by
  have := h .tested .assumed
  revert this
  decide

theorem refuted_le (a : Status) : Status.refuted ≤ a := by cases a <;> decide

theorem le_proven (a : Status) : a ≤ Status.proven := by cases a <;> decide

/-- The greatest lower bound of two statuses: the strongest status that neither exceeds. -/
def meet : Status → Status → Status
  | .refuted, _ => .refuted
  | _, .refuted => .refuted
  | .proven, s => s
  | s, .proven => s
  | .tested, .tested => .tested
  | .assumed, .assumed => .assumed
  | _, _ => .unknown

theorem meet_le_left (a b : Status) : a.meet b ≤ a := by cases a <;> cases b <;> decide

theorem meet_le_right (a b : Status) : a.meet b ≤ b := by cases a <;> cases b <;> decide

theorem le_meet {a b c : Status} : c ≤ a → c ≤ b → c ≤ a.meet b := by
  cases a <;> cases b <;> cases c <;> decide

end Status

/-- A claim: an id (unique within a set of claims), a status, its evidence (a theorem
name, or the program, platform and inputs of a test), its scope (what exactly is claimed,
and where it stops), the ids of the claims it was derived from, and the names of the
assumptions it rests on. A claim read from a manifest has no premises and no
assumptions; an `assumed` claim is itself an assumption, named by its id
(`Claim.carried`). -/
structure Claim where
  id : String
  status : Status
  evidence : String
  scope : String
  premises : List String
  assumptions : List String
  deriving Repr

/-- The assumptions that a claim passes on to a conclusion derived from it: its own id
when it is `assumed`, then its named assumptions. -/
def Claim.carried (c : Claim) : List String :=
  (if c.status = .assumed then [c.id] else []) ++ c.assumptions

/-- A claim carries nothing exactly when it is not `assumed` and names no assumption. The two
ways of resting on an assumption are read together everywhere: by `check`, by `checkAllowing`
and by a derivation. -/
theorem Claim.carried_eq_nil_iff {c : Claim} :
    c.carried = [] ↔ c.status ≠ .assumed ∧ c.assumptions = [] := by
  by_cases h : c.status = .assumed <;> simp [Claim.carried, h]

/-! ## Combination -/

/-- The meet of the premises' statuses, `proven` for no premise. -/
def meetAll (ps : List Claim) : Status :=
  ps.foldr (fun p s => p.status.meet s) .proven

/-- The status of a conclusion derived from the premises `ps`: the greatest lower bound
of their statuses. A conclusion with no premise is `unknown`, not `proven`: nothing
supports it. A derivation step that is not immediate (more than chaining the premises)
must itself be one of the premises. -/
def combineStatus (ps : List Claim) : Status :=
  if ps.isEmpty then .unknown else meetAll ps

/-- The assumptions of a conclusion derived from `ps`: everything each premise carries
(`Claim.carried`), in the order of the premises. -/
def combineAssumptions (ps : List Claim) : List String :=
  ps.flatMap Claim.carried

/-- The conclusion `id` derived from the premises `ps`. -/
def derive (id evidence scope : String) (ps : List Claim) : Claim where
  id := id
  status := combineStatus ps
  evidence := evidence
  scope := scope
  premises := ps.map (·.id)
  assumptions := combineAssumptions ps

/-- The conclusion `id` derived from the claims of `cs` named by `premiseIds`, or `none`
when one of them is missing: a missing premise is refused, not dropped. -/
def deriveFrom (cs : List Claim) (id evidence scope : String) (premiseIds : List String) :
    Option Claim :=
  (premiseIds.mapM fun i => cs.find? (·.id == i)).map (derive id evidence scope)

theorem meetAll_le {ps : List Claim} {p : Claim} (h : p ∈ ps) : meetAll ps ≤ p.status := by
  induction ps with
  | nil => cases h
  | cons q qs ih =>
    simp only [meetAll, List.foldr_cons] at *
    cases h with
    | head => exact Status.meet_le_left _ _
    | tail _ h => exact Status.le_trans (Status.meet_le_right _ _) (ih h)

theorem le_meetAll {ps : List Claim} {s : Status} (h : ∀ p ∈ ps, s ≤ p.status) :
    s ≤ meetAll ps := by
  induction ps with
  | nil => exact Status.le_proven s
  | cons q qs ih =>
    simp only [meetAll, List.foldr_cons] at *
    exact Status.le_meet (h q (List.mem_cons_self ..))
      (ih fun p hp => h p (List.mem_cons_of_mem _ hp))

/-- A conclusion is never stronger than any of its premises. -/
theorem combineStatus_le {ps : List Claim} {p : Claim} (h : p ∈ ps) :
    combineStatus ps ≤ p.status := by
  have : ps.isEmpty = false := by cases ps <;> simp_all
  simp only [combineStatus, this]
  exact meetAll_le h

/-- A conclusion with premises is as strong as every status that no premise is below: it
is not weakened more than its weakest premise requires. -/
theorem le_combineStatus {ps : List Claim} {s : Status} (hne : ps ≠ [])
    (h : ∀ p ∈ ps, s ≤ p.status) : s ≤ combineStatus ps := by
  have : ps.isEmpty = false := by cases ps <;> simp_all
  simp only [combineStatus, this]
  exact le_meetAll h

/-- Security: a refuted premise makes the conclusion refuted. -/
theorem combineStatus_refuted {ps : List Claim} {p : Claim} (h : p ∈ ps)
    (hr : p.status = .refuted) : combineStatus ps = .refuted := by
  have := combineStatus_le h
  rw [hr] at this
  exact Status.le_antisymm this (Status.refuted_le _)

/-- Security: no silent weakening. If one premise is below a status `req`, then so is the
conclusion. -/
theorem no_silent_weakening {ps : List Claim} {p : Claim} {req : Status} (h : p ∈ ps)
    (hp : ¬ req ≤ p.status) : ¬ req ≤ combineStatus ps :=
  fun hc => hp (Status.le_trans hc (combineStatus_le h))

/-- Security: the conclusion carries the union of its premises' assumptions. -/
theorem combineAssumptions_superset {ps : List Claim} {p : Claim} {a : String} (h : p ∈ ps)
    (ha : a ∈ p.assumptions) : a ∈ combineAssumptions ps := by
  simp only [combineAssumptions, List.mem_flatMap, Claim.carried, List.mem_append]
  exact ⟨p, h, .inr ha⟩

/-- Security: an `assumed` premise becomes a named assumption of the conclusion. -/
theorem combineAssumptions_assumed {ps : List Claim} {p : Claim} (h : p ∈ ps)
    (ha : p.status = .assumed) : p.id ∈ combineAssumptions ps := by
  simp only [combineAssumptions, List.mem_flatMap, Claim.carried, List.mem_append, ha]
  exact ⟨p, h, .inl (by simp [ha])⟩

/-- Nothing else is carried: each assumption of the conclusion comes from a premise. -/
theorem mem_combineAssumptions {ps : List Claim} {a : String} :
    a ∈ combineAssumptions ps ↔ ∃ p ∈ ps, a ∈ p.carried := by
  simp [combineAssumptions]

/-! ## Requirement profiles -/

/-- A requirement: the claim `claim` must reach the status `required`, the level. Which
assumptions the claim may carry is the other half of a requirement, and it is not a field
here: `check` allows none (`Requirement.Satisfied`), and `checkAllowing` takes the list with
the requirement (`AllowingRequirement`). -/
structure Requirement where
  claim : String
  required : Status
  deriving DecidableEq, Repr

/-- A requirement profile, for example "bit-exact determinism proven". -/
abbrev Profile := List Requirement

/-- The level of `r` alone: some claim of `cs` has the id `r.claim`, and every claim of `cs`
with that id is at least as strong as `r.required`. The assumptions that the claims carry are
not read, so it is not a guarantee on its own: it accepts a claim that is `proven` or `tested`
under a named assumption, for example the conclusion of `deriveUnder` from one `assumed`
premise, which is `proven` under the name of that premise. Use `check` or `checkAllowing` to
decide a requirement. No check uses this reading: it is the half of `Requirement.Satisfied` and
of `Requirement.SatisfiedAllowing` that is about the status
(`Requirement.Satisfied.satisfiedLevel`, `Requirement.SatisfiedAllowing.satisfiedLevel`). -/
def Requirement.SatisfiedLevel (cs : List Claim) (r : Requirement) : Prop :=
  (∃ c ∈ cs, c.id = r.claim) ∧ ∀ c ∈ cs, c.id = r.claim → r.required ≤ c.status

/-- The computable form of `Requirement.SatisfiedLevel`. -/
def Requirement.holdsLevel (cs : List Claim) (r : Requirement) : Bool :=
  cs.any (·.id == r.claim) && cs.all fun c => !(c.id == r.claim) || r.required.ble c.status

theorem Requirement.holdsLevel_iff (cs : List Claim) (r : Requirement) :
    r.holdsLevel cs = true ↔ r.SatisfiedLevel cs := by
  simp only [holdsLevel, SatisfiedLevel, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun c hc hid => (h2 c hc).resolve_left fun hne => hne hid⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun c hc => ?_⟩
    by_cases hid : c.id = r.claim
    · exact .inr (h2 c hc hid)
    · exact .inl hid

instance (cs : List Claim) (r : Requirement) : Decidable (r.SatisfiedLevel cs) :=
  decidable_of_iff _ (r.holdsLevel_iff cs)

/-- `r` is satisfied by `cs`: some claim of `cs` has the id `r.claim`, and every claim of `cs`
with that id is at least as strong as `r.required` and carries no assumption
(`Claim.carried`: it is not `assumed`, and it names none). No assumption is allowed: it is
`Requirement.SatisfiedAllowing` with the empty list
(`Requirement.satisfied_iff_satisfiedAllowing_nil`). The level and the assumptions are
independent: a requirement for `assumed` does not allow an `assumed` claim
(`Requirement.not_satisfied_of_assumed`); a requirement that accepts an assumption names it, with
`checkAllowing`.

An id names one proposition, so two claims with one id are two records about the same
proposition, and the weakest of them decides: the check does not rest on the convention that
ids are unique, which it does not verify. In particular a refuted claim with the id fails every
requirement on it except one for `refuted` (`Requirement.not_satisfied_of_refuted`), wherever
it stands in `cs` (`Requirement.satisfied_perm`). -/
def Requirement.Satisfied (cs : List Claim) (r : Requirement) : Prop :=
  (∃ c ∈ cs, c.id = r.claim) ∧
    ∀ c ∈ cs, c.id = r.claim → r.required ≤ c.status ∧ c.carried = []

/-- The computable form of `Requirement.Satisfied`. -/
def Requirement.holds (cs : List Claim) (r : Requirement) : Bool :=
  cs.any (·.id == r.claim) && cs.all fun c =>
    !(c.id == r.claim) || (r.required.ble c.status && c.carried.isEmpty)

theorem Requirement.holds_iff (cs : List Claim) (r : Requirement) :
    r.holds cs = true ↔ r.Satisfied cs := by
  simp only [holds, Satisfied, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne, List.isEmpty_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun c hc hid => (h2 c hc).resolve_left fun hne => hne hid⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun c hc => ?_⟩
    by_cases hid : c.id = r.claim
    · exact .inr (h2 c hc hid)
    · exact .inl hid

instance (cs : List Claim) (r : Requirement) : Decidable (r.Satisfied cs) :=
  decidable_of_iff _ (r.holds_iff cs)

/-- The check is at most as permissive as the level alone: what it adds is that no claim with
the id carries an assumption. -/
theorem Requirement.Satisfied.satisfiedLevel {cs : List Claim} {r : Requirement}
    (h : r.Satisfied cs) : r.SatisfiedLevel cs :=
  ⟨h.1, fun c hc hid => (h.2 c hc hid).1⟩

/-- Compatibility: when no claim of `cs` with the id `r.claim` carries an assumption, the check
and the level alone are the same. -/
theorem Requirement.satisfied_iff_satisfiedLevel {cs : List Claim} {r : Requirement}
    (hno : ∀ c ∈ cs, c.id = r.claim → c.carried = []) :
    r.Satisfied cs ↔ r.SatisfiedLevel cs :=
  ⟨Satisfied.satisfiedLevel,
    fun h => ⟨h.1, fun c hc hid => ⟨h.2 c hc hid, hno c hc hid⟩⟩⟩

/-- Compatibility for a required status of `proven` or `tested`: when no claim of `cs` with the
id `r.claim` names an assumption (`Claim.assumptions`), the check and the level alone are the
same. A claim with the id may be `assumed`, and so carry its own id: it fails both, since
`assumed` is below neither `proven` nor `tested`. -/
theorem Requirement.satisfied_iff_satisfiedLevel_of_floor {cs : List Claim} {r : Requirement}
    (hreq : r.required = .proven ∨ r.required = .tested)
    (hno : ∀ c ∈ cs, c.id = r.claim → c.assumptions = []) :
    r.Satisfied cs ↔ r.SatisfiedLevel cs := by
  refine ⟨Satisfied.satisfiedLevel, fun h => ⟨h.1, fun c hc hid => ⟨h.2 c hc hid, ?_⟩⟩⟩
  refine Claim.carried_eq_nil_iff.2 ⟨fun hs => ?_, hno c hc hid⟩
  have hle := h.2 c hc hid
  rw [hs] at hle
  rcases hreq with hr | hr <;> rw [hr] at hle <;> exact absurd hle (by decide)

/-- Security, no assumption is allowed: a claim with the id of a requirement that carries an
assumption fails it, whatever its status, whatever the level required and whatever the other
claims with that id say. -/
theorem Requirement.not_satisfied_of_carried {cs : List Claim} {r : Requirement} {c : Claim}
    (hc : c ∈ cs) (hid : c.id = r.claim) (hne : c.carried ≠ []) : ¬ r.Satisfied cs :=
  fun h => hne (h.2 c hc hid).2

/-- Security: an `assumed` claim with the id of a requirement fails it, for every level
required: `assumed`, `unknown` and `refuted` included. Asking for the level `assumed` does not
allow an assumption. -/
theorem Requirement.not_satisfied_of_assumed {cs : List Claim} {r : Requirement} {c : Claim}
    (hc : c ∈ cs) (hid : c.id = r.claim) (hs : c.status = .assumed) : ¬ r.Satisfied cs :=
  not_satisfied_of_carried hc hid fun h => (Claim.carried_eq_nil_iff.1 h).1 hs

/-- Security: a claim with the id of a requirement that names an assumption fails it, whatever
its status and the level required. -/
theorem Requirement.not_satisfied_of_assumptions {cs : List Claim} {r : Requirement} {c : Claim}
    (hc : c ∈ cs) (hid : c.id = r.claim) (ha : c.assumptions ≠ []) : ¬ r.Satisfied cs :=
  not_satisfied_of_carried hc hid fun h => ha (Claim.carried_eq_nil_iff.1 h).2

/-- Security: a refuted claim with the id of a requirement fails it, whatever the other claims
with that id say and wherever the refuted claim stands (the level `refuted` is reached by
every status, so it is excepted). -/
theorem Requirement.not_satisfied_of_refuted {cs : List Claim} {r : Requirement} {c : Claim}
    (hc : c ∈ cs) (hid : c.id = r.claim) (hr : c.status = .refuted)
    (hreq : r.required ≠ .refuted) : ¬ r.Satisfied cs := fun h => by
  have hle := (h.2 c hc hid).1
  rw [hr] at hle
  exact hreq (Status.le_antisymm hle (Status.refuted_le _))

/-- A requirement is satisfied by a list of claims exactly when it is satisfied by any
reordering of it. -/
theorem Requirement.satisfied_perm {cs cs' : List Claim} {r : Requirement} (hp : cs.Perm cs') :
    r.Satisfied cs ↔ r.Satisfied cs' := by
  simp only [Satisfied, hp.mem_iff]

/-- The first-claim reading of a requirement: the first claim of `cs` with id `r.claim` exists,
is at least as strong as `r.required` and carries no assumption; later claims with that id are
not read. No check uses it. It is defined to state how `Requirement.Satisfied` relates to it:
`Satisfied` implies it (`Requirement.Satisfied.satisfiedFirst`), and the two agree when the ids
of `cs` are pairwise distinct (`Requirement.satisfied_iff_satisfiedFirst`). -/
def Requirement.SatisfiedFirst (cs : List Claim) (r : Requirement) : Prop :=
  ∃ c, cs.find? (·.id == r.claim) = some c ∧ r.required ≤ c.status ∧ c.carried = []

/-- Reading every claim with the id is at most as permissive as reading the first. -/
theorem Requirement.Satisfied.satisfiedFirst {cs : List Claim} {r : Requirement}
    (h : r.Satisfied cs) : r.SatisfiedFirst cs := by
  obtain ⟨⟨c, hc, hid⟩, hall⟩ := h
  cases hf : cs.find? (·.id == r.claim) with
  | none => exact absurd hid (by simpa using List.find?_eq_none.1 hf c hc)
  | some d =>
    exact ⟨d, hf, hall d (List.mem_of_find?_eq_some hf) (by simpa using List.find?_some hf)⟩

/-- Compatibility: when the ids of `cs` are pairwise distinct, reading every claim with the id
and reading the first are the same. -/
theorem Requirement.satisfied_iff_satisfiedFirst {cs : List Claim} {r : Requirement}
    (hnd : (cs.map (·.id)).Nodup) : r.Satisfied cs ↔ r.SatisfiedFirst cs := by
  refine ⟨Satisfied.satisfiedFirst, ?_⟩
  rintro ⟨d, hd, hreq⟩
  have hdid : d.id = r.claim := by simpa using List.find?_some hd
  refine ⟨⟨d, List.mem_of_find?_eq_some hd, hdid⟩, fun c hc hid => ?_⟩
  suffices h : ∀ {cs : List Claim}, (cs.map (·.id)).Nodup →
      cs.find? (·.id == r.claim) = some d → c ∈ cs → c = d by
    rw [h hnd hd hc]; exact hreq
  intro cs hnd hd hc
  induction cs with
  | nil => cases hc
  | cons a as ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    by_cases ha : a.id = r.claim
    · have had : a = d := by simpa [List.find?_cons, ha] using hd
      rcases List.mem_cons.1 hc with rfl | hc
      · exact had
      · exact absurd (List.mem_map_of_mem (f := (·.id)) hc) (by rw [hid, ← ha]; exact hnd.1)
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact absurd hid ha
      · exact ih hnd.2 (by simpa [List.find?_cons, ha] using hd) hc

/-- The result of a check: every requirement met, or the failing requirements. -/
inductive Verdict where
  | met
  | unmet (failing : List Requirement)
  deriving DecidableEq, Repr

/-- The requirements of `p` that `cs` does not satisfy, in the order of `p`. -/
def failing (cs : List Claim) (p : Profile) : List Requirement :=
  p.filter fun r => !r.holds cs

/-- Check the claims `cs` against the profile `p`. The profile is an argument, with no
default and no lowering: each requirement is compared with its own status. No assumption is
allowed: a claim that carries one fails the requirements on its id
(`Requirement.Satisfied`). A profile that accepts named assumptions is checked with
`checkAllowing`. -/
def check (cs : List Claim) (p : Profile) : Verdict :=
  match failing cs p with
  | [] => .met
  | f@(_ :: _) => .unmet f

theorem mem_failing {cs : List Claim} {p : Profile} {r : Requirement} :
    r ∈ failing cs p ↔ r ∈ p ∧ ¬ r.Satisfied cs := by
  simp [failing, ← Requirement.holds_iff]

theorem check_eq (cs : List Claim) (p : Profile) :
    check cs p = if failing cs p = [] then .met else .unmet (failing cs p) := by
  unfold check
  split <;> simp_all

/-- Soundness and completeness of "met": the check returns `met` exactly when every
requirement of the profile is satisfied. -/
theorem check_met_iff {cs : List Claim} {p : Profile} :
    check cs p = .met ↔ ∀ r ∈ p, r.Satisfied cs := by
  rw [check_eq]
  constructor
  · intro h r hr
    by_cases hf : failing cs p = []
    · exact Classical.byContradiction fun hs =>
        by simpa [hf] using (mem_failing (cs := cs)).2 ⟨hr, hs⟩
    · simp [hf] at h
  · intro h
    have : failing cs p = [] := List.eq_nil_iff_forall_not_mem.2 fun r hr =>
      ((mem_failing.1 hr).2 (h r (mem_failing.1 hr).1))
    simp [this]

/-- Soundness and completeness of "unmet": the check returns `unmet f` exactly for the
nonempty list `f` of the requirements of the profile that are not satisfied, in the
order of the profile. -/
theorem check_unmet_iff {cs : List Claim} {p : Profile} {f : List Requirement} :
    check cs p = .unmet f ↔ f = failing cs p ∧ f ≠ [] := by
  rw [check_eq]
  by_cases hf : failing cs p = [] <;> simp [hf] <;> constructor <;> intro h <;> simp_all

/-- The unmet list names exactly the requirements that are not satisfied. -/
theorem check_unmet_mem {cs : List Claim} {p : Profile} {f : List Requirement}
    (h : check cs p = .unmet f) (r : Requirement) : r ∈ f ↔ r ∈ p ∧ ¬ r.Satisfied cs := by
  rw [(check_unmet_iff.1 h).1, mem_failing]

/-- Security: a requirement that is not satisfied is always reported. -/
theorem check_unmet_of_not_satisfied {cs : List Claim} {p : Profile} {r : Requirement}
    (hr : r ∈ p) (hs : ¬ r.Satisfied cs) : ∃ f, check cs p = .unmet f ∧ r ∈ f := by
  have hm : r ∈ failing cs p := mem_failing.2 ⟨hr, hs⟩
  have hne : failing cs p ≠ [] := List.ne_nil_of_mem hm
  exact ⟨failing cs p, check_unmet_iff.2 ⟨rfl, hne⟩, hm⟩

/-! ## Monotonicity -/

/-- `Strengthened cs cs'`: `cs'` lists the same ids in the same order as `cs`, each with a
status at least as strong and carrying (`Claim.carried`) no assumption that the claim of `cs`
did not carry. Evidence, scope and premises may change, and assumptions may be dropped.

A status at least as strong is not enough: a claim that gains an assumption is not stronger. A
`tested` claim that names no assumption meets a requirement for `tested`, and the `proven`
claim that names the assumption `h` does not; an `unknown` claim meets a requirement for
`unknown`, and the `assumed` claim, which carries its own id, does not (the `#guard`s at the
end of this file). -/
inductive Strengthened : List Claim → List Claim → Prop
  | nil : Strengthened [] []
  | cons {c c' : Claim} {cs cs' : List Claim} :
      c.id = c'.id → c.status ≤ c'.status → (∀ a ∈ c'.carried, a ∈ c.carried) →
      Strengthened cs cs' → Strengthened (c :: cs) (c' :: cs')

/-- Every claim of the stronger list has a claim of the weaker list with its id, a status at
most as strong, and every assumption that it carries. -/
theorem Strengthened.exists_of_mem_right {cs cs' : List Claim} (hs : Strengthened cs cs')
    {x' : Claim} (hx' : x' ∈ cs') :
    ∃ x ∈ cs, x.id = x'.id ∧ x.status ≤ x'.status ∧
      ∀ a ∈ x'.carried, a ∈ x.carried := by
  induction hs with
  | nil => exact nomatch hx'
  | cons hid hle hsub _ ih =>
    rcases List.mem_cons.1 hx' with rfl | hx'
    · exact ⟨_, List.mem_cons_self .., hid, hle, hsub⟩
    · obtain ⟨x, hx, h⟩ := ih hx'
      exact ⟨x, List.mem_cons_of_mem _ hx, h⟩

/-- Every claim of the weaker list has a claim of the stronger list with its id. -/
theorem Strengthened.exists_of_mem_left {cs cs' : List Claim} (hs : Strengthened cs cs')
    {x : Claim} (hx : x ∈ cs) : ∃ x' ∈ cs', x'.id = x.id := by
  induction hs with
  | nil => exact nomatch hx
  | cons hid _ _ _ ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, List.mem_cons_self .., hid.symm⟩
    · obtain ⟨x', hx', h⟩ := ih hx
      exact ⟨x', List.mem_cons_of_mem _ hx', h⟩

/-- `StrengthenedPlain cs cs'`: the weakest relation, position by position, under which the
plain `check` is monotone. `cs'` lists the same ids in the same order as `cs`, and each claim of
`cs` that carries no assumption is replaced by one that carries none and has a status at least
as strong. A claim of `cs` that carries an assumption meets no requirement under `check`, so
nothing is asked of what replaces it: its status may even be lower.

It is implied by `Strengthened` (`Strengthened.plain`), it is enough for `check`
(`check_mono_plain`), and for one claim it is necessary (`StrengthenedPlain.of_satisfied_imp`).
It is not enough for `checkAllowing`: the `proven` claim that names `h` and the `refuted` claim
that names `g` are related by it, and the first meets "`proven`, allowing `h`" while the second
does not (an `example` at the end of this file). `checkAllowing_mono` needs `Strengthened`. -/
inductive StrengthenedPlain : List Claim → List Claim → Prop
  | nil : StrengthenedPlain [] []
  | cons {c c' : Claim} {cs cs' : List Claim} :
      c.id = c'.id → (c.carried = [] → c.status ≤ c'.status ∧ c'.carried = []) →
      StrengthenedPlain cs cs' → StrengthenedPlain (c :: cs) (c' :: cs')

/-- `Strengthened` implies the relation that the plain check needs. -/
theorem Strengthened.plain {cs cs' : List Claim} (hs : Strengthened cs cs') :
    StrengthenedPlain cs cs' := by
  induction hs with
  | nil => exact .nil
  | cons hid hle hsub _ ih =>
    refine .cons hid (fun hnil => ⟨hle, List.eq_nil_iff_forall_not_mem.2 fun a ha => ?_⟩) ih
    have := hsub a ha
    rw [hnil] at this
    cases this

theorem StrengthenedPlain.exists_of_mem_right {cs cs' : List Claim}
    (hs : StrengthenedPlain cs cs') {x' : Claim} (hx' : x' ∈ cs') :
    ∃ x ∈ cs, x.id = x'.id ∧
      (x.carried = [] → x.status ≤ x'.status ∧ x'.carried = []) := by
  induction hs with
  | nil => exact nomatch hx'
  | cons hid h _ ih =>
    rcases List.mem_cons.1 hx' with rfl | hx'
    · exact ⟨_, List.mem_cons_self .., hid, h⟩
    · obtain ⟨x, hx, h⟩ := ih hx'
      exact ⟨x, List.mem_cons_of_mem _ hx, h⟩

theorem StrengthenedPlain.exists_of_mem_left {cs cs' : List Claim}
    (hs : StrengthenedPlain cs cs') {x : Claim} (hx : x ∈ cs) : ∃ x' ∈ cs', x'.id = x.id := by
  induction hs with
  | nil => exact nomatch hx
  | cons hid _ _ ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, List.mem_cons_self .., hid.symm⟩
    · obtain ⟨x', hx', h⟩ := ih hx
      exact ⟨x', List.mem_cons_of_mem _ hx', h⟩

/-- A requirement satisfied under the plain check stays satisfied under `StrengthenedPlain`. -/
theorem Requirement.Satisfied.mono_plain {cs cs' : List Claim} {r : Requirement}
    (hs : StrengthenedPlain cs cs') (h : r.Satisfied cs) : r.Satisfied cs' := by
  obtain ⟨⟨d, hd, hdid⟩, hall⟩ := h
  obtain ⟨d', hd', hdid'⟩ := hs.exists_of_mem_left hd
  refine ⟨⟨d', hd', hdid'.trans hdid⟩, fun x' hx' hxid' => ?_⟩
  obtain ⟨x, hx, hxid, hx'⟩ := hs.exists_of_mem_right hx'
  obtain ⟨hreq, hnil⟩ := hall x hx (hxid.trans hxid')
  exact ⟨Status.le_trans hreq (hx' hnil).1, (hx' hnil).2⟩

/-- Monotonicity of the plain check under the weakest relation: `StrengthenedPlain` never turns
"met" into "unmet". -/
theorem check_mono_plain {cs cs' : List Claim} {p : Profile} (hs : StrengthenedPlain cs cs')
    (h : check cs p = .met) : check cs' p = .met :=
  check_met_iff.2 fun r hr => (check_met_iff.1 h r hr).mono_plain hs

/-- Necessity, for one claim: if replacing `c` by `c'`, with the same id, turns no satisfied
requirement into an unsatisfied one, the two are related as `StrengthenedPlain` asks. -/
theorem StrengthenedPlain.of_satisfied_imp {c c' : Claim} (hid : c.id = c'.id)
    (h : ∀ r : Requirement, r.Satisfied [c] → r.Satisfied [c']) :
    StrengthenedPlain [c] [c'] :=
  .cons hid (fun hnil =>
    (h ⟨c.id, c.status⟩ ⟨⟨c, List.mem_singleton.2 rfl, rfl⟩, fun d hd _ => by
      rw [List.mem_singleton.1 hd]; exact ⟨Status.le_refl _, hnil⟩⟩).2 c'
      (List.mem_singleton.2 rfl) hid.symm) .nil

/-- A corollary of `Requirement.Satisfied.mono_plain`, by `Strengthened.plain`. -/
theorem Requirement.Satisfied.mono {cs cs' : List Claim} {r : Requirement}
    (hs : Strengthened cs cs') (h : r.Satisfied cs) : r.Satisfied cs' :=
  h.mono_plain hs.plain

/-- Monotonicity: strengthening the evidence never turns "met" into "unmet". A corollary of
`check_mono_plain`, which asks less; `Strengthened` is the relation that `checkAllowing_mono`
needs. -/
theorem check_mono {cs cs' : List Claim} {p : Profile} (hs : Strengthened cs cs')
    (h : check cs p = .met) : check cs' p = .met :=
  check_mono_plain hs.plain h

/-- The verdict does not depend on the order of the claims. -/
theorem check_perm {cs cs' : List Claim} (hp : cs.Perm cs') (p : Profile) :
    check cs p = check cs' p := by
  have hf : failing cs p = failing cs' p :=
    List.filter_congr fun r _ => congrArg (!·) (Bool.eq_iff_iff.2 (by
      rw [Requirement.holds_iff, Requirement.holds_iff]; exact Requirement.satisfied_perm hp))
  rw [check_eq, check_eq, hf]

/-! ## Completeness against an inventory

`check` reads the claims it is given. It cannot tell a set of claims from the same set with
one record removed: under `Requirement.Satisfied` alone, removing a refuted claim can turn
"unmet" into "met" (`Requirement.satisfied_of_refutation_deleted`). What is missing cannot be
recovered from what remains, so the issuer of the claims also issues an `Inventory`: for each
id, the number of records it issued. `checkComplete` requires, for each requirement, that the
number of claims with its id equals the inventory's, and then checks as `check` does. Against
an inventory that the full set of claims matches, removing claims never turns "unmet" into
"met" (`Requirement.SatisfiedComplete.of_sublist`, `checkComplete_of_sublist`).

What the model does not contain: that the inventory is the one the issuer issued. An inventory
lowered together with the claims passes; its integrity is an assumption of every result here.
-/

/-- An inventory: for each id, the number of records that the issuer of a set of claims says
it issued. For a claim id it counts the claims with that id (`Requirement.SatisfiedComplete`);
for a conclusion id it counts the supports of that conclusion
(`SupportRequirement.SatisfiedComplete`). -/
abbrev Inventory := String → Nat

/-- `r` is satisfied by `cs`, and `cs` has exactly as many claims with id `r.claim` as the
inventory `inv` says. -/
def Requirement.SatisfiedComplete (inv : Inventory) (cs : List Claim) (r : Requirement) : Prop :=
  cs.countP (·.id == r.claim) = inv r.claim ∧ r.Satisfied cs

/-- The computable form of `Requirement.SatisfiedComplete`. -/
def Requirement.holdsComplete (inv : Inventory) (cs : List Claim) (r : Requirement) : Bool :=
  cs.countP (·.id == r.claim) == inv r.claim && r.holds cs

theorem Requirement.holdsComplete_iff (inv : Inventory) (cs : List Claim) (r : Requirement) :
    r.holdsComplete inv cs = true ↔ r.SatisfiedComplete inv cs := by
  simp only [holdsComplete, SatisfiedComplete, Bool.and_eq_true, beq_iff_eq, holds_iff]

/-- Check the claims `cs` against the profile `p` and the inventory `inv`: as `check`, with a
requirement also failing when the number of claims with its id is not the inventory's. -/
def checkComplete (inv : Inventory) (cs : List Claim) (p : Profile) : Verdict :=
  match p.filter fun r => !r.holdsComplete inv cs with
  | [] => .met
  | f@(_ :: _) => .unmet f

/-- Soundness and completeness of "met" against an inventory. -/
theorem checkComplete_met_iff {inv : Inventory} {cs : List Claim} {p : Profile} :
    checkComplete inv cs p = .met ↔ ∀ r ∈ p, r.SatisfiedComplete inv cs := by
  have hnil : (p.filter fun r => !r.holdsComplete inv cs) = [] ↔
      ∀ r ∈ p, r.SatisfiedComplete inv cs := by
    simp [List.filter_eq_nil_iff, Requirement.holdsComplete_iff]
  rw [← hnil]
  unfold checkComplete
  split <;> simp_all

/-- The verdict against an inventory does not depend on the order of the claims. -/
theorem checkComplete_perm {inv : Inventory} {cs cs' : List Claim} (hp : cs.Perm cs')
    (p : Profile) : checkComplete inv cs p = checkComplete inv cs' p := by
  have hf : (p.filter fun r => !r.holdsComplete inv cs) =
      p.filter fun r => !r.holdsComplete inv cs' :=
    List.filter_congr fun r _ => by
      have : r.holds cs = r.holds cs' := Bool.eq_iff_iff.2 (by
        rw [Requirement.holds_iff, Requirement.holds_iff]
        exact Requirement.satisfied_perm hp)
      simp only [Requirement.holdsComplete, hp.countP_eq, this]
  unfold checkComplete
  rw [hf]

/-- Security: against an inventory that the claims `cs` match on the id of `r`, a sublist of
`cs` satisfies `r` only if `cs` does. Removing claims never turns "unmet" into "met". -/
theorem Requirement.SatisfiedComplete.of_sublist {inv : Inventory} {cs cs' : List Claim}
    {r : Requirement} (hsub : cs'.Sublist cs) (hinv : cs.countP (·.id == r.claim) = inv r.claim)
    (h : r.SatisfiedComplete inv cs') : r.SatisfiedComplete inv cs := by
  have hf : cs'.filter (·.id == r.claim) = cs.filter (·.id == r.claim) :=
    (hsub.filter _).eq_of_length (by
      rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter, h.1, hinv])
  obtain ⟨⟨c, hc, hid⟩, hall⟩ := h.2
  refine ⟨hinv, ⟨c, hsub.subset hc, hid⟩, fun d hd hdid => hall d ?_ hdid⟩
  have hd' : d ∈ cs.filter (·.id == r.claim) := List.mem_filter.2 ⟨hd, by simpa using hdid⟩
  rw [← hf] at hd'
  exact (List.mem_filter.1 hd').1

/-- Security: against an inventory that the claims `cs` match on every id of the profile, a
sublist of `cs` is "met" only if `cs` is. -/
theorem checkComplete_of_sublist {inv : Inventory} {cs cs' : List Claim} {p : Profile}
    (hsub : cs'.Sublist cs) (hinv : ∀ r ∈ p, cs.countP (·.id == r.claim) = inv r.claim)
    (h : checkComplete inv cs' p = .met) : checkComplete inv cs p = .met :=
  checkComplete_met_iff.2 fun r hr =>
    (checkComplete_met_iff.1 h r hr).of_sublist hsub (hinv r hr)

/-- The limit of `Requirement.Satisfied` without an inventory: removing the refuted claim of
two claims with one id turns "not satisfied" into "satisfied". -/
theorem Requirement.satisfied_of_refutation_deleted (x e s : String) :
    ¬ (Requirement.mk x .proven).Satisfied
        [⟨x, .refuted, e, s, [], []⟩, ⟨x, .proven, e, s, [], []⟩] ∧
      (Requirement.mk x .proven).Satisfied [⟨x, .proven, e, s, [], []⟩] :=
  ⟨Requirement.not_satisfied_of_refuted (List.mem_cons_self ..) rfl rfl nofun,
    ⟨_, List.mem_cons_self .., rfl⟩, fun c hc _ => by
      rw [List.mem_singleton.1 hc]; exact ⟨Status.le_refl _, rfl⟩⟩

/-! ## Supports: independent evidence for one conclusion

A single status cannot say "proven under the assumptions `A`, and tested on the range
`R`". The two are independent: either one supports the conclusion on its own, and neither
range contains the other. A `Conclusion` therefore has a list of `Support`s, each with its
own status, evidence, scope (for a test, the range) and assumptions.

The two ways of combining evidence are kept apart:

* *all premises are needed* (a derivation step): a derived support takes one support of
  each premise, the meet of their statuses and the union of their assumptions
  (`Support.combine`, `deriveSupports`). This is `combineStatus` and
  `combineAssumptions` applied to one choice; for premises with one support each it is
  exactly them (`deriveSupports_ofClaim`);
* *any one support suffices* (independent evidence): the supports are kept side by side
  in a list (`Conclusion.addSupports`); they are never merged into one status.

A requirement (`SupportRequirement`) is met by a conclusion when none of its supports is
refuted and one of them reaches the required status and rests on no assumption outside
the requirement's `allowed` list (`SupportRequirement.Meets`). The check fails closed on
refutation: a refuted support is evidence that the conclusion is false, so no other
support can outweigh it. This includes a refuted derived support, which comes from a
refuted support of a premise.

What is proven, by theorem:

* adding supports that are not refuted never turns "met" into "unmet":
  `SupportRequirement.Satisfied.mono`, `checkSupports_mono`, `Extended.addSupports`;
  adding supports to premises never removes a derived support (`deriveSupports_mono`);
* security, fail closed: a conclusion with a refuted support meets no requirement
  (`not_satisfied_of_refuted`), so adding a refuted support makes every requirement on
  that conclusion unmet (`checkSupports_addSupports_refuted`);
* no derived support is stronger than the support it takes from any premise
  (`deriveSupports_le`), so a derived support meets a requirement only if every premise
  has a support that meets it (`deriveSupports_no_silent_weakening`), and every support
  of an independent combination is one of the supports combined, unchanged
  (`mem_addSupports`);
* every choice of one support per premise yields a derived support
  (`combine_mem_deriveSupports`), and a premise whose supports are all refuted makes
  every derived support refuted (`deriveSupports_refuted`);
* the check is sound and complete: `checkSupports_eq_nil_iff`, `mem_checkSupports`.

What the model does not contain: as with claims, whether a support's evidence is what its
status says, and the meaning of its scope.
-/

/-- One support of a conclusion: a status, its evidence, its scope (what exactly it
covers; for a test, the range of inputs) and the names of the assumptions it rests on. -/
structure Support where
  status : Status
  evidence : String
  scope : String
  assumptions : List String
  deriving Repr

/-- `s.Le t`: `t` is at least as strong as `s`: its status is at least `s`'s and it rests
on no assumption that `s` does not rest on. -/
def Support.Le (s t : Support) : Prop :=
  s.status ≤ t.status ∧ ∀ a ∈ t.assumptions, a ∈ s.assumptions

/-- A claim as a support: its status, evidence and scope, and the assumptions it passes
on (`Claim.carried`, which names an `assumed` claim itself). -/
def Claim.support (c : Claim) : Support where
  status := c.status
  evidence := c.evidence
  scope := c.scope
  assumptions := c.carried

/-- A conclusion: an id (unique within a set of conclusions) and its independent
supports. A conclusion with no support is not established. -/
structure Conclusion where
  id : String
  supports : List Support
  deriving Repr

/-- A claim as a conclusion with one support. -/
def Conclusion.ofClaim (c : Claim) : Conclusion :=
  ⟨c.id, [c.support]⟩

/-- Record independent supports `ss` for `c`, after its own. -/
def Conclusion.addSupports (c : Conclusion) (ss : List Support) : Conclusion :=
  { c with supports := c.supports ++ ss }

/-- Every way to choose one element from each list, in the order of the lists. -/
def choices {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | l :: ls => l.flatMap fun a => (choices ls).map (a :: ·)

/-- The support derived from `ss`, one support of each premise: the meet of their
statuses and the union of their assumptions, in the order of `ss`. -/
def Support.combine (evidence scope : String) (ss : List Support) : Support where
  status := ss.foldr (fun s t => s.status.meet t) .proven
  evidence := evidence
  scope := scope
  assumptions := ss.flatMap (·.assumptions)

/-- The supports of a conclusion derived from the premises `ps`, all of which are needed:
one for each choice of one support per premise. A conclusion with no premise, or with a
premise that has no support, has no derived support. -/
def deriveSupports (evidence scope : String) (ps : List Conclusion) : List Support :=
  if ps.isEmpty then [] else
    (choices (ps.map (·.supports))).map (Support.combine evidence scope)

/-- The conclusion `id` derived from the premises `ps`. -/
def Conclusion.derive (id evidence scope : String) (ps : List Conclusion) : Conclusion :=
  ⟨id, deriveSupports evidence scope ps⟩

/-- The conclusion `id` derived from the conclusions of `cs` named by `premiseIds`, or
`none` when one of them is missing: a missing premise is refused, not dropped. -/
def Conclusion.deriveFrom (cs : List Conclusion) (id evidence scope : String)
    (premiseIds : List String) : Option Conclusion :=
  (premiseIds.mapM fun i => cs.find? (·.id == i)).map (Conclusion.derive id evidence scope)

theorem mem_choices_of_mem {α : Type} {c : List α} {ls : List (List α)} {l : List α}
    (hc : c ∈ choices ls) (hl : l ∈ ls) : ∃ a ∈ l, a ∈ c := by
  induction ls generalizing c with
  | nil => cases hl
  | cons m ms ih =>
    simp only [choices, List.mem_flatMap, List.mem_map] at hc
    obtain ⟨a, ha, c', hc', rfl⟩ := hc
    cases hl with
    | head => exact ⟨a, ha, List.mem_cons_self ..⟩
    | tail _ hl =>
      obtain ⟨b, hb, hbc⟩ := ih hc' hl
      exact ⟨b, hb, List.mem_cons_of_mem _ hbc⟩

theorem combine_status_le {e sc : String} {ss : List Support} {t : Support} (h : t ∈ ss) :
    (Support.combine e sc ss).status ≤ t.status := by
  induction ss with
  | nil => cases h
  | cons u us ih =>
    simp only [Support.combine, List.foldr_cons] at *
    cases h with
    | head => exact Status.meet_le_left _ _
    | tail _ h => exact Status.le_trans (Status.meet_le_right _ _) (ih h)

theorem combine_le {e sc : String} {ss : List Support} {t : Support} (h : t ∈ ss) :
    (Support.combine e sc ss).Le t :=
  ⟨combine_status_le h, fun a ha => by
    simp only [Support.combine, List.mem_flatMap]
    exact ⟨t, h, ha⟩⟩

theorem mem_deriveSupports {e sc : String} {ps : List Conclusion} {s : Support} :
    s ∈ deriveSupports e sc ps ↔
      ps ≠ [] ∧ ∃ c ∈ choices (ps.map (·.supports)), Support.combine e sc c = s := by
  unfold deriveSupports
  cases ps <;> simp

/-- Every choice of one support per premise yields a derived support. -/
theorem combine_mem_deriveSupports {e sc : String} {ps : List Conclusion} {c : List Support}
    (hne : ps ≠ []) (hc : c ∈ choices (ps.map (·.supports))) :
    Support.combine e sc c ∈ deriveSupports e sc ps :=
  mem_deriveSupports.2 ⟨hne, c, hc, rfl⟩

/-- No derived support is stronger than the support it takes from any premise: for each
premise there is a support of that premise that is at least as strong. -/
theorem deriveSupports_le {e sc : String} {ps : List Conclusion} {s : Support} {p : Conclusion}
    (hs : s ∈ deriveSupports e sc ps) (hp : p ∈ ps) : ∃ t ∈ p.supports, s.Le t := by
  obtain ⟨_, c, hc, rfl⟩ := mem_deriveSupports.1 hs
  obtain ⟨t, ht, htc⟩ := mem_choices_of_mem hc (List.mem_map_of_mem hp)
  exact ⟨t, ht, combine_le htc⟩

/-- Security: a premise whose supports are all refuted makes every derived support
refuted. -/
theorem deriveSupports_refuted {e sc : String} {ps : List Conclusion} {s : Support}
    {p : Conclusion} (hs : s ∈ deriveSupports e sc ps) (hp : p ∈ ps)
    (hr : ∀ t ∈ p.supports, t.status = .refuted) : s.status = .refuted := by
  obtain ⟨t, ht, hle, _⟩ := deriveSupports_le hs hp
  rw [hr t ht] at hle
  exact Status.le_antisymm hle (Status.refuted_le _)

/-- Every support of an independent combination is one of the supports combined,
unchanged. -/
theorem mem_addSupports {c : Conclusion} {ss : List Support} {s : Support} :
    s ∈ (c.addSupports ss).supports ↔ s ∈ c.supports ∨ s ∈ ss := by
  simp [Conclusion.addSupports]

theorem choices_singletons (cs : List Claim) :
    choices (cs.map fun c => [c.support]) = [cs.map Claim.support] := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [choices, ih]

/-- For premises with one support each (claims), derivation is `combineStatus` and
`combineAssumptions`: the support model extends the claim model. -/
theorem deriveSupports_ofClaim {e sc : String} {ps : List Claim} (hne : ps ≠ []) :
    deriveSupports e sc (ps.map Conclusion.ofClaim) =
      [{ status := combineStatus ps, evidence := e, scope := sc,
         assumptions := combineAssumptions ps }] := by
  have hne' : (ps.map Conclusion.ofClaim).isEmpty = false := by cases ps <;> simp_all
  have hps : ps.isEmpty = false := by cases ps <;> simp_all
  have hmap : (ps.map Conclusion.ofClaim).map (·.supports) = ps.map fun c => [c.support] := by
    simp [Function.comp_def, Conclusion.ofClaim]
  have hst : (ps.map Claim.support).foldr (fun s t => s.status.meet t) Status.proven =
      meetAll ps := by
    simp [meetAll, List.foldr_map, Claim.support]
  simp only [deriveSupports, hne', hmap, choices_singletons, combineStatus, hps,
    Bool.false_eq_true, if_false, List.map_cons, List.map_nil, Support.combine, hst,
    combineAssumptions, List.flatMap_map]
  rfl

/-! ## Requirements on supports -/

/-- A requirement on a conclusion: one of its supports must reach the status `required`
and rest on no assumption outside `allowed`. With `allowed = []`, an assumption-free
support is required. -/
structure SupportRequirement where
  conclusion : String
  required : Status
  allowed : List String
  deriving DecidableEq, Repr

/-- The support `s` meets the requirement `r`. -/
def SupportRequirement.Meets (r : SupportRequirement) (s : Support) : Prop :=
  r.required ≤ s.status ∧ ∀ a ∈ s.assumptions, a ∈ r.allowed

/-- The computable form of `SupportRequirement.Meets`. -/
def SupportRequirement.meets (r : SupportRequirement) (s : Support) : Bool :=
  r.required.ble s.status && s.assumptions.all (· ∈ r.allowed)

theorem SupportRequirement.meets_iff (r : SupportRequirement) (s : Support) :
    r.meets s = true ↔ r.Meets s := by
  simp only [meets, Meets, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]; rfl

/-- A support that meets a requirement still meets it when replaced by one at least as
strong. -/
theorem SupportRequirement.Meets.mono {r : SupportRequirement} {s t : Support}
    (hst : s.Le t) (h : r.Meets s) : r.Meets t :=
  ⟨Status.le_trans h.1 hst.1, fun a ha => h.2 a (hst.2 a ha)⟩

/-- Security: no silent weakening by derivation. If a derived support meets `r`, so does
some support of every premise; if no support of one premise meets `r`, no derived
support does. -/
theorem deriveSupports_no_silent_weakening {e sc : String} {ps : List Conclusion}
    {p : Conclusion} {r : SupportRequirement} (hp : p ∈ ps)
    (hnone : ∀ t ∈ p.supports, ¬ r.Meets t) :
    ∀ s ∈ deriveSupports e sc ps, ¬ r.Meets s := fun s hs hm => by
  obtain ⟨t, ht, hle⟩ := deriveSupports_le hs hp
  exact hnone t ht (hm.mono hle)

/-- A support profile: requirements on conclusions. -/
abbrev SupportProfile := List SupportRequirement

/-- `r` is satisfied by `cs`: the conclusion of `cs` with id `r.conclusion` (the first)
exists, none of its supports is refuted (fail closed), and one of its supports meets
`r`. -/
def SupportRequirement.Satisfied (cs : List Conclusion) (r : SupportRequirement) : Prop :=
  ∃ c, cs.find? (·.id == r.conclusion) = some c ∧
    (∀ s ∈ c.supports, s.status ≠ .refuted) ∧ ∃ s ∈ c.supports, r.Meets s

/-- The computable form of `SupportRequirement.Satisfied`. -/
def SupportRequirement.holds (cs : List Conclusion) (r : SupportRequirement) : Bool :=
  match cs.find? (·.id == r.conclusion) with
  | none => false
  | some c => c.supports.all (·.status != .refuted) && c.supports.any r.meets

theorem SupportRequirement.holds_iff (cs : List Conclusion) (r : SupportRequirement) :
    r.holds cs = true ↔ r.Satisfied cs := by
  unfold holds Satisfied
  cases cs.find? (·.id == r.conclusion) with
  | none => simp
  | some c => simp [SupportRequirement.meets_iff]

/-- Security, fail closed: a conclusion with a refuted support satisfies no requirement,
whatever its other supports. -/
theorem not_satisfied_of_refuted {cs : List Conclusion} {r : SupportRequirement}
    {c : Conclusion} {s : Support} (hc : cs.find? (·.id == r.conclusion) = some c)
    (hs : s ∈ c.supports) (hr : s.status = .refuted) : ¬ r.Satisfied cs := by
  rintro ⟨d, hd, hno, _⟩
  rw [hc] at hd
  cases hd
  exact hno s hs hr

/-- Check the conclusions `cs` against the profile `p`: the requirements of `p` that `cs`
does not satisfy, in the order of `p`. The profile is met exactly when this is empty. -/
def checkSupports (cs : List Conclusion) (p : SupportProfile) : List SupportRequirement :=
  p.filter fun r => !r.holds cs

theorem mem_checkSupports {cs : List Conclusion} {p : SupportProfile}
    {r : SupportRequirement} : r ∈ checkSupports cs p ↔ r ∈ p ∧ ¬ r.Satisfied cs := by
  simp [checkSupports, ← SupportRequirement.holds_iff]

/-- Soundness and completeness: nothing is reported exactly when every requirement of the
profile is satisfied. -/
theorem checkSupports_eq_nil_iff {cs : List Conclusion} {p : SupportProfile} :
    checkSupports cs p = [] ↔ ∀ r ∈ p, r.Satisfied cs := by
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · intro h r hr
    exact Classical.byContradiction fun hs => h r (mem_checkSupports.2 ⟨hr, hs⟩)
  · intro h r hr
    exact (mem_checkSupports.1 hr).2 (h r (mem_checkSupports.1 hr).1)

/-- Security, fail closed: adding a refuted support to a conclusion makes every
requirement on it unmet (the conclusion is the first with its id). -/
theorem checkSupports_addSupports_refuted {cs ds : List Conclusion} {c : Conclusion}
    {ss : List Support} {s : Support} {p : SupportProfile} {r : SupportRequirement}
    (hpre : ∀ d ∈ cs, d.id ≠ c.id) (hs : s ∈ ss) (hr : s.status = .refuted) (hrp : r ∈ p)
    (hrc : r.conclusion = c.id) : r ∈ checkSupports (cs ++ c.addSupports ss :: ds) p := by
  have hnone : cs.find? (·.id == r.conclusion) = none :=
    List.find?_eq_none.2 fun d hd => by simpa [hrc] using hpre d hd
  have hfind : (cs ++ c.addSupports ss :: ds).find? (·.id == r.conclusion) =
      some (c.addSupports ss) := by
    rw [hrc] at hnone ⊢
    simp [List.find?_append, hnone, List.find?_cons, Conclusion.addSupports]
  exact mem_checkSupports.2
    ⟨hrp, not_satisfied_of_refuted hfind (mem_addSupports.2 (.inr hs)) hr⟩

/-- `Extended cs cs'`: `cs'` lists the same ids in the same order as `cs`, each with every
support it had in `cs` and possibly more, none of them refuted: every refuted support of
`cs'` was already in `cs`. -/
inductive Extended : List Conclusion → List Conclusion → Prop
  | nil : Extended [] []
  | cons {c c' : Conclusion} {cs cs' : List Conclusion} :
      c.id = c'.id → (∀ s ∈ c.supports, s ∈ c'.supports) →
      (∀ s ∈ c'.supports, s.status = .refuted → s ∈ c.supports) → Extended cs cs' →
      Extended (c :: cs) (c' :: cs')

theorem Extended.refl : (cs : List Conclusion) → Extended cs cs
  | [] => .nil
  | _ :: cs => .cons rfl (fun _ h => h) (fun _ h _ => h) (Extended.refl cs)

/-- Adding independent supports that are not refuted to one conclusion of a list extends
the list. -/
theorem Extended.addSupports (cs ds : List Conclusion) (c : Conclusion) (ss : List Support)
    (hss : ∀ s ∈ ss, s.status ≠ .refuted) :
    Extended (cs ++ c :: ds) (cs ++ c.addSupports ss :: ds) := by
  induction cs with
  | nil =>
    refine .cons rfl (fun _ h => mem_addSupports.2 (.inl h)) (fun s h hr => ?_)
      (Extended.refl ds)
    rcases mem_addSupports.1 h with h | h
    · exact h
    · exact absurd hr (hss s h)
  | cons _ _ ih => exact .cons rfl (fun _ h => h) (fun _ h _ => h) ih

theorem SupportRequirement.Satisfied.mono {cs cs' : List Conclusion} {r : SupportRequirement}
    (hx : Extended cs cs') (h : r.Satisfied cs) : r.Satisfied cs' := by
  induction hx with
  | nil => exact h
  | @cons c c' _ _ hid hsub hnew _ ih =>
    obtain ⟨d, hd, hreq⟩ := h
    by_cases hc : (c.id == r.conclusion) = true
    · have hc' : (c'.id == r.conclusion) = true := hid ▸ hc
      simp only [List.find?_cons, hc] at hd
      cases hd
      obtain ⟨hno, s, hs, hm⟩ := hreq
      exact ⟨c', by simp [List.find?_cons, hc'],
        fun t ht hr => hno t (hnew t ht hr) hr, s, hsub s hs, hm⟩
    · have hc0 : (c.id == r.conclusion) = false := by simpa using hc
      have hc' : (c'.id == r.conclusion) = false := hid ▸ hc0
      simp only [List.find?_cons, hc0] at hd
      obtain ⟨d', hd', hreq'⟩ := ih ⟨d, hd, hreq⟩
      exact ⟨d', by simp [List.find?_cons, hc', hd'], hreq'⟩

/-- Monotonicity: adding supports that are not refuted never turns "met" into "unmet". -/
theorem checkSupports_mono {cs cs' : List Conclusion} {p : SupportProfile}
    (hx : Extended cs cs') (h : checkSupports cs p = []) : checkSupports cs' p = [] :=
  checkSupports_eq_nil_iff.2 fun r hr => (checkSupports_eq_nil_iff.1 h r hr).mono hx

/-- `Extended` relates premise lists of the same length, position by position. -/
theorem Extended.length_eq {ps ps' : List Conclusion} (hx : Extended ps ps') :
    ps.length = ps'.length := by
  induction hx with
  | nil => rfl
  | cons _ _ _ _ ih => simp [ih]

theorem choices_mono {ps ps' : List Conclusion} (hx : Extended ps ps') {c : List Support}
    (hc : c ∈ choices (ps.map (·.supports))) : c ∈ choices (ps'.map (·.supports)) := by
  induction hx generalizing c with
  | nil => exact hc
  | cons _ hsub _ _ ih =>
    simp only [List.map_cons, choices, List.mem_flatMap, List.mem_map] at hc ⊢
    obtain ⟨a, ha, c', hc', rfl⟩ := hc
    exact ⟨a, hsub a ha, c', ih hc', rfl⟩

/-- Monotonicity of derivation: adding supports to the premises never removes a derived
support. It can add derived supports, and one of them is refuted when it takes a refuted
support of another premise; the check then fails closed. -/
theorem deriveSupports_mono {e sc : String} {ps ps' : List Conclusion} (hx : Extended ps ps')
    {s : Support} (hs : s ∈ deriveSupports e sc ps) : s ∈ deriveSupports e sc ps' := by
  obtain ⟨hne, c, hc, rfl⟩ := mem_deriveSupports.1 hs
  have hne' : ps' ≠ [] := by
    intro h
    have := hx.length_eq
    simp [h] at this
    exact hne this
  exact mem_deriveSupports.2 ⟨hne', c, choices_mono hx hc, rfl⟩

/-! ## Completeness of supports against an inventory

The check of supports fails closed on a refuted support, so removing that support from a
conclusion can turn "unmet" into "met". As for claims, this is detected only against an
`Inventory`, which here gives the number of supports of each conclusion
(`SupportRequirement.SatisfiedComplete.of_sublist`). The integrity of the inventory is assumed,
as for claims.
-/

/-- `r` is satisfied by `cs`, and the conclusion of `cs` with id `r.conclusion` (the first) has
exactly as many supports as the inventory `inv` says. -/
def SupportRequirement.SatisfiedComplete (inv : Inventory) (cs : List Conclusion)
    (r : SupportRequirement) : Prop :=
  (∃ c, cs.find? (·.id == r.conclusion) = some c ∧ c.supports.length = inv r.conclusion) ∧
    r.Satisfied cs

/-- The computable form of `SupportRequirement.SatisfiedComplete`. -/
def SupportRequirement.holdsComplete (inv : Inventory) (cs : List Conclusion)
    (r : SupportRequirement) : Bool :=
  (match cs.find? (·.id == r.conclusion) with
    | none => false
    | some c => c.supports.length == inv r.conclusion) && r.holds cs

theorem SupportRequirement.holdsComplete_iff (inv : Inventory) (cs : List Conclusion)
    (r : SupportRequirement) : r.holdsComplete inv cs = true ↔ r.SatisfiedComplete inv cs := by
  unfold holdsComplete SatisfiedComplete
  rw [Bool.and_eq_true, SupportRequirement.holds_iff]
  cases cs.find? (·.id == r.conclusion) <;> simp

/-- Check the conclusions `cs` against the profile `p` and the inventory `inv`: as
`checkSupports`, with a requirement also reported when the number of supports of its
conclusion is not the inventory's. -/
def checkSupportsComplete (inv : Inventory) (cs : List Conclusion) (p : SupportProfile) :
    List SupportRequirement :=
  p.filter fun r => !r.holdsComplete inv cs

/-- Soundness and completeness against an inventory: nothing is reported exactly when every
requirement of the profile is satisfied and its conclusion has the inventory's number of
supports. -/
theorem checkSupportsComplete_eq_nil_iff {inv : Inventory} {cs : List Conclusion}
    {p : SupportProfile} :
    checkSupportsComplete inv cs p = [] ↔ ∀ r ∈ p, r.SatisfiedComplete inv cs := by
  simp [checkSupportsComplete, List.filter_eq_nil_iff, SupportRequirement.holdsComplete_iff]

/-- Security: against an inventory that the supports of the conclusion `c` match, the
conclusion `c'` with a sublist of those supports satisfies `r` only if `c` does. Removing
supports never turns "unmet" into "met". -/
theorem SupportRequirement.SatisfiedComplete.of_sublist {inv : Inventory}
    {cs cs' : List Conclusion} {r : SupportRequirement} {c c' : Conclusion}
    (hc : cs.find? (·.id == r.conclusion) = some c)
    (hc' : cs'.find? (·.id == r.conclusion) = some c')
    (hsub : c'.supports.Sublist c.supports) (hinv : c.supports.length = inv r.conclusion)
    (h : r.SatisfiedComplete inv cs') : r.SatisfiedComplete inv cs := by
  obtain ⟨⟨d, hd, hlen⟩, e, he, hno, hm⟩ := h
  rw [hc'] at hd he
  cases hd
  cases he
  have heq : c'.supports = c.supports := hsub.eq_of_length (hlen.trans hinv.symm)
  exact ⟨⟨c, hc, hinv⟩, c, hc, heq ▸ hno, heq ▸ hm⟩

/-! ## Requirements with allowed assumptions

`Requirement.Satisfied` allows no assumption. A claim that names assumptions
(`Claim.assumptions`), or that is itself an assumption (`assumed`), is accepted only by a
requirement that names what it carries (`Claim.carried`): `Requirement.SatisfiedAllowing` asks,
of every claim with the id, the level of the requirement and that each carried assumption is in
a list `allowed` that the requirement states. It is `SupportRequirement.Meets` applied to every
claim with the id, read as a support (`Claim.support`). With `allowed = []` it is
`Requirement.Satisfied`, and `checkAllowing` is `check`.

What is proven, by theorem:

* with nothing allowed it is the plain check, for one requirement
  (`Requirement.satisfied_iff_satisfiedAllowing_nil`) and for a profile, where the requirements
  reported are those that `check` reports (`checkAllowing_nil`,
  `check_met_iff_checkAllowing_nil`); what the plain check accepts is accepted under every
  allowed list (`Requirement.Satisfied.satisfiedAllowing`);
* allowing assumptions never lowers the level: it is never more permissive than the level alone
  (`Requirement.SatisfiedAllowing.satisfiedLevel`). It can be more permissive than the plain
  check, which is its purpose, and it is the same when no claim with the id carries an
  assumption (`Requirement.satisfiedAllowing_iff_satisfied`), or when the required status is
  `proven` or `tested` and no claim with the id names an assumption
  (`Requirement.satisfiedAllowing_iff_satisfied_of_floor`);
* security, no unconditional acceptance: a claim with the id that carries an assumption outside
  `allowed` fails the requirement, whatever its status
  (`Requirement.not_satisfiedAllowing_of_not_allowed`);
* allowing more assumptions never turns "satisfied" into "not satisfied"
  (`Requirement.SatisfiedAllowing.mono_allowed`);
* a refuted claim with the id still fails the requirement
  (`Requirement.not_satisfiedAllowing_of_refuted`), wherever it stands
  (`Requirement.satisfiedAllowing_perm`, `checkAllowing_perm`);
* allowing the name of an `assumed` claim does not lower the status that is required: for
  `proven` or `tested`, an `assumed` claim with the id fails for every `allowed`
  (`Requirement.not_satisfiedAllowing_of_assumed`);
* the check is sound and complete: `checkAllowing_eq_nil_iff`, `mem_checkAllowing`;
* strengthening evidence (`Strengthened`) never turns "met" into "unmet", for every allowed
  list: `Requirement.SatisfiedAllowing.mono`, `checkAllowing_mono`;
* the reasons of refusal (`Requirement.refusals`) are empty exactly when the requirement is met
  (`Requirement.refusals_eq_nil_iff`), and they are the same, up to their order, for any
  reordering of the claims (`Requirement.refusals_perm`).

What this section does not contain: a conclusion that rests on a tested claim and on an assumed
claim together has, by `combineStatus`, the status `unknown`, and no `allowed` list makes it
reach `tested`; the derivation that reads such a chain as `tested` under the name of the
assumption is `deriveUnder` (the section "Derivation under named assumptions" below). Whether
an allowed assumption holds is outside the model.
-/

/-- `r` is satisfied by `cs` under the allowed assumptions `allowed`: some claim of `cs` has the
id `r.claim`, and every claim of `cs` with that id is at least as strong as `r.required` and
carries (`Claim.carried`) no assumption outside `allowed`. It is `SupportRequirement.Meets` for
every claim with the id, read as a support; `Requirement.satisfiedAllowing_iff` unfolds it. -/
def Requirement.SatisfiedAllowing (allowed : List String) (cs : List Claim) (r : Requirement) :
    Prop :=
  (∃ c ∈ cs, c.id = r.claim) ∧
    ∀ c ∈ cs, c.id = r.claim →
      SupportRequirement.Meets ⟨r.claim, r.required, allowed⟩ c.support

/-- `Requirement.SatisfiedAllowing` in terms of statuses and carried assumptions. -/
theorem Requirement.satisfiedAllowing_iff {allowed : List String} {cs : List Claim}
    {r : Requirement} :
    r.SatisfiedAllowing allowed cs ↔ (∃ c ∈ cs, c.id = r.claim) ∧
      ∀ c ∈ cs, c.id = r.claim →
        r.required ≤ c.status ∧ ∀ a ∈ c.carried, a ∈ allowed :=
  Iff.rfl

/-- The computable form of `Requirement.SatisfiedAllowing`. -/
def Requirement.holdsAllowing (allowed : List String) (cs : List Claim) (r : Requirement) : Bool :=
  cs.any (·.id == r.claim) && cs.all fun c =>
    !(c.id == r.claim) || (SupportRequirement.mk r.claim r.required allowed).meets c.support

theorem Requirement.holdsAllowing_iff (allowed : List String) (cs : List Claim) (r : Requirement) :
    r.holdsAllowing allowed cs = true ↔ r.SatisfiedAllowing allowed cs := by
  simp only [holdsAllowing, SatisfiedAllowing, Bool.and_eq_true, List.any_eq_true,
    List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne,
    SupportRequirement.meets_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun c hc hid => (h2 c hc).resolve_left fun hne => hne hid⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun c hc => ?_⟩
    by_cases hid : c.id = r.claim
    · exact .inr (h2 c hc hid)
    · exact .inl hid

instance (allowed : List String) (cs : List Claim) (r : Requirement) :
    Decidable (r.SatisfiedAllowing allowed cs) :=
  decidable_of_iff _ (r.holdsAllowing_iff allowed cs)

/-- Allowing assumptions never lowers the level: a requirement satisfied under any `allowed`
list reaches its level (`Requirement.SatisfiedLevel`). It need not be satisfied in the sense of
`Requirement.Satisfied`, which allows nothing: a `proven` claim that names `h` meets the
requirement that allows `h`, and not the plain one (a `#guard` at the end of this file). -/
theorem Requirement.SatisfiedAllowing.satisfiedLevel {allowed : List String} {cs : List Claim}
    {r : Requirement} (h : r.SatisfiedAllowing allowed cs) : r.SatisfiedLevel cs :=
  ⟨h.1, fun c hc hid => (h.2 c hc hid).1⟩

/-- The plain check is the check with nothing allowed. -/
theorem Requirement.satisfied_iff_satisfiedAllowing_nil {cs : List Claim} {r : Requirement} :
    r.Satisfied cs ↔ r.SatisfiedAllowing [] cs :=
  and_congr_right fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    and_congr_right fun _ => List.eq_nil_iff_forall_not_mem.trans
      (forall_congr' fun _ => ⟨fun h ha => absurd ha h, fun h ha => nomatch h ha⟩)

/-- The computable forms agree: `Requirement.holds` is `Requirement.holdsAllowing` with nothing
allowed. -/
theorem Requirement.holds_eq_holdsAllowing_nil (cs : List Claim) (r : Requirement) :
    r.holds cs = r.holdsAllowing [] cs :=
  Bool.eq_iff_iff.2 (by
    rw [holds_iff, holdsAllowing_iff]; exact satisfied_iff_satisfiedAllowing_nil)

/-- Monotone in the allowed list: a requirement satisfied under `allowed` is satisfied under
every list that contains `allowed`. -/
theorem Requirement.SatisfiedAllowing.mono_allowed {allowed allowed' : List String}
    {cs : List Claim} {r : Requirement} (hsub : allowed ⊆ allowed')
    (h : r.SatisfiedAllowing allowed cs) : r.SatisfiedAllowing allowed' cs :=
  ⟨h.1, fun c hc hid => ⟨(h.2 c hc hid).1, fun a ha => hsub ((h.2 c hc hid).2 a ha)⟩⟩

/-- What the plain check accepts is accepted under every allowed list. -/
theorem Requirement.Satisfied.satisfiedAllowing {allowed : List String} {cs : List Claim}
    {r : Requirement} (h : r.Satisfied cs) : r.SatisfiedAllowing allowed cs :=
  (satisfied_iff_satisfiedAllowing_nil.1 h).mono_allowed (List.nil_subset _)

/-- Compatibility: when no claim of `cs` with the id `r.claim` carries an assumption, the
allowed list changes nothing: the requirement is satisfied under it exactly when the plain check
satisfies it (and, by `Requirement.satisfied_iff_satisfiedLevel`, when its level is reached). -/
theorem Requirement.satisfiedAllowing_iff_satisfied {allowed : List String} {cs : List Claim}
    {r : Requirement} (hno : ∀ c ∈ cs, c.id = r.claim → c.carried = []) :
    r.SatisfiedAllowing allowed cs ↔ r.Satisfied cs :=
  ⟨fun h => (satisfied_iff_satisfiedLevel hno).2 h.satisfiedLevel, Satisfied.satisfiedAllowing⟩

/-- A claim that is not `assumed` carries exactly its named assumptions. -/
theorem Claim.carried_of_ne_assumed {c : Claim} (h : c.status ≠ .assumed) :
    c.carried = c.assumptions := by
  simp [Claim.carried, h]

/-- Compatibility for a required status of `proven` or `tested`: when no claim of `cs` with the
id `r.claim` names an assumption (`Claim.assumptions`), the allowed list changes nothing: the
requirement is satisfied under it exactly when the plain check satisfies it (and, by
`Requirement.satisfied_iff_satisfiedLevel_of_floor`, when its level is reached). A claim with
the id may be `assumed`, and so carry its own id: it fails every reading, since `assumed` is
below neither `proven` nor `tested`. -/
theorem Requirement.satisfiedAllowing_iff_satisfied_of_floor {allowed : List String}
    {cs : List Claim} {r : Requirement} (hreq : r.required = .proven ∨ r.required = .tested)
    (hno : ∀ c ∈ cs, c.id = r.claim → c.assumptions = []) :
    r.SatisfiedAllowing allowed cs ↔ r.Satisfied cs :=
  ⟨fun h => (satisfied_iff_satisfiedLevel_of_floor hreq hno).2 h.satisfiedLevel,
    Satisfied.satisfiedAllowing⟩

/-- Security, no unconditional acceptance: a claim with the id of a requirement that carries an
assumption outside `allowed` fails the requirement, whatever its status and whatever the other
claims with that id say. -/
theorem Requirement.not_satisfiedAllowing_of_not_allowed {allowed : List String}
    {cs : List Claim} {r : Requirement} {c : Claim} {a : String} (hc : c ∈ cs)
    (hid : c.id = r.claim) (ha : a ∈ c.carried) (hna : a ∉ allowed) :
    ¬ r.SatisfiedAllowing allowed cs :=
  fun h => hna ((h.2 c hc hid).2 a ha)

/-- Security: a refuted claim with the id of a requirement fails it under every `allowed` list
(a requirement for `refuted` is excepted, as in `Requirement.not_satisfied_of_refuted`). -/
theorem Requirement.not_satisfiedAllowing_of_refuted {allowed : List String} {cs : List Claim}
    {r : Requirement} {c : Claim} (hc : c ∈ cs) (hid : c.id = r.claim)
    (hr : c.status = .refuted) (hreq : r.required ≠ .refuted) :
    ¬ r.SatisfiedAllowing allowed cs := fun h => by
  have hle : r.required ≤ c.status := (h.2 c hc hid).1
  rw [hr] at hle
  exact hreq (Status.le_antisymm hle (Status.refuted_le _))

/-- Monotonicity under an allowed list: strengthening the evidence (`Strengthened`) never turns
"satisfied" into "not satisfied", whatever is allowed. This is why a stronger claim carries no
assumption that the weaker did not: for the list that allows exactly what the weaker claim
carries, nothing less would do. -/
theorem Requirement.SatisfiedAllowing.mono {allowed : List String} {cs cs' : List Claim}
    {r : Requirement} (hs : Strengthened cs cs') (h : r.SatisfiedAllowing allowed cs) :
    r.SatisfiedAllowing allowed cs' := by
  obtain ⟨⟨d, hd, hdid⟩, hall⟩ := h
  obtain ⟨d', hd', hdid'⟩ := hs.exists_of_mem_left hd
  refine ⟨⟨d', hd', hdid'.trans hdid⟩, fun x' hx' hxid' => ?_⟩
  obtain ⟨x, hx, hxid, hle⟩ := hs.exists_of_mem_right hx'
  exact (hall x hx (hxid.trans hxid')).mono (show x.support.Le x'.support from hle)

/-- A requirement is satisfied under `allowed` by a list of claims exactly when it is satisfied
under `allowed` by any reordering of it. -/
theorem Requirement.satisfiedAllowing_perm {allowed : List String} {cs cs' : List Claim}
    {r : Requirement} (hp : cs.Perm cs') :
    r.SatisfiedAllowing allowed cs ↔ r.SatisfiedAllowing allowed cs' := by
  simp only [SatisfiedAllowing, hp.mem_iff]

/-- The status that is required is not lowered by allowing a name: when `r.required` is `proven`
or `tested`, an `assumed` claim with the id fails the requirement for every `allowed` list, the
one that names the claim included. -/
theorem Requirement.not_satisfiedAllowing_of_assumed {allowed : List String} {cs : List Claim}
    {r : Requirement} {c : Claim} (hreq : r.required = .proven ∨ r.required = .tested)
    (hc : c ∈ cs) (hid : c.id = r.claim) (hs : c.status = .assumed) :
    ¬ r.SatisfiedAllowing allowed cs := fun h => by
  have hle : r.required ≤ c.status := (h.2 c hc hid).1
  rw [hs] at hle
  rcases hreq with hr | hr <;> rw [hr] at hle <;> exact absurd hle (by decide)

/-- A requirement with the assumptions that it allows: the claim `claim` must reach the status
`required` and carry no assumption outside `allowed`. Without an `allowed` list, none is
allowed. -/
structure AllowingRequirement extends Requirement where
  allowed : List String := []
  deriving DecidableEq, Repr

/-- A profile of requirements, each with the assumptions that it allows. -/
abbrev AllowingProfile := List AllowingRequirement

/-- Check the claims `cs` against the profile `p`: the requirements of `p` that `cs` does not
satisfy under their own allowed assumptions (`Requirement.SatisfiedAllowing`), in the order of
`p`. The profile is met exactly when this is empty. -/
def checkAllowing (cs : List Claim) (p : AllowingProfile) : List AllowingRequirement :=
  p.filter fun r => !r.toRequirement.holdsAllowing r.allowed cs

theorem mem_checkAllowing {cs : List Claim} {p : AllowingProfile} {r : AllowingRequirement} :
    r ∈ checkAllowing cs p ↔ r ∈ p ∧ ¬ r.toRequirement.SatisfiedAllowing r.allowed cs := by
  simp [checkAllowing, ← Requirement.holdsAllowing_iff]

/-- Soundness and completeness: nothing is reported exactly when every requirement of the
profile is satisfied under its own allowed assumptions. -/
theorem checkAllowing_eq_nil_iff {cs : List Claim} {p : AllowingProfile} :
    checkAllowing cs p = [] ↔ ∀ r ∈ p, r.toRequirement.SatisfiedAllowing r.allowed cs := by
  simp [checkAllowing, List.filter_eq_nil_iff, Requirement.holdsAllowing_iff]

/-- The requirements reported do not depend on the order of the claims. -/
theorem checkAllowing_perm {cs cs' : List Claim} (hp : cs.Perm cs') (p : AllowingProfile) :
    checkAllowing cs p = checkAllowing cs' p :=
  List.filter_congr fun r _ => congrArg (!·) (Bool.eq_iff_iff.2 (by
    rw [Requirement.holdsAllowing_iff, Requirement.holdsAllowing_iff]
    exact Requirement.satisfiedAllowing_perm hp))

/-- Monotonicity: strengthening the evidence never turns "met" into "unmet", whatever each
requirement allows. -/
theorem checkAllowing_mono {cs cs' : List Claim} {p : AllowingProfile}
    (hs : Strengthened cs cs') (h : checkAllowing cs p = []) : checkAllowing cs' p = [] :=
  checkAllowing_eq_nil_iff.2 fun r hr => (checkAllowing_eq_nil_iff.1 h r hr).mono hs

/-- `r` is satisfied by `cs` under `allowed`, and `cs` has exactly as many claims with id
`r.claim` as the inventory `inv` says. -/
def Requirement.SatisfiedAllowingComplete (inv : Inventory) (allowed : List String)
    (cs : List Claim) (r : Requirement) : Prop :=
  cs.countP (·.id == r.claim) = inv r.claim ∧ r.SatisfiedAllowing allowed cs

/-- Check the claims `cs` against the profile `p` and the inventory `inv`: as `checkAllowing`,
with a requirement also reported when the number of claims with its id is not the
inventory's. -/
def checkAllowingComplete (inv : Inventory) (cs : List Claim) (p : AllowingProfile) :
    List AllowingRequirement :=
  p.filter fun r => !(cs.countP (·.id == r.claim) == inv r.claim &&
    r.toRequirement.holdsAllowing r.allowed cs)

/-- Soundness and completeness against an inventory. -/
theorem checkAllowingComplete_eq_nil_iff {inv : Inventory} {cs : List Claim}
    {p : AllowingProfile} : checkAllowingComplete inv cs p = [] ↔
      ∀ r ∈ p, r.toRequirement.SatisfiedAllowingComplete inv r.allowed cs := by
  simp [checkAllowingComplete, List.filter_eq_nil_iff, Requirement.holdsAllowing_iff,
    Requirement.SatisfiedAllowingComplete]

/-- Security: against an inventory that the claims `cs` match on the id of `r`, a sublist of
`cs` satisfies `r` under `allowed` only if `cs` does. Removing claims never turns "unmet" into
"met", whatever is allowed. -/
theorem Requirement.SatisfiedAllowingComplete.of_sublist {inv : Inventory}
    {allowed : List String} {cs cs' : List Claim} {r : Requirement} (hsub : cs'.Sublist cs)
    (hinv : cs.countP (·.id == r.claim) = inv r.claim)
    (h : r.SatisfiedAllowingComplete inv allowed cs') :
    r.SatisfiedAllowingComplete inv allowed cs := by
  have hf : cs'.filter (·.id == r.claim) = cs.filter (·.id == r.claim) :=
    (hsub.filter _).eq_of_length (by
      rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter, h.1, hinv])
  obtain ⟨⟨c, hc, hid⟩, hall⟩ := h.2
  refine ⟨hinv, ⟨c, hsub.subset hc, hid⟩, fun d hd hdid => hall d ?_ hdid⟩
  have hd' : d ∈ cs.filter (·.id == r.claim) := List.mem_filter.2 ⟨hd, by simpa using hdid⟩
  rw [← hf] at hd'
  exact (List.mem_filter.1 hd').1

/-- Security: against an inventory that the claims `cs` match on every id of the profile, a
sublist of `cs` reports nothing only if `cs` reports nothing. -/
theorem checkAllowingComplete_of_sublist {inv : Inventory} {cs cs' : List Claim}
    {p : AllowingProfile} (hsub : cs'.Sublist cs)
    (hinv : ∀ r ∈ p, cs.countP (·.id == r.claim) = inv r.claim)
    (h : checkAllowingComplete inv cs' p = []) : checkAllowingComplete inv cs p = [] :=
  checkAllowingComplete_eq_nil_iff.2 fun r hr =>
    (checkAllowingComplete_eq_nil_iff.1 h r hr).of_sublist hsub (hinv r hr)

/-- The plain check is the check with nothing allowed: for a profile read with no allowed
assumption, `checkAllowing` reports the requirements that `check` reports (`failing`), in the
same order. -/
theorem checkAllowing_nil (cs : List Claim) (p : Profile) :
    checkAllowing cs (p.map fun r => { toRequirement := r }) =
      (failing cs p).map fun r => { toRequirement := r } := by
  rw [checkAllowing, failing, List.filter_map]
  exact congrArg _ (List.filter_congr fun r _ =>
    congrArg (!·) (Requirement.holds_eq_holdsAllowing_nil cs r).symm)

/-- `check` is met exactly when `checkAllowing`, with nothing allowed, reports nothing. -/
theorem check_met_iff_checkAllowing_nil {cs : List Claim} {p : Profile} :
    check cs p = .met ↔ checkAllowing cs (p.map fun r => { toRequirement := r }) = [] := by
  rw [checkAllowing_nil, List.map_eq_nil_iff, check_eq]
  by_cases hf : failing cs p = [] <;> simp [hf]

/-! ## Reasons of refusal -/

/-- Why a requirement is not met: no claim has its id, a claim with its id is below the level
(with the status of that claim), or a claim with its id carries assumptions that are not
allowed (with those assumptions). The second and the third are independent: one claim can give
both. -/
inductive Refusal where
  | noClaim
  | level (actual : Status)
  | assumptions (notAllowed : List String)
  deriving DecidableEq, Repr

/-- The reasons why `cs` does not satisfy `r` under the allowed assumptions `allowed`: `noClaim`
when no claim has the id, and then, for each claim with the id in the order of `cs`, `level`
when its status is below `r.required` and `assumptions` when it carries assumptions outside
`allowed`. For the plain `check`, `allowed` is `[]`. There is none exactly when the requirement
is satisfied (`Requirement.refusals_eq_nil_iff`). -/
def Requirement.refusals (allowed : List String) (cs : List Claim) (r : Requirement) :
    List Refusal :=
  (if cs.any (·.id == r.claim) then [] else [.noClaim]) ++
    cs.flatMap fun c =>
      if c.id == r.claim then
        (if r.required.ble c.status then [] else [.level c.status]) ++
          (if c.carried.all (allowed.contains ·) then []
            else [.assumptions (c.carried.filter (!allowed.contains ·))])
      else []

/-- A requirement has no reason of refusal exactly when it is satisfied. -/
theorem Requirement.refusals_eq_nil_iff {allowed : List String} {cs : List Claim}
    {r : Requirement} : r.refusals allowed cs = [] ↔ r.SatisfiedAllowing allowed cs := by
  simp only [refusals, List.append_eq_nil_iff, List.flatMap_eq_nil_iff, satisfiedAllowing_iff]
  refine and_congr (by simp) (forall_congr' fun c => forall_congr' fun _ => ?_)
  by_cases hid : c.id = r.claim
  · have hle : r.required ≤ c.status ↔ r.required.ble c.status = true := Iff.rfl
    by_cases hl : r.required.ble c.status = true <;>
      by_cases ha : c.carried.all (allowed.contains ·) = true <;> simp_all
  · simp [hid]

/-- The plain check has no reason of refusal exactly when the requirement is satisfied. -/
theorem Requirement.refusals_nil_eq_nil_iff {cs : List Claim} {r : Requirement} :
    r.refusals [] cs = [] ↔ r.Satisfied cs :=
  refusals_eq_nil_iff.trans satisfied_iff_satisfiedAllowing_nil.symm

/-- The reasons of refusal of a reordering of the claims are a reordering of the reasons. -/
theorem Requirement.refusals_perm {allowed : List String} {cs cs' : List Claim}
    {r : Requirement} (hp : cs.Perm cs') :
    (r.refusals allowed cs).Perm (r.refusals allowed cs') := by
  unfold refusals
  rw [hp.any_eq]
  exact (hp.flatMap_right _).append_left _

/-- `noClaim` is a reason exactly when no claim has the id. -/
theorem Requirement.noClaim_mem_refusals {allowed : List String} {cs : List Claim}
    {r : Requirement} :
    Refusal.noClaim ∈ r.refusals allowed cs ↔ ∀ c ∈ cs, c.id ≠ r.claim := by
  have hno : ∀ c : Claim, Refusal.noClaim ∉
      (if c.id == r.claim then
        (if r.required.ble c.status then [] else [Refusal.level c.status]) ++
          (if c.carried.all (allowed.contains ·) then []
            else [Refusal.assumptions (c.carried.filter (!allowed.contains ·))])
      else []) := by
    intro c
    split
    · split <;> split <;> simp
    · simp
  simp only [refusals, List.mem_append, List.mem_flatMap]
  constructor
  · rintro (h | ⟨c, _, hc⟩)
    · by_cases hany : cs.any (·.id == r.claim) = true
      · simp [hany] at h
      · simpa using hany
    · exact absurd hc (hno c)
  · intro h
    have hany : cs.any (·.id == r.claim) = false := by simpa using h
    exact .inl (by simp [hany])

/-- `level s` is a reason exactly when a claim with the id has the status `s`, and `s` is below
the level required. The level is reported whether or not the assumptions of that claim are
allowed. -/
theorem Requirement.level_mem_refusals {allowed : List String} {cs : List Claim}
    {r : Requirement} {s : Status} : Refusal.level s ∈ r.refusals allowed cs ↔
      ∃ c ∈ cs, c.id = r.claim ∧ c.status = s ∧ ¬ r.required ≤ s := by
  have hle : ∀ c : Claim, r.required ≤ c.status ↔ r.required.ble c.status = true :=
    fun _ => Iff.rfl
  simp only [refusals, List.mem_append, List.mem_flatMap]
  constructor
  · rintro (h | ⟨c, hc, h⟩)
    · split at h <;> simp at h
    · refine ⟨c, hc, ?_⟩
      split at h
      · rename_i hid
        rcases List.mem_append.1 h with h | h
        · split at h
          · simp at h
          · rename_i hl
            have hs : s = c.status := by simpa using h
            exact ⟨by simpa using hid, hs.symm, hs ▸ fun h => hl ((hle c).1 h)⟩
        · split at h <;> simp at h
      · simp at h
  · rintro ⟨c, hc, hid, rfl, hl⟩
    refine .inr ⟨c, hc, ?_⟩
    have hl' : r.required.ble c.status = false := by
      simpa using fun h => hl ((hle c).2 h)
    simp [hid, hl']

/-- `assumptions as` is a reason exactly when a claim with the id carries assumptions outside
`allowed`, and `as` lists them, in the order in which the claim carries them. -/
theorem Requirement.assumptions_mem_refusals {allowed : List String} {cs : List Claim}
    {r : Requirement} {as : List String} : Refusal.assumptions as ∈ r.refusals allowed cs ↔
      ∃ c ∈ cs, c.id = r.claim ∧
        as = c.carried.filter (!allowed.contains ·) ∧ as ≠ [] := by
  have hne : ∀ c : Claim, c.carried.all (allowed.contains ·) = true ↔
      c.carried.filter (!allowed.contains ·) = [] := by
    intro c
    simp [List.filter_eq_nil_iff]
  simp only [refusals, List.mem_append, List.mem_flatMap]
  constructor
  · rintro (h | ⟨c, hc, h⟩)
    · split at h <;> simp at h
    · refine ⟨c, hc, ?_⟩
      split at h
      · rename_i hid
        rcases List.mem_append.1 h with h | h
        · split at h <;> simp at h
        · split at h
          · simp at h
          · rename_i ha
            have hs : as = c.carried.filter (!allowed.contains ·) := by simpa using h
            exact ⟨by simpa using hid, hs, hs ▸ fun h => ha ((hne c).2 h)⟩
      · simp at h
  · rintro ⟨c, hc, hid, rfl, ha⟩
    refine .inr ⟨c, hc, ?_⟩
    have ha' : c.carried.all (allowed.contains ·) = false := by
      simpa using fun h => ha ((hne c).1 h)
    rw [show (c.id == r.claim) = true from beq_iff_eq.2 hid, ha']
    simp

/-! ## Derivation under named assumptions

`derive` reads an `assumed` premise twice: it lowers the status of the conclusion by the meet
(`proven` with `assumed` is `assumed`, `tested` with `assumed` is `unknown`), and it carries the
id of the premise as a named assumption. A conclusion that rests on tested evidence and on a
named assumption is therefore `unknown`, and no requirement "`tested`, allowing that assumption"
can be met by it.

`deriveUnder` reads an `assumed` premise once: as a name. Its status is the meet of the statuses
of the premises that are not `assumed` (`combineStatusUnder`), and its assumptions are those of
`derive` (`combineAssumptions`), which already hold the id of every `assumed` premise. The
conclusion reads "this level, under these assumptions", the two halves that
`Requirement.SatisfiedAllowing` asks for separately. `derive`, `deriveFrom`, `combineStatus` and
`Claim.carried` are unchanged.

What is proven, by theorem:

* the assumptions are kept: the conclusion carries exactly what its premises carry
  (`mem_deriveUnder_carried`, `deriveUnder_carried`);
* the level is that of the evidence that is not an assumption: with at least one premise, the
  status is the strongest status that no premise other than an `assumed` one is below
  (`combineStatusUnder_le`, `le_combineStatusUnder`, `le_combineStatusUnder_iff`); for no
  premise it is `unknown`, and for premises that are all `assumed` it is `proven`, under their
  names; a refuted premise gives `refuted`
  (`combineStatusUnder_refuted`), an `unknown` premise gives at most `unknown`
  (`combineStatusUnder_le_unknown`), and the status is never `assumed`
  (`combineStatusUnder_ne_assumed`);
* security, an assumption that is not allowed is never an unconditional guarantee: when a
  premise carries an assumption, the conclusion meets no requirement under the plain `check`
  (`Requirement.not_satisfied_deriveUnder`), and when a premise carries an assumption outside
  the allowed list, it meets none under that list
  (`Requirement.not_satisfiedAllowing_deriveUnder`);
* premise by premise: the conclusion of at least one premise meets "level `lvl`, allowing
  `allowed`" exactly when every premise is `assumed` or reaches `lvl`, and every assumption that
  a premise carries is in `allowed` (`Requirement.satisfiedAllowing_deriveUnder_iff`). This holds
  for every level; for the level `assumed` it asks that every premise that is not `assumed` be
  `proven`;
* allowing a name does not raise the level: a conclusion that meets a requirement under any
  allowed list has every premise that is not `assumed` at the level required
  (`Requirement.SatisfiedAllowing.le_premise_of_deriveUnder`);
* `derive` is a view of `deriveUnder` that loses information and is never stronger: its status
  is at most that of `deriveUnder` (`combineStatus_le_combineStatusUnder`), equal to it when no
  premise is `assumed` (`combineStatus_eq_of_no_assumed`), and its meet with `assumed` when one
  is (`combineStatus_eq_of_assumed`);
* the flat status (`Claim.flatStatus`) of a conclusion of `deriveUnder` is at most the status
  that `derive` gives (`flatStatus_deriveUnder_le`), and it is that status when every premise
  that names an assumption is `assumed` (`flatStatus_deriveUnder`). Without that hypothesis no
  function of the conclusion gives the status of `derive` (`not_exists_flat_of_deriveUnder`):
  an `assumed` premise `h` and a `proven` premise `h` that names `h` give the same conclusion
  under `deriveUnder`, and `assumed` and `proven` under `derive`. A claim that carries an
  assumption has a flat status of at most `assumed` (`Claim.flatStatus_le_assumed`), so it is
  never `proven` or `tested`;
* strengthening the premises (`Strengthened`) never lowers the status and never adds an
  assumption (`combineStatusUnder_mono`, `combineAssumptions_mono`, `deriveUnder_strengthened`);
  `StrengthenedPlain` is not enough (a `#guard` at the end of this file);
* the status does not depend on the order of the premises, and the assumptions are the same up
  to their order (`combineStatusUnder_perm`, `combineAssumptions_perm`);
* `deriveFromUnder` reads every claim with a named id, not the first: its conclusion is
  `deriveUnder` of exactly those claims (`deriveFromUnder_eq_some_iff`,
  `deriveFromUnder_eq_some`), a named id without a claim gives `none`
  (`deriveFromUnder_eq_none_iff`), a refuted claim with a named id gives `refuted` wherever it
  stands (`deriveFromUnder_refuted`, `deriveFromUnder_status_le`), every assumption that such a
  claim carries is carried (`mem_deriveFromUnder_carried`), and the result does not depend on
  the order of the claims (`deriveFromUnder_perm`: the same id, status, evidence and scope, and
  the same premises and assumptions up to their order) or on the order or repetition of the ids
  named (`deriveFromUnder_congr_ids`, `deriveFromUnder_perm_ids`: equal in every field). Two
  claims with one named id that both carry a name give that name twice. `deriveFrom` is
  unchanged: it reads the first claim with each id.

What this section does not contain:

* the status of a conclusion of `deriveUnder`, read alone, is not a guarantee. The level-only
  reading (`Requirement.SatisfiedLevel`, `Requirement.holdsLevel`) accepts such a conclusion:
  from the one premise `h`, `assumed`, the conclusion is `proven` under the name `h`, and it
  reaches the level `proven`. For a claim built by `derive` from claims that name no assumption
  (as claims read from a manifest), the status alone was a safe reading, since an assumption
  lowered it; for `deriveUnder` it is not. The readings that are guarantees are `check` and
  `checkAllowing`, which read what the claim carries. `derive` applied to a conclusion of
  `deriveUnder` does not flatten it: it keeps `proven` or `tested`, with the names
  (`#guard`s at the end of this file);
* a manifest of evidentc has no field for assumptions. A claim built with `deriveUnder` must not
  be written to a manifest by its status alone: that drops the names, and what is left reads as
  an unconditional guarantee. Write `Claim.flatStatus`, or keep the claim and check it with
  `checkAllowing`. Nothing here enforces this;
* an assumption is a name, a string. Nothing checks that a name a requirement allows denotes
  the assumption that the reader has in mind, or that the assumption holds;
* removing a refuted premise raises the status of the conclusion, as for `derive` (a `#guard`
  at the end of this file): a derivation reads the premises it is given. As for `derive`, a
  conclusion with no premise is `unknown`.
-/

/-- The status of a conclusion derived from the premises `ps` under named assumptions: the
greatest lower bound of the statuses of the premises that are not `assumed`. An `assumed`
premise does not lower it: it contributes `proven`, the unit of `Status.meet`, and it is read
as a name instead (`Claim.carried`, `combineAssumptions`). As for `combineStatus`, a conclusion
with no premise is `unknown`; a conclusion whose premises are all `assumed` is `proven` under
their names. -/
def combineStatusUnder (ps : List Claim) : Status :=
  if ps.isEmpty then .unknown else meetAll (ps.filter (·.status != .assumed))

/-- The conclusion `id` derived from the premises `ps` under named assumptions: the status
`combineStatusUnder ps`, and the assumptions and the other fields of `derive`. It is read with
`checkAllowing`, by a requirement that names the assumptions; the plain `check` refuses it when
a premise carries an assumption (`Requirement.not_satisfied_deriveUnder`). -/
def deriveUnder (id evidence scope : String) (ps : List Claim) : Claim where
  id := id
  status := combineStatusUnder ps
  evidence := evidence
  scope := scope
  premises := ps.map (·.id)
  assumptions := combineAssumptions ps

/-- `deriveUnder` from the claims of `cs` named by `premiseIds`. The premises are every claim of
`cs` whose id is in `premiseIds`, in the order of `cs`: every record of a named id is read, so a
refuted record of a premise is not hidden by another record with its id
(`deriveFromUnder_refuted`), and the result does not depend on the order of `cs`
(`deriveFromUnder_perm`). The result is `none` when some named id has no claim in `cs`
(`deriveFromUnder_eq_none_iff`): a missing premise is refused, not dropped. Only the set of the
ids named matters, so their order and a repeated id change nothing
(`deriveFromUnder_congr_ids`). The field `premises` of the conclusion holds the id of each
premise read, one for each record.

This differs on purpose from `deriveFrom`, which reads the first claim with each id and is
unchanged. -/
def deriveFromUnder (cs : List Claim) (id evidence scope : String) (premiseIds : List String) :
    Option Claim :=
  if ∀ i ∈ premiseIds, ∃ c ∈ cs, c.id = i then
    some (deriveUnder id evidence scope (cs.filter (·.id ∈ premiseIds)))
  else none

/-- The status of a claim read without its assumptions, as a single status has to be: the status
itself for a claim that carries nothing, and its meet with `assumed` for one that carries an
assumption (`assumed` for `proven`, `unknown` for `tested`). For a conclusion of `deriveUnder`
it is at most the status that `derive` gives (`flatStatus_deriveUnder_le`). -/
def Claim.flatStatus (c : Claim) : Status :=
  if c.carried = [] then c.status else c.status.meet .assumed

/-- A meet is `assumed` only when one of the two statuses is. -/
theorem Status.meet_eq_assumed {a b : Status} (h : a.meet b = .assumed) :
    a = .assumed ∨ b = .assumed := by
  revert h
  cases a <;> cases b <;> decide

/-- With at least one premise, `combineStatusUnder` is the meet of the statuses of the premises
that are not `assumed`. -/
theorem combineStatusUnder_of_ne_nil {ps : List Claim} (hne : ps ≠ []) :
    combineStatusUnder ps = meetAll (ps.filter (·.status != .assumed)) := by
  have : ps.isEmpty = false := by cases ps <;> simp_all
  simp [combineStatusUnder, this]

/-- The level is handled: a conclusion under named assumptions is never stronger than a premise
that is not `assumed`. -/
theorem combineStatusUnder_le {ps : List Claim} {p : Claim} (h : p ∈ ps)
    (hna : p.status ≠ .assumed) : combineStatusUnder ps ≤ p.status := by
  rw [combineStatusUnder_of_ne_nil (List.ne_nil_of_mem h)]
  exact meetAll_le (List.mem_filter.2 ⟨h, by simpa using hna⟩)

/-- A conclusion under named assumptions, with premises, is as strong as every status that no
premise other than an `assumed` one is below: only the assumptions are taken out of the level. -/
theorem le_combineStatusUnder {ps : List Claim} {s : Status} (hne : ps ≠ [])
    (h : ∀ p ∈ ps, p.status ≠ .assumed → s ≤ p.status) : s ≤ combineStatusUnder ps := by
  rw [combineStatusUnder_of_ne_nil hne]
  exact le_meetAll fun p hp =>
    h p (List.mem_filter.1 hp).1 (by simpa using (List.mem_filter.1 hp).2)

/-- The level of a conclusion under named assumptions, premise by premise: with at least one
premise, it reaches `s` exactly when every premise is `assumed` or reaches `s`. -/
theorem le_combineStatusUnder_iff {ps : List Claim} {s : Status} (hne : ps ≠ []) :
    s ≤ combineStatusUnder ps ↔ ∀ p ∈ ps, p.status = .assumed ∨ s ≤ p.status := by
  constructor
  · intro h p hp
    by_cases hna : p.status = .assumed
    · exact .inl hna
    · exact .inr (Status.le_trans h (combineStatusUnder_le hp hna))
  · intro h
    exact le_combineStatusUnder hne fun p hp hna => (h p hp).resolve_left hna

/-- Security: a refuted premise makes the conclusion under named assumptions refuted, whatever
is assumed. -/
theorem combineStatusUnder_refuted {ps : List Claim} {p : Claim} (h : p ∈ ps)
    (hr : p.status = .refuted) : combineStatusUnder ps = .refuted := by
  have := combineStatusUnder_le h (by rw [hr]; decide)
  rw [hr] at this
  exact Status.le_antisymm this (Status.refuted_le _)

/-- An `unknown` premise makes the conclusion under named assumptions at most `unknown`: naming
assumptions does not establish what is not established. -/
theorem combineStatusUnder_le_unknown {ps : List Claim} {p : Claim} (h : p ∈ ps)
    (hu : p.status = .unknown) : combineStatusUnder ps ≤ .unknown := by
  have := combineStatusUnder_le h (by rw [hu]; decide)
  rwa [hu] at this

/-- The status of a conclusion under named assumptions is never `assumed`: an assumption is a
name that the conclusion carries, not its level. -/
theorem combineStatusUnder_ne_assumed (ps : List Claim) : combineStatusUnder ps ≠ .assumed := by
  unfold combineStatusUnder
  split
  · decide
  · suffices h : ∀ l : List Claim, (∀ p ∈ l, p.status ≠ .assumed) → meetAll l ≠ .assumed from
      h _ fun p hp => by simpa using (List.mem_filter.1 hp).2
    intro l hl
    induction l with
    | nil => decide
    | cons q qs ih =>
      intro h
      have h' : q.status.meet (meetAll qs) = .assumed := h
      rcases Status.meet_eq_assumed h' with h' | h'
      · exact hl q (List.mem_cons_self ..) h'
      · exact ih (fun p hp => hl p (List.mem_cons_of_mem _ hp)) h'

/-- What a conclusion of `deriveUnder` carries is its named assumptions, those of `derive`. -/
theorem deriveUnder_carried (id e s : String) (ps : List Claim) :
    (deriveUnder id e s ps).carried = combineAssumptions ps :=
  Claim.carried_of_ne_assumed (combineStatusUnder_ne_assumed ps)

/-- The assumptions are kept, and nothing is added: a conclusion of `deriveUnder` carries
exactly what its premises carry, the id of each `assumed` premise included. -/
theorem mem_deriveUnder_carried {id e s : String} {ps : List Claim} {a : String} :
    a ∈ (deriveUnder id e s ps).carried ↔ ∃ p ∈ ps, a ∈ p.carried := by
  rw [deriveUnder_carried]
  exact mem_combineAssumptions

/-- `derive` is never stronger than `deriveUnder`: its status is at most the status under named
assumptions. -/
theorem combineStatus_le_combineStatusUnder (ps : List Claim) :
    combineStatus ps ≤ combineStatusUnder ps := by
  by_cases hne : ps = []
  · subst hne
    exact Status.le_refl _
  · exact le_combineStatusUnder hne fun p hp _ => combineStatus_le hp

/-- With no `assumed` premise, `derive` and `deriveUnder` give the same status. -/
theorem combineStatus_eq_of_no_assumed {ps : List Claim} (h : ∀ p ∈ ps, p.status ≠ .assumed) :
    combineStatus ps = combineStatusUnder ps := by
  by_cases hne : ps = []
  · subst hne
    rfl
  · exact Status.le_antisymm (combineStatus_le_combineStatusUnder ps)
      (le_combineStatus hne fun p hp => combineStatusUnder_le hp (h p hp))

/-- The status under named assumptions, lowered by `assumed`, is at most the status that
`derive` gives: `derive` lowers by `assumed` only when a premise is `assumed`. -/
theorem meet_assumed_le_combineStatus (ps : List Claim) :
    (combineStatusUnder ps).meet .assumed ≤ combineStatus ps := by
  by_cases hne : ps = []
  · subst hne
    decide
  · refine le_combineStatus hne fun p hp => ?_
    by_cases hna : p.status = .assumed
    · rw [hna]
      exact Status.meet_le_right _ _
    · exact Status.le_trans (Status.meet_le_left _ _) (combineStatusUnder_le hp hna)

/-- With an `assumed` premise, the status that `derive` gives is the status under named
assumptions lowered by `assumed`: `derive` counts the assumption in the level too. -/
theorem combineStatus_eq_of_assumed {ps : List Claim} {p : Claim} (hp : p ∈ ps)
    (ha : p.status = .assumed) :
    combineStatus ps = (combineStatusUnder ps).meet .assumed := by
  refine Status.le_antisymm (Status.le_meet (combineStatus_le_combineStatusUnder ps) ?_)
    (meet_assumed_le_combineStatus ps)
  rw [← ha]
  exact combineStatus_le hp

/-- The flat status of a claim that carries nothing is its status. -/
theorem Claim.flatStatus_of_carried_eq_nil {c : Claim} (h : c.carried = []) :
    c.flatStatus = c.status := by
  simp [Claim.flatStatus, h]

/-- The flat status of a claim that carries an assumption is the meet of its status with
`assumed`. -/
theorem Claim.flatStatus_of_carried_ne_nil {c : Claim} (h : c.carried ≠ []) :
    c.flatStatus = c.status.meet .assumed := by
  simp [Claim.flatStatus, h]

/-- The flat status is at most the status. -/
theorem Claim.flatStatus_le (c : Claim) : c.flatStatus ≤ c.status := by
  unfold Claim.flatStatus
  split
  · exact Status.le_refl _
  · exact Status.meet_le_left _ _

/-- The flat status of a claim that carries an assumption is at most `assumed`: it is never
`proven` or `tested`, so it does not read as a guarantee without conditions. -/
theorem Claim.flatStatus_le_assumed {c : Claim} (h : c.carried ≠ []) :
    c.flatStatus ≤ .assumed := by
  rw [Claim.flatStatus_of_carried_ne_nil h]
  exact Status.meet_le_right _ _

/-- The flat status of a conclusion of `deriveUnder` is at most the status that `derive` gives
from the same premises: read without its assumptions, `deriveUnder` claims no more than
`derive`. -/
theorem flatStatus_deriveUnder_le (id e s : String) (ps : List Claim) :
    (deriveUnder id e s ps).flatStatus ≤ (derive id e s ps).status := by
  show (deriveUnder id e s ps).flatStatus ≤ combineStatus ps
  by_cases hc : (deriveUnder id e s ps).carried = []
  · rw [Claim.flatStatus_of_carried_eq_nil hc]
    have hno : ∀ p ∈ ps, p.status ≠ .assumed := fun p hp ha => by
      have hm : p.id ∈ (deriveUnder id e s ps).carried :=
        mem_deriveUnder_carried.2 ⟨p, hp, by simp [Claim.carried, ha]⟩
      rw [hc] at hm
      cases hm
    rw [combineStatus_eq_of_no_assumed hno]
    exact Status.le_refl _
  · rw [Claim.flatStatus_of_carried_ne_nil hc]
    exact meet_assumed_le_combineStatus ps

/-- `derive` is the flat view of `deriveUnder`: when every premise that names an assumption is
`assumed` (as for premises read from a manifest, which name none), the flat status of the
conclusion of `deriveUnder` is the status that `derive` gives. Without the hypothesis it is at
most that status (`flatStatus_deriveUnder_le`), and no function of the conclusion gives it
(`not_exists_flat_of_deriveUnder`). -/
theorem flatStatus_deriveUnder {ps : List Claim} (id e s : String)
    (hwf : ∀ p ∈ ps, p.status ≠ .assumed → p.assumptions = []) :
    (deriveUnder id e s ps).flatStatus = (derive id e s ps).status := by
  show (deriveUnder id e s ps).flatStatus = combineStatus ps
  by_cases hc : (deriveUnder id e s ps).carried = []
  · exact Status.le_antisymm (flatStatus_deriveUnder_le id e s ps) (by
      rw [Claim.flatStatus_of_carried_eq_nil hc]
      exact combineStatus_le_combineStatusUnder ps)
  · rw [Claim.flatStatus_of_carried_ne_nil hc]
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hc
    obtain ⟨p, hp, hap⟩ := mem_deriveUnder_carried.1 ha
    have hpa : p.status = .assumed := Classical.byContradiction fun hna => by
      rw [Claim.carried_of_ne_assumed hna, hwf p hp hna] at hap
      cases hap
    exact (combineStatus_eq_of_assumed hp hpa).symm

/-- The limit of every flat reading: no function of the conclusion of `deriveUnder` gives the
status of `derive` for all premises. The `assumed` premise `h`, and the `proven` premise `h`
that names the assumption `h`, give the same conclusion under `deriveUnder`; `derive` gives
`assumed` for the first and `proven` for the second. -/
theorem not_exists_flat_of_deriveUnder (id e s : String) :
    ¬ ∃ f : Claim → Status, ∀ ps, f (deriveUnder id e s ps) = (derive id e s ps).status := by
  rintro ⟨f, hf⟩
  have h1 := hf [⟨"h", .assumed, "", "", [], []⟩]
  have h2 := hf [⟨"h", .proven, "", "", [], ["h"]⟩]
  have heq : deriveUnder id e s [⟨"h", .assumed, "", "", [], []⟩] =
      deriveUnder id e s [⟨"h", .proven, "", "", [], ["h"]⟩] := rfl
  rw [heq] at h1
  have : Status.assumed = .proven := h1.symm.trans h2
  cases this

/-- Security, no unconditional guarantee: when a premise is `assumed` or names an assumption,
the conclusion of `deriveUnder` meets no requirement on its id under the plain `check`, whatever
its status, whatever the level required and whatever the other claims say. -/
theorem Requirement.not_satisfied_deriveUnder {cs : List Claim} {r : Requirement}
    {id e s : String} {ps : List Claim} {p : Claim} (hc : deriveUnder id e s ps ∈ cs)
    (hid : id = r.claim) (hp : p ∈ ps) (hcar : p.carried ≠ []) : ¬ r.Satisfied cs :=
  not_satisfied_of_carried hc hid fun h => by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hcar
    have hm : a ∈ (deriveUnder id e s ps).carried := mem_deriveUnder_carried.2 ⟨p, hp, ha⟩
    rw [h] at hm
    cases hm

/-- Security, no acceptance outside the allowed list: when a premise carries an assumption that
is not in `allowed`, the conclusion of `deriveUnder` meets no requirement on its id under
`allowed`, whatever its status and the level required. -/
theorem Requirement.not_satisfiedAllowing_deriveUnder {allowed : List String} {cs : List Claim}
    {r : Requirement} {id e s : String} {ps : List Claim} {p : Claim} {a : String}
    (hc : deriveUnder id e s ps ∈ cs) (hid : id = r.claim) (hp : p ∈ ps) (ha : a ∈ p.carried)
    (hna : a ∉ allowed) : ¬ r.SatisfiedAllowing allowed cs :=
  not_satisfiedAllowing_of_not_allowed hc hid (mem_deriveUnder_carried.2 ⟨p, hp, ha⟩) hna

/-- Premise by premise: the conclusion of `deriveUnder` from at least one premise, alone under
its id, meets "level `lvl`, allowing `allowed`" exactly when every premise is `assumed` or
reaches `lvl`, and every assumption that a premise carries is in `allowed`. It holds for every
level: for `lvl = assumed`, a premise that is not `assumed` reaches it only when it is `proven`.
Without a premise the conclusion is `unknown` and the right side holds for every level (a
`#guard` at the end of this file). -/
theorem Requirement.satisfiedAllowing_deriveUnder_iff {allowed : List String} {id e s : String}
    {ps : List Claim} {lvl : Status} (hne : ps ≠ []) :
    (Requirement.mk id lvl).SatisfiedAllowing allowed [deriveUnder id e s ps] ↔
      (∀ p ∈ ps, p.status = .assumed ∨ lvl ≤ p.status) ∧
        ∀ p ∈ ps, ∀ a ∈ p.carried, a ∈ allowed := by
  rw [satisfiedAllowing_iff]
  constructor
  · rintro ⟨_, h⟩
    obtain ⟨hl, ha⟩ := h _ (List.mem_singleton.2 rfl) rfl
    exact ⟨(le_combineStatusUnder_iff hne).1 hl,
      fun p hp a hap => ha a (mem_deriveUnder_carried.2 ⟨p, hp, hap⟩)⟩
  · rintro ⟨hl, ha⟩
    refine ⟨⟨_, List.mem_singleton.2 rfl, rfl⟩, fun c hc _ => ?_⟩
    rw [List.mem_singleton.1 hc]
    refine ⟨(le_combineStatusUnder_iff hne).2 hl, fun a hac => ?_⟩
    obtain ⟨p, hp, hap⟩ := mem_deriveUnder_carried.1 hac
    exact ha p hp a hap

/-- Allowing a name does not raise the level: when a conclusion of `deriveUnder` is among claims
that satisfy a requirement on its id, under any allowed list, every premise that is not
`assumed` reaches the level required. -/
theorem Requirement.SatisfiedAllowing.le_premise_of_deriveUnder {allowed : List String}
    {cs : List Claim} {r : Requirement} {id e s : String} {ps : List Claim} {p : Claim}
    (h : r.SatisfiedAllowing allowed cs) (hc : deriveUnder id e s ps ∈ cs) (hid : id = r.claim)
    (hp : p ∈ ps) (hna : p.status ≠ .assumed) : r.required ≤ p.status := by
  have hle : r.required ≤ combineStatusUnder ps := (h.2 _ hc hid).1
  exact Status.le_trans hle (combineStatusUnder_le hp hna)

/-- Monotonicity: strengthening the premises (`Strengthened`) never lowers the status of the
conclusion under named assumptions. -/
theorem combineStatusUnder_mono {ps ps' : List Claim} (hs : Strengthened ps ps') :
    combineStatusUnder ps ≤ combineStatusUnder ps' := by
  have key : ∀ t : Status, Status.assumed ≤ t → t ≠ .assumed → t = .proven := by
    intro t
    cases t <;> decide
  cases hs with
  | nil => exact Status.le_refl _
  | cons hid hle hsub htl =>
    refine le_combineStatusUnder (List.cons_ne_nil _ _) fun x' hx' hna' => ?_
    obtain ⟨x, hx, _, hxle, _⟩ := (Strengthened.cons hid hle hsub htl).exists_of_mem_right hx'
    by_cases hna : x.status = .assumed
    · rw [hna] at hxle
      rw [key _ hxle hna']
      exact Status.le_proven _
    · exact Status.le_trans (combineStatusUnder_le hx hna) hxle

/-- Monotonicity: strengthening the premises (`Strengthened`) never adds an assumption to the
conclusion, of `derive` or of `deriveUnder`. -/
theorem combineAssumptions_mono {ps ps' : List Claim} (hs : Strengthened ps ps') {a : String}
    (ha : a ∈ combineAssumptions ps') : a ∈ combineAssumptions ps := by
  obtain ⟨x', hx', hax'⟩ := mem_combineAssumptions.1 ha
  obtain ⟨x, hx, _, _, hsub⟩ := hs.exists_of_mem_right hx'
  exact mem_combineAssumptions.2 ⟨x, hx, hsub a hax'⟩

/-- Monotonicity of `deriveUnder`: from strengthened premises it gives a strengthened
conclusion, so by `checkAllowing_mono` and `check_mono` no check turns from "met" to "unmet". -/
theorem deriveUnder_strengthened {ps ps' : List Claim} (hs : Strengthened ps ps')
    (id e s e' s' : String) :
    Strengthened [deriveUnder id e s ps] [deriveUnder id e' s' ps'] :=
  .cons rfl (combineStatusUnder_mono hs) (fun a ha => by
    rw [deriveUnder_carried] at ha ⊢
    exact combineAssumptions_mono hs ha) .nil

/-- The status of a conclusion under named assumptions does not depend on the order of the
premises. -/
theorem combineStatusUnder_perm {ps ps' : List Claim} (hp : ps.Perm ps') :
    combineStatusUnder ps = combineStatusUnder ps' := by
  have aux : ∀ {l l' : List Claim}, l.Perm l' → combineStatusUnder l ≤ combineStatusUnder l' := by
    intro l l' h
    by_cases hne : l' = []
    · subst hne
      rw [h.eq_nil]
      exact Status.le_refl _
    · exact le_combineStatusUnder hne fun p hp' hna =>
        combineStatusUnder_le (h.mem_iff.2 hp') hna
  exact Status.le_antisymm (aux hp) (aux hp.symm)

/-- The assumptions of a conclusion, of `derive` or of `deriveUnder`, are the same for any
reordering of the premises, up to their own order. -/
theorem combineAssumptions_perm {ps ps' : List Claim} (hp : ps.Perm ps') :
    (combineAssumptions ps).Perm (combineAssumptions ps') :=
  hp.flatMap_right _

/-- `deriveFromUnder` gives a conclusion exactly when every named id has a claim in `cs`, and the
conclusion is then `deriveUnder` of every claim of `cs` with a named id, in the order of `cs`. -/
theorem deriveFromUnder_eq_some_iff {cs : List Claim} {id e s : String} {premiseIds : List String}
    {d : Claim} :
    deriveFromUnder cs id e s premiseIds = some d ↔
      (∀ i ∈ premiseIds, ∃ c ∈ cs, c.id = i) ∧
        d = deriveUnder id e s (cs.filter (·.id ∈ premiseIds)) := by
  unfold deriveFromUnder
  split
  · rename_i h
    exact ⟨fun hd => ⟨h, (Option.some.inj hd).symm⟩, fun hd => congrArg some hd.2.symm⟩
  · rename_i h
    exact ⟨fun hd => (nomatch hd), fun hd => absurd hd.1 h⟩

/-- A conclusion of `deriveFromUnder` is `deriveUnder` of premises that are exactly the claims
of `cs` with a named id: every record of each named id, and nothing else. -/
theorem deriveFromUnder_eq_some {cs : List Claim} {id e s : String} {premiseIds : List String}
    {d : Claim} (h : deriveFromUnder cs id e s premiseIds = some d) :
    ∃ ps, d = deriveUnder id e s ps ∧ ∀ p, p ∈ ps ↔ p ∈ cs ∧ p.id ∈ premiseIds :=
  ⟨_, (deriveFromUnder_eq_some_iff.1 h).2, fun p => by simp [List.mem_filter]⟩

/-- A missing premise is refused: `deriveFromUnder` gives `none` exactly when some named id has
no claim in `cs`. -/
theorem deriveFromUnder_eq_none_iff {cs : List Claim} {id e s : String}
    {premiseIds : List String} :
    deriveFromUnder cs id e s premiseIds = none ↔ ∃ i ∈ premiseIds, ∀ c ∈ cs, c.id ≠ i := by
  unfold deriveFromUnder
  split
  · rename_i h
    refine ⟨fun hd => (nomatch hd), fun ⟨i, hi, hno⟩ => ?_⟩
    obtain ⟨c, hc, hid⟩ := h i hi
    exact absurd hid (hno c hc)
  · rename_i h
    refine ⟨fun _ => ?_, fun _ => rfl⟩
    exact Classical.byContradiction fun hne => h fun i hi =>
      Classical.byContradiction fun hno => hne ⟨i, hi, fun c hc hid => hno ⟨c, hc, hid⟩⟩

/-- Security: a refuted claim of `cs` with a named id makes the conclusion of `deriveFromUnder`
refuted, wherever it stands in `cs` and whatever the other claims with that id say. -/
theorem deriveFromUnder_refuted {cs : List Claim} {id e s : String} {premiseIds : List String}
    {d c : Claim} (h : deriveFromUnder cs id e s premiseIds = some d) (hc : c ∈ cs)
    (hid : c.id ∈ premiseIds) (hr : c.status = .refuted) : d.status = .refuted := by
  obtain ⟨_, rfl⟩ := deriveFromUnder_eq_some_iff.1 h
  exact combineStatusUnder_refuted (List.mem_filter.2 ⟨hc, by simpa using hid⟩) hr

/-- The level of a conclusion of `deriveFromUnder`: it is never stronger than a claim of `cs`
with a named id that is not `assumed`. -/
theorem deriveFromUnder_status_le {cs : List Claim} {id e s : String}
    {premiseIds : List String} {d c : Claim} (h : deriveFromUnder cs id e s premiseIds = some d)
    (hc : c ∈ cs) (hid : c.id ∈ premiseIds) (hna : c.status ≠ .assumed) :
    d.status ≤ c.status := by
  obtain ⟨_, rfl⟩ := deriveFromUnder_eq_some_iff.1 h
  exact combineStatusUnder_le (List.mem_filter.2 ⟨hc, by simpa using hid⟩) hna

/-- The assumptions are kept, and nothing is added: a conclusion of `deriveFromUnder` carries
exactly what the claims of `cs` with a named id carry, every record of each id included. -/
theorem mem_deriveFromUnder_carried {cs : List Claim} {id e s : String}
    {premiseIds : List String} {d : Claim} {a : String}
    (h : deriveFromUnder cs id e s premiseIds = some d) :
    a ∈ d.carried ↔ ∃ c ∈ cs, c.id ∈ premiseIds ∧ a ∈ c.carried := by
  obtain ⟨_, rfl⟩ := deriveFromUnder_eq_some_iff.1 h
  rw [mem_deriveUnder_carried]
  constructor
  · rintro ⟨p, hp, ha⟩
    exact ⟨p, (List.mem_filter.1 hp).1, by simpa using (List.mem_filter.1 hp).2, ha⟩
  · rintro ⟨c, hc, hid, ha⟩
    exact ⟨c, List.mem_filter.2 ⟨hc, by simpa using hid⟩, ha⟩

/-- Only the set of the ids named matters: for two lists with the same members,
`deriveFromUnder` gives the same result, equal in every field. A repeated id and the order of
the ids change nothing. -/
theorem deriveFromUnder_congr_ids {cs : List Claim} {id e s : String}
    {premiseIds premiseIds' : List String} (h : ∀ i, i ∈ premiseIds ↔ i ∈ premiseIds') :
    deriveFromUnder cs id e s premiseIds = deriveFromUnder cs id e s premiseIds' := by
  have hf : cs.filter (·.id ∈ premiseIds) = cs.filter (·.id ∈ premiseIds') :=
    List.filter_congr fun c _ => by simp [h]
  cases hr : deriveFromUnder cs id e s premiseIds' with
  | none =>
    obtain ⟨i, hi, hno⟩ := deriveFromUnder_eq_none_iff.1 hr
    exact deriveFromUnder_eq_none_iff.2 ⟨i, (h i).2 hi, hno⟩
  | some d =>
    obtain ⟨hall, hd⟩ := deriveFromUnder_eq_some_iff.1 hr
    exact deriveFromUnder_eq_some_iff.2 ⟨fun i hi => hall i ((h i).1 hi), by rw [hf]; exact hd⟩

/-- The result of `deriveFromUnder` is the same, in every field, for any reordering of the ids
named. -/
theorem deriveFromUnder_perm_ids {cs : List Claim} {id e s : String}
    {premiseIds premiseIds' : List String} (hp : premiseIds.Perm premiseIds') :
    deriveFromUnder cs id e s premiseIds = deriveFromUnder cs id e s premiseIds' :=
  deriveFromUnder_congr_ids fun _ => hp.mem_iff

/-- `deriveFromUnder` does not depend on the order of the claims: for a reordering of `cs` it
gives a conclusion when it gave one (and so `none` when it gave `none`), with the same id,
status, evidence and scope; the premises and the assumptions carried are the same up to their
order. -/
theorem deriveFromUnder_perm {cs cs' : List Claim} {id e s : String} {premiseIds : List String}
    {d : Claim} (hp : cs.Perm cs') (h : deriveFromUnder cs id e s premiseIds = some d) :
    ∃ d', deriveFromUnder cs' id e s premiseIds = some d' ∧ d'.id = d.id ∧
      d'.status = d.status ∧ d'.evidence = d.evidence ∧ d'.scope = d.scope ∧
      d'.premises.Perm d.premises ∧ d'.carried.Perm d.carried := by
  obtain ⟨hall, rfl⟩ := deriveFromUnder_eq_some_iff.1 h
  have hf : (cs'.filter (·.id ∈ premiseIds)).Perm (cs.filter (·.id ∈ premiseIds)) :=
    (hp.filter _).symm
  refine ⟨_, deriveFromUnder_eq_some_iff.2 ⟨fun i hi => ?_, rfl⟩, rfl,
    combineStatusUnder_perm hf, rfl, rfl, hf.map _, ?_⟩
  · obtain ⟨c, hc, hid⟩ := hall i hi
    exact ⟨c, hp.mem_iff.1 hc, hid⟩
  · rw [deriveUnder_carried, deriveUnder_carried]
    exact combineAssumptions_perm hf

end Evident.Verification.Assurance

section
open Evident.Verification.Assurance

private def testClaim (id : String) (s : Status) : Claim := ⟨id, s, "", "", [], []⟩
private def testSupport (s : Status) : Support := ⟨s, "", "", []⟩
private def testRequirement : Requirement := ⟨"x", .proven⟩
private def testSupportRequirement : SupportRequirement := ⟨"x", .proven, []⟩
/-- The inventory that says `n` records were issued for `x` and none for any other id. -/
private def testInventory (n : Nat) : Inventory := fun id => if id == "x" then n else 0

-- Two claims with one id, one of them refuted: unmet, in either order.
#guard check [testClaim "x" .proven, testClaim "x" .refuted] [testRequirement] =
  .unmet [testRequirement]
#guard check [testClaim "x" .refuted, testClaim "x" .proven] [testRequirement] =
  .unmet [testRequirement]
-- Two claims with one id that both reach the requirement, distinct ids, and a missing claim.
#guard check [testClaim "x" .proven, testClaim "x" .proven] [testRequirement] = .met
#guard check [testClaim "x" .proven, testClaim "y" .tested] [testRequirement, ⟨"y", .tested⟩] =
  .met
#guard check [testClaim "y" .proven] [testRequirement] = .unmet [testRequirement]
-- The limit without an inventory: with the refuted claim removed, the check is met.
#guard check [testClaim "x" .proven] [testRequirement] = .met
-- With the inventory of the two claims issued, the removal is detected: unmet before it and
-- after it. A full set without a refutation is met.
#guard checkComplete (testInventory 2) [testClaim "x" .refuted, testClaim "x" .proven]
  [testRequirement] = .unmet [testRequirement]
#guard checkComplete (testInventory 2) [testClaim "x" .proven] [testRequirement] =
  .unmet [testRequirement]
#guard checkComplete (testInventory 2) [testClaim "x" .proven, testClaim "x" .proven]
  [testRequirement] = .met
-- What the integrity of the inventory carries: lowered together with the claims, it passes.
#guard checkComplete (testInventory 1) [testClaim "x" .proven] [testRequirement] = .met
-- Supports: a refuted support fails the requirement, and removing it turns the check to met.
#guard checkSupports [⟨"x", [testSupport .proven, testSupport .refuted]⟩]
  [testSupportRequirement] = [testSupportRequirement]
#guard checkSupports [⟨"x", [testSupport .proven]⟩] [testSupportRequirement] = []
-- With the inventory of the two supports issued, the removal is detected.
#guard checkSupportsComplete (testInventory 2)
  [⟨"x", [testSupport .proven, testSupport .refuted]⟩] [testSupportRequirement] =
  [testSupportRequirement]
#guard checkSupportsComplete (testInventory 2) [⟨"x", [testSupport .proven]⟩]
  [testSupportRequirement] = [testSupportRequirement]
#guard checkSupportsComplete (testInventory 2)
  [⟨"x", [testSupport .proven, testSupport .tested]⟩] [testSupportRequirement] = []
#guard checkSupportsComplete (testInventory 1) [⟨"x", [testSupport .proven]⟩]
  [testSupportRequirement] = []
-- Allowed assumptions: a proven claim that names the assumption `h` fails a requirement that
-- allows none and one that allows another, and meets one that allows `h`.
#guard checkAllowing [⟨"x", .proven, "", "", [], ["h"]⟩]
  [{ claim := "x", required := .proven }] = [{ claim := "x", required := .proven }]
-- `check` allows no assumption either: that same claim is refused, and the reason is the
-- assumption that is not allowed, not the level.
#guard check [⟨"x", .proven, "", "", [], ["h"]⟩] [testRequirement] = .unmet [testRequirement]
#guard testRequirement.refusals [] [⟨"x", .proven, "", "", [], ["h"]⟩] = [.assumptions ["h"]]
#guard testRequirement.holdsLevel [⟨"x", .proven, "", "", [], ["h"]⟩]
-- Allowing `h` accepts it: `SatisfiedAllowing` does not imply `Satisfied`.
#guard testRequirement.holdsAllowing ["h"] [⟨"x", .proven, "", "", [], ["h"]⟩] &&
  !testRequirement.holds [⟨"x", .proven, "", "", [], ["h"]⟩]
#guard checkAllowing [⟨"x", .proven, "", "", [], ["h"]⟩]
  [{ claim := "x", required := .proven, allowed := ["g"] }] =
  [{ claim := "x", required := .proven, allowed := ["g"] }]
#guard checkAllowing [⟨"x", .proven, "", "", [], ["h"]⟩]
  [{ claim := "x", required := .proven, allowed := ["g", "h"] }] = []
-- A claim without assumptions is read as by `check`; an `assumed` claim carries its own id, and
-- allowing that id does not make it reach `tested`; a refuted claim with the id still fails.
#guard checkAllowing [testClaim "x" .proven] [{ claim := "x", required := .proven }] = []
#guard checkAllowing [testClaim "x" .assumed]
  [{ claim := "x", required := .tested, allowed := ["x"] }] =
  [{ claim := "x", required := .tested, allowed := ["x"] }]
#guard checkAllowing [⟨"x", .proven, "", "", [], ["h"]⟩, testClaim "x" .refuted]
  [{ claim := "x", required := .proven, allowed := ["h"] }] =
  [{ claim := "x", required := .proven, allowed := ["h"] }]

-- The level `assumed` does not allow an assumption: under `check` an `assumed` claim meets no
-- requirement, and the reason is its own id, which it carries. The requirement that names the
-- id accepts it.
#guard [Status.proven, .tested, .assumed, .unknown, .refuted].all fun lvl =>
  check [testClaim "x" .assumed] [⟨"x", lvl⟩] = .unmet [⟨"x", lvl⟩]
#guard (Requirement.mk "x" .assumed).refusals [] [testClaim "x" .assumed] = [.assumptions ["x"]]
#guard checkAllowing [testClaim "x" .assumed]
  [{ claim := "x", required := .assumed, allowed := ["x"] }] = []
-- The reasons of refusal: no claim, the level, an assumption, and both for one claim; for two
-- claims with one id, the reasons of each.
#guard testRequirement.refusals [] [testClaim "y" .proven] = [.noClaim]
#guard testRequirement.refusals [] [testClaim "x" .tested] = [.level .tested]
#guard testRequirement.refusals ["h"] [⟨"x", .tested, "", "", [], ["g", "h"]⟩] =
  [.level .tested, .assumptions ["g"]]
#guard testRequirement.refusals [] [testClaim "x" .assumed, ⟨"x", .proven, "", "", [], ["h"]⟩] =
  [.level .assumed, .assumptions ["x"], .assumptions ["h"]]
#guard testRequirement.refusals ["h"] [⟨"x", .proven, "", "", [], ["h"]⟩] = []
-- A status at least as strong is not a stronger claim when an assumption is gained: `tested`
-- to `proven` naming `h`, and `unknown` to `assumed`, each turn "met" into "unmet". The second
-- claim of each pair carries an assumption that the first did not, so the pair is not in
-- `Strengthened`.
#guard check [testClaim "x" .tested] [⟨"x", .tested⟩] = .met &&
  check [⟨"x", .proven, "", "", [], ["h"]⟩] [⟨"x", .tested⟩] = .unmet [⟨"x", .tested⟩]
#guard check [testClaim "x" .unknown] [⟨"x", .unknown⟩] = .met &&
  check [testClaim "x" .assumed] [⟨"x", .unknown⟩] = .unmet [⟨"x", .unknown⟩]

/-- One row of the table of the module docstring: for the claim `x` with the status `s` and the
named assumptions `as`, and each level `proven`, `tested`, `assumed`, `unknown`, `refuted`, four
marks for the allowed lists `[]`, `[h]`, `[x]`, `[h, x]`: `+` met, `-` not met. -/
private def tableRow (s : Status) (as : List String) : List String :=
  [Status.proven, .tested, .assumed, .unknown, .refuted].map fun lvl =>
    String.ofList <| [[], ["h"], ["x"], ["h", "x"]].map fun allowed =>
      if (Requirement.mk "x" lvl).holdsAllowing allowed [⟨"x", s, "", "", [], as⟩] then '+'
      else '-'

#guard tableRow .proven [] = ["++++", "++++", "++++", "++++", "++++"]
#guard tableRow .proven ["h"] = ["-+-+", "-+-+", "-+-+", "-+-+", "-+-+"]
#guard tableRow .tested [] = ["----", "++++", "----", "++++", "++++"]
#guard tableRow .tested ["h"] = ["----", "-+-+", "----", "-+-+", "-+-+"]
#guard tableRow .assumed [] = ["----", "----", "--++", "--++", "--++"]
#guard tableRow .assumed ["h"] = ["----", "----", "---+", "---+", "---+"]
#guard tableRow .unknown [] = ["----", "----", "----", "++++", "++++"]
#guard tableRow .unknown ["h"] = ["----", "----", "----", "-+-+", "-+-+"]
#guard tableRow .refuted [] = ["----", "----", "----", "----", "++++"]
#guard tableRow .refuted ["h"] = ["----", "----", "----", "----", "-+-+"]
-- `StrengthenedPlain` is not enough for `checkAllowing`: the `proven` claim that names `h` and
-- the `refuted` claim that names `g` are related by it, since the first carries an assumption;
-- under "`proven`, allowing `h`" the first is met and the second is not.
example : StrengthenedPlain [⟨"x", .proven, "", "", [], ["h"]⟩]
    [⟨"x", .refuted, "", "", [], ["g"]⟩] :=
  .cons rfl (fun h => absurd h (by simp [Claim.carried])) .nil
#guard checkAllowing [⟨"x", .proven, "", "", [], ["h"]⟩]
    [{ claim := "x", required := .proven, allowed := ["h"] }] = [] &&
  checkAllowing [⟨"x", .refuted, "", "", [], ["g"]⟩]
    [{ claim := "x", required := .proven, allowed := ["h"] }] ≠ []
-- The first mark of each cell is the plain `check`.
#guard [Status.proven, .tested, .assumed, .unknown, .refuted].all fun s =>
  [[], ["h"]].all fun as => [Status.proven, .tested, .assumed, .unknown, .refuted].all fun lvl =>
    (check [⟨"x", s, "", "", [], as⟩] [⟨"x", lvl⟩] == .met) ==
      (Requirement.mk "x" lvl).holdsAllowing [] [⟨"x", s, "", "", [], as⟩]

-- Derivation under named assumptions. Tested evidence `t` and the assumption `h`: `derive`
-- gives `unknown`, `deriveUnder` gives `tested` under the name `h`.
private def underTested : Claim :=
  deriveUnder "x" "" "" [testClaim "t" .tested, testClaim "h" .assumed]
#guard underTested.status = .tested && underTested.assumptions = ["h"] &&
  underTested.premises = ["t", "h"]
#guard (derive "x" "" "" [testClaim "t" .tested, testClaim "h" .assumed]).status = .unknown
-- The plain check refuses it at `tested`, and the reason is the assumption; allowing `h` meets
-- `tested` and does not meet `proven`; allowing another name meets nothing.
#guard check [underTested] [⟨"x", .tested⟩] = .unmet [⟨"x", .tested⟩]
#guard (Requirement.mk "x" .tested).refusals [] [underTested] = [.assumptions ["h"]]
#guard checkAllowing [underTested] [{ claim := "x", required := .tested, allowed := ["h"] }] = []
#guard checkAllowing [underTested] [{ claim := "x", required := .proven, allowed := ["h"] }] =
  [{ claim := "x", required := .proven, allowed := ["h"] }]
#guard checkAllowing [underTested] [{ claim := "x", required := .tested, allowed := ["k"] }] =
  [{ claim := "x", required := .tested, allowed := ["k"] }]
-- A proof under `h`: `proven` under the name `h`, where `derive` gives `assumed`. With a test
-- too: `tested` under `h`, where `derive` gives `unknown`. Only assumptions: `proven` under
-- their names.
#guard (deriveUnder "x" "" "" [testClaim "p" .proven, testClaim "h" .assumed]).status = .proven &&
  (deriveUnder "x" "" "" [testClaim "p" .proven, testClaim "h" .assumed]).assumptions = ["h"] &&
  (derive "x" "" "" [testClaim "p" .proven, testClaim "h" .assumed]).status = .assumed
#guard (deriveUnder "x" "" ""
    [testClaim "p" .proven, testClaim "t" .tested, testClaim "h" .assumed]).status = .tested &&
  (deriveUnder "x" "" ""
    [testClaim "p" .proven, testClaim "t" .tested, testClaim "h" .assumed]).assumptions = ["h"] &&
  (derive "x" "" ""
    [testClaim "p" .proven, testClaim "t" .tested, testClaim "h" .assumed]).status = .unknown
#guard (deriveUnder "x" "" "" [testClaim "h" .assumed, testClaim "g" .assumed]).status = .proven &&
  (deriveUnder "x" "" "" [testClaim "h" .assumed, testClaim "g" .assumed]).assumptions =
    ["h", "g"]
-- An assumption does not establish what is not established: with an `unknown` premise the
-- conclusion is `unknown`, and with a refuted premise it is refuted, whatever the other is.
#guard (deriveUnder "x" "" "" [testClaim "u" .unknown, testClaim "h" .assumed]).status = .unknown
#guard [Status.proven, .tested, .assumed, .unknown, .refuted].all fun s =>
  (deriveUnder "x" "" "" [testClaim "a" s, testClaim "r" .refuted]).status = .refuted &&
    (deriveUnder "x" "" ""
      [testClaim "a" s, testClaim "h" .assumed, testClaim "r" .refuted]).status = .refuted
-- The named assumptions of a premise are carried with the id of an `assumed` premise.
#guard (deriveUnder "x" "" ""
  [⟨"p", .proven, "", "", [], ["g"]⟩, testClaim "h" .assumed]).assumptions = ["g", "h"]
-- Deletion: with the refuted premise removed, the status rises, as for `derive`. A derivation
-- reads the premises it is given.
#guard (deriveUnder "x" "" "" [testClaim "t" .tested, testClaim "r" .refuted]).status = .refuted &&
  (deriveUnder "x" "" "" [testClaim "t" .tested]).status = .tested &&
  (derive "x" "" "" [testClaim "t" .tested, testClaim "r" .refuted]).status = .refuted &&
  (derive "x" "" "" [testClaim "t" .tested]).status = .tested
-- The flat status: what `derive` gives for these premises, and the status itself for a
-- conclusion that carries nothing.
#guard underTested.flatStatus = .unknown &&
  (deriveUnder "x" "" "" [testClaim "p" .proven, testClaim "h" .assumed]).flatStatus = .assumed &&
  (deriveUnder "x" "" "" [testClaim "p" .proven, testClaim "t" .tested]).flatStatus = .tested
-- For a `proven` premise that names `h`, the flat status (`assumed`) is below what `derive`
-- gives (`proven`): the conclusion does not say whether a premise was `assumed`.
#guard (deriveUnder "x" "" "" [⟨"p", .proven, "", "", [], ["h"]⟩]).flatStatus = .assumed &&
  (derive "x" "" "" [⟨"p", .proven, "", "", [], ["h"]⟩]).status = .proven
-- No premise: `unknown`, as for `derive`. `Requirement.satisfiedAllowing_deriveUnder_iff` needs a
-- premise: here its right side holds for every level, and `proven` is not met.
#guard (deriveUnder "x" "" "" []).status = .unknown &&
  !(Requirement.mk "x" .proven).holdsAllowing [] [deriveUnder "x" "" "" []]
-- `StrengthenedPlain` is not enough for `combineStatusUnder_mono`: the pair of the `example`
-- above lowers the status of the conclusion.
#guard (deriveUnder "x" "" "" [⟨"x", .proven, "", "", [], ["h"]⟩]).status = .proven &&
  (deriveUnder "x" "" "" [⟨"x", .refuted, "", "", [], ["g"]⟩]).status = .refuted
-- The status of a conclusion of `deriveUnder` read alone is not a guarantee. The worst case:
-- from the one premise `h`, `assumed`, the conclusion is `proven` under the name `h`. The level
-- alone (`holdsLevel`) accepts it at `proven`; `check` refuses it, and `checkAllowing` accepts it
-- only when `h` is allowed.
private def underAssumed : Claim := deriveUnder "x" "" "" [testClaim "h" .assumed]
#guard underAssumed.status = .proven && underAssumed.assumptions = ["h"] &&
  testRequirement.holdsLevel [underAssumed] &&
  check [underAssumed] [testRequirement] = .unmet [testRequirement] &&
  checkAllowing [underAssumed] [{ claim := "x", required := .proven }] ≠ [] &&
  checkAllowing [underAssumed] [{ claim := "x", required := .proven, allowed := ["k"] }] ≠ [] &&
  checkAllowing [underAssumed] [{ claim := "x", required := .proven, allowed := ["h"] }] = [] &&
  underAssumed.flatStatus = .assumed
-- `derive` does not flatten a conclusion of `deriveUnder`: it keeps `proven` or `tested`, with
-- the names.
#guard (derive "y" "" "" [underAssumed]).status = .proven &&
  (derive "y" "" "" [underAssumed]).assumptions = ["h"] &&
  (derive "y" "" "" [underTested]).status = .tested &&
  (derive "y" "" "" [underTested]).assumptions = ["h"]
-- `deriveFromUnder` reads every claim with a named id; a missing premise is refused.
#guard ((deriveFromUnder [testClaim "t" .tested, testClaim "h" .assumed] "x" "" ""
    ["t", "h"]).map (·.status)) = some .tested &&
  ((deriveFromUnder [testClaim "t" .tested, testClaim "h" .assumed, testClaim "o" .refuted]
    "x" "" "" ["t", "h"]).map (·.premises)) = some ["t", "h"] &&
  (deriveFromUnder [testClaim "t" .tested] "x" "" "" ["t", "h"]).isNone
-- A refuted record under the id of a premise is read wherever it stands: the conclusion is
-- refuted for both orders, and the requirement that allows `h` is not met. `deriveFrom` reads
-- the first record with the id, and its status depends on the order.
#guard [[testClaim "t" .tested, testClaim "h" .assumed, testClaim "h" .refuted],
    [testClaim "t" .tested, testClaim "h" .refuted, testClaim "h" .assumed]].all fun cs =>
  match deriveFromUnder cs "x" "" "" ["t", "h"] with
  | none => false
  | some d => d.status = .refuted && d.assumptions = ["h"] && d.premises.length = 3 &&
      checkAllowing [d] [{ claim := "x", required := .tested, allowed := ["h"] }] ≠ []
#guard ((deriveFrom [testClaim "t" .tested, testClaim "h" .assumed, testClaim "h" .refuted]
    "x" "" "" ["t", "h"]).map (·.status)) = some .unknown &&
  ((deriveFrom [testClaim "t" .tested, testClaim "h" .refuted, testClaim "h" .assumed]
    "x" "" "" ["t", "h"]).map (·.status)) = some .refuted
-- A repeated id, and the order of the ids, change nothing: the status and the list carried
-- are the same, with no name repeated. Two `assumed` records under one id give its name twice.
#guard [["t", "h"], ["h", "t"], ["t", "h", "h", "t"]].all fun ids =>
  match deriveFromUnder [testClaim "t" .tested, testClaim "h" .assumed] "x" "" "" ids with
  | none => false
  | some d => d.status = .tested && d.assumptions = ["h"] && d.premises = ["t", "h"]
#guard ((deriveFromUnder [testClaim "h" .assumed, testClaim "h" .assumed] "x" "" ""
    ["h"]).map (·.assumptions)) = some ["h", "h"]

end
