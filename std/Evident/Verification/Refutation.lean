-- SPDX-License-Identifier: MIT OR Apache-2.0
import Evident.Verification.Assurance

/-!
# Refutation as a fact of its own: a two-axis reading of claims

`Evident.Verification.Assurance` gives a claim one status, in an order with `refuted` at the
bottom, and a derivation takes the meet of the statuses, so a refuted premise makes a refuted
conclusion. One status then says two things at once: how much a record supports its
proposition, and whether a counterexample is known. This module reads the same evidence on two
axes, beside the existing model and without changing it:

* `Level`, the support that a record has: `proven`, `tested`, `assumed`, `unknown`, in the order
  of `Status` without `refuted` (`Level.le_iff_toStatus_le`, `Level.toStatus_meet`);
* `Record`, a claim with a `level` and, separately, a flag `refuted`. The scope of a refutation is
  the key (id and subject) and the range of its record;
* `Ask`, a requirement: a key, a level, an allowed list of assumptions and an asked range. There
  is no level `refuted` to ask for;
* `Ask.Accepts`, acceptance, which asks three independent things: some range serves the ask (the
  positive axis, read as `Requirement.Serves` reads it: a record that supports it reaches the
  level and carries no assumption outside the list, and so does every record with the key over
  the same range), no refutation applies (the negative axis: a refuted record with the key whose
  range is not provably elsewhere, `Ask.Refutes`, which reads no level), and the ranges compared
  are well-formed. `failing` checks a profile;
* `deriveRec` and `deriveUnderRec`, derivation: the levels combine by the meet (as `derive` and
  `deriveUnder` combine statuses), and the refutations by "some premise is refuted".

The key and the range are read through the existing definitions (`Ask.toRequirement`,
`Record.toClaim`, `Requirement.Supports`, `Requirement.elsewhere`, `Requirement.WellRanged`):
the two models differ in how they read evidence, not in what a key or a range means.

## Relation to the existing model

`Record.toClaim` reads a record as a claim: a refuted record is a `refuted` claim, whatever its
level, and another record has its level as its status. `Record.ofClaim` reads a claim as a
record: a `refuted` claim is a refuted record with the level `unknown`. A claim survives the
round trip (`Record.toClaim_ofClaim`); a record survives it exactly when it is not refuted or has
the level `unknown` (`Record.ofClaim_toClaim_iff`). A refuted record with support has no claim
of its own: two such records that differ only in their level are one claim
(`Record.toClaim_level_lost`).

Acceptance is `checkAllowing` under the translation, for every record, a refuted record with
support included (`Ask.accepts_iff_satisfiedAllowing`, `checkAllowing_toClaim`), and `check` for
an ask that allows nothing (`Ask.accepts_iff_satisfied`, `check_toClaim_met_iff`). In the other
direction, every requirement of the existing model for a level other than `refuted` is satisfied
exactly when its ask accepts the records of the claims (`satisfiedAllowing_iff_accepts`,
`satisfied_iff_accepts`). A refuted record with support never decides differently from its
claim: when it supports the ask or is over the range of a record that does, its refutation
applies (`Ask.refutes_of_supports`, `Ask.refutes_of_sameRange`), so both models refuse.

The one divergence is the level `refuted`. A requirement of the existing model for that level is
met by a refuted claim alone, while no ask of this model, for any level and any allowed list,
accepts a refuted record alone (`refuted_level_diverges`, `Ask.not_accepts_of_all_refuted`). The
smallest witness is one claim `x`, `refuted`, with no assumption, no subject and no range, and
the requirement "`x` at the level `refuted`". With it, adding a refutation turns "unmet" into
"met" in the existing model (`refutation_added_meets`: the empty list is unmet, since the
requirement reads no claim), which cannot happen here (`Ask.accepts_of_accepts_cons_refuted`).
The existing reading follows from its definition (the level `refuted` is reached by every
status, and the clause on refutations excepts that level), so it is not an error of `check`; but
a requirement read as a guarantee should not be met by the evidence that the proposition is
false, and on that reading this model is the right one. The weakest ask here is the level
`unknown`, which asks a record with the key and still fails on a refutation.

Derivation agrees with the existing one under the translation: `deriveRec` is `derive` and
`deriveUnderRec` is `deriveUnder` on the records of claims (`deriveRec_ofClaim`,
`deriveUnderRec_ofClaim`), and the status of the claim of a conclusion of `deriveRec` is the
status of `derive` for every record (`deriveRec_toClaim_status`). What the two axes add is that
the conclusion keeps its support while a refutation acts: withdrawing every refutation of the
premises leaves its level as it was (`deriveRec_level_withdraw`), whereas a `refuted` conclusion
of `derive` has no level left. For a refuted premise whose level is `assumed`, which no claim
translates to, the conclusion carries the id of that premise and the claim of the premise
carries nothing; both conclusions are refuted, so no verdict depends on it.

## What is proven

* the order on levels is a partial order with `proven` at the top and `unknown` at the bottom,
  and it is the order of `Status` (`Level.le_refl`, `Level.le_trans`, `Level.le_antisymm`,
  `Level.le_iff_toStatus_le`);
* correspondence: `Ask.accepts_iff_satisfiedAllowing`, `Ask.accepts_iff_satisfied`,
  `satisfiedAllowing_iff_accepts`, `satisfied_iff_accepts`, `checkAllowing_toClaim`,
  `check_toClaim_met_iff`, `deriveRec_ofClaim`, `deriveUnderRec_ofClaim`,
  `deriveRec_toClaim_status`; the divergence: `refuted_level_diverges`,
  `refutation_added_meets`;
* a refutation is never lost through a derivation, and none is invented: the conclusion is
  refuted exactly when some premise is (`deriveRec_refuted_iff`, `deriveUnderRec_refuted_iff`);
  a conclusion is never stronger than a premise (`deriveRec_level_le`);
* the order of the records does not matter, and a duplicate neither strengthens nor weakens:
  acceptance depends only on the members of the list (`Ask.accepts_congr`, `Ask.accepts_perm`,
  `Ask.accepts_cons_of_mem`), as does the conclusion of a derivation, up to the order and the
  repetitions of its names (`deriveRec_congr`). The existing reading has the same property
  (`satisfiedWith_congr`);
* adding a refutation never turns "not accepted" into "accepted"
  (`Ask.accepts_of_accepts_cons_refuted`, `Ask.accepts_of_accepts_append_refuted`), and
  refutations alone accept nothing (`Ask.not_accepts_of_all_refuted`);
* adding records, supports among them, never removes the effect of a refutation
  (`Ask.not_accepts_of_refutes`, `Ask.not_accepts_of_refutes_of_subset`);
* read without versions, this model newly accepts nothing: acceptance by the ask of any
  requirement of the existing model, the level `refuted` included, implies that the requirement
  is satisfied (`satisfiedAllowing_of_accepts`). The versioned reading (`Stamped`,
  `Ask.AcceptsAt`) is the exception: it accepts lists that the reading without versions rejects
  (`scenario_version`);
* conflicts as values: `Conflict` holds a positive record and an applicable refutation, and
  `Ask.verdict` reports a conflict exactly when one exists (`Ask.verdict_conflict_iff`), with
  every positive record and every applicable refutation (`Ask.verdict_conflict_lists`), and
  adopts exactly what `Ask.Accepts` accepts (`Ask.verdict_adopted_iff`). When some range serves,
  the ranges are well-formed and the asked level is above `unknown`, an ask is not accepted
  exactly when a conflict exists (`Ask.not_accepts_iff_hasConflict`, not vacuous:
  `not_accepts_iff_hasConflict_applies`); each of the three premises is needed
  (`not_accepts_without_conflict`, `not_accepts_without_conflict_unknown`,
  `not_accepts_without_conflict_illRanged`). A conflict reads neither the level nor the allowed
  list of the ask, and a level of the positive record only as "above `unknown`"
  (`Ask.hasConflict_ask`, `Ask.positive_level`), and adding records never removes one
  (`Ask.hasConflict_mono`, `Ask.hasConflict_congr`);
* scenarios, in general: a proof and a refutation over one range (`Ask.hasConflict_of_sameRange`,
  `Ask.hasConflict_self`); a refutation over a disjoint range changes nothing
  (`Ask.accepts_cons_of_disjoint`); one that shares a point applies to the whole ask
  (`Ask.refutes_of_overlap`); weaker positive evidence beside a refutation is a conflict
  (`Ask.hasConflict_cons_positive`); assumptions do not set a refutation aside
  (`Ask.refutes_assumptions`, `Ask.positive_assumptions`); a recorded conflict detects the
  deletion of its refutation (`Ask.refuting_not_mem_of_accepts`); versions (`Stamped`,
  `Ask.acceptsAt_cons_ne`, `Ask.not_acceptsAt_of_refutes`). The theorems `scenario_*` prove one
  list each, with the verdict of the existing model beside.

The `#guard`s at the end of this file are computed examples, not guarantees: the table of a few
verdicts, the divergence on the level `refuted`, ranges, derivation, and the limits below.

## Limits

These are the limits of the existing checks, kept here:

* the list of records is all that is read. Removing a refuted record turns "not accepted" into
  "accepted", and so does removing a weaker record over the range that serves, since the weakest
  record over one range decides (`#guard`s). Acceptance is a guarantee relative to a complete
  list; this module has no inventory, and the inventories of the existing model count claims;
* a refutation is set aside only by the test `Domain.disjoint` on well-formed ranges, and a
  record over a range that is not well-formed fails the ask;
* a derivation reads the premises it is given: a refutation of a premise that is not passed is
  not seen;
* an ask reads the records with its own key only: a refutation of an assumption that the ask
  allows, a record with the assumption's name as its id, is not read (`scenario_assumption`);
* a record carries no version. `Stamped` reads records per version, which accepts a list that
  the reading without versions rejects (`scenario_version`); that is justified only when the
  version names one realization, which this module does not check;
* a round trip through a claim loses the support of a refuted record, and with it the conflict
  that the record was by itself (`Ask.not_positive_roundTrip`, `conflict_lost_roundTrip`).

## Responsibilities

Three responsibilities can be told apart: the completeness of the evidence (whether the list
holds every record issued), the semantics of the evidence (what a record says: its level, its
refutation, the names it carries, its key and range, and how a derivation combines them), and the
assurance policy of the user (an ask: the level, the allowed names, the asked range). The two
axes remove one coupling of the existing model, between the policy and the negative evidence:
no level of an ask is reached by a refutation, the refutation clause reads no level
(`Ask.Refutes`), and the level of a conclusion reads no refutation
(`deriveRec_level_withdraw`). The coupling points that remain are:

1. completeness and the verdict: acceptance is anti-monotone in refutations and in weaker records
   over one range, so a verdict holds only for a complete list;
2. semantics and policy over one range: "the weakest record over the range decides" is a rule
   for combining supports, fixed in `Ask.Serves` and not chosen by the ask;
3. the range tests: `Domain.sub` decides support and `Domain.disjoint` the scope of a
   refutation, and a range that is not well-formed fails the ask whatever the policy;
4. the level `assumed` is also a name: a record at that level carries its own id
   (`Record.carried`), so asking for `assumed` needs the id in the allowed list;
5. the key: the id and the subject are matched exactly for support and for the scope of a
   refutation alike;
6. the producer: an output that records one status (`Claim`) cannot write a refuted record with
   support, and a derivation propagates a refutation only from the premises passed to it.
-/

namespace Evident.Verification.Refutation

open Evident.Verification.Assurance

/-! ## Levels of support -/

/-- The support that a record has: the positive axis alone. It is `Status` without `refuted`,
with the same order. -/
inductive Level where
  | proven
  | tested
  | assumed
  | unknown
  deriving DecidableEq, Repr

namespace Level

/-- `a.ble b`: `b` is at least as strong as `a`. -/
def ble : Level → Level → Bool
  | .unknown, _ => true
  | .tested, .tested => true
  | .tested, .proven => true
  | .assumed, .assumed => true
  | .assumed, .proven => true
  | .proven, .proven => true
  | _, _ => false

instance : LE Level := ⟨fun a b => a.ble b = true⟩

instance (a b : Level) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.ble b = true))

theorem le_refl (a : Level) : a ≤ a := by cases a <;> decide

theorem le_trans {a b c : Level} : a ≤ b → b ≤ c → a ≤ c := by
  cases a <;> cases b <;> cases c <;> decide

theorem le_antisymm {a b : Level} : a ≤ b → b ≤ a → a = b := by
  cases a <;> cases b <;> decide

theorem unknown_le (a : Level) : Level.unknown ≤ a := by cases a <;> decide

theorem le_proven (a : Level) : a ≤ Level.proven := by cases a <;> decide

/-- The greatest lower bound of two levels. -/
def meet : Level → Level → Level
  | .proven, s => s
  | s, .proven => s
  | .tested, .tested => .tested
  | .assumed, .assumed => .assumed
  | _, _ => .unknown

theorem meet_le_left (a b : Level) : a.meet b ≤ a := by cases a <;> cases b <;> decide

theorem meet_le_right (a b : Level) : a.meet b ≤ b := by cases a <;> cases b <;> decide

theorem le_meet {a b c : Level} : c ≤ a → c ≤ b → c ≤ a.meet b := by
  cases a <;> cases b <;> cases c <;> decide

/-- The status that a level is in the order of `Status`. -/
def toStatus : Level → Status
  | .proven => .proven
  | .tested => .tested
  | .assumed => .assumed
  | .unknown => .unknown

/-- The level of a status: `refuted`, which says nothing about support, is `unknown`. -/
def ofStatus : Status → Level
  | .proven => .proven
  | .tested => .tested
  | .assumed => .assumed
  | .unknown => .unknown
  | .refuted => .unknown

theorem toStatus_ne_refuted (a : Level) : a.toStatus ≠ .refuted := by cases a <;> decide

theorem ofStatus_toStatus (a : Level) : ofStatus a.toStatus = a := by cases a <;> rfl

theorem toStatus_ofStatus {s : Status} (h : s ≠ .refuted) : (ofStatus s).toStatus = s := by
  cases s <;> first | rfl | exact absurd rfl h

/-- `toStatus` is an order embedding: the order on levels is the order of `Status`. -/
theorem le_iff_toStatus_le (a b : Level) : a ≤ b ↔ a.toStatus ≤ b.toStatus := by
  cases a <;> cases b <;> decide

/-- `toStatus` maps the meet to the meet. -/
theorem toStatus_meet (a b : Level) : (a.meet b).toStatus = a.toStatus.meet b.toStatus := by
  cases a <;> cases b <;> rfl

theorem toStatus_eq_assumed {a : Level} : a.toStatus = .assumed ↔ a = .assumed := by
  cases a <;> decide

theorem ofStatus_eq_assumed {s : Status} : ofStatus s = .assumed ↔ s = .assumed := by
  cases s <;> decide

/-- The meet of a list of levels, `proven` for none. -/
def meetAll (ls : List Level) : Level := ls.foldr meet .proven

theorem le_meetAll_iff {l : Level} : ∀ {ls : List Level}, l ≤ meetAll ls ↔ ∀ m ∈ ls, l ≤ m
  | [] => ⟨fun _ _ h => (nomatch h), fun _ => le_proven l⟩
  | m :: ms => by
    show l ≤ m.meet (meetAll ms) ↔ _
    rw [List.forall_mem_cons, ← le_meetAll_iff]
    exact ⟨fun h => ⟨le_trans h (meet_le_left _ _), le_trans h (meet_le_right _ _)⟩,
      fun h => le_meet h.1 h.2⟩

/-- The meet of a list depends only on its members: not on their order, nor on repetitions. -/
theorem meetAll_congr {ls ms : List Level} (h : ∀ m, m ∈ ls ↔ m ∈ ms) :
    meetAll ls = meetAll ms :=
  le_antisymm (le_meetAll_iff.2 fun m hm => le_meetAll_iff.1 (le_refl _) m ((h m).2 hm))
    (le_meetAll_iff.2 fun m hm => le_meetAll_iff.1 (le_refl _) m ((h m).1 hm))

end Level

/-! ## Records -/

/-- A record: a claim whose evidence is on two axes. `level` is the support that the record
has (`proven`, `tested`, `assumed`, `unknown`); `refuted` says whether a counterexample is known.
The two are independent: a record can be `proven` and refuted (a proof and a counterexample
for one key and range, which is a contradiction in the evidence, and is not accepted). The
scope of a refutation is the key and the range of its record: it applies to the requirements
that read the record and whose asked range is not provably elsewhere (`Ask.Refutes`), as in
`Requirement.Refutes`. The other fields are those of `Claim`. -/
structure Record where
  id : String
  level : Level
  refuted : Bool
  evidence : String
  scope : String
  premises : List String
  assumptions : List String
  subject : Option String := none
  domain : Option Domain := none
  deriving Repr

/-- The claim of the existing model that a record is read as: a refuted record is a `refuted`
claim, whatever its level, and the other records keep their level as their status. The level
of a refuted record is lost (`Record.toClaim_level_lost`). -/
def Record.toClaim (x : Record) : Claim where
  id := x.id
  status := if x.refuted then .refuted else x.level.toStatus
  evidence := x.evidence
  scope := x.scope
  premises := x.premises
  assumptions := x.assumptions
  subject := x.subject
  domain := x.domain

/-- The record that a claim of the existing model is read as: a `refuted` claim is a refuted
record with the level `unknown`, and the other claims are not refuted, with their status as
their level. -/
def Record.ofClaim (c : Claim) : Record where
  id := c.id
  level := Level.ofStatus c.status
  refuted := c.status == .refuted
  evidence := c.evidence
  scope := c.scope
  premises := c.premises
  assumptions := c.assumptions
  subject := c.subject
  domain := c.domain

/-- The translation of a claim and back is the claim itself. -/
theorem Record.toClaim_ofClaim (c : Claim) : (Record.ofClaim c).toClaim = c := by
  cases c with
  | mk id s e sc p a sub d => cases s <;> rfl

/-- The translation of a record and back is the record itself exactly when a refuted record has
the level `unknown`: the existing model has no claim for a record that is refuted and has
support. -/
theorem Record.ofClaim_toClaim_iff (x : Record) :
    Record.ofClaim x.toClaim = x ↔ (x.refuted = true → x.level = .unknown) := by
  cases x with
  | mk id l r e sc p a sub d =>
    cases r <;> cases l <;> simp [Record.ofClaim, Record.toClaim, Level.ofStatus, Level.toStatus]

/-- What the existing model cannot hold: two records that differ only in their support, both
refuted, are one claim. -/
theorem Record.toClaim_level_lost (x : Record) (h : x.refuted = true) (l : Level) :
    ({ x with level := l } : Record).toClaim = x.toClaim := by
  simp [Record.toClaim, h]

theorem Record.ofClaim_refuted {c : Claim} : (Record.ofClaim c).refuted = true ↔ c.status = .refuted := by
  simp [Record.ofClaim]

theorem Record.toClaim_status_refuted {x : Record} :
    x.toClaim.status = .refuted ↔ x.refuted = true := by
  cases hx : x.refuted <;> simp [Record.toClaim, hx, Level.toStatus_ne_refuted]

/-- The assumptions that a record passes on: its own id when its level is `assumed`, then its
named assumptions, as `Claim.carried`. -/
def Record.carried (x : Record) : List String :=
  (if x.level = .assumed then [x.id] else []) ++ x.assumptions

theorem Record.carried_toClaim {x : Record} (h : x.refuted = false) :
    x.toClaim.carried = x.carried := by
  simp [Claim.carried, Record.carried, Record.toClaim, h, Level.toStatus_eq_assumed]

theorem Record.carried_ofClaim (c : Claim) : (Record.ofClaim c).carried = c.carried := by
  simp [Claim.carried, Record.carried, Record.ofClaim, Level.ofStatus_eq_assumed]

/-! ## Acceptance -/

/-- A requirement of the two-axis model: the claim `claim` about `subject`, over `domain`, must
have at least the support `level`, carry no assumption outside `allowed`, and have no refutation
that applies. There is no level `refuted` to ask for. -/
structure Ask where
  claim : String
  level : Level
  allowed : List String := []
  subject : Option String := none
  domain : Option Domain := none
  deriving DecidableEq, Repr

/-- The requirement of the existing model with the key, the range and the level of `a`. The key
and range semantics of the two models are this one: `Ask` reads, covers and sets aside records
through it. -/
def Ask.toRequirement (a : Ask) : Requirement :=
  ⟨a.claim, a.level.toStatus, a.subject, a.domain⟩

/-- `a` with its allowed list, as a requirement of `checkAllowing`. -/
def Ask.toAllowing (a : Ask) : AllowingRequirement :=
  ⟨a.toRequirement, a.allowed⟩

/-- The ask of a requirement of the existing model, with an allowed list. A requirement for the
level `refuted` has no ask: it is read here as one for `unknown`, which differs
(`refuted_level_diverges`). -/
def Ask.ofRequirement (r : Requirement) (allowed : List String) : Ask :=
  ⟨r.claim, Level.ofStatus r.required, allowed, r.subject, r.domain⟩

theorem Ask.toRequirement_ofRequirement {r : Requirement} (h : r.required ≠ .refuted)
    (allowed : List String) : (Ask.ofRequirement r allowed).toRequirement = r := by
  cases r with
  | mk c s sub d =>
    simp only [Ask.ofRequirement, Ask.toRequirement, Level.toStatus_ofStatus h]

/-- The positive condition on one record: its support reaches the level, and it carries no
assumption outside the allowed list. Whether it is refuted is not read here. -/
def Ask.Good (a : Ask) (x : Record) : Prop :=
  a.level ≤ x.level ∧ ∀ n ∈ x.carried, n ∈ a.allowed

/-- The range of `x` serves `a` in `rs`: `x` supports `a` (key and range,
`Requirement.Supports`), it meets the positive condition, and so does every record of `rs` with
the key of `a` over the same range. -/
def Ask.Serves (a : Ask) (rs : List Record) (x : Record) : Prop :=
  a.toRequirement.Supports x.toClaim ∧ a.Good x ∧
    ∀ y ∈ rs, a.toRequirement.Reads y.toClaim → y.toClaim.sameRange x.toClaim = true → a.Good y

/-- `y` is a refutation that applies to `a`: `a` reads it, it is refuted, and its range is not
provably elsewhere than the asked one. Its level is not read. -/
def Ask.Refutes (a : Ask) (y : Record) : Prop :=
  a.toRequirement.Reads y.toClaim ∧ y.refuted = true ∧ a.toRequirement.elsewhere y.toClaim = false

/-- The ranges compared are well-formed: the asked one, and that of every record that `a` reads. -/
def Ask.WellRanged (a : Ask) (rs : List Record) : Prop :=
  Domain.wellFormedOpt a.domain = true ∧
    ∀ y ∈ rs, a.toRequirement.Reads y.toClaim → Domain.wellFormedOpt y.domain = true

/-- `a` accepts `rs`: some range serves it (positive axis), no refutation applies (negative
axis), and the ranges compared are well-formed. -/
def Ask.Accepts (a : Ask) (rs : List Record) : Prop :=
  (∃ x ∈ rs, a.Serves rs x) ∧ (∀ y ∈ rs, ¬ a.Refutes y) ∧ a.WellRanged rs

instance (a : Ask) (x : Record) : Decidable (a.Good x) := by
  unfold Ask.Good; infer_instance

instance (a : Ask) (rs : List Record) (x : Record) : Decidable (a.Serves rs x) := by
  unfold Ask.Serves Requirement.Supports Requirement.Reads; infer_instance

instance (a : Ask) (y : Record) : Decidable (a.Refutes y) := by
  unfold Ask.Refutes Requirement.Reads; infer_instance

instance (a : Ask) (rs : List Record) : Decidable (a.WellRanged rs) := by
  unfold Ask.WellRanged Requirement.Reads; infer_instance

instance (a : Ask) (rs : List Record) : Decidable (a.Accepts rs) := by
  unfold Ask.Accepts; infer_instance

/-- The asks of `p` that `rs` does not satisfy, in the order of `p`. -/
def failing (rs : List Record) (p : List Ask) : List Ask :=
  p.filter fun a => !decide (a.Accepts rs)

/-! ## The negative axis -/

/-- A supporting range of a well-formed asked range is never provably elsewhere than it. -/
theorem elsewhere_eq_false_of_covers {r : Requirement} {c : Claim}
    (hw : Domain.wellFormedOpt r.domain = true) (hc : r.covers c = true) :
    r.elsewhere c = false := by
  unfold Requirement.covers at hc
  unfold Requirement.elsewhere
  cases hr : r.domain with
  | none => rfl
  | some D =>
    cases hd : c.domain with
    | none => rfl
    | some E =>
      simp only [hr, hd] at hc
      rw [hr] at hw
      cases hdis : D.disjoint E with
      | false => exact hdis
      | true =>
        obtain ⟨x, hx⟩ := Domain.exists_holds_of_wellFormed hw
        exact absurd ⟨x, hx, Domain.sub_sound hc x hx⟩ (Domain.disjoint_sound hdis)

/-- A refuted record never serves: when it supports a well-formed asked range, it is a
refutation that applies. -/
theorem Ask.refutes_of_supports {a : Ask} {x : Record}
    (hw : Domain.wellFormedOpt a.domain = true) (hs : a.toRequirement.Supports x.toClaim)
    (hx : x.refuted = true) : a.Refutes x :=
  ⟨hs.1, hx, elsewhere_eq_false_of_covers hw hs.2⟩

/-- A refuted record over the same range as a supporting one applies. -/
theorem Ask.refutes_of_sameRange {a : Ask} {x y : Record}
    (hw : Domain.wellFormedOpt a.domain = true) (hs : a.toRequirement.Supports x.toClaim)
    (hr : a.toRequirement.Reads y.toClaim) (hsame : y.toClaim.sameRange x.toClaim = true)
    (hy : y.refuted = true) : a.Refutes y :=
  ⟨hr, hy, elsewhere_eq_false_of_covers hw (Requirement.covers_of_sameRange hsame hs.2)⟩

/-- An applicable refutation fails the ask, whatever supports it. -/
theorem Ask.not_accepts_of_refutes {a : Ask} {rs : List Record} {y : Record} (hy : y ∈ rs)
    (h : a.Refutes y) : ¬ a.Accepts rs :=
  fun ha => ha.2.1 y hy h

/-- Adding records, supports among them, never removes the effect of a refutation: a list that
contains every record of `rs`, and an applicable refutation of `rs`, is not accepted. -/
theorem Ask.not_accepts_of_refutes_of_subset {a : Ask} {rs rs' : List Record} {y : Record}
    (hy : y ∈ rs) (h : a.Refutes y) (hsub : ∀ x ∈ rs, x ∈ rs') : ¬ a.Accepts rs' :=
  a.not_accepts_of_refutes (hsub y hy) h

/-- Refutations alone accept nothing: no ask accepts a list of refuted records. -/
theorem Ask.not_accepts_of_all_refuted {a : Ask} {rs : List Record}
    (h : ∀ x ∈ rs, x.refuted = true) : ¬ a.Accepts rs := by
  rintro ⟨⟨x, hx, hs, _⟩, hno, hw⟩
  exact hno x hx (a.refutes_of_supports hw.1 hs (h x hx))

/-- Adding a refuted record never turns "not accepted" into "accepted". -/
theorem Ask.accepts_of_accepts_cons_refuted {a : Ask} {rs : List Record} {y : Record}
    (hy : y.refuted = true) (h : a.Accepts (y :: rs)) : a.Accepts rs := by
  obtain ⟨⟨x, hx, hs, hg, hall⟩, hno, hw1, hw2⟩ := h
  rcases List.mem_cons.1 hx with rfl | hx
  · exact absurd (a.refutes_of_supports hw1 hs hy) (hno x (List.mem_cons_self ..))
  · exact ⟨⟨x, hx, hs, hg, fun z hz => hall z (List.mem_cons_of_mem _ hz)⟩,
      fun z hz => hno z (List.mem_cons_of_mem _ hz),
      hw1, fun z hz => hw2 z (List.mem_cons_of_mem _ hz)⟩

/-- Adding refuted records, anywhere, never turns "not accepted" into "accepted". -/
theorem Ask.accepts_of_accepts_append_refuted {a : Ask} {rs : List Record} :
    ∀ {ys : List Record}, (∀ y ∈ ys, y.refuted = true) → a.Accepts (ys ++ rs) → a.Accepts rs
  | [], _, h => h
  | y :: _, hys, h =>
    accepts_of_accepts_append_refuted (fun z hz => hys z (List.mem_cons_of_mem _ hz))
      (a.accepts_of_accepts_cons_refuted (hys y (List.mem_cons_self ..)) h)

/-! ## Order and repetition -/

/-- Acceptance depends only on the members of the list: not on their order, nor on how often a
record occurs. -/
theorem Ask.accepts_congr {a : Ask} {rs rs' : List Record} (h : ∀ x, x ∈ rs ↔ x ∈ rs') :
    a.Accepts rs ↔ a.Accepts rs' := by
  simp only [Ask.Accepts, Ask.Serves, Ask.WellRanged, h]

/-- The order of the records does not matter. -/
theorem Ask.accepts_perm {a : Ask} {rs rs' : List Record} (hp : rs.Perm rs') :
    a.Accepts rs ↔ a.Accepts rs' :=
  a.accepts_congr fun _ => hp.mem_iff

/-- A duplicate does not strengthen, nor weaken: adding a copy of a record changes nothing. -/
theorem Ask.accepts_cons_of_mem {a : Ask} {rs : List Record} {x : Record} (hx : x ∈ rs) :
    a.Accepts (x :: rs) ↔ a.Accepts rs :=
  a.accepts_congr fun _ => ⟨fun h => (List.mem_cons.1 h).elim (· ▸ hx) id,
    List.mem_cons_of_mem _⟩

/-- The same holds of the existing model, for every condition: `Requirement.SatisfiedWith`
depends only on the members of the list. -/
theorem satisfiedWith_congr {good : Claim → Prop} {r : Requirement} {cs cs' : List Claim}
    (h : ∀ c, c ∈ cs ↔ c ∈ cs') : r.SatisfiedWith good cs ↔ r.SatisfiedWith good cs' := by
  simp only [Requirement.SatisfiedWith, Requirement.Serves, Requirement.WellRanged, h]

/-! ## Correspondence with `check` and `checkAllowing` -/

/-- The positive condition of the existing model, on the claim of a record that is not refuted,
is the positive condition here. -/
theorem Ask.good_iff_of_not_refuted {a : Ask} {x : Record} (hx : x.refuted = false) :
    (a.toRequirement.required ≤ x.toClaim.status ∧ ∀ n ∈ x.toClaim.carried, n ∈ a.allowed) ↔
      a.Good x := by
  rw [Record.carried_toClaim hx]
  simp only [Ask.Good, Ask.toRequirement, Record.toClaim, hx, Bool.false_eq_true, ite_false,
    ← Level.le_iff_toStatus_le]

/-- On a refuted record the condition of the existing model fails, for every level here. -/
theorem Ask.not_good_of_refuted {a : Ask} {x : Record} (hx : x.refuted = true) :
    ¬ (a.toRequirement.required ≤ x.toClaim.status ∧ ∀ n ∈ x.toClaim.carried, n ∈ a.allowed) := by
  rintro ⟨h, _⟩
  simp only [Ask.toRequirement, Record.toClaim, hx, ite_true] at h
  cases ha : a.level <;> rw [ha] at h <;> exact absurd h (by decide)

/-- Correspondence: an ask accepts a list of records exactly when its requirement is satisfied,
under its allowed list, by the claims of the records. It holds for every record, also one that
is refuted and has support, which the existing model reads as `refuted`. -/
theorem Ask.accepts_iff_satisfiedAllowing (a : Ask) (rs : List Record) :
    a.Accepts rs ↔ a.toRequirement.SatisfiedAllowing a.allowed (rs.map Record.toClaim) := by
  have hwr : a.WellRanged rs ↔ a.toRequirement.WellRanged (rs.map Record.toClaim) := by
    simp only [Ask.WellRanged, Requirement.WellRanged, List.forall_mem_map]
    rfl
  constructor
  · rintro ⟨⟨x, hx, hs, hg, hall⟩, hno, hw⟩
    have hgood : ∀ y ∈ rs, a.toRequirement.Reads y.toClaim →
        y.toClaim.sameRange x.toClaim = true →
        a.toRequirement.required ≤ y.toClaim.status ∧ ∀ n ∈ y.toClaim.carried, n ∈ a.allowed :=
      fun y hy hr hsame => by
        cases hyr : y.refuted with
        | true => exact absurd (a.refutes_of_sameRange hw.1 hs hr hsame hyr) (hno y hy)
        | false => exact (Ask.good_iff_of_not_refuted hyr).2 (hall y hy hr hsame)
    refine ⟨⟨x.toClaim, List.mem_map_of_mem hx, hs,
      hgood x hx hs.1 (Claim.sameRange_refl _), ?_⟩, ?_, hwr.1 hw⟩
    · intro d hd hr hsame
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hd
      exact hgood y hy hr hsame
    · intro d hd hrf
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hd
      exact absurd ⟨hrf.1, Record.toClaim_status_refuted.1 hrf.2.1, hrf.2.2⟩ (hno y hy)
  · rintro ⟨⟨c, hc, hs, hg, hall⟩, hno, hw⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
    have hgood : ∀ y ∈ rs, a.toRequirement.Reads y.toClaim →
        y.toClaim.sameRange x.toClaim = true → a.Good y := fun y hy hr hsame => by
      have h := hall y.toClaim (List.mem_map_of_mem hy) hr hsame
      cases hyr : y.refuted with
      | true => exact absurd h (Ask.not_good_of_refuted hyr)
      | false => exact (Ask.good_iff_of_not_refuted hyr).1 h
    refine ⟨⟨x, hx, hs, hgood x hx hs.1 (Claim.sameRange_refl _), hgood⟩, ?_, hwr.2 hw⟩
    intro y hy hrf
    exact Level.toStatus_ne_refuted a.level
      (hno y.toClaim (List.mem_map_of_mem hy)
        ⟨hrf.1, Record.toClaim_status_refuted.2 hrf.2.1, hrf.2.2⟩)

/-- Correspondence with `check`: with nothing allowed, an ask accepts exactly when its
requirement is satisfied in the sense of `check`. -/
theorem Ask.accepts_iff_satisfied {a : Ask} (h : a.allowed = []) (rs : List Record) :
    a.Accepts rs ↔ a.toRequirement.Satisfied (rs.map Record.toClaim) := by
  rw [Requirement.satisfied_iff_satisfiedAllowing_nil, ← h]
  exact a.accepts_iff_satisfiedAllowing rs

/-- The other direction: a requirement of the existing model for a level other than `refuted`
is satisfied under an allowed list exactly when its ask accepts the records of the claims. -/
theorem satisfiedAllowing_iff_accepts {r : Requirement} (hr : r.required ≠ .refuted)
    (allowed : List String) (cs : List Claim) :
    r.SatisfiedAllowing allowed cs ↔
      (Ask.ofRequirement r allowed).Accepts (cs.map Record.ofClaim) := by
  rw [Ask.accepts_iff_satisfiedAllowing, Ask.toRequirement_ofRequirement hr, List.map_map]
  rw [List.map_id'' (f := Record.toClaim ∘ Record.ofClaim) fun c => Record.toClaim_ofClaim c]
  rfl

/-- The other direction for `check`. -/
theorem satisfied_iff_accepts {r : Requirement} (hr : r.required ≠ .refuted) (cs : List Claim) :
    r.Satisfied cs ↔ (Ask.ofRequirement r []).Accepts (cs.map Record.ofClaim) := by
  rw [Requirement.satisfied_iff_satisfiedAllowing_nil]
  exact satisfiedAllowing_iff_accepts hr [] cs

/-- `checkAllowing` of the claims of the records reports the asks that `failing` reports. -/
theorem checkAllowing_toClaim (rs : List Record) (p : List Ask) :
    checkAllowing (rs.map Record.toClaim) (p.map Ask.toAllowing) =
      (failing rs p).map Ask.toAllowing := by
  rw [checkAllowing, failing, List.filter_map]
  congr 1
  apply List.filter_congr
  intro a _
  show (!(a.toRequirement.holdsAllowing a.allowed (rs.map Record.toClaim))) = !decide (a.Accepts rs)
  congr 1
  rw [Bool.eq_iff_iff, Requirement.holdsAllowing_iff, decide_eq_true_iff]
  exact (a.accepts_iff_satisfiedAllowing rs).symm

/-- `check` of the claims of the records is met exactly when `failing` reports nothing, for
asks that allow nothing. -/
theorem check_toClaim_met_iff {rs : List Record} {p : List Ask} (hp : ∀ a ∈ p, a.allowed = []) :
    check (rs.map Record.toClaim) (p.map Ask.toRequirement) = .met ↔ failing rs p = [] := by
  rw [check_met_iff, failing, List.filter_eq_nil_iff, List.forall_mem_map]
  refine forall_congr' fun a => forall_congr' fun ha => ?_
  rw [← Ask.accepts_iff_satisfied (hp a ha)]
  simp

/-- The precise divergence. A requirement of the existing model for the level `refuted` is met
by a refuted claim alone; no ask of this model accepts a refuted record alone, for any level and
any allowed list. Every other requirement of the existing model corresponds to an ask
(`satisfiedAllowing_iff_accepts`). -/
theorem refuted_level_diverges (x e s : String) :
    (Requirement.mk x .refuted none none).Satisfied [⟨x, .refuted, e, s, [], [], none, none⟩] ∧
      ∀ a : Ask, ¬ a.Accepts [Record.ofClaim ⟨x, .refuted, e, s, [], [], none, none⟩] := by
  refine ⟨?_, fun a => Ask.not_accepts_of_all_refuted fun y hy => ?_⟩
  · refine ⟨⟨_, List.mem_singleton_self _, ⟨⟨rfl, rfl⟩, rfl⟩, ⟨Status.le_refl _, rfl⟩,
      fun d hd _ _ => ?_⟩, fun _ _ _ => rfl, rfl, fun d hd _ => ?_⟩
    · rw [List.mem_singleton.1 hd]; exact ⟨Status.le_refl _, rfl⟩
    · rw [List.mem_singleton.1 hd]; rfl
  · rw [List.mem_singleton.1 hy]; rfl

/-- In the existing model, adding a refutation can turn "unmet" into "met": a requirement for
the level `refuted` reads no claim in the empty list, and is met once a refuted claim is added.
This model has no such case (`Ask.accepts_of_accepts_cons_refuted`). -/
theorem refutation_added_meets (x e s : String) :
    ¬ (Requirement.mk x .refuted none none).Satisfied [] ∧
      (Requirement.mk x .refuted none none).Satisfied [⟨x, .refuted, e, s, [], [], none, none⟩] :=
  ⟨fun h => (by obtain ⟨⟨_, h, _⟩, _⟩ := h; cases h), (refuted_level_diverges x e s).1⟩

/-! ## Derivation -/

/-- The support of a conclusion from the premises `ps`: the meet of their levels, `unknown`
for no premise. Refutations are not read. -/
def combineLevel (ps : List Record) : Level :=
  if ps.isEmpty then .unknown else Level.meetAll (ps.map (·.level))

/-- The conclusion `id`, with no subject and no range, from the premises `ps`: the levels
combine by the meet (at most `unknown` when a premise names a subject or states a range, as
for `derive`), and the refutations by "some premise is refuted". The assumptions are those that
the premises carry. -/
def deriveRec (id evidence scope : String) (ps : List Record) : Record where
  id := id
  level :=
    if ps.all (fun p => p.subject.isNone && p.domain.isNone) then combineLevel ps
    else (combineLevel ps).meet .unknown
  refuted := ps.any (·.refuted)
  evidence := evidence
  scope := scope
  premises := ps.map (·.toClaim.key)
  assumptions := ps.flatMap Record.carried

/-- The support of a conclusion under named assumptions: the meet of the levels of the premises
whose level is not `assumed`, as `combineStatusUnder`. -/
def combineLevelUnder (ps : List Record) : Level :=
  if ps.isEmpty then .unknown else Level.meetAll ((ps.filter (·.level != .assumed)).map (·.level))

/-- `deriveUnder` on two axes: the level of `combineLevelUnder` (at most `unknown` when a
premise names a subject, states a range or has the id of the conclusion), and the refutations
by "some premise is refuted". -/
def deriveUnderRec (id evidence scope : String) (ps : List Record) : Record where
  id := id
  level :=
    if ps.all (fun p => p.subject.isNone && p.domain.isNone && p.id != id) then
      combineLevelUnder ps
    else (combineLevelUnder ps).meet .unknown
  refuted := ps.any (·.refuted)
  evidence := evidence
  scope := scope
  premises := ps.map (·.toClaim.key)
  assumptions := ps.flatMap Record.carried

/-- A refutation is never lost through a derivation: the conclusion is refuted exactly when
some premise is. -/
theorem deriveRec_refuted_iff {id e s : String} {ps : List Record} :
    (deriveRec id e s ps).refuted = true ↔ ∃ p ∈ ps, p.refuted = true := by
  simp [deriveRec]

theorem deriveUnderRec_refuted_iff {id e s : String} {ps : List Record} :
    (deriveUnderRec id e s ps).refuted = true ↔ ∃ p ∈ ps, p.refuted = true := by
  simp [deriveUnderRec]

/-- The support of a conclusion does not read refutations: withdrawing every refutation of the
premises leaves its level as it was. -/
theorem deriveRec_level_withdraw (id e s : String) (ps : List Record) :
    (deriveRec id e s (ps.map fun p => { p with refuted := false })).level =
      (deriveRec id e s ps).level := by
  simp [deriveRec, combineLevel, List.map_map, Function.comp_def, List.all_map]

/-- A conclusion is never stronger than a premise. -/
theorem deriveRec_level_le {id e s : String} {ps : List Record} {p : Record} (hp : p ∈ ps) :
    (deriveRec id e s ps).level ≤ p.level := by
  have hne : ps.isEmpty = false := by cases ps <;> simp_all
  have hc : combineLevel ps ≤ p.level := by
    simp only [combineLevel, hne, Bool.false_eq_true, ite_false]
    exact Level.le_meetAll_iff.1 (Level.le_refl _) _ (List.mem_map_of_mem hp)
  simp only [deriveRec]
  split
  · exact hc
  · exact Level.le_trans (Level.meet_le_left _ _) hc

/-- The conclusion depends only on the members of the premise list, up to the order and the
repetitions of its assumptions and premises: the level and the refutation are equal, and the
names carried are the same. -/
theorem deriveRec_congr {id e s : String} {ps qs : List Record} (h : ∀ x, x ∈ ps ↔ x ∈ qs) :
    (deriveRec id e s ps).level = (deriveRec id e s qs).level ∧
      (deriveRec id e s ps).refuted = (deriveRec id e s qs).refuted ∧
      ∀ n, n ∈ (deriveRec id e s ps).assumptions ↔ n ∈ (deriveRec id e s qs).assumptions := by
  have hempty : ps.isEmpty = qs.isEmpty := by
    cases ps with
    | nil => cases qs with
      | nil => rfl
      | cons q _ => exact absurd ((h q).2 (List.mem_cons_self ..)) (List.not_mem_nil)
    | cons p _ => cases qs with
      | nil => exact absurd ((h p).1 (List.mem_cons_self ..)) (List.not_mem_nil)
      | cons _ _ => rfl
  have hlev : combineLevel ps = combineLevel qs := by
    simp only [combineLevel, hempty]
    congr 1
    exact Level.meetAll_congr fun m => by simp only [List.mem_map, h]
  have hall : ∀ f : Record → Bool, ps.all f = qs.all f := fun f => by
    rw [Bool.eq_iff_iff]; simp only [List.all_eq_true, h]
  have hany : ∀ f : Record → Bool, ps.any f = qs.any f := fun f => by
    rw [Bool.eq_iff_iff]; simp only [List.any_eq_true, h]
  refine ⟨?_, hany _, fun n => ?_⟩
  · simp only [deriveRec, hlev, hall]
  · simp only [deriveRec, List.mem_flatMap, h]

/-! ### Derivation and the existing model -/

/-- The meet of the statuses of the claims of records: `refuted` when a record is refuted, and
the meet of the levels otherwise. -/
theorem meetAll_toClaim : ∀ ps : List Record,
    meetAll (ps.map Record.toClaim) =
      if ps.any (·.refuted) then .refuted else (Level.meetAll (ps.map (·.level))).toStatus
  | [] => rfl
  | p :: ps => by
    have ih := meetAll_toClaim ps
    show p.toClaim.status.meet (meetAll (ps.map Record.toClaim)) = _
    rw [ih]
    cases hp : p.refuted <;> cases hps : ps.any (·.refuted) <;>
      simp only [Record.toClaim, hp, hps, List.any_cons, Bool.false_or, Bool.true_or,
        Bool.or_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons]
    · show p.level.toStatus.meet _ = (p.level.meet _).toStatus
      rw [Level.toStatus_meet]
      rfl
    · cases p.level <;> rfl
    · rfl
    · rfl

/-- The status of the claim of a conclusion is the status that `derive` gives from the claims of
the premises, for every premise, also one that is refuted and has support. -/
theorem deriveRec_toClaim_status (id e s : String) (ps : List Record) :
    (deriveRec id e s ps).toClaim.status = (derive id e s (ps.map Record.toClaim)).status := by
  have hall : ((ps.map Record.toClaim).all fun p => p.subject.isNone && p.domain.isNone) =
      ps.all fun p => p.subject.isNone && p.domain.isNone := by
    simp only [List.all_map, Function.comp_def]; rfl
  simp only [Record.toClaim, deriveRec, derive, hall, combineStatus, combineLevel, List.isEmpty_map]
  cases hn : ps.isEmpty
  · simp only [Bool.false_eq_true, ite_false]
    rw [meetAll_toClaim]
    cases hr : ps.any (·.refuted) <;> simp only [Bool.false_eq_true, ite_true, ite_false]
    · split
      · rfl
      · exact Level.toStatus_meet _ _
    · split
      · rfl
      · rfl
  · have : ps = [] := List.isEmpty_iff.1 hn
    subst this
    rfl

/-- Through the translation of claims, `deriveRec` is `derive`. -/
theorem deriveRec_ofClaim (id e s : String) (ps : List Claim) :
    (deriveRec id e s (ps.map Record.ofClaim)).toClaim = derive id e s ps := by
  have hcar : (ps.map Record.ofClaim).flatMap Record.carried = ps.flatMap Claim.carried := by
    induction ps with
    | nil => rfl
    | cons c cs ih => simp only [List.map_cons, List.flatMap_cons, Record.carried_ofClaim, ih]
  have hkey : (ps.map Record.ofClaim).map (·.toClaim.key) = ps.map Claim.key := by
    simp only [List.map_map, Function.comp_def, Record.toClaim_ofClaim]
  have hstatus := deriveRec_toClaim_status id e s (ps.map Record.ofClaim)
  rw [List.map_map, List.map_id'' (f := Record.toClaim ∘ Record.ofClaim)
    fun c => Record.toClaim_ofClaim c] at hstatus
  have h1 : (deriveRec id e s (ps.map Record.ofClaim)).toClaim =
      { derive id e s ps with status := (deriveRec id e s (ps.map Record.ofClaim)).toClaim.status } := by
    simp only [deriveRec, hkey, hcar]
    simp only [Record.toClaim, derive, combineAssumptions]
  rw [h1, hstatus]

/-- Through the translation of claims, `deriveUnderRec` is `deriveUnder`. -/
theorem deriveUnderRec_ofClaim (id e s : String) (ps : List Claim) :
    (deriveUnderRec id e s (ps.map Record.ofClaim)).toClaim = deriveUnder id e s ps := by
  have hcar : (ps.map Record.ofClaim).flatMap Record.carried = ps.flatMap Claim.carried := by
    induction ps with
    | nil => rfl
    | cons c cs ih => simp only [List.map_cons, List.flatMap_cons, Record.carried_ofClaim, ih]
  have hkey : (ps.map Record.ofClaim).map (·.toClaim.key) = ps.map Claim.key := by
    simp only [List.map_map, Function.comp_def, Record.toClaim_ofClaim]
  have hfilter : (ps.map Record.ofClaim).filter (·.level != .assumed) =
      (ps.filter (·.status != .assumed)).map Record.ofClaim := by
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro c _
    show (Level.ofStatus c.status != .assumed) = (c.status != .assumed)
    cases c.status <;> decide
  have hall : ((ps.map Record.ofClaim).all fun p =>
      p.subject.isNone && p.domain.isNone && p.id != id) =
      ps.all fun p => p.subject.isNone && p.domain.isNone && p.id != id := by
    simp only [List.all_map, Function.comp_def]; rfl
  have hany : ((ps.filter (·.status != .assumed)).map Record.ofClaim).any (·.refuted) =
      (ps.map Record.ofClaim).any (·.refuted) := by
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    constructor
    · rintro ⟨x, hx, h⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
      exact ⟨_, List.mem_map_of_mem (List.mem_filter.1 hc).1, h⟩
    · rintro ⟨x, hx, h⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
      refine ⟨_, List.mem_map_of_mem (List.mem_filter.2 ⟨hc, ?_⟩), h⟩
      simp [Record.ofClaim_refuted.1 h]
  have hstatus : (deriveUnderRec id e s (ps.map Record.ofClaim)).toClaim.status =
      (deriveUnder id e s ps).status := by
    simp only [Record.toClaim, deriveUnderRec, deriveUnder, hall, combineLevelUnder,
      combineStatusUnder, hfilter, List.isEmpty_map]
    cases hn : ps.isEmpty
    · simp only [Bool.false_eq_true, ite_false]
      have hm := meetAll_toClaim ((ps.filter (·.status != .assumed)).map Record.ofClaim)
      rw [List.map_map, List.map_id'' (f := Record.toClaim ∘ Record.ofClaim)
        fun c => Record.toClaim_ofClaim c, hany] at hm
      rw [hm, List.map_map]
      cases hr : (ps.map Record.ofClaim).any (·.refuted) <;>
        simp only [Bool.false_eq_true, ite_true, ite_false]
      · split
        · rfl
        · exact Level.toStatus_meet _ _
      · split
        · rfl
        · rfl
    · have : ps = [] := List.isEmpty_iff.1 hn
      subst this
      rfl
  have h1 : (deriveUnderRec id e s (ps.map Record.ofClaim)).toClaim =
      { deriveUnder id e s ps with
        status := (deriveUnderRec id e s (ps.map Record.ofClaim)).toClaim.status } := by
    simp only [deriveUnderRec, hkey, hcar]
    simp only [Record.toClaim, deriveUnder, combineAssumptions]
  rw [h1, hstatus]

/-! ## Conflicts as values

A list can hold positive evidence and an applicable refutation over the same asked key and range.
`Ask.Accepts` rejects it, and so does the existing model, whose reasons
(`Requirement.refusals`) name one level, `refuted`, and not the proof. Here the contradiction is
a value: `Conflict` holds a positive record and a refuting record, with their keys and ranges,
and `Ask.verdict` reports every positive record and every applicable refutation. It reads the
level of a record only as "above `unknown`" and does not read the level of the ask, so it is
never resolved by comparing levels (`Ask.hasConflict_ask`, `Ask.positive_level`). -/

/-- `p` is positive evidence over the key and the range of `a`: `a` reads it, its range covers
the asked one, and its level is above `unknown`. Neither the level of `a` nor whether `p` is
refuted is read. -/
def Ask.Positive (a : Ask) (p : Record) : Prop :=
  a.toRequirement.Supports p.toClaim ∧ p.level ≠ .unknown

instance (a : Ask) (p : Record) : Decidable (a.Positive p) := by
  unfold Ask.Positive Requirement.Supports Requirement.Reads; infer_instance

/-- A conflict over `a` in `rs`: a record of `rs` that is positive evidence over the asked key
and range, and a record of `rs` that is a refutation applying to `a`. The two may be one record
(positive and refuted at once). The scopes of the conflict are the keys and the ranges of the
two records. -/
structure Conflict (a : Ask) (rs : List Record) where
  positive : Record
  refuting : Record
  positive_mem : positive ∈ rs
  refuting_mem : refuting ∈ rs
  isPositive : a.Positive positive
  refutes : a.Refutes refuting

/-- Some conflict over `a` exists in `rs`. -/
def Ask.HasConflict (a : Ask) (rs : List Record) : Prop :=
  ∃ p ∈ rs, ∃ q ∈ rs, a.Positive p ∧ a.Refutes q

instance (a : Ask) (rs : List Record) : Decidable (a.HasConflict rs) := by
  unfold Ask.HasConflict; infer_instance

theorem Ask.hasConflict_iff_nonempty {a : Ask} {rs : List Record} :
    a.HasConflict rs ↔ Nonempty (Conflict a rs) :=
  ⟨fun ⟨p, hp, q, hq, hpos, hr⟩ => ⟨⟨p, q, hp, hq, hpos, hr⟩⟩,
    fun ⟨c⟩ => ⟨c.positive, c.positive_mem, c.refuting, c.refuting_mem, c.isPositive, c.refutes⟩⟩

/-- Why an ask is not adopted. `conflict` lists every positive record and every applicable
refutation; `refuted` lists the applicable refutations when no record is positive; `illRanged`
and `unserved` (no range serves) list no record. -/
inductive Reason where
  | conflict (positives refutations : List Record)
  | refuted (refutations : List Record)
  | illRanged
  | unserved
  deriving Repr

/-- The verdict on an ask: adopted, or rejected with a reason. -/
inductive Verdict where
  | adopted
  | rejected (reason : Reason)
  deriving Repr

/-- The kind of a verdict, without the records it lists. -/
inductive Verdict.Kind where
  | adopted
  | conflict
  | refuted
  | illRanged
  | unserved
  deriving DecidableEq, Repr

def Verdict.kind : Verdict → Verdict.Kind
  | .adopted => .adopted
  | .rejected (.conflict _ _) => .conflict
  | .rejected (.refuted _) => .refuted
  | .rejected .illRanged => .illRanged
  | .rejected .unserved => .unserved

/-- The positive records of `rs` over `a`, in the order of `rs`. -/
def Ask.positives (a : Ask) (rs : List Record) : List Record :=
  rs.filter fun p => decide (a.Positive p)

/-- The refutations of `rs` that apply to `a`, in the order of `rs`. -/
def Ask.refutations (a : Ask) (rs : List Record) : List Record :=
  rs.filter fun q => decide (a.Refutes q)

/-- The verdict. A conflict is reported first, whatever else holds; then a refutation with no
positive record; then ranges that are not well-formed; then whether a range serves. A
`conflict` does not mean that the ask would be accepted without the refutation: `Ask.Positive`
reads neither the assumptions of the record nor `Ask.Good`, so a proof that carries an
assumption the ask does not allow, beside a refutation, is reported as a conflict. -/
def Ask.verdict (a : Ask) (rs : List Record) : Verdict :=
  if !(a.positives rs).isEmpty && !(a.refutations rs).isEmpty then
    .rejected (.conflict (a.positives rs) (a.refutations rs))
  else if !(a.refutations rs).isEmpty then .rejected (.refuted (a.refutations rs))
  else if !decide (a.WellRanged rs) then .rejected .illRanged
  else if decide (∃ x ∈ rs, a.Serves rs x) then .adopted
  else .rejected .unserved

private theorem isEmpty_filter_eq_false {α : Type} {p : α → Bool} {l : List α} :
    (l.filter p).isEmpty = false ↔ ∃ x ∈ l, p x = true := by
  cases h : (l.filter p) with
  | nil =>
    simp only [List.isEmpty_nil, Bool.true_eq_false, false_iff]
    rintro ⟨x, hx, hpx⟩
    have : x ∈ l.filter p := List.mem_filter.2 ⟨hx, hpx⟩
    rw [h] at this; cases this
  | cons y ys =>
    simp only [List.isEmpty_cons, true_iff]
    have : y ∈ l.filter p := by rw [h]; exact List.mem_cons_self ..
    exact ⟨y, (List.mem_filter.1 this).1, (List.mem_filter.1 this).2⟩

theorem Ask.positives_ne {a : Ask} {rs : List Record} :
    (a.positives rs).isEmpty = false ↔ ∃ p ∈ rs, a.Positive p := by
  simp only [Ask.positives, isEmpty_filter_eq_false, decide_eq_true_eq]

theorem Ask.refutations_ne {a : Ask} {rs : List Record} :
    (a.refutations rs).isEmpty = false ↔ ∃ q ∈ rs, a.Refutes q := by
  simp only [Ask.refutations, isEmpty_filter_eq_false, decide_eq_true_eq]

/-- The verdict reports a conflict exactly when one exists. -/
theorem Ask.verdict_conflict_iff {a : Ask} {rs : List Record} :
    (∃ ps ns, a.verdict rs = .rejected (.conflict ps ns)) ↔ a.HasConflict rs := by
  constructor
  · rintro ⟨ps, ns, h⟩
    unfold Ask.verdict at h
    cases hp : (a.positives rs).isEmpty <;> cases hn : (a.refutations rs).isEmpty <;>
      simp only [hp, hn, Bool.not_false, Bool.not_true, Bool.and_self, Bool.and_true,
        Bool.and_false, Bool.false_eq_true, ite_true, ite_false] at h
    · obtain ⟨p, hpm, hpos⟩ := Ask.positives_ne.1 hp
      obtain ⟨q, hqm, hq⟩ := Ask.refutations_ne.1 hn
      exact ⟨p, hpm, q, hqm, hpos, hq⟩
    all_goals first | cases h | ((split at h <;> try split at h) <;> cases h)
  · rintro ⟨p, hpm, q, hqm, hpos, hq⟩
    refine ⟨a.positives rs, a.refutations rs, ?_⟩
    unfold Ask.verdict
    rw [Ask.positives_ne.2 ⟨p, hpm, hpos⟩, Ask.refutations_ne.2 ⟨q, hqm, hq⟩]
    rfl

/-- The records of a reported conflict: every positive record and every applicable refutation
of `rs`, none left out, none added. -/
theorem Ask.verdict_conflict_lists {a : Ask} {rs ps ns : List Record}
    (h : a.verdict rs = .rejected (.conflict ps ns)) :
    ps = a.positives rs ∧ ns = a.refutations rs := by
  unfold Ask.verdict at h
  cases hp : (a.positives rs).isEmpty <;> cases hn : (a.refutations rs).isEmpty <;>
    simp only [hp, hn, Bool.not_false, Bool.not_true, Bool.and_self, Bool.and_true,
      Bool.and_false, Bool.false_eq_true, ite_true, ite_false] at h
  · cases h; exact ⟨rfl, rfl⟩
  all_goals first | cases h | ((split at h <;> try split at h) <;> cases h)

/-- The verdict adopts exactly what `Ask.Accepts` accepts. -/
theorem Ask.verdict_adopted_iff {a : Ask} {rs : List Record} :
    a.verdict rs = .adopted ↔ a.Accepts rs := by
  constructor
  · intro h
    unfold Ask.verdict at h
    cases hn : (a.refutations rs).isEmpty
    · simp only [hn, Bool.not_false, Bool.and_true, ite_true] at h
      split at h <;> cases h
    · simp only [hn, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false] at h
      have hno : ∀ y ∈ rs, ¬ a.Refutes y := fun y hy hr => by
        rw [Ask.refutations_ne.2 ⟨y, hy, hr⟩] at hn; cases hn
      by_cases hw : a.WellRanged rs
      · by_cases hs : ∃ x ∈ rs, a.Serves rs x
        · exact ⟨hs, hno, hw⟩
        · simp [hw, hs] at h
      · simp [hw] at h
  · rintro ⟨hs, hno, hw⟩
    have hn : (a.refutations rs).isEmpty = true := by
      cases h : (a.refutations rs).isEmpty
      · obtain ⟨y, hy, hr⟩ := Ask.refutations_ne.1 h; exact absurd hr (hno y hy)
      · rfl
    unfold Ask.verdict
    simp [hn, hw, hs]

/-- A conflict rejects the ask. -/
theorem Ask.not_accepts_of_hasConflict {a : Ask} {rs : List Record} (h : a.HasConflict rs) :
    ¬ a.Accepts rs := by
  obtain ⟨_, _, q, hq, _, hr⟩ := h
  exact a.not_accepts_of_refutes hq hr

/-- When the positive axis is met and the ranges are well-formed, an ask above `unknown` is
not adopted exactly when a conflict exists. Each premise is needed: without `hs`
(`not_accepts_without_conflict`), without `hl` (`not_accepts_without_conflict_unknown`), without
`hw` (`not_accepts_without_conflict_illRanged`), "not adopted" does not imply a conflict.

Where it applies: one refutation at the level `unknown` over the same range as a supporting
record makes that range fail `Ask.Serves`, so for a proof and a refutation over one range
(scenario 1, `[x proven, x unknown refuted]`) `hs` fails and this theorem says nothing, while a
conflict exists. It applies when the refutation overlaps the asked range only in part, over
another range than the serving one (`not_accepts_iff_hasConflict_applies`: `[0, 10]` against
`[8, 12]`), and when the level of the refuting record reaches the asked one. -/
theorem Ask.not_accepts_iff_hasConflict {a : Ask} {rs : List Record} (hl : a.level ≠ .unknown)
    (hs : ∃ x ∈ rs, a.Serves rs x) (hw : a.WellRanged rs) :
    ¬ a.Accepts rs ↔ a.HasConflict rs := by
  constructor
  · intro hna
    obtain ⟨x, hx, hsx, hgx, _⟩ := hs
    have : ∃ q ∈ rs, a.Refutes q := Classical.byContradiction fun hno =>
      hna ⟨⟨x, hx, hsx, hgx, ‹_›⟩, fun q hq hr => hno ⟨q, hq, hr⟩, hw⟩
    obtain ⟨q, hq, hr⟩ := this
    refine ⟨x, hx, q, hq, ⟨hsx, fun he => hl ?_⟩, hr⟩
    have := hgx.1
    rw [he] at this
    cases ha : a.level <;> rw [ha] at this <;> first | rfl | exact absurd this (by decide)
  · exact Ask.not_accepts_of_hasConflict

/-- The premise `hs` of `Ask.not_accepts_iff_hasConflict` is needed: an empty list is not
accepted, and has no conflict. -/
theorem not_accepts_without_conflict (a : Ask) : ¬ a.Accepts [] ∧ ¬ a.HasConflict [] :=
  ⟨(fun ⟨⟨_, h, _⟩, _⟩ => nomatch h), (fun ⟨_, h, _⟩ => nomatch h)⟩

/-- A conflict is not resolved by levels: it reads neither the level of the ask nor its allowed
list. Nearly definitional (`Iff.rfl`): it records a property of the definitions. -/
theorem Ask.hasConflict_ask {a : Ask} {rs : List Record} (l : Level) (allowed : List String) :
    ({ a with level := l, allowed := allowed } : Ask).HasConflict rs ↔ a.HasConflict rs :=
  Iff.rfl

/-- A conflict is not resolved by levels: raising or lowering the level of the positive record,
as long as it stays above `unknown`, leaves it positive. -/
theorem Ask.positive_level {a : Ask} {p : Record} {l : Level} (hl : l ≠ .unknown)
    (hp : a.Positive p) : a.Positive { p with level := l } := by
  refine ⟨?_, hl⟩
  have := hp.1
  cases hr : p.refuted <;> simpa [Record.toClaim, Requirement.Supports, Requirement.Reads,
    Requirement.covers, hr] using this

/-- Adding records, at any level, never removes a conflict. -/
theorem Ask.hasConflict_mono {a : Ask} {rs rs' : List Record} (hsub : ∀ x ∈ rs, x ∈ rs')
    (h : a.HasConflict rs) : a.HasConflict rs' := by
  obtain ⟨p, hp, q, hq, h1, h2⟩ := h
  exact ⟨p, hsub p hp, q, hsub q hq, h1, h2⟩

/-- A conflict depends only on the members of the list: not on their order, nor on repetitions. -/
theorem Ask.hasConflict_congr {a : Ask} {rs rs' : List Record} (h : ∀ x, x ∈ rs ↔ x ∈ rs') :
    a.HasConflict rs ↔ a.HasConflict rs' :=
  ⟨Ask.hasConflict_mono fun x => (h x).1, Ask.hasConflict_mono fun x => (h x).2⟩

/-! ## Scenarios, in general

The theorems below state, for any records, what the concrete theorems `scenario_*` at the end of
this file show for one list each, with the verdict of the existing model beside this one. -/

/-- Scenario 1 (a proof and a refutation, same key, same range): a positive record and a
refuted record with the same key over the same range form a conflict. -/
theorem Ask.hasConflict_of_sameRange {a : Ask} {rs : List Record} {p q : Record}
    (hw : Domain.wellFormedOpt a.domain = true) (hp : p ∈ rs) (hq : q ∈ rs)
    (hpos : a.Positive p) (hr : a.toRequirement.Reads q.toClaim)
    (hsame : q.toClaim.sameRange p.toClaim = true) (hqr : q.refuted = true) :
    a.HasConflict rs :=
  ⟨p, hp, q, hq, hpos, a.refutes_of_sameRange hw hpos.1 hr hsame hqr⟩

/-- Scenario 1, one record: a record that is positive and refuted is a conflict by itself. -/
theorem Ask.hasConflict_self {a : Ask} {p : Record} (hw : Domain.wellFormedOpt a.domain = true)
    (hpos : a.Positive p) (hr : p.refuted = true) : a.HasConflict [p] :=
  ⟨p, List.mem_singleton_self _, p, List.mem_singleton_self _, hpos,
    a.refutes_of_supports hw hpos.1 hr⟩

/-- Scenario 2 (a refutation over a disjoint range): a record whose range is provably disjoint
from a well-formed asked range neither covers nor refutes the ask. -/
theorem Ask.not_covers_not_refutes_of_disjoint {a : Ask} {q : Record} {D E : Domain}
    (ha : a.domain = some D) (hD : D.wellFormed = true) (hq : q.domain = some E)
    (hdis : D.disjoint E = true) :
    a.toRequirement.covers q.toClaim = false ∧ ¬ a.Refutes q := by
  have hel : a.toRequirement.elsewhere q.toClaim = true := by
    simp only [Requirement.elsewhere, Ask.toRequirement, Record.toClaim, ha, hq, hdis]
  have hw : Domain.wellFormedOpt a.toRequirement.domain = true := by
    simp only [Ask.toRequirement, ha, Domain.wellFormedOpt, hD]
  refine ⟨?_, fun h => by rw [h.2.2] at hel; cases hel⟩
  cases hc : a.toRequirement.covers q.toClaim with
  | false => rfl
  | true => rw [elsewhere_eq_false_of_covers hw hc] at hel; cases hel

/-- Scenario 2: adding a record over a range provably disjoint from the asked one changes
nothing, except that its range must be well-formed when the ask reads it. By
`Ask.accepts_iff_satisfiedAllowing` the existing model gives the same verdicts. -/
theorem Ask.accepts_cons_of_disjoint {a : Ask} {rs : List Record} {q : Record} {D E : Domain}
    (ha : a.domain = some D) (hD : D.wellFormed = true) (hq : q.domain = some E)
    (hdis : D.disjoint E = true) :
    a.Accepts (q :: rs) ↔
      a.Accepts rs ∧ (a.toRequirement.Reads q.toClaim → Domain.wellFormedOpt q.domain = true) := by
  obtain ⟨hnc, hnr⟩ := a.not_covers_not_refutes_of_disjoint ha hD hq hdis
  have hns : ∀ x : Record, a.toRequirement.Supports x.toClaim →
      q.toClaim.sameRange x.toClaim = false := fun x hs => by
    cases h : q.toClaim.sameRange x.toClaim with
    | false => rfl
    | true => rw [Requirement.covers_of_sameRange h hs.2] at hnc; cases hnc
  constructor
  · rintro ⟨⟨x, hx, hs, hg, hall⟩, hno, hw1, hw2⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [hs.2] at hnc; cases hnc
    · exact ⟨⟨⟨x, hx, hs, hg, fun y hy => hall y (List.mem_cons_of_mem _ hy)⟩,
        fun y hy => hno y (List.mem_cons_of_mem _ hy), hw1,
        fun y hy => hw2 y (List.mem_cons_of_mem _ hy)⟩, hw2 q (List.mem_cons_self ..)⟩
  · rintro ⟨⟨⟨x, hx, hs, hg, hall⟩, hno, hw1, hw2⟩, hqw⟩
    refine ⟨⟨x, List.mem_cons_of_mem _ hx, hs, hg, fun y hy hr hsame => ?_⟩,
      fun y hy => ?_, hw1, fun y hy => ?_⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      · rw [hns x hs] at hsame; cases hsame
      · exact hall y hy hr hsame
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact hnr
      · exact hno y hy
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact hqw
      · exact hw2 y hy

/-- Scenario 3 (a partial overlap): a refuted record whose range shares one point with the asked
range applies to the whole ask, also to the part of the asked range that it does not reach. -/
theorem Ask.refutes_of_overlap {a : Ask} {q : Record} {D E : Domain}
    (hr : a.toRequirement.Reads q.toClaim) (hq : q.refuted = true) (ha : a.domain = some D)
    (he : q.domain = some E) (h : ∃ x, D.Holds x ∧ E.Holds x) : a.Refutes q :=
  have h' := Requirement.refutes_of_overlap (r := a.toRequirement) (c := q.toClaim) hr
    (Record.toClaim_status_refuted.2 hq) ha he h
  ⟨h'.1, hq, h'.2.2⟩

/-- Scenario 4 (weaker positive evidence): adding a positive record, of any level, to a list in
which a refutation applies gives a conflict, never an acceptance. -/
theorem Ask.hasConflict_cons_positive {a : Ask} {rs : List Record} {w : Record}
    (hw : a.Positive w) (h : ∃ q ∈ rs, a.Refutes q) : a.HasConflict (w :: rs) := by
  obtain ⟨q, hq, hr⟩ := h
  exact ⟨w, List.mem_cons_self .., q, List.mem_cons_of_mem _ hq, hw, hr⟩

/-- Scenario 5 (a refutation of a proof under an assumption): a refutation applies whatever
assumptions it names; its own assumptions are not read. Nearly definitional (`Iff.rfl`). -/
theorem Ask.refutes_assumptions {a : Ask} {q : Record} (hs : List String) :
    a.Refutes { q with assumptions := hs } ↔ a.Refutes q :=
  Iff.rfl

/-- Scenario 5: a positive record stays positive whatever it assumes, and a conflict does not
read the allowed list (`Ask.hasConflict_ask`): allowing an assumption never sets a refutation
aside. A refutation of the assumption itself, a record with the assumption's name as its id, is
not read at all (`scenario_assumption`). Nearly definitional (`Iff.rfl`). -/
theorem Ask.positive_assumptions {a : Ask} {p : Record} (hs : List String) :
    a.Positive { p with assumptions := hs } ↔ a.Positive p :=
  Iff.rfl

/-- Scenario 6 (the refutation alone deleted): a conflict that was recorded, compared with a
later acceptance of another list, proves that its refuting record is missing from that list.
Without a recorded conflict, or an inventory, nothing in the list itself shows the deletion
(`scenario_deletion`). Nearly definitional: the contrapositive of
`Ask.not_accepts_of_refutes`. -/
theorem Ask.refuting_not_mem_of_accepts {a : Ask} {rs rs' : List Record} (c : Conflict a rs)
    (h : a.Accepts rs') : c.refuting ∉ rs' :=
  fun hm => a.not_accepts_of_refutes hm c.refutes h

/-- A record stamped with the version of the realization it is about. `Record` and `Claim` have
no version: a version written into the subject would make it part of the key, matched exactly,
and the key as text (`Claim.key`) is not injective (`key_collision`). The version is a name
given by the issuer; that it identifies one realization is an assumption of the reader. -/
structure Stamped where
  version : String
  record : Record
  deriving Repr

/-- The records about the version `v`. -/
def atVersion (v : String) (ss : List Stamped) : List Record :=
  (ss.filter (·.version == v)).map (·.record)

/-- `a` accepts the records about the version `v`. -/
def Ask.AcceptsAt (a : Ask) (v : String) (ss : List Stamped) : Prop :=
  a.Accepts (atVersion v ss)

instance (a : Ask) (v : String) (ss : List Stamped) : Decidable (a.AcceptsAt v ss) := by
  unfold Ask.AcceptsAt; infer_instance

theorem atVersion_cons_ne {v : String} {s : Stamped} {ss : List Stamped} (h : s.version ≠ v) :
    atVersion v (s :: ss) = atVersion v ss := by
  simp [atVersion, h]

/-- Scenario 7 (versions): a record about another version, a refutation or a proof, changes
nothing. -/
theorem Ask.acceptsAt_cons_ne {a : Ask} {v : String} {s : Stamped} {ss : List Stamped}
    (h : s.version ≠ v) : a.AcceptsAt v (s :: ss) ↔ a.AcceptsAt v ss := by
  rw [Ask.AcceptsAt, Ask.AcceptsAt, atVersion_cons_ne h]

/-- Scenario 7: a refutation about the version asked for applies. -/
theorem Ask.not_acceptsAt_of_refutes {a : Ask} {v : String} {s : Stamped} {ss : List Stamped}
    (hs : s ∈ ss) (hv : s.version = v) (h : a.Refutes s.record) : ¬ a.AcceptsAt v ss :=
  a.not_accepts_of_refutes (List.mem_map.2 ⟨s, List.mem_filter.2 ⟨hs, by simp [hv]⟩, rfl⟩) h

/-! ## What this model newly accepts, and what a round trip loses -/

/-- Read without versions, this model newly accepts nothing (the versioned reading `Stamped`,
`Ask.AcceptsAt` is the exception, `scenario_version`). For every requirement of the existing
model, the level `refuted` included, and every list of claims, acceptance by the ask of the
requirement implies that the requirement is satisfied. With `satisfiedAllowing_iff_accepts`,
the two differ only on the level `refuted`, where this model is stricter
(`refuted_level_diverges`). -/
theorem satisfiedAllowing_of_accepts {r : Requirement} {allowed : List String} {cs : List Claim}
    (h : (Ask.ofRequirement r allowed).Accepts (cs.map Record.ofClaim)) :
    r.SatisfiedAllowing allowed cs := by
  by_cases hr : r.required = .refuted
  · rw [Ask.accepts_iff_satisfiedAllowing, List.map_map,
      List.map_id'' (f := Record.toClaim ∘ Record.ofClaim) fun c => Record.toClaim_ofClaim c] at h
    obtain ⟨claim, req, sub, dom⟩ := r
    simp only at hr
    subst hr
    obtain ⟨⟨c, hc, hs, hg, hall⟩, _, hw⟩ := h
    exact ⟨⟨c, hc, hs, ⟨Status.refuted_le _, hg.2⟩,
      fun d hd hrd hsame => ⟨Status.refuted_le _, (hall d hd hrd hsame).2⟩⟩,
      fun _ _ _ => rfl, hw⟩
  · exact (satisfiedAllowing_iff_accepts hr allowed cs).2 h

/-- Writing a refuted record as a claim and reading it back gives the level `unknown`: it is no
longer positive evidence, and the conflict that it was by itself is gone
(`conflict_lost_roundTrip`). -/
theorem Ask.not_positive_roundTrip {a : Ask} {x : Record} (hx : x.refuted = true) :
    ¬ a.Positive (Record.ofClaim x.toClaim) := by
  rintro ⟨_, h⟩
  apply h
  simp [Record.ofClaim, Record.toClaim, hx, Level.ofStatus]

/-! ## Examples

Each `#guard` below is one computed case, not a guarantee: the guarantees are the theorems
above. -/

/-- A record with no subject, no range and no assumption. -/
private def rec (x : String) (l : Level) (refuted : Bool) (assumptions : List String := [])
    (domain : Option Domain := none) : Record :=
  ⟨x, l, refuted, "e", "s", [], assumptions, none, domain⟩

/-- A claim with no subject, no range and no assumption. -/
private def claim (x : String) (s : Status) : Claim := ⟨x, s, "e", "s", [], [], none, none⟩

private def range (lo hi : Int) : Domain := ⟨[("v", ⟨lo, hi⟩)]⟩

-- Acceptance needs the level and no applicable refutation.
#guard decide ((Ask.mk "x" .proven [] none none).Accepts [rec "x" .proven false])
#guard !decide ((Ask.mk "x" .proven [] none none).Accepts [rec "x" .proven true])
#guard !decide ((Ask.mk "x" .unknown [] none none).Accepts [rec "x" .unknown true])
#guard !decide ((Ask.mk "x" .proven [] none none).Accepts [rec "x" .tested false])
#guard !decide ((Ask.mk "x" .proven [] none none).Accepts [rec "x" .proven false ["h"]])
#guard decide ((Ask.mk "x" .proven ["h"] none none).Accepts [rec "x" .proven false ["h"]])
#guard decide ((Ask.mk "x" .assumed ["x"] none none).Accepts [rec "x" .assumed false])

-- A refutation applies whatever supports the record, in either order.
#guard !decide ((Ask.mk "x" .proven [] none none).Accepts
  [rec "x" .proven false, rec "x" .unknown true])
#guard !decide ((Ask.mk "x" .proven [] none none).Accepts
  [rec "x" .unknown true, rec "x" .proven false])

-- The divergence: the existing requirement for `refuted` is met by a refuted claim alone, and
-- no ask accepts the record of that claim.
#guard (Requirement.mk "x" .refuted none none).holds [claim "x" .refuted]
#guard [Level.proven, .tested, .assumed, .unknown].all fun l =>
  [[], ["x"]].all fun allowed =>
    !decide ((Ask.mk "x" l allowed none none).Accepts [Record.ofClaim (claim "x" .refuted)])

-- The same verdicts as `check` for every other level, on these lists.
#guard [Status.proven, .tested, .assumed, .unknown].all fun s =>
  [[claim "x" .proven], [claim "x" .tested], [claim "x" .assumed], [claim "x" .unknown],
    [claim "x" .refuted], [claim "x" .proven, claim "x" .refuted], []].all fun cs =>
    (Requirement.mk "x" s none none).holds cs ==
      decide ((Ask.ofRequirement ⟨"x", s, none, none⟩ []).Accepts (cs.map Record.ofClaim))

-- A refuted record with support is one claim of the existing model, `refuted`.
#guard (rec "x" .proven true).toClaim.status == .refuted
#guard (Record.ofClaim (rec "x" .proven true).toClaim).level == .unknown

-- Ranges: a refutation provably elsewhere does not apply; one that overlaps does.
#guard decide ((Ask.mk "x" .proven [] none (some (range 0 10))).Accepts
  [rec "x" .proven false [] (some (range 0 10)), rec "x" .unknown true [] (some (range 11 20))])
#guard !decide ((Ask.mk "x" .proven [] none (some (range 0 10))).Accepts
  [rec "x" .proven false [] (some (range 0 10)), rec "x" .unknown true [] (some (range 10 20))])

-- Derivation: the levels by the meet, the refutations by "some premise is refuted". The
-- conclusion keeps the support of its premises while the refutation acts.
#guard (deriveRec "c" "e" "s" [rec "a" .proven false, rec "b" .proven true]).refuted
#guard (deriveRec "c" "e" "s" [rec "a" .proven false, rec "b" .proven true]).level == .proven
#guard (deriveRec "c" "e" "s" [rec "a" .proven false, rec "b" .tested false]).level == .tested
#guard !(deriveRec "c" "e" "s" [rec "a" .proven false, rec "b" .tested false]).refuted
#guard (deriveRec "c" "e" "s" []).level == .unknown
#guard (derive "c" "e" "s" [claim "a" .proven, claim "b" .refuted]).status == .refuted

-- Limits shared with the existing model. Removing a refuted record turns "not accepted" into
-- "accepted": the list is all that is read, and no inventory is asked here.
#guard !decide ((Ask.mk "x" .proven [] none none).Accepts
  [rec "x" .proven false, rec "x" .unknown true])
#guard decide ((Ask.mk "x" .proven [] none none).Accepts [rec "x" .proven false])
-- Over one range the weakest record decides, so removing a weaker record that is not refuted
-- turns "not accepted" into "accepted" too.
#guard !decide ((Ask.mk "x" .tested [] none none).Accepts
  [rec "x" .tested false, rec "x" .unknown false])
#guard decide ((Ask.mk "x" .tested [] none none).Accepts [rec "x" .tested false])

/-! ## Scenarios on concrete records

Each theorem below is one list, proved by the kernel (`decide`), with the verdict of the
existing model (`Requirement.holdsAllowing` on the claims of the records) beside the verdict of
this one. They are examples; the general statements are the theorems of the section Scenarios,
in general. -/

/-- A record that is proven and refuted is a conflict by itself, and its round trip through a
claim is not. -/
theorem conflict_lost_roundTrip :
    (Ask.mk "x" .proven [] none none).HasConflict [rec "x" .proven true] ∧
      ¬ (Ask.mk "x" .proven [] none none).HasConflict
        [Record.ofClaim (rec "x" .proven true).toClaim] := by
  decide

/-- The key of a claim as text, with which a conclusion lists its premises, is not injective:
an id with `@` and no subject has the key of a shorter id with a subject. -/
theorem key_collision :
    (Record.toClaim ⟨"a@b", .proven, false, "e", "s", [], [], none, none⟩).key =
      (Record.toClaim ⟨"a", .proven, false, "e", "s", [], [], some "b", none⟩).key := by
  decide

/-- The premise `hl` of `Ask.not_accepts_iff_hasConflict` is needed: an ask at the level
`unknown`, a record at `unknown` and a refutation at `unknown`, with no range. A range serves
and the ranges are well-formed; the ask is not accepted, and no record is positive, so there is
no conflict. -/
theorem not_accepts_without_conflict_unknown :
    let a : Ask := ⟨"x", .unknown, [], none, none⟩
    let rs := [rec "x" .unknown false, rec "x" .unknown true]
    decide (∃ x ∈ rs, a.Serves rs x) = true ∧ decide (a.WellRanged rs) = true ∧
      decide (a.Accepts rs) = false ∧ decide (a.HasConflict rs) = false := by
  decide

/-- The premise `hw` of `Ask.not_accepts_iff_hasConflict` is needed: an ask over the range
`[5, 1]`, which is not well-formed, and one proof over `[0, 10]`. A range serves; the ask is not
accepted, and there is no refutation, so there is no conflict. -/
theorem not_accepts_without_conflict_illRanged :
    let a : Ask := ⟨"x", .proven, [], none, some (range 5 1)⟩
    let rs := [rec "x" .proven false [] (some (range 0 10))]
    decide (∃ x ∈ rs, a.Serves rs x) = true ∧ decide (a.WellRanged rs) = false ∧
      decide (a.Accepts rs) = false ∧ decide (a.HasConflict rs) = false := by
  decide

/-- `Ask.not_accepts_iff_hasConflict` is not vacuous: a proof over `[0, 10]` and a refutation
over `[8, 12]` satisfy its three premises, and there the ask is not accepted and a conflict
exists. Over one range (`[x proven, x unknown refuted]`) the premise `hs` fails while a conflict
exists, so the theorem does not apply there. -/
theorem not_accepts_iff_hasConflict_applies :
    let a : Ask := ⟨"x", .proven, [], none, some (range 0 10)⟩
    let rs := [rec "x" .proven false [] (some (range 0 10)),
      rec "x" .unknown true [] (some (range 8 12))]
    let b : Ask := ⟨"x", .proven, [], none, none⟩
    let same := [rec "x" .proven false, rec "x" .unknown true]
    decide (∃ x ∈ rs, a.Serves rs x) = true ∧ decide (a.WellRanged rs) = true ∧
      decide (a.Accepts rs) = false ∧ decide (a.HasConflict rs) = true ∧
      decide (∃ x ∈ same, b.Serves same x) = false ∧ decide (b.HasConflict same) = true := by
  decide

/-- Scenario 1: a proof and a refutation over the same key and range. Both models reject; the
verdict here names the conflict, while the reasons of the existing model are one level,
`refuted`, and do not name the proof. A requirement for the level `refuted` is met in the
existing model. -/
theorem scenario_sameRange :
    let a : Ask := ⟨"x", .proven, [], none, none⟩
    let rs := [rec "x" .proven false, rec "x" .unknown true]
    a.toRequirement.holdsAllowing [] (rs.map Record.toClaim) = false ∧
      decide (a.Accepts rs) = false ∧ (a.verdict rs).kind = .conflict ∧
      a.toRequirement.refusals [] (rs.map Record.toClaim) = [.level .refuted] ∧
      (Requirement.mk "x" .refuted none none).holds (rs.map Record.toClaim) = true := by
  decide

/-- Scenario 2: a refutation over a range disjoint from the asked one. Both models accept. -/
theorem scenario_disjoint :
    let a : Ask := ⟨"x", .proven, [], none, some (range 0 10)⟩
    let rs := [rec "x" .proven false [] (some (range 0 10)),
      rec "x" .unknown true [] (some (range 11 20))]
    a.toRequirement.holdsAllowing [] (rs.map Record.toClaim) = true ∧
      (a.verdict rs).kind = .adopted := by
  decide

/-- Scenario 3: a refutation over `[8, 12]` beside a proof over `[0, 10]`. The ask over
`[0, 10]` is rejected in both models, with a conflict here; the ask over `[0, 7]`, which the
refutation does not reach, is accepted in both; the ask over `[8, 10]` is a conflict. -/
theorem scenario_overlap :
    let rs := [rec "x" .proven false [] (some (range 0 10)),
      rec "x" .unknown true [] (some (range 8 12))]
    let a (lo hi : Int) : Ask := ⟨"x", .proven, [], none, some (range lo hi)⟩
    (a 0 10).toRequirement.holdsAllowing [] (rs.map Record.toClaim) = false ∧
      ((a 0 10).verdict rs).kind = .conflict ∧
      (a 0 7).toRequirement.holdsAllowing [] (rs.map Record.toClaim) = true ∧
      ((a 0 7).verdict rs).kind = .adopted ∧
      ((a 8 10).verdict rs).kind = .conflict := by
  decide

/-- Scenario 4: a weaker positive record. Beside a refutation, adding a tested record turns the
reason from `refuted` into `conflict`; both models reject either way. Without a refutation, a
tested record beside a proof over one range rejects an ask for `proven` as `unserved`, not as a
conflict, and an ask for `tested` is accepted. -/
theorem scenario_weaker :
    let a : Ask := ⟨"x", .proven, [], none, none⟩
    let t : Ask := ⟨"x", .tested, [], none, none⟩
    let q := rec "x" .unknown true
    let w := rec "x" .tested false
    let p := rec "x" .proven false
    (a.verdict [q]).kind = .refuted ∧ (a.verdict [w, q]).kind = .conflict ∧
      a.toRequirement.holdsAllowing [] ([w, q].map Record.toClaim) = false ∧
      (a.verdict [p, w]).kind = .unserved ∧
      a.toRequirement.holdsAllowing [] ([p, w].map Record.toClaim) = false ∧
      (t.verdict [p, w]).kind = .adopted ∧
      t.toRequirement.holdsAllowing [] ([p, w].map Record.toClaim) = true := by
  decide

/-- Scenario 5: a proof under the assumption `h` and a refutation with the same key. Allowing
`h` does not set the refutation aside, in either model. A refutation of the assumption `h`
itself, a record with the id `h`, is not read by an ask for `x` that allows `h`: both models
accept. -/
theorem scenario_assumption :
    let a : Ask := ⟨"x", .proven, ["h"], none, none⟩
    let p := rec "x" .proven false ["h"]
    (a.verdict [p, rec "x" .unknown true]).kind = .conflict ∧
      a.toRequirement.holdsAllowing ["h"] ([p, rec "x" .unknown true].map Record.toClaim) =
        false ∧
      (a.verdict [p, rec "h" .unknown true]).kind = .adopted ∧
      a.toRequirement.holdsAllowing ["h"] ([p, rec "h" .unknown true].map Record.toClaim) =
        true := by
  decide

/-- Scenario 6: deleting the refutation alone turns "rejected" into "accepted" in both models. -/
theorem scenario_deletion :
    let a : Ask := ⟨"x", .proven, [], none, none⟩
    let p := rec "x" .proven false
    let q := rec "x" .unknown true
    (a.verdict [p, q]).kind = .conflict ∧ (a.verdict [p]).kind = .adopted ∧
      a.toRequirement.holdsAllowing [] ([p, q].map Record.toClaim) = false ∧
      a.toRequirement.holdsAllowing [] ([p].map Record.toClaim) = true := by
  decide

/-- Scenario 7: versions. A refutation about the version `v1` does not apply to `v2`, while the
same records without their versions, which is all a claim holds, are rejected in both models. A
proof about `v1` alone is accepted without versions and does not serve `v2`. -/
theorem scenario_version :
    let a : Ask := ⟨"x", .proven, [], none, none⟩
    let ss : List Stamped := [⟨"v2", rec "x" .proven false⟩, ⟨"v1", rec "x" .unknown true⟩]
    decide (a.AcceptsAt "v2" ss) = true ∧ decide (a.AcceptsAt "v1" ss) = false ∧
      decide (a.Accepts (ss.map (·.record))) = false ∧
      a.toRequirement.holdsAllowing [] (ss.map (·.record.toClaim)) = false ∧
      decide (a.Accepts [rec "x" .proven false]) = true ∧
      decide (a.AcceptsAt "v2" [⟨"v1", rec "x" .proven false⟩]) = false := by
  decide

end Evident.Verification.Refutation
