import Evidentc.Realization.Plan

/-!
# The input range of a need as a predicate and an interval form, and the decided fit

A need states the inputs it supplies as a predicate (`Need.space`), and a contract states its
domain as a predicate (`Contract.domain`). This module adds the forms that a machine can
compare, and the decision of the fit of a contract to a need at a site:

* `RangeForm need conv`, the need's range on the argument words of the convention: one interval
  for each word, with the proof (`sound`) that the arguments of every input the use supplies
  are inside them. The intervals over-approximate the predicate, in one direction only: the
  predicate need not be an interval. `RangeForm.bounds` gives the `Bounds` of the plan from the
  form (`RangeForm.bounds_intervals`);
* `DomainForm conv c`, the contract's domain on the argument words: intervals with the proof
  that every word inside them is an input of the domain (an under-approximation of the domain);
* `Cover need c`, what is known of the range part of the fit: `covered` with its proof,
  `notCovered` with its proof, or `unknown`;
* `coverCheck f d`, the cover found from the two forms: `covered` when each interval of the
  range is inside the interval of the domain at its position (`Interval.sub`), and otherwise
  `unknown` (`coverCheck_covered`, `coverCheck_unknown`). It never gives `notCovered`
  (`coverCheck_notCovered`);
* `Cover.refute`, a refutation of the cover from a witness: an input the use supplies, outside
  the domain, each stated of the predicates themselves;
* `FitReason` and `FitDecision need c s`, the part of the fit that fails or is not decided, and
  the decision: `fits` with the proof, `unfit` with the proof of the contrary, or `unknown`;
* `decideFit cv s`, the decision at the site `s`, from the cover `cv`: the accuracy and the site
  are decided, the cover is taken as given. It fits exactly when the cover is `covered`, the
  accuracy implies the need's and the site is admitted (`decideFit_fits_iff`). An `unknown`
  cover with a decided accuracy and site gives `unknown .domain` (`decideFit_unknown`): an
  unknown never becomes a fit, nor a refutation. The order is the accuracy, then the site, then
  the cover, so an `unknown` cover with an accuracy that does not imply the need's gives
  `unfit .accuracy`, and one at a site that is not admitted gives `unfit .site`.

**The stricter readings taken here.** Each is a choice where a weaker form would type-check or
would read more into the forms than they state.

* **`RangeForm.represented` is a proof that the form's author supplies.** The forms speak of
  argument words, and the cover speaks of inputs of the model. Going from one to the other
  needs every input the use supplies to have a representation. A contract carries no
  `Realizes`, so the representation is not taken from it, and it is never assumed: a form
  without that proof cannot be built.
* **`coverCheck` gives `covered` or `unknown`, and never `notCovered`.** The domain form is
  sound only (inside the intervals is inside the domain), so a word outside its intervals may
  still be an input of the domain. A refutation is therefore never inferred from the intervals:
  it is a separate entry, `Cover.refute`, which takes an input of the need's predicate that is
  outside the contract's predicate. So an unknown is never turned into a refutation or a fit.
* **`RangeForm.complete` is an `Option (PLift …)`.** The converse of `sound` is a proposition,
  and an `Option` holds a type, so it is lifted. It is optional and is not read by `coverCheck`.
* **The comparison is position by position, with `Interval.sub`.** The forms have no parameter
  names (there is no lowering here), so `Domain.sub`, which matches constraints by name, is not
  used; its per-interval test is.
* **`FitReason` and `FitDecision` are stated here,** indexed by a contract and a site, with three
  cases, so that the offers built later use this decision and no other.
-/

namespace Evidentc.Realization

open Evident.Computation Evident.Verification

variable {α : Type} {m : α → Nat}

/-- **The range of a need on the argument words of a convention.** The intervals contain the
arguments of every input the use supplies (`sound`), and every such input has a representation
(`represented`). The converse of `sound`, when it is known, is `complete`. -/
structure RangeForm (need : Need Site α) (conv : Convention need.interface) where
  /-- One interval for each argument word, in the order of the arguments. -/
  intervals : List Assurance.Interval
  /-- The arguments of every input the use supplies are inside the intervals. -/
  sound : ∀ x, need.space (need.interface.readIn x) → Within intervals (conv.args x)
  /-- Every input the use supplies has a representation. -/
  represented : ∀ a, need.space a → ∃ x, need.interface.readIn x = a
  /-- When it is known: every word inside the intervals is the argument of an input the use
  supplies. -/
  complete :
    Option (PLift (∀ x, Within intervals (conv.args x) → need.space (need.interface.readIn x)))

variable {need : Need Site α} {conv : Convention need.interface}

/-- The bounds of a plan, from the range form. -/
def RangeForm.bounds (f : RangeForm need conv) : Bounds need conv where
  intervals := f.intervals
  inside := f.sound

/-- The bounds have the form's intervals. -/
private theorem RangeForm.bounds_intervals (f : RangeForm need conv) :
    f.bounds.intervals = f.intervals := rfl

/-- **The domain of a contract on the argument words of a convention.** Every word inside the
intervals is the representation of an input of the domain. -/
structure DomainForm {I : Interface α} (conv : Convention I) (c : Contract m I) where
  /-- One interval for each argument word, in the order of the arguments. -/
  intervals : List Assurance.Interval
  /-- Every word inside the intervals represents an input of the domain. -/
  sound : ∀ x, Within intervals (conv.args x) → c.domain (I.readIn x)

/-- What is known of the cover of the need's inputs by the contract's domain. -/
inductive Cover (need : Need Site α) (c : Contract m need.interface) : Type where
  /-- The domain covers every input the use supplies. -/
  | covered (h : ∀ a, need.space a → c.domain a)
  /-- The domain does not cover every input the use supplies. -/
  | notCovered (h : ¬ ∀ a, need.space a → c.domain a)
  /-- Neither is known. -/
  | unknown

/-- **A refutation of the cover from a witness**: an input the use supplies that is outside the
domain, each stated of the predicate itself. -/
def Cover.refute {c : Contract m need.interface} {a : α} (hm : need.space a)
    (hd : ¬ c.domain a) : Cover need c :=
  .notCovered fun h => hd (h a hm)

namespace Internal

/-- Each interval of `r` is inside the interval of `d` at its position, and there are as many. -/
def intervalsSub : List Assurance.Interval → List Assurance.Interval → Bool
  | [], [] => true
  | i :: is, j :: js => i.sub j && intervalsSub is js
  | _, _ => false

/-- Words inside the intervals `r` are inside the intervals `d` when `intervalsSub r d`. -/
private theorem within_of_intervalsSub :
    ∀ {r d : List Assurance.Interval} {ws : List (BitVec 32)},
      intervalsSub r d = true → Within r ws → Within d ws
  | [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, h, hw => by
    simp only [intervalsSub, Bool.and_eq_true] at h
    exact ⟨Assurance.Interval.sub_sound h.1 hw.1, within_of_intervalsSub h.2 hw.2⟩
  | [], [], _ :: _, _, hw => hw.elim
  | [], _ :: _, _, h, _ => by simp [intervalsSub] at h
  | _ :: _, [], _, h, _ => by simp [intervalsSub] at h
  | _ :: _, _ :: _, [], _, hw => hw.elim

/-- When each interval of the range is inside the domain's, the domain covers every input the
use supplies: the input has a representation (`represented`), its arguments are inside the
range's intervals (`sound`), so inside the domain's, so it is in the domain. -/
theorem RangeForm.covers {c : Contract m need.interface} (f : RangeForm need conv)
    (d : DomainForm conv c) (h : intervalsSub f.intervals d.intervals = true) :
    ∀ a, need.space a → c.domain a := fun a ha => by
  obtain ⟨x, rfl⟩ := f.represented a ha
  exact d.sound x (within_of_intervalsSub h (f.sound x ha))

end Internal

/-- **The cover found from the forms**: `covered` when each interval of the range is inside the
interval of the domain at its position, and `unknown` otherwise. -/
def coverCheck {c : Contract m need.interface} (f : RangeForm need conv) (d : DomainForm conv c) :
    Cover need c :=
  if h : Internal.intervalsSub f.intervals d.intervals = true then
    .covered (Internal.RangeForm.covers f d h)
  else .unknown

variable {c : Contract m need.interface}

/-- When each interval of the range is inside the domain's, the cover is `covered`. -/
theorem coverCheck_covered {f : RangeForm need conv} {d : DomainForm conv c}
    (h : Internal.intervalsSub f.intervals d.intervals = true) :
    ∃ hc, coverCheck f d = .covered hc := by
  unfold coverCheck
  split
  · next h' => exact ⟨Internal.RangeForm.covers f d h', rfl⟩
  · contradiction

/-- Otherwise the cover is `unknown`. -/
theorem coverCheck_unknown {f : RangeForm need conv} {d : DomainForm conv c}
    (h : Internal.intervalsSub f.intervals d.intervals = false) : coverCheck f d = .unknown := by
  unfold coverCheck
  split
  · next h' => rw [h] at h'; cases h'
  · rfl

/-- `coverCheck` never refutes the cover: a refutation needs a witness (`Cover.refute`). -/
theorem coverCheck_notCovered (f : RangeForm need conv) (d : DomainForm conv c)
    (h : ¬ ∀ a, need.space a → c.domain a) : coverCheck f d ≠ .notCovered h := by
  unfold coverCheck
  split <;> intro he <;> cases he

/-- The part of the fit that fails or is not decided. -/
inductive FitReason where
  | domain
  | accuracy
  | site
  deriving DecidableEq, Repr

/-- **The decision of the fit** of the contract `c` to the need at the site `s`: it fits, with the
proof; it does not fit, with the proof; or it is unknown, with the part that was not decided. -/
inductive FitDecision (need : Need Site α) (c : Contract m need.interface) (s : Site) : Type where
  | fits (h : Fit need c s)
  | unfit (why : FitReason) (h : ¬ Fit need c s)
  | unknown (why : FitReason)

/-- **The fit at the site `s`, from the cover `cv`.** The accuracy and the site are decided; the
cover is taken as given. -/
def decideFit (cv : Cover need c) (s : Site) : FitDecision need c s :=
  if ha : c.accuracy.implies need.accuracy = true then
    if hs : need.sites s = true then
      match cv with
      | .covered h => .fits ⟨h, ha, hs⟩
      | .notCovered h => .unfit .domain fun f => h f.covers
      | .unknown => .unknown .domain
    else .unfit .site fun f => hs f.site
  else .unfit .accuracy fun f => ha f.accuracy

/-- **The decision fits exactly when** the cover is `covered`, the accuracy implies the need's
and the site is admitted. A refutation or an unknown cover never fits. -/
theorem decideFit_fits_iff {cv : Cover need c} {s : Site} :
    (∃ h, decideFit cv s = .fits h) ↔
      (∃ hc, cv = .covered hc) ∧ c.accuracy.implies need.accuracy = true ∧
        need.sites s = true := by
  unfold decideFit
  split
  · next ha =>
    split
    · next hs =>
      cases cv with
      | covered h =>
        exact ⟨fun _ => ⟨⟨h, rfl⟩, ha, hs⟩, fun _ => ⟨⟨h, ha, hs⟩, rfl⟩⟩
      | notCovered h =>
        refine ⟨fun ⟨_, he⟩ => ?_, fun ⟨⟨_, he⟩, _⟩ => ?_⟩ <;> cases he
      | unknown =>
        refine ⟨fun ⟨_, he⟩ => ?_, fun ⟨⟨_, he⟩, _⟩ => ?_⟩ <;> cases he
    · next hs =>
      refine ⟨fun ⟨_, he⟩ => ?_, fun ⟨_, _, h⟩ => absurd h hs⟩
      cases he
  · next ha =>
    refine ⟨fun ⟨_, he⟩ => ?_, fun ⟨_, h, _⟩ => absurd h ha⟩
    cases he

/-- An unknown cover, with a decided accuracy and site, gives `unknown .domain`. -/
theorem decideFit_unknown {s : Site} (ha : c.accuracy.implies need.accuracy = true)
    (hs : need.sites s = true) : decideFit (.unknown : Cover need c) s = .unknown .domain := by
  unfold decideFit
  rw [dite_eq_left_of_eq_true (eq_true ha), dite_eq_left_of_eq_true (eq_true hs)]

end Evidentc.Realization
