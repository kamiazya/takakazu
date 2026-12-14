import Evident
import Conversions.Kinds

/-!
# Values that carry evidence

A refined value is a value together with a proof that a property holds of it: Lean core's
`Subtype`, `{ x : α // P x }` (`Refined P`). The property is a proposition, so the proof has no
run-time content: a refined value is represented by the value alone (`Subtype.val`), and every
rule below states what happens to that representation.

* Introduction. `Refined.check P x` is the run-time check: it tests `P x` once and returns the
  value with its evidence, or `none`. It is sound (`check_sound`: the value returned is the value
  checked, and its property holds by its type), complete (`check_complete`: it succeeds wherever
  the property holds) and so fails exactly where the property fails (`check_eq_none_iff`); on the
  representation it is the checked form of the identity in the sense of
  `Conversions.IsChecked` (`check_isChecked`). A literal is introduced with a proof by
  evaluation (`⟨5, by decide⟩`), with no run-time check at all.
* Elimination. A value that already carries the evidence passes the check
  (`check_val`), so a check of it can be removed.
* Conversion. Evidence of `P` is evidence of every weaker `Q` (`weaken`), with the same
  representation (`weaken_val`).
* Propagation. A function `f` with `∀ x, P x → Q (f x)` maps refined values to refined values
  (`map`), and the representation of the result is `f` of the representation (`map_val`): the
  run-time code is `f` alone. Maps compose (`map_map`).

## Contracts of evident-std

`Evident.Verification.Contract.Sound c f` says that `f` maps every 32-bit state satisfying `c.requires` to
one satisfying `c.ensures`. That is exactly the premise of `map`: a contract is sound for `f` if
and only if `f` lifts to a function between the refined types of its two predicates
(`sound_iff_lift`). Sound contracts therefore compose like maps: if `c` is sound for `f`, `d` is
sound for `g` and what `c` ensures implies what `d` requires, the contract from `c.requires` to
`d.ensures` is sound for `g ∘ f` (`sound_comp`), with no new proof about the composite.

Searched before defining: Lean core has `Subtype`, `Subtype.val`, `Subtype.property` and
`Subtype.map`-like functions only for lists (`List.attach`, `List.pmap`); there is no
`Subtype.map` or `Subtype.impEmbedding` in core (they are mathlib's), so `weaken` and `map` are
defined here with mathlib's meanings (`Subtype.map f h`, `Subtype.imp`-style coercion).
evident-std has `Contract.Sound` and no composition lemma.
-/

namespace RefinedValues

/-- A value of `α` with evidence that `P` holds of it. -/
abbrev Refined {α : Type} (P : α → Prop) : Type := { x : α // P x }

namespace Refined

variable {α β γ : Type} {P Q : α → Prop} {R : β → Prop} {S : γ → Prop}

/-- The run-time check of `P`: the value with its evidence, or `none`. -/
def check (P : α → Prop) [DecidablePred P] (x : α) : Option (Refined P) :=
  if h : P x then some ⟨x, h⟩ else none

/-- **Soundness of the check**: what it returns is the value checked (and `P` holds of it, by
the type of the result). -/
theorem check_sound [DecidablePred P] {x : α} {r : Refined P} (h : check P x = some r) :
    r.val = x := by
  unfold check at h
  split at h
  · cases h; rfl
  · cases h

/-- **Completeness of the check**: it succeeds wherever `P` holds. -/
theorem check_complete [DecidablePred P] {x : α} (h : P x) : check P x = some ⟨x, h⟩ :=
  dif_pos h

/-- The check fails exactly where `P` fails. -/
theorem check_eq_none_iff [DecidablePred P] (x : α) : check P x = none ↔ ¬ P x := by
  unfold check
  split
  · next h => exact ⟨fun hn => absurd hn (Option.some_ne_none _), fun hn => absurd h hn⟩
  · next h => exact ⟨fun _ => h, fun _ => rfl⟩

/-- On the representation, the check is the checked form of the identity on `P`. -/
theorem check_isChecked [DecidablePred P] :
    Conversions.IsChecked P id (fun x => (check P x).map Subtype.val) := by
  intro x
  refine ⟨fun h => ?_, fun h => ?_⟩
  · show (check P x).map Subtype.val = some x
    rw [check_complete h]; rfl
  · show (check P x).map Subtype.val = none
    rw [(check_eq_none_iff x).2 h]; rfl

/-- **A value that carries the evidence passes the check**, and gets itself back: checking it
again decides nothing. -/
theorem check_val [DecidablePred P] (r : Refined P) : check P r.val = some r :=
  check_complete r.property

/-- Evidence of `P` is evidence of a weaker `Q`. -/
def weaken (h : ∀ x, P x → Q x) (r : Refined P) : Refined Q := ⟨r.val, h r.val r.property⟩

/-- Weakening does not change the representation. -/
theorem weaken_val (h : ∀ x, P x → Q x) (r : Refined P) : (weaken h r).val = r.val := rfl

/-- A function that maps `P` to `R` maps refined values to refined values. -/
def map (f : α → β) (h : ∀ x, P x → R (f x)) (r : Refined P) : Refined R :=
  ⟨f r.val, h r.val r.property⟩

/-- The representation of the result is `f` of the representation: the evidence costs nothing at
run time. -/
theorem map_val (f : α → β) (h : ∀ x, P x → R (f x)) (r : Refined P) :
    (map f h r).val = f r.val := rfl

/-- Maps compose, and the evidence of the composite is the composite of the evidence. -/
theorem map_map (f : α → β) (hf : ∀ x, P x → R (f x)) (g : β → γ) (hg : ∀ y, R y → S (g y))
    (r : Refined P) :
    map g hg (map f hf r) = map (g ∘ f) (fun x hx => hg (f x) (hf x hx)) r := rfl

/-! ## Contracts of evident-std -/

open Evident.Verification

/-- **A contract is sound for `f` exactly when `f` lifts to the refined types** of its two
predicates, with `f` as the representation of the lifted function. -/
theorem sound_iff_lift (c : Contract) (f : BitVec 32 → BitVec 32) :
    c.Sound f ↔ ∃ g : Refined c.requires.holds → Refined c.ensures.holds,
      ∀ r, (g r).val = f r.val := by
  constructor
  · intro h
    exact ⟨map f h, fun _ => rfl⟩
  · rintro ⟨g, hg⟩ x hx
    have := (g ⟨x, hx⟩).property
    rw [hg ⟨x, hx⟩] at this
    exact this

/-- **Sound contracts compose**: if what `c` ensures implies what `d` requires, the contract from
`c.requires` to `d.ensures` is sound for the composite. -/
theorem sound_comp {c d : Contract} {f g : BitVec 32 → BitVec 32} (hf : c.Sound f)
    (hg : d.Sound g) (h : ∀ x, c.ensures.holds x → d.requires.holds x) :
    Contract.Sound ⟨c.requires, d.ensures⟩ (g ∘ f) :=
  fun x hx => hg (f x) (h (f x) (hf x hx))

end Refined

end RefinedValues
