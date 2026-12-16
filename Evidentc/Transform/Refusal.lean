import Evidentc.Transform.Pass

/-!
# Kinds of refusal, checked passes with a typed error, and non-vacuity

**Kinds of refusal.** A checked pass refuses a program at compile time. `Refusal.Kind` sorts the
reasons of such a refusal into four kinds:

* `capability`: the target does not realize an operation, or not with the relation required;
* `precondition`: the program is outside the domain of the pass (the IR's validity, the
  target's legality);
* `evidence`: the operation is realized, but the assurance or the assumptions that its relation
  rests on are below what is required or not granted;
* `internal`: the declarations of the pass themselves are inconsistent.

These are kinds of compile-time refusal only. What a program that was accepted does at run time
(a trap, observed as `none`; an access out of range, `Oob`; an abnormal value, `Abn`; a NaN) is
part of the observations of the target language, not a refusal.

**Checked passes with a typed error.** `CheckedE S T E` is `Checked S T` with the diagnostic of
a refusal in `E` instead of `String`. `CheckedE.toChecked render` renders the diagnostic and
changes nothing else: it accepts the same programs with the same outputs (`toChecked_run_ok`),
so `Accepts` and `Ensures` transfer both ways (`toChecked_accepts`, `toChecked_ensures`), and
rendering commutes with composition (`toChecked_comp`, an equality of checked passes).

**Non-vacuity.** `Checked.AcceptsSome f` says that `f` accepts at least one program; a
soundness statement about a pass that accepts nothing holds vacuously. `Accepts f P` with a
witness of `P` gives it (`Checked.Accepts.acceptsSome`, and the same for `CheckedE`).

This module depends on Lean core and evident.
-/

namespace Evidentc.Transform

/-- The kind of a compile-time refusal. Run-time outcomes (traps as `none`, `Oob`, `Abn`, NaN)
are observations of the target language, not refusals. -/
inductive Refusal.Kind where
  /-- The target does not realize an operation, or not with the required relation. -/
  | capability
  /-- The program is outside the domain of the pass. -/
  | precondition
  /-- The assurance or the assumptions of a relation are below what is required. -/
  | evidence
  /-- The pass's own declarations are inconsistent. -/
  | internal
  deriving DecidableEq, Repr

variable {I₁ O₁ I₂ O₂ I₃ O₃ : Type}

/-- A checked pass whose refusals carry a diagnostic of type `E`: the same shape as `Checked`,
whose diagnostics are strings. -/
structure CheckedE (S : Lang I₁ O₁) (T : Lang I₂ O₂) (E : Type) where
  run : S.Prog → Except E T.Prog
  inRel : I₂ → I₁ → Prop
  outRel : O₁ → O₂ → Prop
  sound : ∀ p q, run p = .ok q → ∀ y x, inRel y x → outRel (S.eval p x) (T.eval q y)

namespace Checked

variable {S : Lang I₁ O₁} {T : Lang I₂ O₂}

/-- It accepts at least one program. -/
def AcceptsSome (f : Checked S T) : Prop := ∃ p q, f.run p = .ok q

/-- A pass that accepts every program of `P` accepts some program, given one program of `P`. -/
theorem Accepts.acceptsSome {f : Checked S T} {P : S.Prog → Prop} (h : f.Accepts P) {w : S.Prog}
    (hw : P w) : f.AcceptsSome :=
  let ⟨q, hq⟩ := h w hw
  ⟨w, q, hq⟩

end Checked

namespace CheckedE

variable {S : Lang I₁ O₁} {T : Lang I₂ O₂} {U : Lang I₃ O₃} {E : Type}

/-- `Checked.bind_eq_ok` for any type of error. -/
private theorem bind_eq_ok {α β : Type} (e : Except E α) (k : α → Except E β) (r : β) :
    e.bind k = .ok r ↔ ∃ q, e = .ok q ∧ k q = .ok r := by
  cases e with
  | error m => exact ⟨fun h => (nomatch h), fun ⟨_, h, _⟩ => (nomatch h)⟩
  | ok q => exact ⟨fun h => ⟨q, rfl, h⟩, fun ⟨_, h, hk⟩ => by cases h; exact hk⟩

private theorem mapError_eq_ok {α E' : Type} (r : E → E') (e : Except E α) (q : α) :
    e.mapError r = .ok q ↔ e = .ok q := by
  cases e <;> simp [Except.mapError]

/-- `f`, then `g`, stopping at the first diagnostic, as `Checked.comp`. -/
def comp (f : CheckedE S T E) (g : CheckedE T U E) : CheckedE S U E where
  run p := (f.run p).bind g.run
  inRel z x := ∃ y, g.inRel z y ∧ f.inRel y x
  outRel a c := ∃ b, f.outRel a b ∧ g.outRel b c
  sound p r hr z x := by
    obtain ⟨q, hq, hr⟩ := (bind_eq_ok _ _ _).1 hr
    exact fun ⟨y, hzy, hyx⟩ => ⟨T.eval q y, f.sound p q hq y x hyx, g.sound q r hr z y hzy⟩

/-- On every program of `pre` that it accepts, the output meets `post`. -/
def Ensures (f : CheckedE S T E) (pre : S.Prog → Prop) (post : T.Prog → Prop) : Prop :=
  ∀ p q, pre p → f.run p = .ok q → post q

/-- It accepts every program of `pre`. -/
def Accepts (f : CheckedE S T E) (pre : S.Prog → Prop) : Prop :=
  ∀ p, pre p → ∃ q, f.run p = .ok q

/-- It accepts at least one program. -/
def AcceptsSome (f : CheckedE S T E) : Prop := ∃ p q, f.run p = .ok q

theorem Accepts.acceptsSome {f : CheckedE S T E} {P : S.Prog → Prop} (h : f.Accepts P)
    {w : S.Prog} (hw : P w) : f.AcceptsSome :=
  let ⟨q, hq⟩ := h w hw
  ⟨w, q, hq⟩

/-- The checked pass whose diagnostics are the rendered diagnostics of `f`. -/
def toChecked (f : CheckedE S T E) (render : E → String) : Checked S T where
  run p := (f.run p).mapError render
  inRel := f.inRel
  outRel := f.outRel
  sound p q hq := f.sound p q ((mapError_eq_ok render _ q).1 hq)

/-- Rendering accepts the same programs, with the same outputs. -/
theorem toChecked_run_ok (f : CheckedE S T E) (render : E → String) (p : S.Prog) (q : T.Prog) :
    (f.toChecked render).run p = .ok q ↔ f.run p = .ok q :=
  mapError_eq_ok render _ q

theorem toChecked_accepts (f : CheckedE S T E) (render : E → String) (P : S.Prog → Prop) :
    (f.toChecked render).Accepts P ↔ f.Accepts P := by
  simp only [Checked.Accepts, Accepts, toChecked_run_ok]

theorem toChecked_ensures (f : CheckedE S T E) (render : E → String) (P : S.Prog → Prop)
    (Q : T.Prog → Prop) : (f.toChecked render).Ensures P Q ↔ f.Ensures P Q := by
  simp only [Checked.Ensures, Ensures, toChecked_run_ok]

theorem toChecked_acceptsSome (f : CheckedE S T E) (render : E → String) :
    (f.toChecked render).AcceptsSome ↔ f.AcceptsSome := by
  simp only [Checked.AcceptsSome, AcceptsSome, toChecked_run_ok]

/-- Rendering commutes with composition: an equality of checked passes. -/
theorem toChecked_comp (f : CheckedE S T E) (g : CheckedE T U E) (render : E → String) :
    (f.comp g).toChecked render = (f.toChecked render).comp (g.toChecked render) := by
  simp only [toChecked, comp, Checked.comp, Checked.mk.injEq, and_true]
  funext p
  cases f.run p <;> rfl

end CheckedE

end Evidentc.Transform
