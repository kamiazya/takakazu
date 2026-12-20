/-!
# A contract for semantics-preserving passes, and its composition

A language (`Lang I O`) is a type of programs with an evaluation from inputs `I` to
observations `O`. A pass (`Pass S T`) maps the programs of `S` to programs of `T` and states:

- its **precondition** `pre` (where the pass applies) and the **postcondition** `post` it
  establishes on its output (an invariant that a later pass may need);
- how the observations of the source and the target are related: a relation `inRel` from
  target inputs to source inputs, and a relation `outRel` from source observations to target
  observations;
- the proof `sound` that, under the precondition, related inputs give related observations,
  and the proof `establishes` of the postcondition.

The relation is on whole-program observations (a refinement of input-output behaviour), not a
step-by-step simulation: it says nothing about intermediate states, effects or cost.

Passes compose (`Pass.comp`) when the postcondition of the first implies the precondition of
the second; that implication (`bridge`) is the only proof obligation of the composition, and
the composite's soundness is proven once, in `Pass.comp`, for every pair of passes. Relations
compose as relations, as the realizations of `experiments/realization-relations` do
(`Realization.comp`, `Preserves₂.comp`); that experiment is not imported here, since it requires
other experiments.

A checked pass (`Checked S T`) returns a program or a diagnostic. Its soundness is about what
it accepts and composes with no bridge (`Checked.comp`); what it establishes (`Checked.Ensures`)
and that it accepts every program of a precondition (`Checked.Accepts`) compose under the
bridge (`Checked.Ensures.comp`, `Checked.Accepts.comp`). A pass with a decidable precondition
gives a checked pass that tests the precondition (`Pass.toChecked`).

Exactness (`Pass.Exact`, `Checked.Exact`: every input related to itself, related observations
equal) is kept by composition (`Pass.Exact.comp`, `Checked.Exact.comp`).

Searched for an existing notion in Lean core (`Init`, `Std`) and in the shared library
(`Evidentc/`): `Pass`, `Simulation`, `Refines`, `Transform`; none was found. The relational
composition is the one of mathlib's `Relation.Comp` (`Mathlib/Logic/Relation.lean`), written
out here because evidentc does not depend on mathlib.
-/

namespace Evidentc.Transform

/-- A language: programs and their evaluation from inputs `I` to observations `O`. -/
structure Lang (I O : Type) where
  Prog : Type
  eval : Prog → I → O

variable {I₁ O₁ I₂ O₂ I₃ O₃ I O : Type}

/-- A pass from `S` to `T`, with its precondition, the postcondition it establishes, the
relations between inputs and between observations, and the proofs. -/
structure Pass (S : Lang I₁ O₁) (T : Lang I₂ O₂) where
  run : S.Prog → T.Prog
  pre : S.Prog → Prop
  post : T.Prog → Prop
  inRel : I₂ → I₁ → Prop
  outRel : O₁ → O₂ → Prop
  sound : ∀ p, pre p → ∀ y x, inRel y x → outRel (S.eval p x) (T.eval (run p) y)
  establishes : ∀ p, pre p → post (run p)

namespace Pass

variable {S : Lang I₁ O₁} {T : Lang I₂ O₂} {U : Lang I₃ O₃}

/-- `f`, then `g`. The bridge says that what `f` establishes is what `g` requires. The
relations of the composite are the relational compositions of the relations of `f` and `g`. -/
def comp (f : Pass S T) (g : Pass T U) (bridge : ∀ q, f.post q → g.pre q) : Pass S U where
  run p := g.run (f.run p)
  pre := f.pre
  post := g.post
  inRel z x := ∃ y, g.inRel z y ∧ f.inRel y x
  outRel a c := ∃ b, f.outRel a b ∧ g.outRel b c
  sound p hp z x := fun ⟨y, hzy, hyx⟩ =>
    ⟨T.eval (f.run p) y, f.sound p hp y x hyx,
      g.sound (f.run p) (bridge _ (f.establishes p hp)) z y hzy⟩
  establishes p hp := g.establishes _ (bridge _ (f.establishes p hp))

@[simp] theorem comp_run (f : Pass S T) (g : Pass T U) (h : ∀ q, f.post q → g.pre q)
    (p : S.Prog) : (f.comp g h).run p = g.run (f.run p) := rfl

/-- An exact pass between languages with the same inputs and observations: equal inputs give
equal observations. -/
def exact {S T : Lang I O} (run : S.Prog → T.Prog) (pre : S.Prog → Prop) (post : T.Prog → Prop)
    (sound : ∀ p, pre p → ∀ x, T.eval (run p) x = S.eval p x)
    (establishes : ∀ p, pre p → post (run p)) : Pass S T where
  run := run
  pre := pre
  post := post
  inRel y x := y = x
  outRel a b := a = b
  sound p hp y x hyx := by subst hyx; exact (sound p hp y).symm
  establishes := establishes

/-- A pass is exact when every input is related to itself and related observations are
equal. -/
def Exact {S T : Lang I O} (P : Pass S T) : Prop :=
  (∀ x, P.inRel x x) ∧ ∀ a b, P.outRel a b → a = b

theorem exact_exact {S T : Lang I O} (run : S.Prog → T.Prog) (pre : S.Prog → Prop)
    (post : T.Prog → Prop) (sound : ∀ p, pre p → ∀ x, T.eval (run p) x = S.eval p x)
    (establishes : ∀ p, pre p → post (run p)) :
    (exact run pre post sound establishes).Exact :=
  ⟨fun _ => rfl, fun _ _ h => h⟩

/-- An exact pass keeps the value of every program of its precondition, on every input. -/
theorem Exact.eval_eq {S T : Lang I O} {P : Pass S T} (h : P.Exact) {p : S.Prog} (hp : P.pre p)
    (x : I) : T.eval (P.run p) x = S.eval p x :=
  (h.2 _ _ (P.sound p hp x x (h.1 x))).symm

/-- Exactness is kept by composition. -/
theorem Exact.comp {S T U : Lang I O} {f : Pass S T} {g : Pass T U} (hf : f.Exact) (hg : g.Exact)
    (h : ∀ q, f.post q → g.pre q) : (f.comp g h).Exact :=
  ⟨fun x => ⟨x, hg.1 x, hf.1 x⟩, fun _ _ ⟨_, hab, hbc⟩ => (hf.2 _ _ hab).trans (hg.2 _ _ hbc)⟩

end Pass

/-! ## Checked passes -/

/-- A checked pass: it returns a program or a diagnostic, and whatever it accepts is related to
its input. -/
structure Checked (S : Lang I₁ O₁) (T : Lang I₂ O₂) where
  run : S.Prog → Except String T.Prog
  inRel : I₂ → I₁ → Prop
  outRel : O₁ → O₂ → Prop
  sound : ∀ p q, run p = .ok q → ∀ y x, inRel y x → outRel (S.eval p x) (T.eval q y)

namespace Checked

variable {S : Lang I₁ O₁} {T : Lang I₂ O₂} {U : Lang I₃ O₃}

theorem bind_eq_ok {α β : Type} (e : Except String α) (k : α → Except String β) (r : β) :
    e.bind k = .ok r ↔ ∃ q, e = .ok q ∧ k q = .ok r := by
  cases e with
  | error m => exact ⟨fun h => (nomatch h), fun ⟨_, h, _⟩ => (nomatch h)⟩
  | ok q => exact ⟨fun h => ⟨q, rfl, h⟩, fun ⟨_, h, hk⟩ => by cases h; exact hk⟩

/-- `f`, then `g`, stopping at the first diagnostic. No bridge is needed for soundness. -/
def comp (f : Checked S T) (g : Checked T U) : Checked S U where
  run p := (f.run p).bind g.run
  inRel z x := ∃ y, g.inRel z y ∧ f.inRel y x
  outRel a c := ∃ b, f.outRel a b ∧ g.outRel b c
  sound p r hr z x := by
    obtain ⟨q, hq, hr⟩ := (bind_eq_ok _ _ _).1 hr
    exact fun ⟨y, hzy, hyx⟩ => ⟨T.eval q y, f.sound p q hq y x hyx, g.sound q r hr z y hzy⟩

/-- On every program of `pre` that it accepts, the output meets `post`. -/
def Ensures (f : Checked S T) (pre : S.Prog → Prop) (post : T.Prog → Prop) : Prop :=
  ∀ p q, pre p → f.run p = .ok q → post q

/-- It accepts every program of `pre`. -/
def Accepts (f : Checked S T) (pre : S.Prog → Prop) : Prop :=
  ∀ p, pre p → ∃ q, f.run p = .ok q

/-- What is established composes when the postcondition of `f` implies the precondition of
`g`. -/
theorem Ensures.comp {f : Checked S T} {g : Checked T U} {P : S.Prog → Prop}
    {Q Q' : T.Prog → Prop} {R : U.Prog → Prop} (hf : f.Ensures P Q) (hg : g.Ensures Q' R)
    (bridge : ∀ q, Q q → Q' q) : (f.comp g).Ensures P R := by
  intro p r hp hr
  obtain ⟨q, hq, hr⟩ := (bind_eq_ok _ _ _).1 hr
  exact hg q r (bridge q (hf p q hp hq)) hr

/-- Acceptance composes under the same bridge: `f` accepts `P` and establishes `Q` there, and
`g` accepts what meets `Q`. -/
theorem Accepts.comp {f : Checked S T} {g : Checked T U} {P : S.Prog → Prop}
    {Q Q' : T.Prog → Prop} (hf : f.Accepts P) (he : f.Ensures P Q) (hg : g.Accepts Q')
    (bridge : ∀ q, Q q → Q' q) : (f.comp g).Accepts P := by
  intro p hp
  obtain ⟨q, hq⟩ := hf p hp
  obtain ⟨r, hr⟩ := hg q (bridge q (he p q hp hq))
  exact ⟨r, (bind_eq_ok _ _ _).2 ⟨q, hq, hr⟩⟩

def Exact {S T : Lang I O} (P : Checked S T) : Prop :=
  (∀ x, P.inRel x x) ∧ ∀ a b, P.outRel a b → a = b

/-- What an exact checked pass accepts has the value of its input, on every input. -/
theorem Exact.eval_eq {S T : Lang I O} {P : Checked S T} (h : P.Exact) {p : S.Prog}
    {q : T.Prog} (hq : P.run p = .ok q) (x : I) : T.eval q x = S.eval p x :=
  (h.2 _ _ (P.sound p q hq x x (h.1 x))).symm

theorem Exact.comp {S T U : Lang I O} {f : Checked S T} {g : Checked T U} (hf : f.Exact)
    (hg : g.Exact) : (f.comp g).Exact :=
  ⟨fun x => ⟨x, hg.1 x, hf.1 x⟩, fun _ _ ⟨_, hab, hbc⟩ => (hf.2 _ _ hab).trans (hg.2 _ _ hbc)⟩

/-- A total exact transformation that keeps the value of every program, as a checked pass
that accepts everything. -/
def ofTotal {S T : Lang I O} (run : S.Prog → T.Prog)
    (sound : ∀ p x, T.eval (run p) x = S.eval p x) : Checked S T where
  run p := .ok (run p)
  inRel y x := y = x
  outRel a b := a = b
  sound p q hq y x hyx := by cases hq; subst hyx; exact (sound p y).symm

theorem ofTotal_exact {S T : Lang I O} (run : S.Prog → T.Prog)
    (sound : ∀ p x, T.eval (run p) x = S.eval p x) : (ofTotal run sound).Exact :=
  ⟨fun _ => rfl, fun _ _ h => h⟩

theorem ofTotal_accepts {S T : Lang I O} (run : S.Prog → T.Prog)
    (sound : ∀ p x, T.eval (run p) x = S.eval p x) (P : S.Prog → Prop) :
    (ofTotal run sound).Accepts P :=
  fun p _ => ⟨run p, rfl⟩

/-- `f` when `c` holds, and otherwise the pass that refuses every program with `msg`: a check
of a parameter of the pass rather than of the program (the name of the function that the
checked lowerings print, `Evidentc.Target.checkName`). -/
def guard (c : Bool) (msg : String) (f : Checked S T) : Checked S T where
  run p := if c then f.run p else .error msg
  inRel := f.inRel
  outRel := f.outRel
  sound p q hq := by
    cases c with
    | false => exact nomatch hq
    | true => exact f.sound p q hq

theorem Exact.guard {S T : Lang I O} {f : Checked S T} (h : f.Exact) (c : Bool) (msg : String) :
    (f.guard c msg).Exact := h

theorem Ensures.guard {f : Checked S T} {P : S.Prog → Prop} {Q : T.Prog → Prop}
    (h : f.Ensures P Q) (c : Bool) (msg : String) : (f.guard c msg).Ensures P Q := by
  intro p q hp hq
  cases c with
  | false => exact nomatch hq
  | true => exact h p q hp hq

theorem Accepts.guard {f : Checked S T} {P : S.Prog → Prop} (h : f.Accepts P) {c : Bool}
    (hc : c = true) (msg : String) : (f.guard c msg).Accepts P := by
  subst hc
  exact h

end Checked

namespace Pass

variable {S : Lang I₁ O₁} {T : Lang I₂ O₂}

/-- The checked pass that tests the precondition and refuses, with `msg`, a program that does
not meet it. -/
def toChecked (P : Pass S T) [DecidablePred P.pre] (msg : String) : Checked S T where
  run p := if P.pre p then .ok (P.run p) else .error msg
  inRel := P.inRel
  outRel := P.outRel
  sound p q hq := by
    by_cases hp : P.pre p
    · simp only [hp, if_true, Except.ok.injEq] at hq
      subst hq
      exact P.sound p hp
    · simp only [hp, if_false] at hq
      exact nomatch hq

theorem toChecked_run_of_not (P : Pass S T) [DecidablePred P.pre] (msg : String) {p : S.Prog}
    (hp : ¬ P.pre p) : (P.toChecked msg).run p = .error msg := by
  simp only [toChecked, hp, if_false]

theorem toChecked_accepts (P : Pass S T) [DecidablePred P.pre] (msg : String) :
    (P.toChecked msg).Accepts P.pre := by
  intro p hp
  exact ⟨P.run p, by simp only [toChecked, hp, if_true]⟩

theorem toChecked_ensures (P : Pass S T) [DecidablePred P.pre] (msg : String) :
    (P.toChecked msg).Ensures P.pre P.post := by
  intro p q hp hq
  simp only [toChecked, hp, if_true, Except.ok.injEq] at hq
  subst hq
  exact P.establishes p hp

theorem Exact.toChecked {S T : Lang I O} {P : Pass S T} [DecidablePred P.pre] (h : P.Exact)
    (msg : String) : (P.toChecked msg).Exact := h

end Pass

end Evidentc.Transform
