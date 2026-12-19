-- SPDX-License-Identifier: MIT OR Apache-2.0
import EvidenceBasis.Cases

/-!
# The pinned controls: inputs that must not elaborate, and the statements that must not change

Each control is a `#guard_msgs` with the full message. A control that elaborates, or that
fails with another message, fails the build. The `example`s that fail here add nothing to the
environment.
-/

namespace EvidenceBasis.Controls

open Evidentc Evidentc.Realization Evidentc.Realization.Examples Evident.Computation
  Evident.Verification EvidenceBasis.Cases

-- P1, kind and count: an exhaustive record whose count is not the size of its range.
/--
error: could not synthesize default value for field 'count_eq' of 'EvidenceBasis.Exhaustive' using tactics
---
error: Tactic `decide` proved that the proposition
  4 = 65535 + 1 - 0
is false
-/
#guard_msgs in
example : Exhaustive := { subject := ranDirect, lo := 0, hi := 65535, count := 4 }

-- P1, kind and count: a sampled record whose count is not its number of points.
/--
error: could not synthesize default value for field 'count_eq' of 'EvidenceBasis.Sampled' using tactics
---
error: Tactic `decide` proved that the proposition
  3 = [0, 1].length
is false
-/
#guard_msgs in
example : Sampled := { subject := ranDirect, lo := 0, hi := 65535, points := [0, 1], count := 3 }

-- P1, kind and count: a sampled record with as many points as its range has inputs.
/--
error: could not synthesize default value for field 'proper' of 'EvidenceBasis.Sampled' using tactics
---
error: Tactic `decide` proved that the proposition
  2 < 1 + 1 - 0
is false
-/
#guard_msgs in
example : Sampled := { subject := ranDirect, lo := 0, hi := 1, points := [0, 1], count := 2 }

-- NC1: a measurement record has no level to state.
/--
error: `status` is not a field of structure `Exhaustive`
-/
#guard_msgs in
example : Exhaustive := { e2Record with status := .proven }

-- NC1: a proof has no level to state either; the level is `Basis.status`.
/--
error: Invalid argument name `level` for function `Basis.proof`

Hint: Perhaps you meant one of the following parameter names:
  • `m`: l̵e̵v̵e̵l̵m̲
  • `f`: l̵e̵v̵e̵l̵f̲
  • `lo`: le̵v̵e̵l̵o̲
  • `hi`: l̵e̵v̵e̵l̵h̲i̲
  • `h`: l̵e̵v̵e̵l̵h̲
-/
#guard_msgs in
example : Basis scale directFn := Basis.proof (level := .proven) 0 65535 direct_spec

-- P5: a proof about the function of `split` is not evidence for `M`.
/--
error: Application type mismatch: The argument
  split_spec
has type
  Spec scale splitFn 0 65535
but is expected to have type
  Spec scale M.code 0 65535
in the application
  Basis.proof 0 65535 split_spec
-/
#guard_msgs in
example := cand M [.proof 0 65535 split_spec]

-- P6: the proof about the code of `M` is not evidence for the changed code of `M2`.
/--
error: Application type mismatch: The argument
  e4
has type
  Basis scale directFn
but is expected to have type
  Basis scale M2.code
in the application
  List.cons e4
-/
#guard_msgs in
example := cand M2 [e4]

-- NC3: a registry that puts two propositions under one name fails the theorem that
-- `Assumed.name_injective` states for the registry of this experiment.
inductive Rogue where
  | below
  | masked
  deriving DecidableEq

def Rogue.name : Rogue → String
  | .below => "inputs_below_65536"
  | .masked => "inputs_below_65536"

/--
error: Tactic `decide` proved that the proposition
  Rogue.below.name = Rogue.masked.name → Rogue.below = Rogue.masked
is false
---
error: Tactic `decide` proved that the proposition
  Rogue.masked.name = Rogue.below.name → Rogue.masked = Rogue.below
is false
-/
#guard_msgs in
example : ∀ a b : Rogue, a.name = b.name → a = b := by
  intro a b
  cases a <;> cases b <;> decide

-- P8: the statements of `Fit.meets`, `Fit.serves` and `Realizes`, as they are at `4b42ed1`.
/--
info: @Fit.meets : ∀ {κ α : Type} {m : α → Nat} {need : Need κ α} {r : Realization κ m need.interface},
  Fit need r →
    ∀ (x : need.interface.ρ),
      need.space (need.interface.readIn x) →
        need.accuracy.Holds (m (need.interface.readIn x)) (need.interface.readOut (r.impl x))
-/
#guard_msgs in
#check @Fit.meets

/--
info: @Fit.serves : ∀ {κ α : Type} {m : α → Nat} {need : Need κ α} {r : Realization κ m need.interface},
  Fit need r →
    ∀ (a : α),
      need.space a → ∃ x, need.interface.readIn x = a ∧ need.accuracy.Holds (m a) (need.interface.readOut (r.impl x))
-/
#guard_msgs in
#check @Fit.serves

/--
info: @Realizes : {α ρ σ : Type} → (α → Nat) → (ρ → α) → (σ → Nat) → (α → Prop) → Accuracy → (ρ → σ) → Prop
-/
#guard_msgs in
#check @Realizes

/--
info: def Evident.Computation.Realizes : {α ρ σ : Type} →
  (α → Nat) → (ρ → α) → (σ → Nat) → (α → Prop) → Accuracy → (ρ → σ) → Prop :=
fun {α ρ σ} m readIn readOut domain g impl =>
  (∀ (a : α), domain a → ∃ x, readIn x = a) ∧ ∀ (x : ρ), domain (readIn x) → g.Holds (m (readIn x)) (readOut (impl x))
-/
#guard_msgs in
#print Realizes

end EvidenceBasis.Controls
