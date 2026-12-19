import Evidentc.Transform.Refusal
import Evidentc.Outcomes
import Evident.Verification.Assurance

/-!
# Base: the #766 layer (copied subset) and the binding statement shared by E, T, R and S

**Copied unchanged from the #766 prototype** (`Realizations/Substitution.lean`):
`Realization`, `Need`, `Realization.Sound`, `Compatible`. They reuse, unchanged,
`Evidentc.Outcomes` (`Decl`, `Requirement`, `firstCase`, `Decl.Covers`, `Outcome`),
`Evident.Verification.Assurance` (`Claim`, `Status`) and `Evidentc.Transform.Refusal.Kind` (P).

**New (F2).** `RealizesR m r t`: the relation of a realization `r` to a model `m`, within `t`.
Its statement mentions the model as a term, so a theorem of this type names its model in its
type (mechanism E). `Candidate m need` bundles one realization with its relation to `m` and its
compatibility with `need`; its type is indexed by the model and the need.
-/

namespace F2

open Evidentc.Outcomes
open Evident.Verification.Assurance (Claim Status)

abbrev RefusalKind := Evidentc.Transform.Refusal.Kind

variable {α β ε : Type}

/-- (#766) One realization of a declaration. -/
structure Realization (α β ε : Type) where
  name : String
  claim : Claim
  decl : Decl α β ε
  impl : α → Outcome β ε

/-- (#766) What the consumer of a declaration requires. -/
structure Need (α β : Type) where
  name : String
  req : Requirement α
  accept : α → β → Bool
  status : Status

/-- (#766) The implementation meets its declaration on the declared space. -/
def Realization.Sound (b : Realization α β ε) : Prop :=
  (∀ x, b.decl.space x = true → ∀ n e, b.impl x = .err n e → b.decl.expected x = some (n, e)) ∧
  (∀ x, b.decl.space x = true → ∀ v, b.impl x = .ok v →
    b.decl.expected x = none ∧ b.decl.success x v = true)

/-- (#766) `b` may stand where `need` is required. -/
structure Compatible (need : Need α β) (b : Realization α β ε) : Prop where
  covers : b.decl.Covers need.req
  failures : ∀ x, need.req.space x = true → ∀ c, firstCase b.decl.failures x = some c →
    (c.name, c.kind) ∈ need.req.failures
  accuracy : ∀ x, need.req.space x = true → firstCase b.decl.failures x = none →
    ∀ v, b.decl.success x v = true → need.accept x v = true
  status : need.status ≤ b.claim.status

/-- NEW. The realization `r` realizes the model `m` within `t` on its declared space: every
success value is within `t` of the model's value. The model is a term of the statement. -/
def RealizesR (m : α → Nat) (r : Realization α Nat ε) (t : Nat) : Prop :=
  ∀ x, r.decl.space x = true → ∀ v, r.impl x = .ok v → v ≤ m x + t ∧ m x ≤ v + t

/-- NEW. A realization of the model `m` that may stand where `need` is required: the relation
to `m`, soundness for its declaration, and compatibility with the need (#766 `Subst` without
the strings `src` and `relation`, indexed by the model and the need instead). -/
structure Candidate (m : α → Nat) (need : Need α Nat) where
  real : Realization α Nat Unit
  tol : Nat
  rel : RealizesR m real tol
  sound : real.Sound
  compat : Compatible need real

end F2
