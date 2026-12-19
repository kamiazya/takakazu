import Evidentc.Transform.Refusal
import Evidentc.Outcomes
import Evident.Verification.Assurance

/-!
# Base: the #766 layer (copied subset) and the binding statement (copied from F2, generalized in F3)

**Copied unchanged from the #766 prototype** (`Realizations/Substitution.lean`):
`Realization`, `Need`, `Realization.Sound`, `Compatible`. They reuse, unchanged,
`Evidentc.Outcomes` (`Decl`, `Requirement`, `firstCase`, `Decl.Covers`, `Outcome`),
`Evident.Verification.Assurance` (`Claim`, `Status`) and `Evidentc.Transform.Refusal.Kind` (P).

**From F2, generalized in F3.** F2's `RealizesR m r t` (Nat outputs, `within t`) becomes
`Realizes m r rel` with any output types and a relation `rel` from a fixed list of kinds
(`Rel.exact`, `Rel.within`). `Candidate m need` carries the relation term. Everything else is
F2's text with the namespace `F3`.
-/

namespace F3

open Evidentc.Outcomes
open Evident.Verification.Assurance (Claim Status)

abbrev RefusalKind := Evidentc.Transform.Refusal.Kind

variable {α β γ ε : Type}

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

/-- F3 (generalizes F2's `RealizesR`). The relation kinds a realization theorem may use. The
registry accepts only these heads, and records the relation term with the theorem. -/
def Rel.exact (_ : α) (m v : β) : Prop := v = m
/-- F2's relation, `within t` on `Nat` (kept as a kind; not used by F3's cases). -/
def Rel.within (t : Nat) (_ : α) (m v : Nat) : Prop := v ≤ m + t ∧ m ≤ v + t

/-- F3 (generalizes F2's `RealizesR m r t`). The realization `r` realizes the model `m` under the
relation `rel` on its declared space: every success value `v` at `x` satisfies `rel x (m x) v`.
The model is a term of the statement (mechanism E). F2's `RealizesR m r t` is
`Realizes m r (Rel.within t)`. -/
def Realizes (m : α → β) (r : Realization α γ ε) (rel : α → β → γ → Prop) : Prop :=
  ∀ x, r.decl.space x = true → ∀ v, r.impl x = .ok v → rel x (m x) v

/-- F3 (generalizes F2's `Candidate`): a realization of the model `m` that may stand where
`need` is required: the relation to `m` (with its kind), soundness for its declaration, and
compatibility with the need. Indexed by the model and the need. -/
structure Candidate (m : α → β) (need : Need α γ) where
  real : Realization α γ Unit
  rel : α → β → γ → Prop
  relOk : Realizes m real rel
  sound : real.Sound
  compat : Compatible need real

/-! ## F3: claims about finite-precision procedures (case C), three separate kinds

A finite-precision procedure is not a `Realization` of a model over `Rat` (its inputs and outputs
are `Float`), so it is bound by claims, not by `Realizes`. The three kinds are three heads; the
registry accepts only these and records the kind with its evidence level. -/

/-- The exact value of a finite `Float` (sign, mantissa, exponent of Lean core's logical model,
`Float.Model.unpack`); `none` for `NaN` and infinities. -/
def floatExact (f : Float) : Option Rat :=
  match f.toModel.unpack with
  | .zero _ => some 0
  | .finite s m e _ =>
    let q : Rat := (s.apply (m : Int) : Rat)
    some (if 0 ≤ e then q * ((2 : Rat) ^ e.toNat) else q / ((2 : Rat) ^ (-e).toNat))
  | _ => none

/-- Kind (i): two procedures over an exact carrier agree on every input (a proof). -/
abbrev ClaimExact (m p : α → β) : Prop := ∀ x, p x = m x

/-- The error check of kind (ii) at one input, as a Boolean. -/
def errAt (m : Rat → Rat) (p : Float → Float) (bound : Rat) (x : Float) : Bool :=
  match floatExact x, floatExact (p x) with
  | some qx, some qy => decide (qy - m qx ≤ bound) && decide (m qx - qy ≤ bound)
  | _, _ => false

/-- Kind (ii): on each input of the finite sample `xs`, the exact value of `p x` is within `bound`
of the model at the exact value of `x`. A claim about the sample only. -/
abbrev ClaimErrorOnSample (m : Rat → Rat) (p : Float → Float) (xs : List Float) (bound : Rat) : Prop :=
  xs.all (errAt m p bound) = true

/-- Kind (iii): on each recorded `(input bits, output bits)` pair, `p` gives the recorded bits. -/
abbrev ClaimBitsOnSample (p : Float → Float) (ref : List (UInt64 × UInt64)) : Prop :=
  ref.all (fun r => (p (Float.ofBits r.1)).toBits == r.2) = true

end F3
