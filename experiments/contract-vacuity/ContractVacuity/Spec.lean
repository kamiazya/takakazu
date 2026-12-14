import Evident.Verification.Assurance

/-!
# Specifications, vacuity and non-vacuity certificates

A specification of a function `f : α → β` is a precondition on the input and a
postcondition on the input and the output. It is sound for `f` (`Spec.Sound`) when every
input that satisfies the precondition gives an output that satisfies the postcondition.

A proof of soundness can be *vacuous*: true of every function, so that it says nothing
about `f` (`Spec.Vacuous`). This happens exactly when, at every input that satisfies the
precondition, every output satisfies the postcondition (`Spec.vacuous_iff`); in
particular when no input satisfies the precondition (`Spec.vacuous_of_unsat`, antecedent
failure) and when the postcondition holds of every output (`Spec.vacuous_of_valid`, a
trivial postcondition such as `True`, `Q ∨ ¬ Q`, or one implied by the precondition).

A *witness* (`Spec.Witness`) is an input that satisfies the precondition and an output
that violates the postcondition there. One witness shows at once that the precondition is
satisfiable and that the postcondition is not implied by it, and it exists exactly when
the specification is not vacuous (`Spec.not_vacuous_iff`). For a fixed `f`, the soundness
of `f` is vacuous in the sense of Beer et al. (Efficient Detection of Vacuity in Temporal
Model Checking: it stays true when the postcondition is replaced by `False`) exactly when
no input satisfies the precondition (`Spec.sound_post_false_iff`).

Non-vacuity does not mean that the specification says what was intended. Two parts of
that question are separated here:

* *intended-domain coverage* (`Spec.Covers`): the precondition accepts every input of a
  stated intended domain. It is a proposition and can be proven (`Coverage.proven`), or
  checked on finitely many inputs (`Coverage.sampled`, the status `tested`), which is no
  guarantee (see the controls);
* *adequacy*: that the intended domain and the postcondition are the ones the user meant.
  It is not a proposition about the specification, so no proof can establish it; at most a
  person reviews it (`Review`, the status `assumed`, never `proven`:
  `Review.status_ne_proven`).

On a finite domain (`Enum`) vacuity is decided by enumeration (`Spec.decideVacuous`,
`Spec.decideVacuous_iff`), so the kernel can prove either answer. On a large domain such
as `BitVec 32` the enumeration is not feasible: non-vacuity is shown by a witness, and
vacuity by a proof.

Lean core and evident-std only.
-/

open Evident.Verification.Assurance (Status)

namespace ContractVacuity

/-- A specification of a function from `α` to `β`: a precondition on the input and a
postcondition on the input and the output. -/
structure Spec (α β : Type) where
  pre : α → Prop
  post : α → β → Prop

namespace Spec

variable {α β : Type} (s : Spec α β)

/-- `s` is sound for `f`: every input that satisfies the precondition gives an output that
satisfies the postcondition. -/
def Sound (f : α → β) : Prop :=
  ∀ x, s.pre x → s.post x (f x)

/-- `s` is vacuous: it is sound for every function, so a proof of soundness says nothing
about the function. -/
def Vacuous : Prop :=
  ∀ f : α → β, s.Sound f

/-- The precondition is satisfiable. -/
def Satisfiable : Prop :=
  ∃ x, s.pre x

/-- A non-vacuity witness: an input that satisfies the precondition and an output that
violates the postcondition at that input. -/
structure Witness where
  input : α
  output : β
  pre_holds : s.pre input
  post_fails : ¬ s.post input output

/-- `s` is vacuous exactly when the postcondition holds of every output at every input that
satisfies the precondition. -/
theorem vacuous_iff : s.Vacuous ↔ ∀ x, s.pre x → ∀ y, s.post x y := by
  constructor
  · intro h x hx y
    exact h (fun _ => y) x hx
  · intro h f x hx
    exact h x hx (f x)

/-- Antecedent failure: a specification whose precondition no input satisfies is vacuous. -/
theorem vacuous_of_unsat (h : ∀ x, ¬ s.pre x) : s.Vacuous :=
  (vacuous_iff s).2 fun x hx => absurd hx (h x)

/-- A trivial postcondition: a specification whose postcondition holds of every input and
output is vacuous. -/
theorem vacuous_of_valid (h : ∀ x y, s.post x y) : s.Vacuous :=
  (vacuous_iff s).2 fun x _ y => h x y

/-- A witness shows that the specification is not vacuous: the constant function with the
witness's output is not sound for it. -/
theorem not_vacuous_of_witness (w : s.Witness) : ¬ s.Vacuous := fun h =>
  w.post_fails (h (fun _ => w.output) w.input w.pre_holds)

/-- A witness shows that the precondition is satisfiable. -/
theorem satisfiable_of_witness (w : s.Witness) : s.Satisfiable :=
  ⟨w.input, w.pre_holds⟩

/-- A specification is not vacuous exactly when it has a witness. -/
theorem not_vacuous_iff : ¬ s.Vacuous ↔ Nonempty s.Witness := by
  constructor
  · intro h
    rw [vacuous_iff] at h
    apply Classical.byContradiction
    intro hw
    apply h
    intro x hx y
    apply Classical.byContradiction
    intro hq
    exact hw ⟨⟨x, y, hx, hq⟩⟩
  · intro ⟨w⟩
    exact not_vacuous_of_witness s w

/-- A vacuous specification has no witness. -/
theorem no_witness_of_vacuous (h : s.Vacuous) (w : s.Witness) : False :=
  not_vacuous_of_witness s w h

/-- The specification with the same precondition and the postcondition `False`. -/
def postFalse : Spec α β := ⟨s.pre, fun _ _ => False⟩

/-- Vacuity in the sense of Beer et al. for a fixed function: the soundness of `f` stays
true when the postcondition is replaced by `False` exactly when no input satisfies the
precondition. -/
theorem sound_post_false_iff (f : α → β) : s.postFalse.Sound f ↔ ∀ x, ¬ s.pre x := by
  simp [Sound, postFalse]

/-- The precondition accepts every input of the intended domain `D`. -/
def Covers (D : α → Prop) : Prop :=
  ∀ x, D x → s.pre x

end Spec

/-! ## Evidence for coverage and adequacy -/

/-- Evidence that the precondition of `s` covers the intended domain `D`:

* `proven`: a proof of `s.Covers D` (a `decide` on a finite domain is such a proof);
* `sampled`: the inputs `xs`, at least one, each in `D` and accepted by the
  precondition. This is a test: it says nothing about the other inputs of `D`, and the
  size of the sample is not judged (one input is enough for the status `tested`);
* `none`: no evidence. -/
inductive Coverage {α β : Type} (s : Spec α β) (D : α → Prop) where
  | proven (h : s.Covers D)
  | sampled (xs : List α) (ne : xs ≠ []) (h : ∀ x ∈ xs, D x ∧ s.pre x)
  | none

/-- The status of coverage evidence: a proof is `proven`, a sample `tested`, none
`unknown`. -/
def Coverage.status {α β : Type} {s : Spec α β} {D : α → Prop} : Coverage s D → Status
  | .proven _ => .proven
  | .sampled _ _ _ => .tested
  | .none => .unknown

/-- Only a proof of coverage has the status `proven`. -/
theorem Coverage.covers_of_status {α β : Type} {s : Spec α β} {D : α → Prop}
    (c : Coverage s D) (h : c.status = .proven) : s.Covers D := by
  cases c with
  | proven hc => exact hc
  | sampled => simp [status] at h
  | none => simp [status] at h

/-- Tested coverage is not empty: some input of the intended domain is accepted by the
precondition. A sample that is empty, or that misses the domain, cannot be built. -/
theorem Coverage.exists_of_tested {α β : Type} {s : Spec α β} {D : α → Prop}
    (c : Coverage s D) (h : c.status = .tested) : ∃ x, D x ∧ s.pre x := by
  cases c with
  | proven => simp [status] at h
  | sampled xs ne hs =>
    match xs, ne, hs with
    | x :: _, _, hs => exact ⟨x, hs x (List.mem_cons_self ..)⟩
  | none => simp [status] at h

/-- A review of adequacy: whether the specification (its intended domain and its
postcondition) says what was meant. Adequacy is not a proposition about the
specification, so it has no proof constructor: at most a person reviews it. -/
inductive Review where
  | reviewed (by_ : String) (named : by_ ≠ "")
  | none

/-- A review is `assumed` (it rests on the reviewer's judgement), no review `unknown`. -/
def Review.status : Review → Status
  | .reviewed _ _ => .assumed
  | .none => .unknown

/-- An `assumed` review names a reviewer: an anonymous review cannot be built. -/
theorem Review.named_of_assumed (r : Review) (h : r.status = .assumed) :
    ∃ n, n ≠ "" ∧ ∃ hn, r = .reviewed n hn := by
  cases r with
  | reviewed n hn => exact ⟨n, hn, hn, rfl⟩
  | none => simp [status] at h

/-- Adequacy is never `proven`. -/
theorem Review.status_ne_proven (r : Review) : r.status ≠ .proven := by
  cases r <;> simp [status]

/-- A non-vacuity certificate of `s` for the intended domain `D`: a witness, evidence of
coverage and the review of adequacy, each kept with its own status. -/
structure Certificate {α β : Type} (s : Spec α β) (D : α → Prop) where
  witness : s.Witness
  coverage : Coverage s D
  review : Review

/-- A vacuous specification has no certificate. -/
theorem Certificate.not_vacuous {α β : Type} {s : Spec α β} {D : α → Prop}
    (c : Certificate s D) : ¬ s.Vacuous :=
  Spec.not_vacuous_of_witness s c.witness

/-! ## Finite domains: vacuity decided by enumeration -/

/-- A finite type with a complete list of its elements. -/
class Enum (α : Type) where
  elems : List α
  complete : ∀ x, x ∈ elems

instance : Enum Bool := ⟨[false, true], fun x => by cases x <;> simp⟩

theorem BitVec.mem_enum (n : Nat) (x : BitVec n) :
    x ∈ (List.range (2 ^ n)).map (BitVec.ofNat n) :=
  List.mem_map.2 ⟨x.toNat, List.mem_range.2 x.isLt, by simp⟩

instance (n : Nat) : Enum (BitVec n) := ⟨(List.range (2 ^ n)).map (BitVec.ofNat n),
  BitVec.mem_enum n⟩

namespace Spec

variable {α β : Type} [Enum α] [Enum β] (s : Spec α β) [DecidablePred s.pre]
  [∀ x y, Decidable (s.post x y)]

/-- Decide vacuity by enumerating every input and output. -/
def decideVacuous : Bool :=
  (Enum.elems : List α).all fun x => !decide (s.pre x) ||
    (Enum.elems : List β).all fun y => decide (s.post x y)

/-- The enumeration decides vacuity: it is sound and complete. -/
theorem decideVacuous_iff : s.decideVacuous = true ↔ s.Vacuous := by
  rw [vacuous_iff]
  simp only [decideVacuous, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq]
  constructor
  · intro h x hx y
    rcases h x (Enum.complete x) with h | h
    · exact absurd hx h
    · exact h y (Enum.complete y)
  · intro h x _
    by_cases hx : s.pre x
    · exact .inr fun y _ => h x hx y
    · exact .inl hx

end Spec

end ContractVacuity
