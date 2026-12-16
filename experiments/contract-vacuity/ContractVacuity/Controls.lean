import ContractVacuity.Vocabulary

/-!
# Negative controls

Specifications over `BitVec 32` that a check of soundness alone accepts, and that the
strict policy is meant to reject or to report as weaker evidence. Each control is a
function-independent fact about the specification, proven here.

Vacuous (sound for every function, here shown for the constant 0, which breaks the
intended "nonzero in, nonzero out"):

* `unsatPre`: precondition `x > 2^32 - 1`, which no 32-bit state satisfies;
* `truePost`: postcondition `True`;
* `emPost`: postcondition `y ≠ 0 ∨ ¬ y ≠ 0`;
* `preImplied`: postcondition `x ≠ 0`, implied by the precondition alone.

Not vacuous, but weaker than intended for the intended domain "every nonzero state":

* `narrowPre`: precondition `x ≥ 2`, which misses the input 1 (`narrowPre_not_covers`);
* `halfPre`: precondition `x < 2^31`. It covers every input of a sample of 256 nonzero
  states (`halfPreCertificate`, coverage `tested`) and still misses `2^31`
  (`halfPre_not_covers`): a sample is no guarantee;
* `offByOnePost`: postcondition `y ≠ 1` in place of `y ≠ 0`. It is not vacuous and its
  precondition provably covers the domain; only a review of adequacy can catch it, and
  the strict policy accepts it unless such a review is required (`controls_strict`,
  `controls_strict_reviewed`).

On a finite domain the kernel decides vacuity itself: `ContractVacuity/Finite.lean`.

The default and the strict policy on these specifications: `ContractVacuity/Profiles.lean`.
-/

open Evident.Verification.Assurance

namespace ContractVacuity.Controls

abbrev W := BitVec 32

/-! ## Vacuous specifications -/

/-- An unsatisfiable precondition: `x > 2^32 - 1`. -/
def unsatPre : Spec W W := ⟨fun x => x.toNat > 2 ^ 32 - 1, fun _ y => y ≠ 0⟩

/-- A trivial postcondition: `True`. -/
def truePost : Spec W W := ⟨fun x => x ≠ 0, fun _ _ => True⟩

/-- A trivial postcondition: `y ≠ 0 ∨ ¬ y ≠ 0`. -/
def emPost : Spec W W := ⟨fun x => x ≠ 0, fun _ y => y ≠ 0 ∨ ¬ y ≠ 0⟩

/-- A postcondition implied by the precondition alone: `x ≠ 0`. -/
def preImplied : Spec W W := ⟨fun x => x ≠ 0, fun x _ => x ≠ 0⟩

theorem unsatPre_vacuous : unsatPre.Vacuous :=
  Spec.vacuous_of_unsat _ fun x h => by
    have := x.isLt
    simp only [unsatPre] at h
    omega

theorem truePost_vacuous : truePost.Vacuous :=
  Spec.vacuous_of_valid _ fun _ _ => trivial

theorem emPost_vacuous : emPost.Vacuous :=
  Spec.vacuous_of_valid _ fun _ y => Classical.em (y ≠ 0)

theorem preImplied_vacuous : preImplied.Vacuous :=
  (Spec.vacuous_iff _).2 fun _ hx _ => hx

/-- No vacuous control has a certificate, for any intended domain: the strict policy can
never be given one for them (`Certificate.not_vacuous`). -/
theorem unsatPre_no_certificate (D : W → Prop) : Certificate unsatPre D → False :=
  fun c => c.not_vacuous unsatPre_vacuous

theorem truePost_no_certificate (D : W → Prop) : Certificate truePost D → False :=
  fun c => c.not_vacuous truePost_vacuous

theorem emPost_no_certificate (D : W → Prop) : Certificate emPost D → False :=
  fun c => c.not_vacuous emPost_vacuous

theorem preImplied_no_certificate (D : W → Prop) : Certificate preImplied D → False :=
  fun c => c.not_vacuous preImplied_vacuous

/-- Coverage of `unsatPre` is never `tested`, for any intended domain: an empty sample,
which every specification would pass, cannot be built, and no input is accepted. -/
theorem unsatPre_no_tested_coverage (D : W → Prop) (c : Coverage unsatPre D) :
    c.status ≠ .tested := fun h => by
  obtain ⟨x, _, hx⟩ := c.exists_of_tested h
  have := x.isLt
  simp only [unsatPre] at hx
  omega

/-- The constant 0, which breaks "nonzero in, nonzero out". -/
def zero : W → W := fun _ => 0

theorem unsatPre_sound_zero : unsatPre.Sound zero := unsatPre_vacuous zero
theorem truePost_sound_zero : truePost.Sound zero := truePost_vacuous zero
theorem emPost_sound_zero : emPost.Sound zero := emPost_vacuous zero
theorem preImplied_sound_zero : preImplied.Sound zero := preImplied_vacuous zero

/-- In the sense of Beer et al.: the soundness of `zero` for `unsatPre` stays true when the
postcondition is replaced by `False`. -/
theorem unsatPre_post_false : unsatPre.postFalse.Sound zero :=
  (Spec.sound_post_false_iff _ _).2 fun x h => by
    have := x.isLt
    simp only [unsatPre] at h
    omega

/-! ## Weaker than intended, not vacuous -/

/-- The intended domain: every nonzero state. -/
def nonzero : W → Prop := fun x => x ≠ 0

/-- A precondition that misses the input 1: `x ≥ 2`. -/
def narrowPre : Spec W W := ⟨fun x => x.toNat ≥ 2, fun _ y => y ≠ 0⟩

/-- A precondition that misses half the states: `x < 2^31`. -/
def halfPre : Spec W W := ⟨fun x => x.toNat < 2 ^ 31, fun _ y => y ≠ 0⟩

/-- A postcondition weaker than intended: `y ≠ 1`. -/
def offByOnePost : Spec W W := ⟨fun x => x ≠ 0, fun _ y => y ≠ 1⟩

def narrowPreWitness : narrowPre.Witness :=
  ⟨2, 0, show (2 : W).toNat ≥ 2 by decide, show ¬ (0 : W) ≠ 0 by decide⟩
def halfPreWitness : halfPre.Witness :=
  ⟨1, 0, show (1 : W).toNat < 2 ^ 31 by decide, show ¬ (0 : W) ≠ 0 by decide⟩
def offByOnePostWitness : offByOnePost.Witness :=
  ⟨1, 1, show (1 : W) ≠ 0 by decide, show ¬ (1 : W) ≠ 1 by decide⟩

theorem narrowPre_not_covers : ¬ narrowPre.Covers nonzero := fun h =>
  absurd (h 1 (show (1 : W) ≠ 0 by decide)) (show ¬ (1 : W).toNat ≥ 2 by decide)

theorem halfPre_not_covers : ¬ halfPre.Covers nonzero := fun h =>
  absurd (h 0x80000000 (show (0x80000000 : W) ≠ 0 by decide))
    (show ¬ (0x80000000 : W).toNat < 2 ^ 31 by decide)

theorem offByOnePost_covers : offByOnePost.Covers nonzero := fun _ h => h

/-- Each of these specifications is sound for some function, so its claim can be
`proven`: the constant 1 for `narrowPre`, `halfPre` and the step's contract, and the
constant 0, which breaks the intended contract, for `offByOnePost`. -/
theorem others_sound : narrowPre.Sound (fun _ => 1) ∧ halfPre.Sound (fun _ => 1) ∧
    offByOnePost.Sound zero ∧ (Contract.toSpec ⟨.nonzero, .nonzero⟩).Sound (fun _ => 1) :=
  ⟨fun _ _ => show (1 : W) ≠ 0 by decide, fun _ _ => show (1 : W) ≠ 0 by decide,
    fun _ _ => show (0 : W) ≠ 1 by decide, fun _ _ => show (1 : W) ≠ 0 by decide⟩

/-- The sample: the states 1 to 256. -/
def sample : List W := (List.range 256).map fun i => BitVec.ofNat 32 (i + 1)

theorem sample_length : sample.length = 256 := by simp [sample]

/-- Every state of the sample is nonzero and satisfies the precondition of `halfPre`. A
proof about the sample (by arithmetic, not enumeration), which is a test of coverage: it
says nothing about the states outside the sample. -/
theorem halfPre_sample : ∀ x ∈ sample, nonzero x ∧ halfPre.pre x := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  have hi := List.mem_range.1 hi
  have h : (BitVec.ofNat 32 (i + 1)).toNat = i + 1 := by
    simp only [BitVec.toNat_ofNat]
    omega
  refine ⟨fun h0 => ?_, ?_⟩
  · have := congrArg BitVec.toNat h0
    rw [h] at this
    simp at this
  · show (BitVec.ofNat 32 (i + 1)).toNat < 2 ^ 31
    omega

def narrowPreCertificate : Certificate narrowPre nonzero := ⟨narrowPreWitness, .none, .none⟩

def halfPreCertificate : Certificate halfPre nonzero :=
  ⟨halfPreWitness, .sampled sample (by simp [sample]) halfPre_sample, .none⟩

def offByOnePostCertificate : Certificate offByOnePost nonzero :=
  ⟨offByOnePostWitness, .proven offByOnePost_covers, .none⟩

/-- `offByOnePost` after a review that (wrongly) accepts it: a review is evidence of
status `assumed`, not proof. -/
def offByOnePostReviewed : Certificate offByOnePost nonzero :=
  ⟨offByOnePostWitness, .proven offByOnePost_covers, .reviewed "reviewer" (by decide)⟩

end ContractVacuity.Controls
