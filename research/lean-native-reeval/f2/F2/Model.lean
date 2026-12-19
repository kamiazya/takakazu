import F2.Base

/-!
# The fixture: one model, three realizations, needs (shared by every mechanism)

Copied from the #766 prototype, case (c) (`Realizations/Scale.lean`): the model
`scale x = 7 x / 10`, and the realizations `u32` (range), `u32Checked` (failure `overflow`) and
`fixed` (accuracy), with their declarations, soundness and compatibility proofs.

**New (F2):** the relation theorems `*_rel : RealizesR scale _ _` (their statement names the
model), `u32Checked_compatible_noOverflow9` (the overlap of c6), and the control fixtures:
`scaleCopy` (c3), `half` (c2), `Alt.needNoOverflow9` (c1), `scaleAlt` (case D).
-/

namespace F2

open Evidentc.Outcomes
open Evident.Verification.Assurance (Claim Status)

/-! ## The model (#766 case (c)) -/

def scale (x : Nat) : Nat := 7 * x / 10

def within (t x v : Nat) : Bool := decide (10 * v ≤ 7 * x + t) && decide (7 * x ≤ 10 * v + t)

def word : Nat := 4294967296

def u32Impl (x : Nat) : Nat := 7 * x % word / 10
def fixedImpl (x : Nat) : Nat := 45875 * x % word / 65536

theorem scale_within (x : Nat) : within 9 x (scale x) = true := by
  unfold within scale; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega

theorem u32Impl_eq (x : Nat) (h : 7 * x < word) : u32Impl x = scale x := by
  simp only [u32Impl, scale, Nat.mod_eq_of_lt h]

theorem fixedImpl_within (x : Nat) (h : x < 65536) : within 12 x (fixedImpl x) = true := by
  have hw : 45875 * x < word := by simp [word]; omega
  simp only [fixedImpl, Nat.mod_eq_of_lt hw, within, Bool.and_eq_true, decide_eq_true_eq]
  omega

def claimOf (st : Status) (ev scope : String) : Claim :=
  { id := "scale_7_10", status := st, evidence := ev, scope, premises := [], assumptions := [] }

def overflowCase : FailureCase Nat Unit :=
  { name := "overflow", kind := .realization, applies := fun x => decide (word ≤ 7 * x),
    payload := fun _ => (), witness := 613566757 }

/-! ## Three realizations (#766) -/

def u32 : Realization Nat Nat Unit where
  name := "u32"
  claim := claimOf .proven "F2.u32Impl_eq" "7 x < 2^32"
  decl := { space := fun x => decide (7 * x < word), failures := [], success := fun x v => v == scale x,
            successWitness := some (0, 0) }
  impl x := .ok (u32Impl x)

def u32Checked : Realization Nat Nat Unit where
  name := "u32Checked"
  claim := claimOf .proven "F2.u32Impl_eq" "x < 2^32; overflow reported"
  decl := { space := fun x => decide (x < word), failures := [overflowCase],
            success := fun x v => v == scale x, successWitness := some (0, 0) }
  impl x := if word ≤ 7 * x then .err "overflow" () else .ok (u32Impl x)

def fixed : Realization Nat Nat Unit where
  name := "fixed"
  claim := claimOf .proven "F2.fixedImpl_within" "x < 65536; within 1.2"
  decl := { space := fun x => decide (x < 65536), failures := [], success := fun x v => within 12 x v,
            successWitness := some (0, 0) }
  impl x := .ok (fixedImpl x)

theorem u32_sound : u32.Sound :=
  ⟨fun _ _ _ _ he => by simp [u32] at he,
   fun x hx v hv => by
    simp only [u32, Outcome.ok.injEq] at hv; subst hv
    simp only [u32, decide_eq_true_eq] at hx
    simp [u32, Decl.expected, firstCase, u32Impl_eq x hx]⟩

theorem u32Checked_sound : u32Checked.Sound := by
  refine ⟨fun x _ n e he => ?_, fun x _ v hv => ?_⟩
  · simp only [u32Checked] at he
    by_cases ho : word ≤ 7 * x
    · simp only [ho, ite_true, Outcome.err.injEq] at he
      cases e
      simp [u32Checked, Decl.expected, firstCase, overflowCase, ho, ← he.1]
    · simp [ho] at he
  · simp only [u32Checked] at hv
    by_cases ho : word ≤ 7 * x
    · simp [ho] at hv
    · simp only [ho, ite_false, Outcome.ok.injEq] at hv
      subst hv
      simp [u32Checked, Decl.expected, firstCase, overflowCase, ho, u32Impl_eq x (by omega)]

theorem fixed_sound : fixed.Sound :=
  ⟨fun _ _ _ _ he => by simp [fixed] at he,
   fun x hx v hv => by
    simp only [fixed, Outcome.ok.injEq] at hv; subst hv
    simp only [fixed, decide_eq_true_eq] at hx
    simp [fixed, Decl.expected, firstCase, fixedImpl_within x hx]⟩

/-! ## The realization theorems: each statement names the model `scale` (NEW) -/

theorem u32_rel : RealizesR scale u32 0 := by
  intro x hx v hv
  simp only [u32, decide_eq_true_eq] at hx
  simp only [u32, Outcome.ok.injEq] at hv
  subst hv; rw [u32Impl_eq x hx]; omega

theorem u32Checked_rel : RealizesR scale u32Checked 0 := by
  intro x _ v hv
  simp only [u32Checked] at hv
  by_cases ho : word ≤ 7 * x
  · simp [ho] at hv
  · simp only [ho, ite_false, Outcome.ok.injEq] at hv
    subst hv; rw [u32Impl_eq x (by omega)]; omega

theorem fixed_rel : RealizesR scale fixed 1 := by
  intro x hx v hv
  simp only [fixed, decide_eq_true_eq] at hx
  simp only [fixed, Outcome.ok.injEq] at hv
  have hw : 45875 * x < word := by simp [word]; omega
  subst hv; simp only [fixedImpl, scale, Nat.mod_eq_of_lt hw]; omega

/-! ## Needs (#766) -/

def need (name : String) (space : Nat → Bool) (failures : List (String × FailureKind)) (t : Nat) :
    Need Nat Nat :=
  { name, req := ⟨space, failures, true⟩, accept := fun x v => within t x v, status := .proven }

/-- Below the overflow bound, within `0.9`. -/
def needNoOverflow9 := need "no-overflow/0.9" (fun x => decide (7 * x < word)) [] 9
/-- Below `65536`, within `1.2`. -/
def needSmall12 := need "small/1.2" (fun x => decide (x < 65536)) [] 12
/-- Every 32-bit input, within `0.9`, `overflow` allowed. -/
def needAll9Overflow := need "all/0.9/overflow" (fun x => decide (x < word)) [("overflow", .realization)] 9

theorem u32_compatible_noOverflow9 : Compatible needNoOverflow9 u32 where
  covers _ h := h
  failures _ _ _ h := by simp [u32, firstCase] at h
  accuracy x _ _ v h := by
    simp only [u32, beq_iff_eq] at h; subst h; exact scale_within x
  status := by decide

theorem fixed_compatible_small12 : Compatible needSmall12 fixed where
  covers _ h := h
  failures _ _ _ h := by simp [fixed, firstCase] at h
  accuracy x _ _ v h := h
  status := by decide

theorem u32Checked_compatible_all9Overflow : Compatible needAll9Overflow u32Checked where
  covers _ h := h
  failures x _ c h := by
    simp only [u32Checked, firstCase, overflowCase] at h
    split at h
    · cases h; simp [needAll9Overflow, need]
    · simp at h
  accuracy x _ _ v h := by
    simp only [u32Checked, beq_iff_eq] at h; subst h; exact scale_within x
  status := by decide

/-- NEW (c6, overlap): `u32Checked` also meets the no-overflow need, where its failure never
applies. Both `u32` and `u32Checked` are candidates for `needNoOverflow9`. -/
theorem u32Checked_compatible_noOverflow9 : Compatible needNoOverflow9 u32Checked where
  covers x h := by
    simp only [needNoOverflow9, need, decide_eq_true_eq] at h
    simp only [u32Checked, decide_eq_true_eq]; omega
  failures x hx c h := by
    simp only [needNoOverflow9, need, decide_eq_true_eq] at hx
    simp only [u32Checked, firstCase, overflowCase] at h
    split at h
    · rename_i ho; simp only [decide_eq_true_eq] at ho; omega
    · simp at h
  accuracy x _ _ v h := by
    simp only [u32Checked, beq_iff_eq] at h; subst h; exact scale_within x
  status := by decide

/-! ## Control fixtures (NEW) -/

/-- c3: a copy of the model, definitionally equal to it, under another name. -/
def scaleCopy (x : Nat) : Nat := 7 * x / 10

/-- c3: a realization theorem about the copy. -/
theorem u32_rel_copy : RealizesR scaleCopy u32 0 := u32_rel

/-- c2: a different model, with its own realization and relation theorem. -/
def half (x : Nat) : Nat := x / 2

def halfR : Realization Nat Nat Unit where
  name := "half"
  claim := claimOf .proven "F2.half_rel" "every x"
  decl := { space := fun _ => true, failures := [], success := fun x v => v == half x,
            successWitness := some (0, 0) }
  impl x := .ok (x >>> 1)

theorem half_rel : RealizesR half halfR 0 := by
  intro x _ v hv
  simp only [halfR, Outcome.ok.injEq] at hv
  subst hv; simp only [half, Nat.shiftRight_eq_div_pow]; omega

namespace Alt
/-- c1 (R-13): a need with the same `name` string as `F2.needNoOverflow9` and a different
content (every 32-bit input, where `u32` overflows). -/
def needNoOverflow9 := need "no-overflow/0.9" (fun x => decide (x < word)) [] 9
end Alt

/-- c1: the two needs have the same name string and differ at `613566757`. -/
theorem c1_same_name_different_content :
    Alt.needNoOverflow9.name = F2.needNoOverflow9.name ∧
      Alt.needNoOverflow9.req.space 613566757 = true ∧
      F2.needNoOverflow9.req.space 613566757 = false := by decide

/-- Case D: a second model, propositionally (not definitionally) equal to `scale`, that shares
the library (`word`, `within`) and the realization `u32`. -/
def scaleAlt (x : Nat) : Nat := x * 7 / 10

theorem scaleAlt_eq : scaleAlt = scale := funext fun x => by simp only [scaleAlt, scale, Nat.mul_comm]

theorem u32_rel_alt : RealizesR scaleAlt u32 0 := scaleAlt_eq ▸ u32_rel

end F2
