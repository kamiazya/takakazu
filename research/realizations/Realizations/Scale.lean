import Realizations.Substitution

/-!
# Case (c): substitutability that depends on the input range and the precision

The model is `scale x = 7 x / 10` on natural numbers (rounded down). Accuracy is stated against
the real value `0.7 x`, in tenths: `within t x v` is `|10 v - 7 x| ≤ t`.

Realizations (32-bit wrapping arithmetic is modelled as `% 2^32` on natural numbers):

| name | implementation | declared space | failures | declared success |
|---|---|---|---|---|
| `exact` | `7 x / 10` (unbounded) | every `x` | none | `v = scale x` |
| `u32` | `(7 x mod 2^32) / 10` | `7 x < 2^32` | none | `v = scale x` |
| `u32Checked` | the same, `overflow` when `7 x ≥ 2^32` | `x < 2^32` | `overflow` (realization) | `v = scale x` |
| `fixed` | `(45875 x mod 2^32) >> 16` | `x < 65536` | none | `within 12 x v` |
| `u32Tested` | as `u32` | as `u32` | none | as `u32`, claim only tested |

All five report **the same claim id**, `scale_7_10`; four of them with status `proven`.
-/

namespace Realizations.Scale

open Evidentc.Outcomes Realizations
open Evident.Verification.Assurance (Claim Status Requirement check Verdict)

def scale (x : Nat) : Nat := 7 * x / 10

def within (t x v : Nat) : Bool := decide (10 * v ≤ 7 * x + t) && decide (7 * x ≤ 10 * v + t)

def word : Nat := 4294967296

def u32Impl (x : Nat) : Nat := 7 * x % word / 10
def fixedImpl (x : Nat) : Nat := 45875 * x % word / 65536

/-- The model is within `9` tenths of `0.7 x`. -/
theorem scale_within (x : Nat) : within 9 x (scale x) = true := by
  unfold within scale; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega

/-- **Relation (range)**: below the overflow bound, the wrapping form is the model. -/
theorem u32Impl_eq (x : Nat) (h : 7 * x < word) : u32Impl x = scale x := by
  simp only [u32Impl, scale, Nat.mod_eq_of_lt h]

/-- **Relation (precision)**: on `x < 65536` the fixed-point form is within `12` tenths. -/
theorem fixedImpl_within (x : Nat) (h : x < 65536) : within 12 x (fixedImpl x) = true := by
  have hw : 45875 * x < word := by simp [word]; omega
  simp only [fixedImpl, Nat.mod_eq_of_lt hw, within, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- The fixed-point form is not within `9` tenths everywhere on its space: at `x = 10` it returns
`6`, and `|60 - 70| = 10`. -/
theorem fixedImpl_not_within9 : within 9 10 (fixedImpl 10) = false := by decide

def claimOf (st : Status) (ev scope : String) : Claim :=
  { id := "scale_7_10", status := st, evidence := ev, scope, premises := [], assumptions := [] }

def overflowCase : FailureCase Nat Unit :=
  { name := "overflow", kind := .realization, applies := fun x => decide (word ≤ 7 * x),
    payload := fun _ => (), witness := 613566757 }

def exact : Realization Nat Nat Unit where
  name := "exact"
  claim := claimOf .proven "definition (the model)" "every x"
  decl := { space := fun _ => true, failures := [], success := fun x v => v == scale x,
            successWitness := some (0, 0) }
  impl x := .ok (scale x)

def u32 : Realization Nat Nat Unit where
  name := "u32"
  claim := claimOf .proven "Realizations.Scale.u32Impl_eq" "7 x < 2^32"
  decl := { space := fun x => decide (7 * x < word), failures := [], success := fun x v => v == scale x,
            successWitness := some (0, 0) }
  impl x := .ok (u32Impl x)

def u32Checked : Realization Nat Nat Unit where
  name := "u32Checked"
  claim := claimOf .proven "Realizations.Scale.u32Impl_eq" "x < 2^32; overflow reported"
  decl := { space := fun x => decide (x < word), failures := [overflowCase],
            success := fun x v => v == scale x, successWitness := some (0, 0) }
  impl x := if word ≤ 7 * x then .err "overflow" () else .ok (u32Impl x)

def fixed : Realization Nat Nat Unit where
  name := "fixed"
  claim := claimOf .proven "Realizations.Scale.fixedImpl_within" "x < 65536; within 1.2"
  decl := { space := fun x => decide (x < 65536), failures := [], success := fun x v => within 12 x v,
            successWitness := some (0, 0) }
  impl x := .ok (fixedImpl x)

/-- N5: as `u32`, with a claim that was only tested. -/
def u32Tested : Realization Nat Nat Unit :=
  { u32 with name := "u32Tested", claim := claimOf .tested "a sample (status as recorded)" "7 x < 2^32" }

/-! ## Soundness of each realization for its declaration -/

theorem exact_sound : exact.Sound :=
  ⟨fun _ _ _ _ he => by simp [exact] at he,
   fun x _ v hv => by
    simp only [exact, Outcome.ok.injEq] at hv; subst hv; simp [exact, Decl.expected, firstCase]⟩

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

/-! ## Needs -/

def need (name : String) (space : Nat → Bool) (failures : List (String × FailureKind)) (t : Nat) :
    Need Nat Nat :=
  { name, req := ⟨space, failures, true⟩, accept := fun x v => within t x v, status := .proven }

/-- Every 32-bit input, within `0.9`, no failure. -/
def needAll9 := need "all/0.9" (fun x => decide (x < word)) [] 9
/-- Every 32-bit input, within `0.9`, `overflow` allowed. -/
def needAll9Overflow := need "all/0.9/overflow" (fun x => decide (x < word)) [("overflow", .realization)] 9
/-- Below the overflow bound, within `0.9`. -/
def needNoOverflow9 := need "no-overflow/0.9" (fun x => decide (7 * x < word)) [] 9
/-- Below `65536`, within `0.9`. -/
def needSmall9 := need "small/0.9" (fun x => decide (x < 65536)) [] 9
/-- Below `65536`, within `1.2`. -/
def needSmall12 := need "small/1.2" (fun x => decide (x < 65536)) [] 12

/-! ## Positive controls: proofs of compatibility -/

theorem exact_compatible_all9 : Compatible needAll9 exact where
  covers _ _ := rfl
  failures _ _ _ h := by simp [exact, firstCase] at h
  accuracy x _ _ v h := by
    simp only [exact, beq_iff_eq] at h; subst h; exact scale_within x
  status := by decide

theorem u32_compatible_noOverflow9 : Compatible needNoOverflow9 u32 where
  covers _ h := h
  failures _ _ _ h := by simp [u32, firstCase] at h
  accuracy x _ _ v h := by
    simp only [u32, beq_iff_eq] at h; subst h; exact scale_within x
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

theorem fixed_compatible_small12 : Compatible needSmall12 fixed where
  covers _ h := h
  failures _ _ _ h := by simp [fixed, firstCase] at h
  accuracy x _ _ v h := h
  status := by decide

/-! ## Negative controls: proofs of incompatibility -/

/-- N1: same claim id and status, incompatible input range. -/
theorem u32_not_compatible_all9 : ¬ Compatible needAll9 u32 := fun hc => by
  have := hc.covers 613566757 (by decide)
  simp [u32, word] at this

/-- N2: weaker accuracy. -/
theorem fixed_not_compatible_small9 : ¬ Compatible needSmall9 fixed := fun hc => by
  have := hc.accuracy 10 (by decide) rfl (fixedImpl 10) (fixedImpl_within 10 (by decide))
  rw [show needSmall9.accept 10 (fixedImpl 10) = within 9 10 (fixedImpl 10) from rfl,
    fixedImpl_not_within9] at this
  cases this

/-- N3: an added failure condition. -/
theorem u32Checked_not_compatible_all9 : ¬ Compatible needAll9 u32Checked := fun hc => by
  have := hc.failures 613566757 (by decide) overflowCase rfl
  simp [needAll9, need] at this

/-- N5: status too low. -/
theorem u32Tested_not_compatible_noOverflow9 : ¬ Compatible needNoOverflow9 u32Tested :=
  fun hc => by have := hc.status; revert this; decide

/-- **H4: the claim id alone.** The requirement "`scale_7_10` proven" of evident's checker is met
by `u32`'s claim, while `u32` is not compatible with the need over every 32-bit input. -/
theorem claimId_not_equivalence :
    check [u32.claim] [⟨"scale_7_10", .proven⟩] = .met ∧
      check [u32Checked.claim] [⟨"scale_7_10", .proven⟩] = .met ∧
      check [fixed.claim] [⟨"scale_7_10", .proven⟩] = .met ∧
      ¬ Compatible needAll9 u32 ∧ ¬ Compatible needAll9 u32Checked ∧
      ¬ Compatible needSmall9 fixed :=
  ⟨by decide, by decide, by decide, u32_not_compatible_all9, u32Checked_not_compatible_all9,
    fixed_not_compatible_small9⟩

/-! ## The declared table -/

def table : List (Subst Nat Nat Unit) :=
  [{ src := "exact", need := needNoOverflow9, dst := u32, relation := "Realizations.Scale.u32Impl_eq",
     sound := u32_sound, compatible := u32_compatible_noOverflow9 },
   { src := "exact", need := needSmall12, dst := fixed,
     relation := "Realizations.Scale.fixedImpl_within", sound := fixed_sound,
     compatible := fixed_compatible_small12 },
   { src := "exact", need := needAll9Overflow, dst := u32Checked,
     relation := "Realizations.Scale.u32Impl_eq", sound := u32Checked_sound,
     compatible := u32Checked_compatible_all9Overflow }]

end Realizations.Scale
