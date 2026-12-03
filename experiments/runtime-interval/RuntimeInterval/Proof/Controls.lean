import RuntimeInterval.Proof.Refine

/-!
# Negative controls: three plausible mistakes, each refuted on a known input

Each definition below differs from the model in one place, and a theorem proves that the
property the model has fails for it, on an input whose bits are computed by the kernel
(`decide +kernel`, no `Lean.ofReduceBool`):

* `addNearest` rounds the endpoints of a sum to nearest instead of outward:
  `addNearest_not_sound` (`1 + 2^-25` is not in `[1, 1] + [2^-25, 2^-25]`), while the model
  gives `[1, 1 + 2^-23]` there (`add_outward_bits`).
* `divNaive` divides by the corners as if the divisor were positive, also when it contains
  `0`: `divNaive_not_sound` (`1 / 0.5 = 2` is not in `[1, 1] / [-1, 1]` computed so), while the
  model gives the two half-lines `[-∞, -1]` and `[1, +∞]` there (`div_across_bits`).
* `refineClaim` reports `met` with every piece once the budget is used up: its claim of
  width fails (`refineClaim_width_false`), while the model reports `unmet` there
  (`refine_unmet_bits`).
-/

set_option exponentiation.threshold 512

namespace RuntimeInterval

open Evidentc Evidentc.Binary32 Binary32Real

theorem toReal_of_su {x : BitVec 32} {n : ℤ} (h : signedUnits x = n) : toReal x = n / 2 ^ 149 := by
  unfold toReal; rw [h]

theorem mem_point {v : BitVec 32} (hf : isFinite v = true) : Mem (toReal v) (.range v v) :=
  ⟨Or.inr ⟨hf, le_rfl⟩, Or.inr ⟨hf, le_rfl⟩⟩

/-- `2^-25`. -/
def tiny : BitVec 32 := 0x33000000

theorem toReal_tiny : toReal tiny = 1 / 2 ^ 25 := by
  rw [toReal_of_su (n := 2 ^ 124) (by decide +kernel)]; norm_num

/-! ## Round to nearest instead of outward -/

/-- The sum with its endpoints rounded to nearest (`Binary32.add`), not outward. -/
def addNearest (X Y : Ival) : Ival :=
  match X.norm, Y.norm with
  | .range a b, .range c d => mk (Binary32.add a c) (Binary32.add b d)
  | _, _ => .empty

theorem addNearest_bits :
    addNearest (.range one one) (.range tiny tiny) = .range one one := by decide +kernel

/-- The model rounds the upper endpoint of the same sum up, to `1 + 2^-23`. -/
theorem add_outward_bits :
    Ival.add (.range one one) (.range tiny tiny) = .range one 0x3F800001 := by decide +kernel

/-- **Rounding to nearest loses containment**: `1 + 2^-25` is not in the sum computed with
endpoints rounded to nearest. -/
theorem addNearest_not_sound :
    ¬ ∀ (x y : ℝ) (X Y : Ival), Mem x X → Mem y Y → Mem (x + y) (addNearest X Y) := by
  intro h
  have hm := h 1 (1 / 2 ^ 25) _ _ mem_one (by rw [← toReal_tiny]; exact mem_point (by decide +kernel))
  rw [addNearest_bits] at hm
  rcases hm.2 with e | ⟨-, hle⟩
  · exact absurd e (by decide +kernel)
  · rw [toReal_one] at hle; norm_num at hle

/-! ## Division by an interval that contains zero, mishandled -/

/-- The quotient from the corners as if the divisor were positive, whatever it contains. -/
def divNaive (X Y : Ival) : Ival :=
  match X.norm, Y.norm with
  | .range a b, .range c d => divPos a b c d
  | _, _ => .empty

/-- `-1`. -/
def minusOne : BitVec 32 := 0xBF800000

/-- `0.5`. -/
def half : BitVec 32 := 0x3F000000

theorem divNaive_bits :
    divNaive (.range one one) (.range minusOne one) = .range minusOne one := by decide +kernel

/-- The model gives the two half-lines on the same input. -/
theorem div_across_bits :
    Ival.div (.range one one) (.range minusOne one) =
      .two (.range negInf minusOne) (.range one posInf) := by decide +kernel

/-- **Mishandling a divisor that contains zero loses containment**: `1 / 0.5 = 2` is not in
`[1, 1] / [-1, 1]` computed from the corners. -/
theorem divNaive_not_sound :
    ¬ ∀ (x y : ℝ) (X Y : Ival), Mem x X → Mem y Y → y ≠ 0 → Mem (x / y) (divNaive X Y) := by
  intro h
  have hhalf : toReal half = 1 / 2 := by
    rw [toReal_of_su (n := 2 ^ 148) (by decide +kernel)]; norm_num
  have hm1 : toReal minusOne = -1 := by
    rw [toReal_of_su (n := -2 ^ 149) (by decide +kernel)]; norm_num
  have hy : Mem (1 / 2) (.range minusOne one) :=
    ⟨Or.inr ⟨by decide +kernel, by rw [hm1]; norm_num⟩,
      Or.inr ⟨by decide +kernel, by rw [toReal_one]; norm_num⟩⟩
  have hm := h 1 (1 / 2) _ _ mem_one hy (by norm_num)
  rw [divNaive_bits] at hm
  rcases hm.2 with e | ⟨-, hle⟩
  · exact absurd e (by decide +kernel)
  · rw [toReal_one] at hle; norm_num at hle

/-! ## A width claimed after the budget ran out -/

/-- Refinement that reports `met` with all pieces, also when the budget ran out. -/
def refineClaim (F : Ival → Ival) (lo hi w : BitVec 32) (budget : Nat) : Refined :=
  match refineLoop F w budget [⟨lo, hi, F (.range lo hi)⟩] [] with
  | (done, pending, _) => .met (done ++ pending)

/-- `2^-6`, the requested width of the controls. -/
def w64 : BitVec 32 := 0x3C800000

/-- With a budget of one examined piece, the model reports `unmet` for `x · (1 - x)` on
`[0, 1]` to width `2^-6`. -/
theorem refine_unmet_bits : (match refine quad 0 one w64 1 with
    | .met _ => false | .unmet _ _ => true) = true := by decide +kernel

/-- **A claim of width after the budget ran out is false**: on the same input `refineClaim`
reports `met`, with a piece whose enclosure is wider than `2^-6`, so the conclusion of
`refine_met_width` fails for it. -/
theorem refineClaim_width_false : (match refineClaim quad 0 one w64 1 with
    | .met ps => ps.any (fun p => !widthOk w64 p.enc)
    | .unmet _ _ => false) = true := by decide +kernel

end RuntimeInterval
