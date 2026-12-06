import LsiWitness.Analyze

/-!
# Incompleteness, decided by the kernel, and the refutation controls

**Incompleteness.** Each theorem `unknown_*` states, for `n = 4` and `m = 17`, both that the
operator is the cyclic convolution with the given impulse response modulo `17` on every input
and every index below `4` (so it is linear and shift invariant, `cv_linear`,
`cv_shiftInvariant`), and that `analyze` returns `unknown` on it. The first half is proven for
every input, by reducing the operator pointwise to one that the checker recognizes and citing
`recognition_sound`; the second is decided by the kernel.

* `unknown_const_cancel`: `addConst [1,1,1,1] (addConst [16,16,16,16] input)`, the identity;
* `unknown_const_product`: `mul input (addConst [3,3,3,3] (scale 0 input))`, three times the
  input;
* `unknown_zero_nonlinear`: `scale 0 (square input)`, zero;
* `unknown_boundary_cancel`: `add (zshift 1 input) (add (shift 1 input) (scale 16 (zshift 1 input)))`,
  the cyclic delay by one;
* `unknown_boundary_identity`: `zshift 0 input` and `trunc 4 input`, the identity.

**Refutation controls** (`refuted_*`): the verdict and its witness, decided by the kernel, and
with `refutation_sound_linear` or `refutation_sound_shift` the property refuted. The
zero-padded delays and the truncations are linear for every length and modulus
(`zshift_linear`, `trunc_linear`), so their refutation is of shift invariance only.

This module imports Lean core and `NttConvolution` only; through `NttConvolution` it depends
transitively on `experiments/modular-arithmetic` and evidentc.
-/

namespace LsiWitness

open NttConvolution Op

/-- The four indices below `4`. -/
theorem lt_four {k : Nat} (hk : k < 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega

/-- From a pointwise equality with a recognized operator to the convolution. -/
theorem conv_of_eq {n m : Nat} {op op' : Op} {h : List Nat} (ha : analyze n m op' = .lsi h)
    (he : ∀ x k, k < n → eval n m op x k = eval n m op' x k) (x : Nat → Nat) {k : Nat}
    (hk : k < n) : eval n m op x k = cconv n (ofList h) x k % m := by
  rw [he x k hk, recognition_sound ha x hk]

theorem unknown_const_cancel :
    (∀ x k, k < 4 → eval 4 17 (addConst [1,1,1,1] (addConst [16,16,16,16] input)) x k =
      cconv 4 (ofList [1,0,0,0]) x k % 17) ∧
    analyze 4 17 (addConst [1,1,1,1] (addConst [16,16,16,16] input)) = .unknown := by
  refine ⟨fun x k hk => conv_of_eq (op' := input) (by decide +kernel) (fun x k hk => ?_) x hk,
    by decide +kernel⟩
  rcases lt_four hk with rfl | rfl | rfl | rfl <;> simp [eval] <;> omega

theorem unknown_const_product :
    (∀ x k, k < 4 → eval 4 17 (mul input (addConst [3,3,3,3] (scale 0 input))) x k =
      cconv 4 (ofList [3,0,0,0]) x k % 17) ∧
    analyze 4 17 (mul input (addConst [3,3,3,3] (scale 0 input))) = .unknown := by
  refine ⟨fun x k hk => conv_of_eq (op' := scale 3 input) (by decide +kernel)
    (fun x k hk => ?_) x hk, by decide +kernel⟩
  rcases lt_four hk with rfl | rfl | rfl | rfl <;> simp [eval] <;> omega

theorem unknown_zero_nonlinear :
    (∀ x k, k < 4 → eval 4 17 (scale 0 (square input)) x k = cconv 4 (ofList [0,0,0,0]) x k % 17) ∧
    analyze 4 17 (scale 0 (square input)) = .unknown := by
  refine ⟨fun x k hk => conv_of_eq (op' := scale 0 input) (by decide +kernel)
    (fun x k _ => by simp [eval]) x hk, by decide +kernel⟩

theorem unknown_boundary_cancel :
    (∀ x k, k < 4 →
      eval 4 17 (add (zshift 1 input) (add (shift 1 input) (scale 16 (zshift 1 input)))) x k =
        cconv 4 (ofList [0,1,0,0]) x k % 17) ∧
    analyze 4 17 (add (zshift 1 input) (add (shift 1 input) (scale 16 (zshift 1 input)))) =
      .unknown := by
  refine ⟨fun x k hk => conv_of_eq (op' := shift 1 input) (by decide +kernel)
    (fun x k hk => ?_) x hk, by decide +kernel⟩
  rcases lt_four hk with rfl | rfl | rfl | rfl <;> simp [eval, cidx] <;> omega

theorem unknown_boundary_identity :
    (∀ x k, k < 4 → eval 4 17 (zshift 0 input) x k = cconv 4 (ofList [1,0,0,0]) x k % 17) ∧
    (∀ x k, k < 4 → eval 4 17 (trunc 4 input) x k = cconv 4 (ofList [1,0,0,0]) x k % 17) ∧
    analyze 4 17 (zshift 0 input) = .unknown ∧ analyze 4 17 (trunc 4 input) = .unknown := by
  refine ⟨fun x k hk => conv_of_eq (op' := input) (by decide +kernel)
      (fun x k _ => by simp [eval]) x hk,
    fun x k hk => conv_of_eq (op' := input) (by decide +kernel)
      (fun x k hk => by simp [eval, hk]) x hk,
    by decide +kernel, by decide +kernel⟩

/-! ## Refutation controls -/

theorem refuted_nonlinear :
    analyze 4 17 (square input) = .notLinear (.additive [1,0,0,0] [1,0,0,0] 0) ∧
    analyze 4 17 (addConst [1,0,0,0] input) = .notLinear (.additive [0,0,0,0] [0,0,0,0] 0) ∧
    analyze 4 17 (mul input input) = .notLinear (.additive [1,0,0,0] [1,0,0,0] 0) := by
  decide +kernel

theorem not_linear_controls :
    ¬ Linear 4 17 (square input) ∧ ¬ Linear 4 17 (addConst [1,0,0,0] input) ∧
    ¬ Linear 4 17 (mul input input) :=
  ⟨(refutation_sound_linear refuted_nonlinear.1).2,
    (refutation_sound_linear refuted_nonlinear.2.1).2,
    (refutation_sound_linear refuted_nonlinear.2.2).2⟩

theorem refuted_boundary :
    analyze 4 17 (zshift 1 input) = .notShiftInvariant ⟨[1,0,0,0], 3, 0⟩ ∧
    analyze 4 17 (zshift 2 input) = .notShiftInvariant ⟨[1,0,0,0], 2, 0⟩ ∧
    analyze 4 17 (zshift 3 input) = .notShiftInvariant ⟨[1,0,0,0], 1, 0⟩ ∧
    analyze 4 17 (trunc 1 input) = .notShiftInvariant ⟨[1,0,0,0], 1, 1⟩ ∧
    analyze 4 17 (trunc 2 input) = .notShiftInvariant ⟨[1,0,0,0], 2, 2⟩ ∧
    analyze 4 17 (trunc 3 input) = .notShiftInvariant ⟨[1,0,0,0], 3, 3⟩ ∧
    analyze 8 65521 (zshift 3 input) = .notShiftInvariant ⟨[1,0,0,0,0,0,0,0], 5, 0⟩ ∧
    analyze 8 65521 (trunc 5 input) = .notShiftInvariant ⟨[1,0,0,0,0,0,0,0], 5, 5⟩ := by
  decide +kernel

theorem not_shiftInvariant_controls :
    ¬ ShiftInvariant 4 17 (zshift 1 input) ∧ ¬ ShiftInvariant 4 17 (trunc 1 input) ∧
    ¬ ShiftInvariant 8 65521 (zshift 3 input) ∧ ¬ ShiftInvariant 8 65521 (trunc 5 input) :=
  ⟨(refutation_sound_shift refuted_boundary.1).2,
    (refutation_sound_shift refuted_boundary.2.2.2.1).2,
    (refutation_sound_shift refuted_boundary.2.2.2.2.2.2.1).2,
    (refutation_sound_shift refuted_boundary.2.2.2.2.2.2.2).2⟩

/-- A zero-padded delay of the input is linear, for every length, modulus and delay. -/
theorem zshift_linear (n m k : Nat) : Linear n m (zshift k input) := by
  constructor
  · intro x y i _
    simp only [eval]
    split
    · rw [Nat.add_mod]
    · simp
  · intro c x i _
    simp only [eval]
    split
    · rw [Nat.mul_mod_mod]
    · simp

/-- A truncation of the input is linear, for every length, modulus and bound. -/
theorem trunc_linear (n m l : Nat) : Linear n m (trunc l input) := by
  constructor
  · intro x y i _
    simp only [eval]
    split
    · rw [Nat.add_mod]
    · simp
  · intro c x i _
    simp only [eval]
    split
    · rw [Nat.mul_mod_mod]
    · simp

end LsiWitness
