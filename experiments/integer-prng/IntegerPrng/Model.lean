import Std.Tactic.BVDecide

/-!
# A 32-bit xorshift step as a model

The model is a list of operations on a 32-bit word. Each operation is
`x := x ^ (x << k)` or `x := x ^ (x >>> k)`. The semantics is exact `BitVec 32`
arithmetic; there is no rounding and no overflow trap, so the generated Rust and WESL
code must produce the same bits.
-/

namespace IntegerPrng

/-- One xorshift operation. -/
inductive Op where
  | xorShl (k : Nat)
  | xorShr (k : Nat)
  deriving Repr, DecidableEq

/-- The shift amount of an operation. -/
def Op.shift : Op → Nat
  | .xorShl k | .xorShr k => k

def Op.eval : Op → BitVec 32 → BitVec 32
  | .xorShl k, x => x ^^^ (x <<< k)
  | .xorShr k, x => x ^^^ (x >>> k)

def evalOps (ops : List Op) (x : BitVec 32) : BitVec 32 :=
  ops.foldl (fun acc op => op.eval acc) x

/-- Marsaglia's xorshift32 with shifts (13, 17, 5): what the model author writes. -/
def xorshift32 : List Op := [.xorShl 13, .xorShr 17, .xorShl 5]

def step (x : BitVec 32) : BitVec 32 := evalOps xorshift32 x

/-- The step written out, one operation after another. -/
theorem step_eq (x : BitVec 32) :
    step x = let y := x ^^^ (x <<< 13); let z := y ^^^ (y >>> 17); z ^^^ (z <<< 5) := by
  rfl

/-- Claim `step_injective`: different states never collide, so no state is lost. Proven
with `bv_decide`, so it trusts the Lean compiler through `Lean.ofReduceBool`. -/
theorem step_injective (a b : BitVec 32) (h : step a = step b) : a = b := by
  simp only [step_eq] at h
  bv_decide

/-- Claim `zero_fixed`: zero maps to zero, so the seed must be nonzero. -/
theorem step_zero : step 0 = 0 := by
  rfl

/-- A word that `x := x ^ (x << k)` with `k > 0` sends to zero is zero: it equals itself
shifted left by `k`, hence by `k * 32`, which is at least the width. -/
theorem eq_zero_of_xor_shiftLeft_eq_zero {x : BitVec 32} {k : Nat} (hk : 0 < k)
    (h : x ^^^ (x <<< k) = 0) : x = 0 := by
  have e : x = x <<< k := BitVec.xor_eq_zero_iff.mp h
  have rep : ∀ n : Nat, x <<< (k * n) = x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ, BitVec.shiftLeft_add, ih, ← e]
  rw [← rep 32]
  exact BitVec.shiftLeft_eq_zero (Nat.le_mul_of_pos_left 32 hk)

/-- The same for `x := x ^ (x >> k)` with `k > 0`. -/
theorem eq_zero_of_xor_ushiftRight_eq_zero {x : BitVec 32} {k : Nat} (hk : 0 < k)
    (h : x ^^^ (x >>> k) = 0) : x = 0 := by
  have e : x = x >>> k := BitVec.xor_eq_zero_iff.mp h
  have rep : ∀ n : Nat, x >>> (k * n) = x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ, BitVec.shiftRight_add, ih, ← e]
  rw [← rep 32]
  exact BitVec.ushiftRight_eq_zero (Nat.le_mul_of_pos_left 32 hk)

/-- Claim `nonzero_preserved`: a nonzero state never becomes zero. Proven without
`bv_decide`, one operation at a time, so that it does not trust the Lean compiler
(`Lean.ofReduceBool`); the generated `unsafe` code rests on it through
`stepContract_sound`. -/
theorem step_ne_zero (x : BitVec 32) (hx : x ≠ 0) : step x ≠ 0 := by
  intro h
  rw [step_eq] at h
  exact hx (eq_zero_of_xor_shiftLeft_eq_zero (by decide)
    (eq_zero_of_xor_ushiftRight_eq_zero (by decide)
      (eq_zero_of_xor_shiftLeft_eq_zero (by decide) h)))

/-- Reference sequence computed in Lean, for comparison with generated code. -/
def sequence (seed : BitVec 32) : Nat → List (BitVec 32)
  | 0 => []
  | n + 1 => let s := step seed; s :: sequence s n

end IntegerPrng
