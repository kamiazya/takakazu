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

/-- The step written out, used to hand the statement to `bv_decide`. -/
theorem step_eq (x : BitVec 32) :
    step x = let y := x ^^^ (x <<< 13); let z := y ^^^ (y >>> 17); z ^^^ (z <<< 5) := by
  rfl

/-- Claim `step_injective`: different states never collide, so no state is lost. -/
theorem step_injective (a b : BitVec 32) (h : step a = step b) : a = b := by
  simp only [step_eq] at h
  bv_decide

/-- Claim `zero_fixed`: zero maps to zero, so the seed must be nonzero. -/
theorem step_zero : step 0 = 0 := by
  rfl

/-- Claim `nonzero_preserved`: a nonzero state never becomes zero. -/
theorem step_ne_zero (x : BitVec 32) (hx : x ≠ 0) : step x ≠ 0 := by
  intro h
  exact hx (step_injective x 0 (h.trans step_zero.symm))

/-- Reference sequence computed in Lean, for comparison with generated code. -/
def sequence (seed : BitVec 32) : Nat → List (BitVec 32)
  | 0 => []
  | n + 1 => let s := step seed; s :: sequence s n

end IntegerPrng
