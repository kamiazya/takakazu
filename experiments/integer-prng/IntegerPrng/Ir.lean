import IntegerPrng.Model

/-!
# Core IR for xorshift steps

The core IR sits between the model (`List Op`) and every target AST. A program is a
sequence of instructions on one 32-bit word `x`; each instruction is
`x := x ^ (x << k)` or `x := x ^ (x >> k)` (logical shift). The semantics is
`BitVec 32`, as in the model. The IR does not bound the shift amount; target lowerings
that need a bound (Rust rejects a constant shift of 32 or more on `u32`) state it as a
hypothesis, see `IntegerPrng.Ir.Program.ShiftsBelow`.
-/

namespace IntegerPrng.Ir

/-- Shift direction. `right` is the logical (unsigned) right shift. -/
inductive Dir where
  | left
  | right
  deriving Repr, DecidableEq

/-- `x := x ^ (x <dir> shift)`. -/
structure Instr where
  dir : Dir
  shift : Nat
  deriving Repr, DecidableEq

def Instr.eval (i : Instr) (x : BitVec 32) : BitVec 32 :=
  match i.dir with
  | .left => x ^^^ (x <<< i.shift)
  | .right => x ^^^ (x >>> i.shift)

abbrev Program := List Instr

def Program.eval (p : Program) (x : BitVec 32) : BitVec 32 :=
  p.foldl (fun acc i => i.eval acc) x

/-- Every shift amount is below the word width. -/
def Program.ShiftsBelow (p : Program) : Prop := ∀ i ∈ p, i.shift < 32

instance (p : Program) : Decidable p.ShiftsBelow :=
  inferInstanceAs (Decidable (∀ i ∈ p, i.shift < 32))

/-- Lowering of one model operation. -/
def lowerOp : Op → Instr
  | .xorShl k => ⟨.left, k⟩
  | .xorShr k => ⟨.right, k⟩

/-- Lowering of a model. -/
def lower (ops : List Op) : Program := ops.map lowerOp

/-- The lowering passes the shift amount through unchanged. -/
theorem lowerOp_shift (op : Op) : (lowerOp op).shift = op.shift := by
  cases op <;> rfl

theorem lowerOp_eval (op : Op) (x : BitVec 32) : (lowerOp op).eval x = op.eval x := by
  cases op <;> rfl

/-- Claim `ir_lowering_exact`: for every model, the lowered IR program has the model's
semantics. No bound on the shift amounts is needed. -/
theorem eval_lower (ops : List Op) (x : BitVec 32) :
    (lower ops).eval x = evalOps ops x := by
  induction ops generalizing x with
  | nil => rfl
  | cons op ops ih =>
    simp only [lower, List.map_cons, Program.eval, List.foldl_cons, evalOps] at ih ⊢
    rw [lowerOp_eval]
    exact ih _

/-- If every shift in the model is below 32, so is every shift in the lowered program. -/
theorem lower_shiftsBelow (ops : List Op) (h : ∀ op ∈ ops, op.shift < 32) :
    (lower ops).ShiftsBelow := by
  intro i hi
  simp only [lower, List.mem_map] at hi
  obtain ⟨op, hop, rfl⟩ := hi
  rw [lowerOp_shift]
  exact h op hop

end IntegerPrng.Ir
