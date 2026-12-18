import LeanNativeFrontend.Models

/-!
# M3: `sum4` on `Int` and its realization in one 32-bit word (R1, R2)

M3 of `PHASE3.md` (section 4.3). No frontend is involved.

- **R1** is the Lean definition `LeanNativeFrontend.Models.sum4` at `α := Int`, with Lean core's
  `Int` addition. The theorems below state `sum4 a b c d` for `a b c d : Int`; nothing in R1
  names a machine type.
- **R2** is a realization in one 32-bit word: the inputs are encoded with `BitVec.ofInt 32`,
  added as words (`r2Word`, wrapping), and the result is read back with `BitVec.toInt`. Its
  stated domain is `Dom 32`: the four inputs and every intermediate value of `((a + b) + c) + d`
  fit in signed 32 bits. Outside it, `r2` refuses (`none`).
- R2 is lowered to an `Ir.Program` (`r2Program`), which passes `Ir.Program.checked`, and whose
  evaluation agrees with R1 on `Dom 32` (`r2Program_agrees`). The refusal is not in the program:
  the IR has one word of result and no failure.

A domain is a requirement: `Meets D r` says that `r` agrees with R1 on every input of `D`.
`R3.lean` uses it to state the choice between R2 and R3.

Lean core lemmas used: `BitVec.ofInt_add`, `BitVec.toInt_ofInt_eq_self`
(`Init/Data/BitVec/Lemmas.lean`).
-/

namespace LeanNativeFrontend.M3

open LeanNativeFrontend.Models Evidentc

/-- `x` fits in `n` signed bits. -/
abbrev Fits (n : Nat) (x : Int) : Prop := -2 ^ (n - 1) ≤ x ∧ x < 2 ^ (n - 1)

/-- The domain of a realization in `n`-bit signed arithmetic: the inputs and every
intermediate value of `((a + b) + c) + d` fit in `n` signed bits. -/
abbrev Dom (n : Nat) (a b c d : Int) : Prop :=
  Fits n a ∧ Fits n b ∧ Fits n c ∧ Fits n d ∧ Fits n (a + b) ∧ Fits n (a + b + c) ∧
    Fits n (a + b + c + d)

/-- The requirement `D` is met by `r` when `r` agrees with R1 on every input of `D`. -/
def Meets (D : Int → Int → Int → Int → Prop) (r : Int → Int → Int → Int → Option Int) : Prop :=
  ∀ a b c d, D a b c d → r a b c d = some (sum4 a b c d)

/-! ## R2 -/

/-- The encoding of an integer as one word (two's complement, modulo `2^32`). -/
abbrev enc32 (x : Int) : BitVec 32 := BitVec.ofInt 32 x

/-- R2 on words: the additions of `sum4`, in its order, as 32-bit (wrapping) additions. It is
written out, not taken from `sum4`, so that the realization does not read the model. -/
def r2Word (a b c d : BitVec 32) : BitVec 32 := ((a + b) + c) + d

/-- R2 on integers: refuses (`none`) outside `Dom 32`. -/
def r2 (a b c d : Int) : Option Int :=
  if Dom 32 a b c d then some (r2Word (enc32 a) (enc32 b) (enc32 c) (enc32 d)).toInt else none

/-- An input that fits is represented faithfully. -/
theorem enc32_toInt {x : Int} (h : Fits 32 x) : (enc32 x).toInt = x :=
  BitVec.toInt_ofInt_eq_self (by decide) h.1 h.2

/-- The word realization agrees with R1 when the **result** fits; nothing is assumed of the
inputs or of the intermediate values (the additions are modular). -/
theorem r2Word_agrees {a b c d : Int} (h : Fits 32 (sum4 a b c d)) :
    (r2Word (enc32 a) (enc32 b) (enc32 c) (enc32 d)).toInt = sum4 a b c d := by
  simp only [r2Word, enc32, ← BitVec.ofInt_add]
  exact BitVec.toInt_ofInt_eq_self (by decide) h.1 h.2

/-- **R2 agrees with R1 on its stated domain.** -/
theorem r2_agrees {a b c d : Int} (h : Dom 32 a b c d) : r2 a b c d = some (sum4 a b c d) := by
  rw [r2, ite_eq_left_of_eq_true _ _ (eq_true h), r2Word_agrees h.2.2.2.2.2.2]

/-- R2 refuses outside its stated domain. -/
theorem r2_refuses {a b c d : Int} (h : ¬ Dom 32 a b c d) : r2 a b c d = none := by
  exact ite_eq_right_of_eq_false _ _ (eq_false h)

theorem r2_meets : Meets (Dom 32) r2 := fun _ _ _ _ => r2_agrees

/-- Without the refusal, the word realization is wrong outside the domain: `2^31 - 1 + 1`
wraps to `-2^31`. -/
theorem r2Word_wraps :
    (r2Word (enc32 (2 ^ 31 - 1)) (enc32 1) (enc32 0) (enc32 0)).toInt ≠ sum4 (2 ^ 31 - 1) 1 0 0 := by
  decide

/-! ## R2 lowered to the IR -/

/-- R2 as an `Ir.Program`: `((a + b) + c) + d` on 32-bit words. -/
def r2Program : Ir.Program :=
  { params := ["a", "b", "c", "d"], body := [],
    result := .add (.add (.add (.var "a") (.var "b")) (.var "c")) (.var "d") }

/-- The program passes the check before lowering. -/
theorem r2Program_checked : r2Program.checked = true := by decide

/-- The program evaluates to the word realization, on every input. -/
theorem r2Program_eval (a b c d : BitVec 32) : r2Program.eval [a, b, c, d] = some (r2Word a b c d) := by
  simp [r2Program, r2Word, Ir.Program.eval, Ir.execStmts, Ir.paramEnv, Ir.Expr.eval, Ir.Env.lookup]

/-- **The program agrees with R1 on R2's stated domain**: on the encoded inputs, it returns a
word that reads back as `sum4 a b c d`. -/
theorem r2Program_agrees {a b c d : Int} (h : Dom 32 a b c d) :
    (r2Program.eval [enc32 a, enc32 b, enc32 c, enc32 d]).map BitVec.toInt = some (sum4 a b c d) := by
  rw [r2Program_eval, Option.map_some, r2Word_agrees h.2.2.2.2.2.2]

/-! ## Pins of the statements -/

/--
info: LeanNativeFrontend.M3.r2_agrees {a b c d : Int} (h : Dom 32 a b c d) : r2 a b c d = some (sum4 a b c d)
-/
#guard_msgs in
#check r2_agrees

/--
info: LeanNativeFrontend.M3.r2Program_agrees {a b c d : Int} (h : Dom 32 a b c d) :
  Option.map BitVec.toInt (r2Program.eval [enc32 a, enc32 b, enc32 c, enc32 d]) = some (sum4 a b c d)
-/
#guard_msgs in
#check r2Program_agrees

/-- R1 is `sum4` at `Int` with Lean core's instance; no machine type occurs. -/
example : type_of% @r2_agrees = ∀ {a b c d : Int}, Dom 32 a b c d →
    r2 a b c d = some (@sum4 Int Int.instAdd a b c d) := rfl

end LeanNativeFrontend.M3
