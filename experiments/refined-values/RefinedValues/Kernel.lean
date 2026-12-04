import RefinedValues.Erase
import OverflowPolicy

/-!
# One kernel, checked and check-erased

The kernel computes `(a * b + a) % m`, an index into a table of `m` entries, for `a, b < 65536`
and `1 ≤ m ≤ 65536` (`Accepts`). Under that contract nothing wraps: the result is
`(a * b + a) mod m` in ℕ, and is below `65536` (`kernelValue_exact`).

## The model program

`kernel` is the program a generator emits when no value carries evidence: it validates the three
inputs, computes, and re-checks at each use what the use needs: that the divisor is not zero
before `%`, and that the index is below `65536` before it is returned.

* `erase [] kernel` (`erase_boundary`): with nothing assumed, the two checks at the uses are
  removed, because the validation at the top and the propagation rules already give their
  properties; the four validating checks stay. Equal to `kernel` on every input
  (`erase_nil_run`).
* `erase contract kernel` (`erase_contract`): with the contract as evidence, every check is
  removed. Equal to `kernel` on every input that satisfies the contract (`erase_run`), and
  different on `(65536, 0, 1)`, which the contract excludes: `kernel` rejects it and the erased
  program returns `0` (`trusted_differs`).

`kernel_run` gives the result of `kernel` on every input: the value where `Accepts` holds, and
no result elsewhere.

## The IR programs

The IR of the evidentc library has no statement that fails, so a rejected input is the two words
`[0, 0]` and an accepted one `[value, 1]` (`OverflowPolicy.checkedWords`), and a check is a
`select`. Three programs, lowered to Rust and WGSL by the checked lowerings of the library:

* `irChecked` (`index_checked`): all six checks of `kernel`;
* `irBoundary` (`index_boundary`): the four checks of `erase [] kernel`;
* `irErased` (`index_erased`): no check, `[value, 1]`.

`irChecked_eval` and `irBoundary_eval`: both return the words of `kernel`'s result on every
argument, so they are equal everywhere (`boundary_agrees`). `irErased_eval`: the erased program
returns `[(a * b + a) % (if m = 0 then 1 else m), 1]`, which is the result of `kernel` under the
contract (`erased_agrees`) and not on `(65536, 0, 1)` (`erased_differs`). `targets_agree` and
`targets_differ` state the same for the Rust and WGSL ASTs.

## The check that the IR does not let go

The divisor of every `%` in the three programs is `select(m == 0, 1, m)`, not `m`. The IR admits
a remainder only if its divisor is non-zero by its syntax (`Ir.Expr.nonZero`), and a parameter is
not; `m % …` with the bare parameter is rejected by `Ir.ArrayProgram.checked`
(`unguarded_rejected`), so the lowering has no way to use the evidence `NonZero m`, whether it
comes from a check or from the contract. That guard is the one check erasure cannot remove
without a change of the IR, which this experiment does not make.
-/

namespace RefinedValues

open Evidentc Evidentc.Ir OverflowPolicy

/-! ## The contract and the value -/

/-- The contract of the kernel: `a, b < 65536` and `1 ≤ m ≤ 65536`. -/
def Accepts (a b m : BitVec 32) : Prop :=
  Below 65536 a ∧ Below 65536 b ∧ NonZero m ∧ Below 65537 m

instance (a b m : BitVec 32) : Decidable (Accepts a b m) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- The value: `(a * b + a) % m` on words. -/
def kernelValue (a b m : BitVec 32) : BitVec 32 := (a * b + a) % m

/-- **Under the contract the machine value is the mathematical one**: no product or sum wraps,
and the result is below `65536`. Each step is a propagation rule of `RefinedValues.U32`. -/
theorem kernelValue_exact {a b m : BitVec 32} (h : Accepts a b m) :
    (kernelValue a b m).toNat = (a.toNat * b.toNat + a.toNat) % m.toNat ∧
      Below 65536 (kernelValue a b m) := by
  obtain ⟨ha, hb, hm, hm'⟩ := h
  obtain ⟨hmul, hbm⟩ := below_mul (m := 65535) (n := 65535) ha hb (by decide)
  have hadd := add_exact hbm ha (by decide)
  have hr := below_rem (a * b + a) hm
  unfold kernelValue
  refine ⟨by rw [BitVec.toNat_umod, hadd, hmul], ?_⟩
  unfold Below at *
  omega

/-! ## The model program -/

/-- The kernel with every check: validation of the inputs, and a check at each use. -/
def kernel : List Stmt := [
  .check (.below 65536) "a",
  .check (.below 65536) "b",
  .check .nonzero "m",
  .check (.below 65537) "m",
  .op "t" .mul "a" "b",
  .op "s" .add "t" "a",
  .check .nonzero "m",
  .op "r" .rem "s" "m",
  .check (.below 65536) "r"]

/-- The contract as evidence. -/
def contract : Facts :=
  [("a", .below 65536), ("b", .below 65536), ("m", .nonzero), ("m", .below 65537)]

/-- With nothing assumed, the two checks at the uses are removed and the validation stays. -/
theorem erase_boundary : erase [] kernel = [
    .check (.below 65536) "a",
    .check (.below 65536) "b",
    .check .nonzero "m",
    .check (.below 65537) "m",
    .op "t" .mul "a" "b",
    .op "s" .add "t" "a",
    .op "r" .rem "s" "m"] := by
  decide +kernel

/-- With the contract as evidence, every check is removed. -/
theorem erase_contract : erase contract kernel = [
    .op "t" .mul "a" "b",
    .op "s" .add "t" "a",
    .op "r" .rem "s" "m"] := by
  decide +kernel

/-- The environment of the three inputs; every other variable starts at `0`. -/
def env3 (a b m : BitVec 32) : Env := fun x =>
  if x = "a" then a else if x = "b" then b else if x = "m" then m else 0

/-- The contract holds in the environment of inputs that satisfy `Accepts`. -/
theorem contract_hold {a b m : BitVec 32} (h : Accepts a b m) : contract.Hold (env3 a b m) := by
  obtain ⟨ha, hb, hm, hm'⟩ := h
  intro f hf
  simp only [contract, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hm
  · exact hm'

/-- The result `r` of a program on the three inputs, or `none` if a check failed. -/
def result (ss : List Stmt) (a b m : BitVec 32) : Option (BitVec 32) :=
  (run (env3 a b m) ss).map (· "r")

/-- **What the checked kernel computes**, on every input: the value under the contract, and no
result outside it. -/
theorem kernel_run (a b m : BitVec 32) :
    result kernel a b m = if Accepts a b m then some (kernelValue a b m) else none := by
  unfold result
  rw [← erase_nil_run, erase_boundary]
  by_cases h1 : Below 65536 a <;> by_cases h2 : Below 65536 b <;> by_cases h3 : NonZero m <;>
    by_cases h4 : Below 65537 m <;>
    simp [run, Stmt.run, Pred.holds, env3, Env.set, Op.apply, Accepts, kernelValue, h1, h2, h3, h4]

/-- What the contract-erased kernel computes, on every input: the value, with no rejection. -/
theorem contract_erased_run (a b m : BitVec 32) :
    result (erase contract kernel) a b m = some (kernelValue a b m) := by
  rw [erase_contract]
  simp [result, run, Stmt.run, env3, Env.set, Op.apply, kernelValue]

/-- **The contract-erased kernel equals the checked one under the contract.** -/
theorem contract_erased_agrees {a b m : BitVec 32} (h : Accepts a b m) :
    result (erase contract kernel) a b m = result kernel a b m := by
  unfold result
  rw [erase_run contract kernel _ (contract_hold h)]

/-- **Outside the contract they differ**: on `(65536, 0, 1)` the checked kernel rejects and the
contract-erased one returns `0`. Evidence that was never established cannot erase a check. -/
theorem trusted_differs :
    ¬ Accepts 65536 0 1 ∧ result kernel 65536 0 1 = none ∧
      result (erase contract kernel) 65536 0 1 = some 0 := by
  refine ⟨by decide, ?_, ?_⟩
  · rw [kernel_run, if_neg (by decide)]
  · rw [erase_contract]; decide +kernel

/-! ## The IR programs -/

def va : Expr := .var "a"
def vb : Expr := .var "b"
def vm : Expr := .var "m"

/-- `(a * b + a) % select(m == 0, 1, m)`: the divisor with the guard that `Ir.Expr.nonZero`
asks for. -/
def valueExpr : Expr := .rem (.add (.mul va vb) va) (.select .eq vm (.lit 0) (.lit 1) vm)

/-- `rest` if `x < n`, else `0`. -/
def ifBelow (x : Expr) (n : BitVec 32) (rest : Expr) : Expr := .select .lt x (.lit n) rest (.lit 0)

/-- `rest` if `x ≠ 0`, else `0`. -/
def ifNonZero (x : Expr) (rest : Expr) : Expr := .select .eq x (.lit 0) (.lit 0) rest

/-- A program of the three parameters. -/
def arr3 (body : List Ir.Stmt) (results : List Expr) : ArrayProgram :=
  { params := ["a", "b", "m"], body := body, results := results }

/-- `[value, ok]` with `r` the value and `ok` the conjunction of the checks: `[0, 0]` unless
`ok`. -/
def withChecks (ok : Expr) : ArrayProgram :=
  arr3 [.decl "r" valueExpr, .decl "ok" ok]
    [.select .eq (.var "ok") (.lit 0) (.lit 0) (.var "r"), .var "ok"]

/-- All six checks of `kernel`, in its order. -/
def irChecked : ArrayProgram :=
  withChecks (ifBelow va 65536 (ifBelow vb 65536 (ifNonZero vm (ifBelow vm 65537
    (ifNonZero vm (ifBelow (.var "r") 65536 (.lit 1)))))))

/-- The four validating checks of `erase [] kernel`. -/
def irBoundary : ArrayProgram :=
  withChecks (ifBelow va 65536 (ifBelow vb 65536 (ifNonZero vm (ifBelow vm 65537 (.lit 1)))))

/-- No check, as `erase contract kernel`: `[value, 1]`. -/
def irErased : ArrayProgram := arr3 [] [valueExpr, .lit 1]

/-- The erased program with the bare parameter as the divisor. -/
def irUnguarded : ArrayProgram := arr3 [] [.rem (.add (.mul va vb) va) vm, .lit 1]

/-- The three programs pass the check before lowering. -/
theorem programs_checked :
    irChecked.checked = true ∧ irBoundary.checked = true ∧ irErased.checked = true := by
  decide +kernel

/-- **The IR rejects the remainder by the bare parameter**: the evidence `NonZero m` cannot reach
the lowering, so the guard `select(m == 0, 1, m)` stays in all three programs. -/
theorem unguarded_rejected : irUnguarded.checked = false := by
  decide +kernel

/-- The value with the divisor guard of the IR programs. -/
def guardedValue (a b m : BitVec 32) : BitVec 32 := (a * b + a) % (if m = 0 then 1 else m)

theorem guardedValue_of_nonZero {a b m : BitVec 32} (h : NonZero m) :
    guardedValue a b m = kernelValue a b m := by
  unfold guardedValue kernelValue
  rw [if_neg h]

/-- The words of the kernel's result. -/
def kernelWords (a b m : BitVec 32) : List (BitVec 32) :=
  checkedWords (if Accepts a b m then some (kernelValue a b m) else none)

/-- The comparison of the IR with a literal bound is the property `Below`. -/
theorem ult_lit (x : BitVec 32) :
    x.ult (BitVec.ofNat 32 65536) = decide (Below 65536 x) ∧
      x.ult (BitVec.ofNat 32 65537) = decide (Below 65537 x) := ⟨rfl, rfl⟩

/-- **`index_checked` returns the words of the checked kernel's result**, on every argument. -/
theorem irChecked_eval (a b m : BitVec 32) :
    irChecked.eval [a, b, m] = some (checkedWords (result kernel a b m)) := by
  rw [kernel_run]
  have e1 := fun x => (ult_lit x).1
  have e2 := fun x => (ult_lit x).2
  have hr : Below 65536 a → Below 65536 b → ¬ m = 0#32 → Below 65537 m →
      Below 65536 ((a * b + a) % m) := fun h1 h2 h3 h4 => (kernelValue_exact ⟨h1, h2, h3, h4⟩).2
  by_cases h1 : Below 65536 a <;> by_cases h2 : Below 65536 b <;> by_cases h3 : m = 0#32 <;>
    by_cases h4 : Below 65537 m <;>
    simp [irChecked, withChecks, arr3, ArrayProgram.eval, paramEnv, execStmts, Ir.Stmt.exec,
      Expr.eval, Ir.Env.lookup, CmpOp.apply, valueExpr, ifBelow, ifNonZero, va, vb, vm,
      e1, e2, Accepts, NonZero, checkedWords, kernelValue, h1, h2, h3, h4, hr]

/-- **`index_boundary` returns the same words**, on every argument. -/
theorem irBoundary_eval (a b m : BitVec 32) :
    irBoundary.eval [a, b, m] = some (checkedWords (result kernel a b m)) := by
  rw [kernel_run]
  have e1 := fun x => (ult_lit x).1
  have e2 := fun x => (ult_lit x).2
  by_cases h1 : Below 65536 a <;> by_cases h2 : Below 65536 b <;> by_cases h3 : m = 0#32 <;>
    by_cases h4 : Below 65537 m <;>
    simp [irBoundary, withChecks, arr3, ArrayProgram.eval, paramEnv, execStmts, Ir.Stmt.exec,
      Expr.eval, Ir.Env.lookup, CmpOp.apply, valueExpr, ifBelow, ifNonZero, va, vb, vm,
      e1, e2, Accepts, NonZero, checkedWords, kernelValue, h1, h2, h3, h4]

/-- **`index_erased` returns the guarded value and `1`**, on every argument. -/
theorem irErased_eval (a b m : BitVec 32) :
    irErased.eval [a, b, m] = some [guardedValue a b m, 1] := by
  simp [irErased, arr3, ArrayProgram.eval, paramEnv, execStmts, Expr.eval, Ir.Env.lookup,
    CmpOp.apply, valueExpr, va, vb, vm, guardedValue]

/-- **`index_erased` returns the words of the contract-erased kernel's result where `m ≠ 0`**;
at `m = 0` the model's `%` gives the dividend and the guarded divisor of the IR gives `0`. -/
theorem irErased_model {a b m : BitVec 32} (h : NonZero m) :
    irErased.eval [a, b, m] = some (checkedWords (result (erase contract kernel) a b m)) := by
  rw [irErased_eval, contract_erased_run, guardedValue_of_nonZero h]
  rfl

/-- At `m = 0` they differ: the model program returns `(a * b + a) % 0 = 5` on `(5, 0, 0)` and
`index_erased` returns `5 % 1 = 0`. -/
theorem irErased_model_differs :
    result (erase contract kernel) 5 0 0 = some 5 ∧ irErased.eval [5, 0, 0] = some [0, 1] := by
  refine ⟨?_, by decide +kernel⟩
  rw [contract_erased_run]; decide +kernel

/-- **Erasing the checks at the uses changes nothing, on every argument.** -/
theorem boundary_agrees (a b m : BitVec 32) : irBoundary.eval [a, b, m] = irChecked.eval [a, b, m] := by
  rw [irBoundary_eval, irChecked_eval]

/-- **Erasing every check changes nothing under the contract.** -/
theorem erased_agrees {a b m : BitVec 32} (h : Accepts a b m) :
    irErased.eval [a, b, m] = irChecked.eval [a, b, m] := by
  rw [irErased_eval, irChecked_eval, kernel_run, if_pos h, guardedValue_of_nonZero h.2.2.1]
  rfl

/-- **Outside the contract the erased program differs**: on `(65536, 0, 1)` the checked and
boundary programs return `[0, 0]` (rejected) and the erased one `[0, 1]` (accepted). -/
theorem erased_differs :
    irChecked.eval [65536, 0, 1] = some [0, 0] ∧ irBoundary.eval [65536, 0, 1] = some [0, 0] ∧
      irErased.eval [65536, 0, 1] = some [0, 1] := by
  decide +kernel

/-! ## Rust and WGSL -/

/-- **The Rust and WGSL functions**: `index_boundary` equals `index_checked` on every argument,
and `index_erased` equals it on every argument that satisfies the contract
(`OverflowPolicy.rustArray_eval`, `OverflowPolicy.wgslArray_eval`: the ASTs of the checked
lowerings return what the programs return). -/
theorem targets_agree (a b m : BitVec 32) :
    (rustArrayOf "index_boundary" irBoundary).eval [a, b, m] =
        (rustArrayOf "index_checked" irChecked).eval [a, b, m] ∧
      (wgslArrayOf "index_boundary" irBoundary).eval [a, b, m] =
        (wgslArrayOf "index_checked" irChecked).eval [a, b, m] ∧
      (Accepts a b m →
        (rustArrayOf "index_erased" irErased).eval [a, b, m] =
            (rustArrayOf "index_checked" irChecked).eval [a, b, m] ∧
          (wgslArrayOf "index_erased" irErased).eval [a, b, m] =
            (wgslArrayOf "index_checked" irChecked).eval [a, b, m]) := by
  simp only [rustArray_eval _ _ programs_checked.1, rustArray_eval _ _ programs_checked.2.1,
    rustArray_eval _ _ programs_checked.2.2, wgslArray_eval _ _ programs_checked.1,
    wgslArray_eval _ _ programs_checked.2.1, wgslArray_eval _ _ programs_checked.2.2]
  exact ⟨boundary_agrees a b m, boundary_agrees a b m, fun h => ⟨erased_agrees h, erased_agrees h⟩⟩

/-- **The Rust and WGSL functions differ outside the contract**, on `(65536, 0, 1)`. -/
theorem targets_differ :
    (rustArrayOf "index_checked" irChecked).eval [65536, 0, 1] = some [0, 0] ∧
      (rustArrayOf "index_erased" irErased).eval [65536, 0, 1] = some [0, 1] ∧
      (wgslArrayOf "index_checked" irChecked).eval [65536, 0, 1] = some [0, 0] ∧
      (wgslArrayOf "index_erased" irErased).eval [65536, 0, 1] = some [0, 1] := by
  simp only [rustArray_eval _ _ programs_checked.1, rustArray_eval _ _ programs_checked.2.2,
    wgslArray_eval _ _ programs_checked.1, wgslArray_eval _ _ programs_checked.2.2]
  exact ⟨erased_differs.1, erased_differs.2.2, erased_differs.1, erased_differs.2.2⟩

/-- No `+` or `*` of the WGSL functions is a const-expression. -/
theorem wgsl_noConstArith :
    (wgslArrayOf "index_checked" irChecked).noConstArith = true ∧
      (wgslArrayOf "index_boundary" irBoundary).noConstArith = true ∧
      (wgslArrayOf "index_erased" irErased).noConstArith = true :=
  ⟨wgslArray_noConstArith _ _ programs_checked.1, wgslArray_noConstArith _ _ programs_checked.2.1,
    wgslArray_noConstArith _ _ programs_checked.2.2⟩

/-- The functions, by name. -/
def arrayFns : List (String × ArrayProgram) := [
  ("index_checked", irChecked),
  ("index_boundary", irBoundary),
  ("index_erased", irErased)]

end RefinedValues
