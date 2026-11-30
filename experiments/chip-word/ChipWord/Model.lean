import IntegerPrng.Model
import Evidentc.Ir
import Std.Tactic.BVDecide

/-!
# The xorshift32 chip word

From a seed, the xorshift32 step (`IntegerPrng.step`, shifts 13, 17, 5) is applied 32
times. The chip word has, as bit `31 - k`, the most significant bit of the `(k + 1)`-th
state, for `k < 32`:

```
chips seed   = Σ_{k<32} msb(step^(k+1) seed) << (31 - k)
state32 seed = step^32 seed
```

The terms of the sum occupy distinct bits, so the sum is written with `|||`.

`chipWordProgram` and `state32Program` are straight-line programs (`Evidentc.Ir`) with the
parameter `seed`. Both run the operations of `IntegerPrng.xorshift32` 32 times on a
variable `x`; the chip-word program also shifts the most significant bit of each new state
into a variable `w` (`w = (w << 1) ^ (x >> 31)`). `state32Program_eval` proves that the
second returns `state32 seed` on every seed. `chipWordProgram_eval` proves that the first
returns `chips seed` on every seed; its last step (`wAcc_eq_chips`) uses `bv_decide`, so it
trusts the Lean compiler through `Lean.ofReduceBool`.
-/

namespace ChipWord

open Evidentc IntegerPrng

/-! ## Reference -/

/-- `step` applied `n` times. -/
def stepN : Nat → BitVec 32 → BitVec 32
  | 0, x => x
  | n + 1, x => step (stepN n x)

/-- The most significant bit of `x`, as the word `0` or `1`. -/
def msbWord (x : BitVec 32) : BitVec 32 := (BitVec.ofBool x.msb).setWidth 32

/-- `Σ_{k<n} msb(step^(k+1) seed) << (31 - k)`. -/
def chipSum (seed : BitVec 32) : Nat → BitVec 32
  | 0 => 0
  | k + 1 => chipSum seed k ||| (msbWord (stepN (k + 1) seed) <<< (31 - k))

/-- The chip word of `seed`. -/
def chips (seed : BitVec 32) : BitVec 32 := chipSum seed 32

/-- The state after the 32 steps of a chip word. -/
def state32 (seed : BitVec 32) : BitVec 32 := stepN 32 seed

/-- The known vectors, by evaluation in the kernel. -/
theorem chips_vectors :
    chips 0xd5976a94 = 0x5b8ee2c9 ∧ state32 0xd5976a94 = 0xb66351fb ∧
      chips 0xb66351fb = 0x41648457 := by
  decide

/-! ## The straight-line programs -/

open Ir in
/-- One operation of the model on the variable `x`. -/
def opStmt : Op → Stmt
  | .xorShl k => .assign "x" (.xor (.var "x") (.shl (.var "x") k))
  | .xorShr k => .assign "x" (.xor (.var "x") (.shr (.var "x") k))

/-- One xorshift32 step on `x`: the operations of `IntegerPrng.xorshift32`. -/
def stepStmts : List Ir.Stmt := xorshift32.map opStmt

open Ir in
/-- One step, then the most significant bit of the new state shifted into `w`. -/
def chipStmts : List Stmt :=
  stepStmts ++ [.assign "w" (.xor (.shl (.var "w") 1) (.shr (.var "x") 31))]

open Ir in
/-- The chip word: 32 times `chipStmts`, returning `w`. -/
def chipWordProgram : Program where
  params := ["seed"]
  body := [.decl "x" (.var "seed"), .decl "w" (.lit 0)] ++ (List.replicate 32 chipStmts).flatten
  result := .var "w"

open Ir in
/-- The state after 32 steps: 32 times `stepStmts`, returning `x`. -/
def state32Program : Program where
  params := ["seed"]
  body := [.decl "x" (.var "seed")] ++ (List.replicate 32 stepStmts).flatten
  result := .var "x"

theorem chipWordProgram_checked : chipWordProgram.checked = true := by decide

theorem state32Program_checked : state32Program.checked = true := by decide

/-! ## Equivalence -/

open Ir in
/-- The environment of `state32Program` after `x` is declared. -/
def envX (x seed : BitVec 32) : Env := [("x", true, x), ("seed", false, seed)]

open Ir in
/-- The environment of `chipWordProgram` after `x` and `w` are declared. -/
def envW (w x seed : BitVec 32) : Env := [("w", true, w), ("x", true, x), ("seed", false, seed)]

theorem stepStmts_envX (x seed : BitVec 32) :
    Ir.execStmts (envX x seed) stepStmts = some (envX (step x) seed) := by
  rw [step_eq]; rfl

theorem chipStmts_envW (w x seed : BitVec 32) :
    Ir.execStmts (envW w x seed) chipStmts =
      some (envW ((w <<< 1) ^^^ (step x >>> 31)) (step x) seed) := by
  rw [step_eq]; rfl

/-- The value of `w` after `n` rounds of `chipStmts` from `w = 0`, `x = seed`. -/
def wAcc (seed : BitVec 32) : Nat → BitVec 32
  | 0 => 0
  | n + 1 => (wAcc seed n <<< 1) ^^^ (stepN (n + 1) seed >>> 31)

theorem stepLoop (seed : BitVec 32) (n : Nat) :
    Ir.execStmts (envX seed seed) (List.replicate n stepStmts).flatten =
      some (envX (stepN n seed) seed) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ', List.flatten_append, Ir.execStmts_append, ih,
      Option.some_bind, List.flatten_singleton, stepStmts_envX]
    rfl

theorem chipLoop (seed : BitVec 32) (n : Nat) :
    Ir.execStmts (envW 0 seed seed) (List.replicate n chipStmts).flatten =
      some (envW (wAcc seed n) (stepN n seed) seed) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ', List.flatten_append, Ir.execStmts_append, ih,
      Option.some_bind, List.flatten_singleton, chipStmts_envW]
    rfl

/-- The shift-and-xor accumulation equals the reference sum, for every seed. The states
`stepN k seed` are atoms for `bv_decide`, so this holds for any 32 words in their place. -/
theorem wAcc_eq_chips (seed : BitVec 32) : wAcc seed 32 = chips seed := by
  simp only [wAcc, chips, chipSum, msbWord]
  bv_decide

/-- The state program returns `state32 seed` on every seed. -/
theorem state32Program_eval (seed : BitVec 32) :
    state32Program.eval [seed] = some (state32 seed) := by
  have hp : state32Program.params.Nodup ∧ [seed].length = state32Program.params.length :=
    ⟨by decide, rfl⟩
  have hb : state32Program.body =
      [.decl "x" (.var "seed")] ++ (List.replicate 32 stepStmts).flatten := rfl
  have h0 : Ir.execStmts (Ir.paramEnv ["seed"] [seed]) [.decl "x" (.var "seed")] =
      some (envX seed seed) := rfl
  have hq : state32Program.params = ["seed"] := rfl
  have hr : state32Program.result = .var "x" := rfl
  rw [Ir.Program.eval, if_pos hp, hb, hq, hr]
  rw [Ir.execStmts_append, h0, Option.some_bind, stepLoop, state32]
  exact rfl

/-- The chip-word program returns `chips seed` on every seed. -/
theorem chipWordProgram_eval (seed : BitVec 32) :
    chipWordProgram.eval [seed] = some (chips seed) := by
  have hp : chipWordProgram.params.Nodup ∧ [seed].length = chipWordProgram.params.length :=
    ⟨by decide, rfl⟩
  have hb : chipWordProgram.body = [.decl "x" (.var "seed"), .decl "w" (.lit 0)] ++
      (List.replicate 32 chipStmts).flatten := rfl
  have h0 : Ir.execStmts (Ir.paramEnv ["seed"] [seed])
      [.decl "x" (.var "seed"), .decl "w" (.lit 0)] = some (envW 0 seed seed) := rfl
  have hq : chipWordProgram.params = ["seed"] := rfl
  have hr : chipWordProgram.result = .var "w" := rfl
  rw [Ir.Program.eval, if_pos hp, hb, hq, hr]
  rw [Ir.execStmts_append, h0, Option.some_bind, chipLoop, ← wAcc_eq_chips]
  exact rfl

end ChipWord
