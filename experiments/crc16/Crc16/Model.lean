import Crc16.Ir
import Std.Tactic.BVDecide

/-!
# CRC-16/CCITT-FALSE over a 16-bit magic and a 32-bit id

The reference is the textbook bitwise CRC: width 16, polynomial `0x1021`, initial value
`0xFFFF`, no reflection of input or output, final xor `0`. Each byte is xored into the
high byte of the register, then the register is shifted left eight times, xoring in the
polynomial whenever the bit shifted out is set. `crc16_check` checks the standard check
value `0x29B1` over the ASCII bytes of `"123456789"`.

The kernel computes the CRC over six bytes: the low 16 bits of `magic`, then the 32 bits of
`id`, both big-endian (`magicIdBytes`). The result is returned in the low 16 bits of a
`u32`; the high 16 bits are zero (`crcMagicId`).

`crcProgram` is the straight-line IR program for it. Per byte it uses the well-known
branch-free form of the same update (`stepU32`), on `u32` values whose high bits are kept
zero by shift masks. `crcProgram_eval` proves that the program returns `crcMagicId` on
every input. Its proof uses `bv_decide` (lemmas `stepU32_eq` and `bytes_eq`), so it trusts
the Lean compiler through `Lean.ofReduceBool`.
-/

namespace Crc16

/-! ## Reference -/

/-- One iteration of the inner loop: shift left by one, and xor the polynomial `0x1021`
if the bit shifted out was set. -/
def bitStep (crc : BitVec 16) : BitVec 16 :=
  if crc.msb then (crc <<< 1) ^^^ 0x1021 else crc <<< 1

/-- `n` iterations of the inner loop. -/
def bitSteps : Nat → BitVec 16 → BitVec 16
  | 0, crc => crc
  | n + 1, crc => bitSteps n (bitStep crc)

/-- One byte: xor it into the high byte of the register, then eight iterations. -/
def byteStep (crc : BitVec 16) (byte : BitVec 8) : BitVec 16 :=
  bitSteps 8 (crc ^^^ (byte.setWidth 16 <<< 8))

/-- CRC-16/CCITT-FALSE: initial value `0xFFFF`, no reflection, final xor `0`. -/
def crc16 (bytes : List (BitVec 8)) : BitVec 16 :=
  bytes.foldl byteStep 0xFFFF

set_option maxRecDepth 100000 in
/-- The standard check value of CRC-16/CCITT-FALSE over the ASCII string `"123456789"`. -/
theorem crc16_check :
    crc16 ([0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39] : List (BitVec 8)) = 0x29B1 := by
  decide

/-- The six input bytes: the low 16 bits of `magic`, then `id`, each big-endian. -/
def magicIdBytes (magic id : BitVec 32) : List (BitVec 8) :=
  [magic.extractLsb' 8 8, magic.extractLsb' 0 8,
   id.extractLsb' 24 8, id.extractLsb' 16 8, id.extractLsb' 8 8, id.extractLsb' 0 8]

/-- The kernel's specification: the CRC of `magicIdBytes magic id`, in the low 16 bits. -/
def crcMagicId (magic id : BitVec 32) : BitVec 32 :=
  (crc16 (magicIdBytes magic id)).setWidth 32

/-! ## The straight-line program -/

/-- The byte of `x` whose lowest bit is bit `24 - s`, as `(x << s) >> 24` (`x >> 24` if
`s = 0`). -/
def byteOf (x : BitVec 32) (s : Nat) : BitVec 32 :=
  if s = 0 then x >>> 24 else (x <<< s) >>> 24

open Ir in
/-- `byteOf` of the variable `src`, as an IR expression. -/
def byteExpr (src : String) (s : Nat) : Expr :=
  if s = 0 then .shr (.var src) 24 else .shr (.shl (.var src) s) 24

open Ir in
/-- The update of the register `c` by the byte `b`, through the variable `x`. The first
byte declares `x`; later bytes assign to it.

```
x = (c >> 8) ^ b;
x = x ^ (x >> 4);
c = ((c << 24) >> 16) ^ ((x << 28) >> 16) ^ (x << 5) ^ x;
```
-/
def byteStmts (first : Bool) (b : Expr) : List Stmt :=
  let x0 := Expr.xor (.shr (.var "c") 8) b
  [if first then .decl "x" x0 else .assign "x" x0,
   .assign "x" (.xor (.var "x") (.shr (.var "x") 4)),
   .assign "c" (.xor (.xor (.shr (.shl (.var "c") 24) 16) (.shr (.shl (.var "x") 28) 16))
     (.xor (.shl (.var "x") 5) (.var "x")))]

open Ir in
/-- The kernel as a straight-line program with parameters `magic` and `id`. -/
def crcProgram : Program where
  params := ["magic", "id"]
  body := [.decl "c" (.lit 0xFFFF)] ++
    byteStmts true (byteExpr "magic" 16) ++ byteStmts false (byteExpr "magic" 24) ++
    byteStmts false (byteExpr "id" 0) ++ byteStmts false (byteExpr "id" 8) ++
    byteStmts false (byteExpr "id" 16) ++ byteStmts false (byteExpr "id" 24)
  result := .var "c"

theorem crcProgram_checked : crcProgram.checked = true := by decide

/-! ## Equivalence -/

/-- The value of `x` after `byteStmts`, on `u32` values. -/
def xU32 (c b : BitVec 32) : BitVec 32 :=
  let x := (c >>> 8) ^^^ b
  x ^^^ (x >>> 4)

/-- The value of `c` after `byteStmts`, on `u32` values. -/
def stepU32 (c b : BitVec 32) : BitVec 32 :=
  let x := xU32 c b
  (((c <<< 24) >>> 16) ^^^ ((x <<< 28) >>> 16)) ^^^ ((x <<< 5) ^^^ x)

open Ir in
theorem execStmts_append (env : Env) (l₁ l₂ : List Stmt) :
    execStmts env (l₁ ++ l₂) = (execStmts env l₁).bind (execStmts · l₂) := by
  induction l₁ generalizing env with
  | nil => rfl
  | cons s l₁ ih =>
    simp only [List.cons_append, execStmts, Option.bind_eq_bind]
    cases Stmt.exec env s with
    | none => rfl
    | some env' => exact ih env'

open Ir in
/-- The environment after `c` is declared. -/
def env0 (c magic id : BitVec 32) : Env := [("c", true, c), ("magic", false, magic), ("id", false, id)]

open Ir in
/-- The environment after `x` is declared. -/
def env1 (x c magic id : BitVec 32) : Env :=
  [("x", true, x), ("c", true, c), ("magic", false, magic), ("id", false, id)]

open Ir in
theorem byteStmts_first (c m i : BitVec 32) (b : Expr) :
    execStmts (env0 c m i) (byteStmts true b) =
      (Expr.eval (env0 c m i) b).map fun v => env1 (xU32 c v) (stepU32 c v) m i := by
  simp only [byteStmts, ite_true, execStmts, Stmt.exec, Expr.eval, Option.bind_eq_bind]
  rcases h : Expr.eval (env0 c m i) b with _ | v
  · simp [h]
  · simp [h, env0, env1, Env.lookup, Env.set, xU32, stepU32]

open Ir in
theorem byteStmts_next (x c m i : BitVec 32) (b : Expr) :
    execStmts (env1 x c m i) (byteStmts false b) =
      (Expr.eval (env1 x c m i) b).map fun v => env1 (xU32 c v) (stepU32 c v) m i := by
  simp only [byteStmts, Bool.false_eq_true, ite_false, execStmts, Stmt.exec, Expr.eval,
    Option.bind_eq_bind]
  rcases h : Expr.eval (env1 x c m i) b with _ | v
  · simp [h, env1, Env.lookup]
  · simp [h, env1, Env.lookup, Env.set, xU32, stepU32]

theorem byteExpr_env0 (c m i : BitVec 32) (s : Nat) :
    Ir.Expr.eval (env0 c m i) (byteExpr "magic" s) = some (byteOf m s) := by
  unfold byteExpr byteOf; split <;> rfl

theorem byteExpr_env1_magic (x c m i : BitVec 32) (s : Nat) :
    Ir.Expr.eval (env1 x c m i) (byteExpr "magic" s) = some (byteOf m s) := by
  unfold byteExpr byteOf; split <;> rfl

theorem byteExpr_env1_id (x c m i : BitVec 32) (s : Nat) :
    Ir.Expr.eval (env1 x c m i) (byteExpr "id" s) = some (byteOf i s) := by
  unfold byteExpr byteOf; split <;> rfl

/-- The program returns the branch-free update applied byte by byte. -/
theorem crcProgram_eval_stepU32 (magic id : BitVec 32) :
    crcProgram.eval [magic, id] = some
      (stepU32 (stepU32 (stepU32 (stepU32 (stepU32 (stepU32 0xFFFF
        (byteOf magic 16)) (byteOf magic 24))
        (byteOf id 0)) (byteOf id 8)) (byteOf id 16)) (byteOf id 24)) := by
  have h0 : Ir.execStmts (Ir.paramEnv ["magic", "id"] [magic, id]) [.decl "c" (.lit 0xFFFF)] =
      some (env0 0xFFFF magic id) := rfl
  simp only [crcProgram, Ir.Program.eval, execStmts_append, h0, Option.some_bind,
    byteStmts_first, byteStmts_next, byteExpr_env0, byteExpr_env1_magic, byteExpr_env1_id,
    Option.map_some', Option.bind_eq_bind]
  rfl

/-- The branch-free update equals the bitwise one on every register and byte. By
`bv_decide` over the 24 input bits. -/
theorem stepU32_eq (crc : BitVec 16) (b : BitVec 8) :
    (byteStep crc b).setWidth 32 = stepU32 (crc.setWidth 32) (b.setWidth 32) := by
  simp only [byteStep, bitSteps, bitStep, stepU32, xU32]
  bv_decide

/-- The bytes, as the shift masks of `byteExpr`. By `bv_decide`. -/
theorem bytes_eq (x : BitVec 32) :
    (x.extractLsb' 0 8).setWidth 32 = (x <<< 24) >>> 24 ∧
    (x.extractLsb' 8 8).setWidth 32 = (x <<< 16) >>> 24 ∧
    (x.extractLsb' 16 8).setWidth 32 = (x <<< 8) >>> 24 ∧
    (x.extractLsb' 24 8).setWidth 32 = x >>> 24 := by
  bv_decide

/-- The straight-line program returns the reference CRC on every input. -/
theorem crcProgram_eval (magic id : BitVec 32) :
    crcProgram.eval [magic, id] = some (crcMagicId magic id) := by
  rw [crcProgram_eval_stepU32]
  simp only [byteOf, if_pos, Nat.reduceEqDiff, if_false, if_true]
  obtain ⟨m0, m1, -, -⟩ := bytes_eq magic
  obtain ⟨i0, i1, i2, i3⟩ := bytes_eq id
  simp only [crcMagicId, crc16, magicIdBytes, List.foldl, stepU32_eq, m0, m1, i0, i1, i2, i3]
  rfl

end Crc16
