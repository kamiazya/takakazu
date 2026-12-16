import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# A guarded division and remainder of a nine-parameter mix

A test fixture for three constructs of the lowerings of `Evidentc.Ir`
(`Evidentc.Ir.RustLower`, `Evidentc.Ir.WgslLower`), all in one function, `guarded_div_rem`:

* nine `u32` parameters, `a0` to `a7` and `d`;
* `/` and `%` by a divisor guarded with a choice, `select(d, 1u, d == 0u)` in WGSL and
  `if d == 0 { 1 } else { d }` in Rust: the IR accepts `/` and `%` only by a divisor that is
  non-zero by its form (`Evidentc.Ir.Expr.nonZero`), so a divisor of 0 is read as 1;
* an array result, `[u32; 2]` in Rust and `array<u32, 2>` in WGSL: the quotient and the
  remainder.

The eight words are mixed with `+`, `-`, `*` (all modulo 2^32), `&` and `^`, each pair by
another operation, so that a swap of two parameters changes the value.

`divRem` is the value model: a division with remainder of `mix` by `d`, and, for `d = 0`, the
quotient `mix` and the remainder 0 (a division by 1). `program` is the IR program
(`Evidentc.Ir.ArrayProgram`); `program_eval` proves that it returns `divRem` on every input,
and `rust_eval` and `wgsl_eval` compose it with the lowering theorems of `Evidentc.Ir`.
`divRem_toNat` restates the model on natural numbers for `d ≠ 0`. No proof uses `bv_decide`,
so none trusts `Lean.ofReduceBool`.
-/

namespace Constructs.GuardedDiv

open Evidentc

/-! ## Value model -/

/-- The nine arguments. -/
structure Args where
  a0 : BitVec 32
  a1 : BitVec 32
  a2 : BitVec 32
  a3 : BitVec 32
  a4 : BitVec 32
  a5 : BitVec 32
  a6 : BitVec 32
  a7 : BitVec 32
  d : BitVec 32
  deriving Repr, DecidableEq

/-- The arguments in the order of the parameters. -/
def Args.words (x : Args) : List (BitVec 32) :=
  [x.a0, x.a1, x.a2, x.a3, x.a4, x.a5, x.a6, x.a7, x.d]

/-- The mix of the eight words: `(a0 + a1) ^ (a2 - a3) ^ (a4 * a5) ^ (a6 & a7)`, modulo
2^32. -/
def mix (x : Args) : BitVec 32 :=
  ((x.a0 + x.a1) ^^^ (x.a2 - x.a3)) ^^^ ((x.a4 * x.a5) ^^^ (x.a6 &&& x.a7))

/-- The quotient and the remainder of `mix` by `d`; a divisor of 0 is read as 1. -/
def divRem (x : Args) : List (BitVec 32) :=
  if x.d = 0 then [mix x, 0] else [mix x / x.d, mix x % x.d]

/-- Known values, by evaluation in the kernel: the divisor 0 (read as 1), 1, 7 and the largest
word, on a mix that wraps around in `+`, `-` and `*`. -/
theorem reference_vectors :
    divRem ⟨1, 2, 3, 4, 5, 6, 7, 8, 0⟩ = [0xffffffe2, 0] ∧
      divRem ⟨1, 2, 3, 4, 5, 6, 7, 8, 1⟩ = [0xffffffe2, 0] ∧
      divRem ⟨1, 2, 3, 4, 5, 6, 7, 8, 7⟩ = [0x24924920, 2] ∧
      divRem ⟨0xffffffff, 0xffffffff, 0, 1, 0x10000, 0x10000, 0xffffffff, 0xffffffff,
        0xffffffff⟩ = [0, 0xfffffffe] ∧
      divRem ⟨0xffffffff, 0xffffffff, 0, 1, 0x10000, 0x10000, 0xffffffff, 0xffffffff, 0⟩ =
        [0xfffffffe, 0] := by
  decide

/-- For a non-zero divisor, the two words are the quotient and the remainder of the natural
numbers. -/
theorem divRem_toNat (x : Args) (h : x.d ≠ 0) :
    (divRem x).map BitVec.toNat = [(mix x).toNat / x.d.toNat, (mix x).toNat % x.d.toNat] := by
  rw [divRem, if_neg h]
  simp [BitVec.toNat_udiv, BitVec.toNat_umod]

/-! ## IR program -/

open Ir in
/-- `if d == 0 then 1 else d`: non-zero by its form (`Ir.Expr.nonZero`). -/
def divisor : Expr := .select .eq (.var "d") (.lit 0) (.lit 1) (.var "d")

open Ir in
/-- The mix in a variable `t`, then its quotient and remainder by the guarded divisor. -/
def program : ArrayProgram where
  params := ["a0", "a1", "a2", "a3", "a4", "a5", "a6", "a7", "d"]
  body := [
    .decl "t" (.xor (.xor (.add (.var "a0") (.var "a1")) (.sub (.var "a2") (.var "a3")))
      (.xor (.mul (.var "a4") (.var "a5")) (.and (.var "a6") (.var "a7"))))]
  results := [.div (.var "t") divisor, .rem (.var "t") divisor]

theorem program_checked : program.checked = true := by decide

/-- The program returns `divRem` on every input. -/
theorem program_eval (x : Args) : program.eval x.words = some (divRem x) := by
  have hp : program.params.Nodup ∧ x.words.length = program.params.length :=
    ⟨by decide, rfl⟩
  rw [Ir.ArrayProgram.eval, if_pos hp]
  rcases x with ⟨a0, a1, a2, a3, a4, a5, a6, a7, d⟩
  by_cases h0 : d = 0
  · subst h0
    simp [program, divisor, divRem, mix, Args.words, Ir.paramEnv, Ir.execStmts,
      Ir.Stmt.exec, Ir.Expr.eval, Ir.Env.lookup, Ir.CmpOp.apply]
  · -- The same hypothesis, with the literal in the form that simp leaves in the choice.
    have h0' : ¬d = 0#32 := h0
    rw [divRem, if_neg h0]
    simp [program, divisor, mix, Args.words, h0', Ir.paramEnv, Ir.execStmts,
      Ir.Stmt.exec, Ir.Expr.eval, Ir.Env.lookup, Ir.CmpOp.apply]

/-! ## Rust and WGSL -/

def fnName : String := "guarded_div_rem"

/-- The Rust AST: nine `u32` parameters, the result `[u32; 2]`. -/
def rust : Rust.ArrayFnDef := program.toRust fnName

/-- The WGSL AST: nine `u32` parameters, the result `array<u32, 2>`. -/
def wgsl : Wgsl.ArrayFnDef := program.toWgsl fnName

theorem program_toRust? : program.toRust? fnName = .ok rust := by
  unfold Ir.ArrayProgram.toRust?
  rw [if_pos program_checked]
  rfl

theorem program_toWgsl? : program.toWgsl? fnName = .ok wgsl := by
  unfold Ir.ArrayProgram.toWgsl?
  rw [if_pos program_checked]
  rfl

/-- The Rust function `guarded_div_rem` returns `divRem` on every input. -/
theorem rust_eval (x : Args) : rust.eval x.words = some (divRem x) := by
  rw [program.toRust?_eval fnName rust program_toRust?, program_eval]

/-- The WGSL function `guarded_div_rem` returns `divRem` on every input. -/
theorem wgsl_eval (x : Args) : wgsl.eval x.words = some (divRem x) := by
  rw [program.toWgsl?_eval fnName wgsl program_toWgsl?, program_eval]

end Constructs.GuardedDiv
