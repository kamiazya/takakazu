import Decimal.Fixed
import OverflowPolicy.Kernel
import Evidentc.Ir.U64

/-!
# Decimal fixed-point operations as programs of the `u32` IR

The stored word is an `i32`, held as its two's complement bits in a `u32` (the convention of
`experiments/overflow-policy`), and the two formats are `dec2 = ⟨32, 2⟩` (hundredths, values
from `-21474836.48` to `21474836.47`) and `dec4 = ⟨32, 4⟩`. A checked result is the two words
`[value, ok]` of `OverflowPolicy.checkedWords`: `[v, 1]` for `some v` and `[0, 0]` for `none`.
The IR has only `u32` operations; WGSL has no 64-bit integer, so nothing here uses one.

* `decAdd` is `OverflowPolicy.i32CheckedAdd`, the checked `i32` sum, unchanged. `decAdd_eval`
  proves that it computes `Format.add` on every pair of words, for every scale.
* `decMul d` multiplies the magnitudes into a 64-bit product in two words
  (`Evidentc.Ir.U64.mulHiExpr`), divides it by `d = 10^s ≤ 2^16` by long division in base
  `2^16` (four `u32` divisions, each of a value below `d · 2^16`), rounds the quotient to
  nearest, ties to even, from the remainder, checks that the rounded magnitude fits the sign's
  half of the range, and applies the sign. Rounding the magnitude to nearest-even and then
  applying the sign is nearest-even on the signed product, since that rounding is symmetric.
* `decDown d` rescales to a scale smaller by `d = 10^k` (`dec4` to `dec2` for `d = 100`): one
  `u32` division of the magnitude, rounded to nearest, ties to even. It cannot fail.
* `decUp d` rescales to a scale larger by `d`: the wrapping product `x · d`, accepted when the
  magnitude is at most `⌊(2^31 - 1) / d⌋`.

That `decMul 100`, `decDown 100` and `decUp 100` compute `Format.mul` and `Format.rescale` is
tested on vectors (`generate vectors` fails otherwise) and decided by the kernel on the
arguments of `known` (`programs_known`), not proven for every argument.
The lowerings to Rust and WGSL are those of the evidentc library, so
`OverflowPolicy.rustArray_eval` and `OverflowPolicy.wgslArray_eval` (instances of
`Ir.ArrayProgram.toRust?_eval` and `toWgsl?_eval`) state that the emitted ASTs return what the
programs return on every list of arguments.
-/

namespace Decimal

open Evidentc Evidentc.Ir
open FixedPoint (Mode)
open OverflowPolicy (checkedWords rustArrayOf wgslArrayOf)

/-- Hundredths in an `i32`. -/
def dec2 : Format := ⟨32, 2⟩

/-- Ten-thousandths in an `i32`. -/
def dec4 : Format := ⟨32, 4⟩

/-- The words `[value, ok]` of a checked result. -/
def words (r : Option Int) : List (BitVec 32) := checkedWords (r.map (BitVec.ofInt 32))

/-! ## What each function has to return, from the model -/

def addRef (a b : BitVec 32) : List (BitVec 32) := words (dec2.add a.toInt b.toInt)
def mulRef (a b : BitVec 32) : List (BitVec 32) := words (dec2.mul .nearestEven a.toInt b.toInt)
def downRef (x : BitVec 32) : List (BitVec 32) :=
  words (Format.rescale 4 dec2 .nearestEven x.toInt)
def upRef (x : BitVec 32) : List (BitVec 32) := words (Format.rescale 2 dec4 .nearestEven x.toInt)

/-! ## Expressions -/

def lit (n : Nat) : Expr := .lit (BitVec.ofNat 32 n)
def va : Expr := .var "a"
def vb : Expr := .var "b"
def vx : Expr := .var "x"
def v (n : String) : Expr := .var n

/-- `1` for a negative `i32`, `0` otherwise. -/
def sign (e : Expr) : Expr := .shr e 31

/-- The sign spread over 32 bits: `0xFFFFFFFF` for a negative `i32`, `0` otherwise. -/
def spread (e : Expr) : Expr := .mul (sign e) (.lit 0xFFFFFFFF)

/-- The magnitude of an `i32` as a `u32` (at most `2^31`): `(e ^ spread) + sign`. -/
def magnitude (e : Expr) : Expr := .add (.xor e (spread e)) (sign e)

/-- `m` with the sign `s` (`0` or `1`) applied: `(m ^ (s · 0xFFFFFFFF)) + s`. -/
def withSign (m s : Expr) : Expr := .add (.xor m (.mul s (.lit 0xFFFFFFFF))) s

/-- `1` where a quotient `q` with remainder `r` by `d` rounds up to nearest, ties to even:
`2r > d`, or `2r = d` and `q` odd. -/
def roundUp (d : Nat) (r q : Expr) : Expr :=
  .select .lt (lit d) (.add r r) (lit 1) (.select .eq (.add r r) (lit d) (.and q (lit 1)) (lit 0))

/-! ## The programs -/

/-- The checked sum: the checked `i32` sum of `experiments/overflow-policy`. -/
def decAdd : ArrayProgram := OverflowPolicy.i32CheckedAdd

/-- The checked product rounded to nearest, ties to even, for the divisor `d = 10^s ≤ 2^16`. -/
def decMul (d : Nat) : ArrayProgram where
  params := ["a", "b"]
  body := [
    .decl "x" (magnitude va),
    .decl "y" (magnitude vb),
    -- The 64-bit product of the magnitudes, `hi · 2^32 + lo`.
    .decl "hi" (U64.mulHiExpr (v "x") (v "y")),
    .decl "lo" (.mul (v "x") (v "y")),
    -- Long division by `d` in base `2^16`, most significant digit first.
    .decl "q3" (.div (.shr (v "hi") 16) (lit d)),
    .decl "r3" (.rem (.shr (v "hi") 16) (lit d)),
    .decl "t2" (.or (.shl (v "r3") 16) (U64.lo16Expr (v "hi"))),
    .decl "q2" (.div (v "t2") (lit d)),
    .decl "r2" (.rem (v "t2") (lit d)),
    .decl "t1" (.or (.shl (v "r2") 16) (.shr (v "lo") 16)),
    .decl "q1" (.div (v "t1") (lit d)),
    .decl "r1" (.rem (v "t1") (lit d)),
    .decl "t0" (.or (.shl (v "r1") 16) (U64.lo16Expr (v "lo"))),
    .decl "q0" (.div (v "t0") (lit d)),
    .decl "r0" (.rem (v "t0") (lit d)),
    -- The quotient `qh · 2^32 + ql`, then rounded: `rh · 2^32 + rl`.
    .decl "qh" (.or (.shl (v "q3") 16) (v "q2")),
    .decl "ql" (.or (.shl (v "q1") 16) (v "q0")),
    .decl "rl" (.add (v "ql") (roundUp d (v "r0") (v "ql"))),
    .decl "rh" (.add (v "qh") (.select .lt (v "rl") (v "ql") (lit 1) (lit 0))),
    -- The sign of the product, and the check: the magnitude is at most `2^31 - 1 + neg`.
    .decl "neg" (sign (.xor va vb)),
    .decl "ok" (.select .eq (v "rh") (lit 0)
      (.select .lt (v "rl") (.add (v "neg") (lit 0x80000000)) (lit 1) (lit 0)) (lit 0))]
  results := [.select .eq (v "ok") (lit 1) (withSign (v "rl") (v "neg")) (lit 0), v "ok"]

/-- Rescaling to a scale smaller by `d`, rounded to nearest, ties to even; it never fails. -/
def decDown (d : Nat) : ArrayProgram where
  params := ["x"]
  body := [
    .decl "m" (magnitude vx),
    .decl "q" (.div (v "m") (lit d)),
    .decl "r" (.rem (v "m") (lit d)),
    .decl "n" (.add (v "q") (roundUp d (v "r") (v "q")))]
  results := [withSign (v "n") (sign vx), lit 1]

/-- Rescaling to a scale larger by `d`, checked: the magnitude is at most `⌊(2^31 - 1) / d⌋`
(for `d` not a power of two, `2^31 / d` has the same floor, so the bound serves both signs). -/
def decUp (d : Nat) : ArrayProgram where
  params := ["x"]
  body := [
    .decl "m" (magnitude vx),
    .decl "ok" (.select .lt (v "m") (lit ((2 ^ 31 - 1) / d + 1)) (lit 1) (lit 0))]
  results := [.select .eq (v "ok") (lit 1) (.mul vx (lit d)) (lit 0), v "ok"]

/-- The emitted functions, by name. -/
def arrayFns : List (String × ArrayProgram) := [
  ("dec2_add", decAdd),
  ("dec2_mul", decMul 100),
  ("dec4_to_dec2", decDown 100),
  ("dec2_to_dec4", decUp 100)]

theorem programs_checked :
    decAdd.checked = true ∧ (decMul 100).checked = true ∧ (decDown 100).checked = true ∧
      (decUp 100).checked = true := by
  decide +kernel

/-! ## The sum is proven on every argument -/

/-- The checked `i32` sum is `Format.add` for a format of width 32, of any scale. -/
theorem add_eq_i32 (F : Format) (hw : F.width = 32) (a b : Int) :
    F.add a b = OverflowPolicy.I32.checkedAdd a b := by
  simp only [Format.add, Format.checked, FixedPoint.Format.fit, Format.word,
    FixedPoint.Format.lo, FixedPoint.Format.hi, OverflowPolicy.I32.checkedAdd,
    OverflowPolicy.I32.InRange, OverflowPolicy.I32.min, OverflowPolicy.I32.max, hw]
  rfl

/-- `dec2_add` computes `Format.add` on every pair of words: `[a + b, 1]` when the true sum is
representable and `[0, 0]` otherwise. -/
theorem decAdd_eval (a b : BitVec 32) : decAdd.eval [a, b] = some (addRef a b) := by
  rw [decAdd, OverflowPolicy.i32CheckedAdd_eval, addRef, words, add_eq_i32 dec2 rfl]

/-- The same for the emitted Rust and WGSL ASTs. -/
theorem decAdd_targets (a b : BitVec 32) :
    (rustArrayOf "dec2_add" decAdd).eval [a, b] = some (addRef a b) ∧
      (wgslArrayOf "dec2_add" decAdd).eval [a, b] = some (addRef a b) := by
  rw [OverflowPolicy.rustArray_eval _ _ programs_checked.1,
    OverflowPolicy.wgslArray_eval _ _ programs_checked.1, decAdd_eval]
  exact ⟨rfl, rfl⟩

/-- The emitted Rust and WGSL ASTs of every function return what its program returns, on every
list of arguments, and the WGSL has no const-expression arithmetic. -/
theorem targets_eval (args : List (BitVec 32)) :
    ∀ np ∈ arrayFns, (rustArrayOf np.1 np.2).eval args = np.2.eval args ∧
      (wgslArrayOf np.1 np.2).eval args = np.2.eval args ∧
      (wgslArrayOf np.1 np.2).noConstArith = true := by
  have hc := programs_checked
  intro np h
  simp only [arrayFns, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨OverflowPolicy.rustArray_eval _ _ hc.1 _, OverflowPolicy.wgslArray_eval _ _ hc.1 _,
      OverflowPolicy.wgslArray_noConstArith _ _ hc.1⟩
  · exact ⟨OverflowPolicy.rustArray_eval _ _ hc.2.1 _, OverflowPolicy.wgslArray_eval _ _ hc.2.1 _,
      OverflowPolicy.wgslArray_noConstArith _ _ hc.2.1⟩
  · exact ⟨OverflowPolicy.rustArray_eval _ _ hc.2.2.1 _,
      OverflowPolicy.wgslArray_eval _ _ hc.2.2.1 _,
      OverflowPolicy.wgslArray_noConstArith _ _ hc.2.2.1⟩
  · exact ⟨OverflowPolicy.rustArray_eval _ _ hc.2.2.2 _,
      OverflowPolicy.wgslArray_eval _ _ hc.2.2.2 _,
      OverflowPolicy.wgslArray_noConstArith _ _ hc.2.2.2⟩

/-! ## Known arguments, decided by the kernel -/

/-- The word of an integer. -/
def w (n : Int) : BitVec 32 := BitVec.ofInt 32 n

/-- Arguments of the product: ties to the even neighbour on both sides and both signs
(`0.05 · 0.10`, `0.15 · 0.10`, `0.25 · 0.10`), a product just below and above a tie, the
largest product and the first that overflows, both ends of the range, and zero with a negative
operand. -/
def knownMul : List (BitVec 32 × BitVec 32) :=
  [(w 5, w 10), (w 15, w 10), (w 25, w 10), (w (-5), w 10), (w (-15), w 10), (w 15, w (-10)),
   (w (-25), w (-10)), (w 7, w 7), (w 3, w 17), (w 123456, w 789), (w (-123456), w 789),
   (w 2147483647, w 100), (w 2147483647, w 101), (w (-2147483648), w 100),
   (w (-2147483648), w (-100)), (w (-2147483648), w 101), (w 46341, w 4634099),
   (w 2147483647, w 2147483647), (w (-2147483648), w (-2147483648)), (w 0, w (-1)),
   (w (-1), w 49), (w (-1), w 50), (w (-1), w 51), (w (-3), w 50)]

/-- Arguments of the rescalings: ties, both signs, and the ends of the ranges. -/
def knownX : List (BitVec 32) :=
  [w 0, w 49, w 50, w 51, w 150, w 250, w (-50), w (-150), w (-250), w (-51), w 12345,
   w 21474836, w 21474837, w (-21474836), w (-21474837), w 2147483647, w (-2147483648),
   w 2147483550, w (-2147483550), w 2147483649]

/-- On the known arguments each program returns what the model specifies. -/
theorem programs_known :
    knownMul.all (fun (a, b) => (decMul 100).eval [a, b] == some (mulRef a b)) = true ∧
      knownX.all (fun x => (decDown 100).eval [x] == some (downRef x)) = true ∧
      knownX.all (fun x => (decUp 100).eval [x] == some (upRef x)) = true := by
  decide +kernel

end Decimal
