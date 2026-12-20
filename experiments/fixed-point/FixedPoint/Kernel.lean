import FixedPoint.Dot
import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# The instance, its derived plan, and the kernel

The instance is the 5-tap Savitzky–Golay smoothing filter (window 5, quadratic), with the
coefficients `(-3, 12, 17, 12, -3) / 35`, for inputs in `[-4, 4]` and a tolerance of `3/2000`
on the absolute error. `derive` chooses `f = 13` for both roundings of the result (`sg_derive`):
the inputs in the signed format of width 17 with 13 fractional bits (`Q3.13`), the coefficients
`(-702, 2809, 3979, 2809, -702) · 2^-13`, a signed 32-bit accumulator with 26 fractional bits,
and the output in the signed format of width 17 with 13 fractional bits.

The kernel is two programs of the evidentc IR over five `u32` parameters, the two's complement
words of the inputs (`i32` bits): `fir_floor` and `fir_nearest`. Each forms the sum of products
`s = Σ x_i · C_i` with the wrapping `u32` product and sum, takes the arithmetic shift
`q = s >> 13` (written with the logical shift: `((s ^ m) >> 13) ^ m` with `m` the sign of `s`
spread over 32 bits), and returns `q` (rounded toward −∞) or `q` plus the carry of the
round-to-nearest-even of the 13 low bits of `s`. The wrapping operations never wrap for inputs
of magnitude at most `xmax = 32768`: `firFloor_eval` and `firNearest_eval` prove that the
programs return the plan's result on every such input, `kernel_sound` that, on the encoded
inputs of every input vector in the range, this result meets the tolerance, and the lowering
theorems of evidentc (`Ir.Program.toRust?_eval`, `Ir.Program.toWgsl?_eval`) carry the
statements to the Rust and WGSL ASTs (`rust_eval`, `wgsl_eval`).
-/

namespace FixedPoint

open Evidentc Evidentc.Ir

/-- The 5-tap Savitzky–Golay smoothing filter on `[-4, 4]` with tolerance `3/2000`, and the
rounding of the result. -/
def sg (mode : Mode) : Problem where
  coeffs := [-3, 12, 17, 12, -3]
  cden := 35
  lo := -4
  hi := 4
  rden := 1
  tol := 3
  tden := 2000
  mode := mode

/-- The derived plan, written out. -/
def sgPlan : Plan where
  frac := 13
  input := ⟨true, 17, 13⟩
  acc := ⟨true, 32, 26⟩
  output := ⟨true, 17, 13⟩
  qcoeffs := [-702, 2809, 3979, 2809, -702]

/-- `derive` chooses `f = 13` and the plan `sgPlan`, for both roundings of the result. -/
theorem sg_derive : (sg .nearestEven).derive = some sgPlan ∧ (sg .floor).derive = some sgPlan := by
  decide +kernel

theorem sg_planAt (mode : Mode) : (sg mode).planAt 13 = sgPlan := by
  cases mode <;> decide +kernel

theorem sg_xmax (mode : Mode) : (sg mode).xmax 13 = 32768 := by
  cases mode <;> decide +kernel

/-! ## The programs -/

/-- The parameters: the words of the five inputs. -/
def params : List String := ["x0", "x1", "x2", "x3", "x4"]

/-- The word of a coefficient: its 32-bit two's complement. -/
def coeffWord (c : Int) : BitVec 32 := BitVec.ofInt 32 c

/-- `Σ x_i · C_i` from the last term: `x0 * C0 + (x1 * C1 + (... + x4 * C4))`, wrapping. -/
def sumExpr : List (String × Int) → Expr
  | [] => .lit 0
  | [(n, c)] => .mul (.var n) (.lit (coeffWord c))
  | (n, c) :: rest => .add (.mul (.var n) (.lit (coeffWord c))) (sumExpr rest)

/-- The statements of both programs: `s` the sum of products, `m` its sign spread over 32 bits
(`0` or `0xFFFFFFFF`), `q = ((s ^ m) >> 13) ^ m` the arithmetic shift of `s` by `13`. -/
def body : List Stmt := [
  .decl "s" (sumExpr (params.zip sgPlan.qcoeffs)),
  .decl "m" (.mul (.shr (.var "s") 31) (.lit 0xFFFFFFFF)),
  .decl "q" (.xor (.shr (.xor (.var "s") (.var "m")) 13) (.var "m"))]

/-- `fir_floor`: the sum rounded toward −∞ to 13 fractional bits. -/
def firFloor : Program := { params := params, body := body, result := .var "q" }

/-- `fir_nearest`: the sum rounded to nearest-even to 13 fractional bits, `q` plus the carry of
`(s & 8191) + 4095 + (q & 1)` (`8191 = 2^13 - 1`, `4095 = 2^12 - 1`): the 13 low bits of `s`
are above the half, or at the half with `q` odd. -/
def firNearest : Program :=
  { params := params, body := body,
    result := .add (.var "q")
      (.shr (.add (.add (.and (.var "s") (.lit 8191)) (.lit 4095)) (.and (.var "q") (.lit 1))) 13) }

theorem programs_checked : firFloor.checked = true ∧ firNearest.checked = true := by
  decide

/-- The sum word `x0 * C0 + (x1 * C1 + (... + x4 * C4))`, wrapping. -/
def sumWord (w0 w1 w2 w3 w4 : BitVec 32) : BitVec 32 :=
  w0 * coeffWord (-702) + (w1 * coeffWord 2809 + (w2 * coeffWord 3979 +
    (w3 * coeffWord 2809 + w4 * coeffWord (-702))))

/-- The sign of `s` spread over 32 bits. -/
def signWord (s : BitVec 32) : BitVec 32 := (s >>> 31) * 0xFFFFFFFF

/-- `((s ^ m) >> 13) ^ m`. -/
def asrWord (s : BitVec 32) : BitVec 32 := ((s ^^^ signWord s) >>> 13) ^^^ signWord s

/-- What both programs compute before their results, on five words. -/
theorem eval_shape (w0 w1 w2 w3 w4 : BitVec 32) (r : Expr) :
    ({ params := params, body := body, result := r } : Program).eval [w0, w1, w2, w3, w4] =
      r.eval (("q", true, asrWord (sumWord w0 w1 w2 w3 w4)) ::
        ("m", true, signWord (sumWord w0 w1 w2 w3 w4)) :: ("s", true, sumWord w0 w1 w2 w3 w4) ::
        paramEnv params [w0, w1, w2, w3, w4]) := by
  simp [Program.eval, params, body, execStmts, Stmt.exec, Expr.eval, sumExpr, sgPlan, paramEnv,
    Env.lookup, asrWord, signWord, sumWord]

/-! ## The words compute the integers -/

/-- `z >> 31` is `1` where the top bit of `z` is set and `0` elsewhere. -/
theorem shr31_eq (z : BitVec 32) : z >>> 31 = if z.msb then 1 else 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.msb_eq_decide]
  have := z.isLt
  by_cases h : 2 ^ 31 ≤ z.toNat
  · rw [if_pos (by simpa using h)]
    show z.toNat >>> 31 = 1
    rw [Nat.shiftRight_eq_div_pow]; omega
  · rw [if_neg (by simpa using h)]
    show z.toNat >>> 31 = 0
    rw [Nat.shiftRight_eq_div_pow]; omega

/-- The IR's arithmetic shift is `BitVec.sshiftRight`. -/
theorem asrWord_eq (s : BitVec 32) : asrWord s = s.sshiftRight 13 := by
  simp only [asrWord, signWord, shr31_eq]
  cases h : s.msb
  · rw [BitVec.sshiftRight_eq_of_msb_false h]
    simp
  · rw [BitVec.sshiftRight_eq_of_msb_true h]
    have : (1 : BitVec 32) * 0xFFFFFFFF = BitVec.allOnes 32 := by decide
    simp only [if_true]
    rw [this, BitVec.xor_allOnes, BitVec.xor_allOnes]

/-- The sum word is the word of the integer sum of products. -/
theorem sumWord_eq (w0 w1 w2 w3 w4 : BitVec 32) :
    sumWord w0 w1 w2 w3 w4 =
      BitVec.ofInt 32 (dotInt sgPlan.qcoeffs [w0.toInt, w1.toInt, w2.toInt, w3.toInt, w4.toInt]) := by
  conv => lhs; rw [← BitVec.ofInt_toInt (x := w0), ← BitVec.ofInt_toInt (x := w1),
    ← BitVec.ofInt_toInt (x := w2), ← BitVec.ofInt_toInt (x := w3), ← BitVec.ofInt_toInt (x := w4)]
  simp only [sumWord, coeffWord, ← BitVec.ofInt_mul, ← BitVec.ofInt_add, dotInt, sgPlan, Int.add_zero]
  congr 1
  simp only [Int.mul_comm]

theorem toInt_ofInt_32 {S : Int} (h : S.natAbs ≤ 2 ^ 31 - 1) : (BitVec.ofInt 32 S).toInt = S :=
  BitVec.toInt_ofInt_eq_self (by decide) (by simp; omega) (by simp; omega)

/-- The arithmetic shift of the word of `S` holds `S / 2^13`, rounded toward −∞. -/
theorem asr_toInt {S : Int} (h : S.natAbs ≤ 2 ^ 31 - 1) :
    ((BitVec.ofInt 32 S).sshiftRight 13).toInt = S / 8192 := by
  rw [BitVec.toInt_sshiftRight, toInt_ofInt_32 h, Int.shiftRight_eq_div_pow]
  rfl

/-- The result of `fir_nearest` from the word of `S`: the round-to-nearest-even of `S / 2^13`. -/
theorem nearest_toInt {S : Int} (h : S.natAbs ≤ 2 ^ 31 - 1) :
    ((BitVec.ofInt 32 S).sshiftRight 13 +
      ((BitVec.ofInt 32 S &&& 8191) + 4095 + ((BitVec.ofInt 32 S).sshiftRight 13 &&& 1)) >>> 13).toInt =
      divRound .nearestEven S (2 ^ 13) := by
  have hq := asr_toInt h
  generalize hqd : (BitVec.ofInt 32 S).sshiftRight 13 = q at hq ⊢
  have hqn : q.toNat = (S / 8192 % 4294967296).toNat := by
    rw [← BitVec.ofInt_toInt (x := q), BitVec.toNat_ofInt, hq]; rfl
  have hsn : (BitVec.ofInt 32 S).toNat = (S % 4294967296).toNat := by
    rw [BitVec.toNat_ofInt]; rfl
  generalize BitVec.ofInt 32 S = s at hsn hqd
  have ha1 : (s &&& 8191).toNat = s.toNat % 8192 := by
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod s.toNat 13
  have ha2 : (q &&& 1).toNat = q.toNat % 2 := by
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod q.toNat 1
  have hc : (((s &&& 8191) + 4095 + (q &&& 1)) >>> 13).toNat =
      (((s.toNat % 8192 + 4095) % 4294967296 + q.toNat % 2) % 4294967296) / 8192 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_add, ha1, ha2,
      Nat.shiftRight_eq_div_pow]
    rfl
  generalize ((s &&& 8191) + 4095 + (q &&& 1)) >>> 13 = c at hc ⊢
  have hcl : c.toNat ≤ 1 := by omega
  have hci : c.toInt = c.toNat := by
    rw [BitVec.toInt_eq_toNat_cond, if_pos (by omega)]
  rw [BitVec.toInt_add, hq, hci, Int.bmod_eq_of_le (by omega) (by omega)]
  simp only [divRound]
  have : ((2 ^ 13 : Nat) : Int) = 8192 := rfl
  rw [this]
  split <;> omega

/-! ## The programs compute the plan's result -/

theorem sum_bound {w0 w1 w2 w3 w4 : BitVec 32} (h0 : w0.toInt.natAbs ≤ 32768)
    (h1 : w1.toInt.natAbs ≤ 32768) (h2 : w2.toInt.natAbs ≤ 32768) (h3 : w3.toInt.natAbs ≤ 32768)
    (h4 : w4.toInt.natAbs ≤ 32768) :
    (dotInt sgPlan.qcoeffs [w0.toInt, w1.toInt, w2.toInt, w3.toInt, w4.toInt]).natAbs ≤ 2 ^ 31 - 1 := by
  simp only [dotInt, sgPlan]
  omega

/-- `fir_floor` returns the plan's result rounded toward −∞ on every five words whose `i32`
values have magnitude at most `xmax = 32768`: `S / 2^13` rounded down, for `S = Σ C_i · x_i`
with the plan's coefficients. -/
theorem firFloor_eval (w0 w1 w2 w3 w4 : BitVec 32) (h0 : w0.toInt.natAbs ≤ 32768)
    (h1 : w1.toInt.natAbs ≤ 32768) (h2 : w2.toInt.natAbs ≤ 32768) (h3 : w3.toInt.natAbs ≤ 32768)
    (h4 : w4.toInt.natAbs ≤ 32768) :
    (firFloor.eval [w0, w1, w2, w3, w4]).map BitVec.toInt =
      some (divRound .floor (dotInt sgPlan.qcoeffs [w0.toInt, w1.toInt, w2.toInt, w3.toInt, w4.toInt])
        (2 ^ sgPlan.frac)) := by
  rw [firFloor, eval_shape]
  simp only [Expr.eval, Env.lookup, if_true, Option.map_some, Option.map]
  rw [asrWord_eq, sumWord_eq, asr_toInt (sum_bound h0 h1 h2 h3 h4)]
  rfl

/-- `fir_nearest` returns the plan's result rounded to nearest-even on the same words. -/
theorem firNearest_eval (w0 w1 w2 w3 w4 : BitVec 32) (h0 : w0.toInt.natAbs ≤ 32768)
    (h1 : w1.toInt.natAbs ≤ 32768) (h2 : w2.toInt.natAbs ≤ 32768) (h3 : w3.toInt.natAbs ≤ 32768)
    (h4 : w4.toInt.natAbs ≤ 32768) :
    (firNearest.eval [w0, w1, w2, w3, w4]).map BitVec.toInt =
      some (divRound .nearestEven
        (dotInt sgPlan.qcoeffs [w0.toInt, w1.toInt, w2.toInt, w3.toInt, w4.toInt]) (2 ^ sgPlan.frac)) := by
  rw [firNearest, eval_shape]
  simp (config := { decide := true }) only [Expr.eval, Env.lookup, if_true, if_false,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some]
  rw [asrWord_eq, sumWord_eq, nearest_toInt (sum_bound h0 h1 h2 h3 h4)]
  rfl

/-- The program of a rounding of the result: `fir_floor` and `fir_nearest` (none for `trunc`). -/
def kernelOf : Mode → Option Program
  | .floor => some firFloor
  | .nearestEven => some firNearest
  | .trunc => none

/-- End to end, for both programs: on the words of the encoded inputs of every input vector
`a_i / d` in `[-4, 4]`, the program returns a result `y` within `3/2000` of the exact value
`Σ c_i · a_i / d` of the filter (`|y · 2^-13 - Σ (b_i / 35) · (a_i / d)| ≤ 3/2000`, with the
denominators multiplied out). -/
theorem kernel_sound (mode : Mode) (p : Program) (hp : kernelOf mode = some p)
    (a0 a1 a2 a3 a4 : Int) (d : Nat) (hd : 0 < d)
    (hr : ∀ a ∈ [a0, a1, a2, a3, a4], -4 * (d : Int) ≤ a ∧ a ≤ 4 * d) :
    ∃ y, (p.eval ([a0, a1, a2, a3, a4].map fun a => BitVec.ofInt 32 (sgPlan.encode a d))).map
        BitVec.toInt = some y ∧
      2000 * (y * d * 35 - (2 ^ 13 : Nat) * dotInt [-3, 12, 17, 12, -3] [a0, a1, a2, a3, a4]).natAbs ≤
        3 * 2 ^ 13 * d * 35 := by
  have hr' : ∀ a ∈ [a0, a1, a2, a3, a4], (sg mode).lo * d ≤ a * (sg mode).rden ∧
      a * (sg mode).rden ≤ (sg mode).hi * d := by
    intro a ha; have := hr a ha; simp only [sg, Int.mul_one]; omega
  obtain ⟨y, hrun, herr⟩ := planAt_sound (sg mode) 13 (by cases mode <;> decide)
    (by cases mode <;> decide +kernel) (by cases mode <;> decide +kernel) [a0, a1, a2, a3, a4] d hd
    (by simp [sg]) hr'
  rw [sg_planAt] at hrun
  have hy := run_some hrun
  -- the encoded inputs fit in `xmax` and their words hold them
  have hx : ∀ a ∈ [a0, a1, a2, a3, a4], (sgPlan.encode a d).natAbs ≤ 32768 := by
    intro a ha
    have := encode_le_xmax (sg mode) 13 (by simp [sg]) hd (hr' a ha)
    rw [sg_xmax] at this
    simpa [Plan.encode, Format.encode, sgPlan] using this
  have hw : ∀ a ∈ [a0, a1, a2, a3, a4], (BitVec.ofInt 32 (sgPlan.encode a d)).toInt = sgPlan.encode a d :=
    fun a ha => toInt_ofInt_32 (by have := hx a ha; omega)
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx hw
  have hb : ∀ a, a = a0 ∨ a = a1 ∨ a = a2 ∨ a = a3 ∨ a = a4 →
      (BitVec.ofInt 32 (sgPlan.encode a d)).toInt.natAbs ≤ 32768 := by
    intro a ha; rw [hw a ha]; exact hx a ha
  refine ⟨y, ?_, by simpa [sg] using herr⟩
  simp only [List.map_cons, List.map_nil]
  have e := hy
  simp only [List.map_cons, List.map_nil] at e
  cases mode with
  | floor =>
    simp only [kernelOf, Option.some.injEq] at hp; subst hp
    rw [firFloor_eval _ _ _ _ _ (hb _ (by simp)) (hb _ (by simp)) (hb _ (by simp)) (hb _ (by simp))
      (hb _ (by simp)), hw _ (by simp), hw _ (by simp), hw _ (by simp), hw _ (by simp),
      hw _ (by simp), e]
    rfl
  | nearestEven =>
    simp only [kernelOf, Option.some.injEq] at hp; subst hp
    rw [firNearest_eval _ _ _ _ _ (hb _ (by simp)) (hb _ (by simp)) (hb _ (by simp)) (hb _ (by simp))
      (hb _ (by simp)), hw _ (by simp), hw _ (by simp), hw _ (by simp), hw _ (by simp),
      hw _ (by simp), e]
    rfl
  | trunc => simp [kernelOf] at hp

/-! ## Rust and WGSL -/

/-- Rust and WGSL ASTs of a program, from the checked lowerings. -/
def rustOf (name : String) (p : Program) : Rust.U32FnDef := p.toRust name
def wgslOf (name : String) (p : Program) : Wgsl.U32FnDef := p.toWgsl name

/-- For a checked program, the Rust AST returns what the program returns on every list of
arguments (`Ir.Program.toRust?_eval`). The checked lowerings refuse a name that is not
`Target.validName`, so these theorems, for every name, apply them to the name `f`: the value of
a lowered function does not depend on its name, and the two ASTs differ only in it. -/
theorem rust_eval (name : String) (p : Program) (h : p.checked = true) (args : List (BitVec 32)) :
    (rustOf name p).eval args = p.eval args :=
  p.toRust?_eval "f" (p.toRust "f") (by unfold Program.toRust?; rw [if_pos h]; rfl) args

theorem wgsl_eval (name : String) (p : Program) (h : p.checked = true) (args : List (BitVec 32)) :
    (wgslOf name p).eval args = p.eval args :=
  p.toWgsl?_eval "f" (p.toWgsl "f") (by unfold Program.toWgsl?; rw [if_pos h]; rfl) args

theorem wgsl_noConstArith (name : String) (p : Program) (h : p.checked = true) :
    (wgslOf name p).noConstArith = true :=
  p.toWgsl?_noConstArith "f" (p.toWgsl "f") (by unfold Program.toWgsl?; rw [if_pos h]; rfl)

/-! ## The binary32 baseline

`fir_f32` is the same filter in binary32, for the comparison of the README (measured, not
proven): the inputs and coefficients as `f32`, each product and each sum rounded once, summed
from the left, `c0 · x0 + c1 · x1 + ... + c4 · x4`, with the negative coefficients written as a
subtraction of `0.085714286 · x` (`c0 · x0 = -(0.085714286 · x0)` exactly, so the rounded
sums are those of the dot product in that order). The decimal literals `0.085714286`,
`0.342857143` and `0.485714286` round to the binary32 values nearest to `3/35`, `12/35` and
`17/35` (checked by check.sh with exact fractions in Python). The lowering theorems of
evidentc carry its value over every binary32 interface to the Rust and WGSL ASTs. -/

def firF32 : F32Program where
  params := params.map (·, .f32)
  body := []
  decls := []
  result := .sub (.add (.add (.sub (.mul (.var "x1") (.lit 342857143 9)) (.mul (.var "x0") (.lit 85714286 9)))
      (.mul (.var "x2") (.lit 485714286 9))) (.mul (.var "x3") (.lit 342857143 9)))
    (.mul (.var "x4") (.lit 85714286 9))

theorem firF32_checked : firF32.checked = true := by decide

def firF32Rust : Rust.F32FnDef := firF32.toRust "fir_f32"
def firF32Wgsl : Wgsl.F32FnDef := firF32.toWgsl "fir_f32"

theorem firF32_toRust? : firF32.toRust? "fir_f32" = .ok firF32Rust := by
  unfold Ir.F32Program.toRust?; rw [if_pos firF32_checked]; rfl

theorem firF32_toWgsl? : firF32.toWgsl? "fir_f32" = .ok firF32Wgsl := by
  unfold Ir.F32Program.toWgsl?; rw [if_pos firF32_checked]; rfl

/-- The Rust AST of `fir_f32` returns what the program returns over every binary32 interface. -/
theorem firF32Rust_evalF32 {F : Type} (ops : Binary32Ops F) (args : List (BitVec 32 ⊕ F)) :
    firF32Rust.evalF32 ops args = firF32.evalWith ops args :=
  Ir.F32Program.toRust?_eval ops "fir_f32" firF32 firF32Rust firF32_toRust? args

theorem firF32Wgsl_evalF32 {F : Type} (ops : Binary32Ops F) (args : List (BitVec 32 ⊕ F)) :
    firF32Wgsl.evalF32 ops args = firF32.evalWith ops args :=
  Ir.F32Program.toWgsl?_eval ops "fir_f32" firF32 firF32Wgsl firF32_toWgsl? args

/-- The functions, by name. -/
def kernelFns : List (String × Program) := [("fir_floor", firFloor), ("fir_nearest", firNearest)]

end FixedPoint
