import Evidentc.Ir.Exp
import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# `e^x` on every `f32` input, as a program of the IR

`ExpTotal.program` computes `e^x` for every `f32` bit pattern `x` with the IR's own operations:

```
nx  = 0.0 - x
h   = x * 0.5
a   = selectLt x P (selectLt nx P x h) h       // x on |x| ≤ 87, else x / 2
e_t, e_k, e_r, e_p = Exp.program's t, k, r, p, reading a
tc  = selectLt e_t 254.0 (selectLt 1.0 e_t e_t 1.0) 254.0
e   = e_p * bitcast<f32>(u32(tc) << 23)
sq  = e * e
q   = selectLt x P x P
inf = 1.0 / (q - q)
result = selectLt (-L) nx 0.0 (selectLt x P (selectLt nx P e sq) (selectLt x H sq (selectLt P x inf x)))
```

with `P = 87.00000762939453125` (the successor of `87`), `H = 88.72283935546875` (the least `f32`
whose `e^x` rounds to `+∞`) and `L = -103.972076416015625` (the least `f32` whose `e^x` does not
round to `+0`). The four declarations `e_t`, `e_k`, `e_r`, `e_p` are those of
`Evidentc.Ir.Exp.program`, renamed (`expDecls`, `expDecls_eq`); the clamp `tc` makes the bit cast
have a value on every input (`ExpTotal.total`).

`ExpTotal.guard` is the guard that lets a caller of `Exp.program` drop the `Option`: `x` on
`|x| ≤ 87`, `+0` otherwise; `ExpTotal.guarded` is the guard followed by `Exp.program`.

* **Totality** `total`: the program has a value on every bit pattern. The one lemma is about the
  clamp: for every bit pattern `t`, `u32(clamp t)` is between `1` and `254` (`toU32_between`,
  from the definition of `<` through `signedUnits`), and the bit cast of `n << 23` has a value
  for each of those `254` words (`ofBits_shift_all`, by the kernel).
* **Special values** `value_of_isNaN`, `value_of_not_lt_H`, `value_of_lt_nx`: a NaN gives itself,
  `+∞` and a finite `x` from `H` up give `+∞`, `-∞` and a finite `x` with `-L < 0 - x` give `+0`.
  `0 - x` is negative for a positive finite `x` (`signBit_nxVal`), and a NaN for a NaN
  (`isNaN_nxVal`).
* **Lowerings** `rust` and `wgsl` are the outputs of the checked lowerings of the library on
  `ExpTotal.program`. `rust_evalF32` and `wgsl_evalF32` prove that each AST returns
  `ExpTotal.value ops x` over every binary32 interface `ops`, on every argument. Whether Rust's
  and WGSL's operations are those of one interface is not proven here.

The statements over ℝ (the agreement with `Exp.program` on `|x| ≤ 87`, the set the guard accepts,
the error bounds and the `+0` below `L` as the correctly rounded value) need mathlib and are not
in this module; they were proven in experiments/exp-total, where this module was incubated and
which was removed when it moved here.

This module depends on Lean core and evidentc only.
-/

namespace Evidentc.Ir.ExpTotal

/-! ## Literals -/

/-- `P = 87.00000762939453125`, the successor of `87` (`0x42AE0001`). -/
def pLit : FExpr := .lit 8700000762939453125 17

/-- `H = 88.72283935546875` (`0x42B17218`). -/
def hLit : FExpr := .lit 8872283935546875 14

/-- `-L = 103.972076416015625` (`L = 0xC2CFF1B4`). -/
def lMagLit : FExpr := .lit 103972076416015625 15

def zeroLit : FExpr := .lit 0 1
def halfLit : FExpr := .lit 5 1
def oneLit : FExpr := .lit 10 1
def topLit : FExpr := .lit 2540 1

/-! ## The splice of `Exp.program` -/

/-- A renaming of the `f32` variables of a word. -/
def renameWord (f : String → String) : FWord → FWord
  | .ofF32 x => .ofF32 (f x)
  | .shl w k => .shl (renameWord f w) k

/-- A renaming of the `f32` variables of an expression (the `u32` expressions of conversions
read `u32` variables only and are kept). -/
def rename (f : String → String) : FExpr → FExpr
  | .var n => .var (f n)
  | .lit m e => .lit m e
  | .add a b => .add (rename f a) (rename f b)
  | .sub a b => .sub (rename f a) (rename f b)
  | .mul a b => .mul (rename f a) (rename f b)
  | .div a b => .div (rename f a) (rename f b)
  | .ofU32 a => .ofU32 a
  | .pow x n => .pow (f x) n
  | .sqrt a => .sqrt (rename f a)
  | .trunc a => .trunc (rename f a)
  | .floor a => .floor (rename f a)
  | .ofBits w => .ofBits (renameWord f w)
  | .exponentField x => .exponentField (f x)
  | .selectLt a b t f' => .selectLt (rename f a) (rename f b) (rename f t) (rename f f')
  | .neg a => .neg (rename f a)

/-- `Exp.program`'s parameter `x` becomes `a`, each declaration `n` becomes `e_n`. -/
def spliceName (n : String) : String := if n = "x" then "a" else "e_" ++ n

/-- `Exp.program`'s declarations, renamed. -/
def expDecls : List (String × FExpr) :=
  Exp.program.decls.map fun d => (spliceName d.1, rename spliceName d.2)

/-- `Exp.horner` in the variable `e_r`. -/
def hornerR : List FExpr → FExpr
  | [] => .lit 0 0
  | [c] => c
  | c :: cs => .add c (.mul (.var "e_r") (hornerR cs))

/-- The renamed declarations, written out. -/
theorem expDecls_eq : expDecls = [
    ("e_t", .add (.mul (.var "a") Exp.log2e) Exp.shift),
    ("e_k", .sub (.trunc (.var "e_t")) Exp.bias),
    ("e_r", .sub (.sub (.var "a") (.mul (.var "e_k") Exp.ln2Hi)) (.mul (.var "e_k") Exp.ln2Lo)),
    ("e_p", hornerR Exp.coeffs)] := by decide

/-! ## The program -/

def nxExpr : FExpr := .sub zeroLit (.var "x")
def hExpr : FExpr := .mul (.var "x") halfLit
def aExpr : FExpr := .selectLt (.var "x") pLit (.selectLt (.var "nx") pLit (.var "x") (.var "h")) (.var "h")
def tcExpr : FExpr :=
  .selectLt (.var "e_t") topLit (.selectLt oneLit (.var "e_t") (.var "e_t") oneLit) topLit
def eExpr : FExpr := .mul (.var "e_p") (.ofBits (.shl (.ofF32 "tc") 23))
def qExpr : FExpr := .selectLt (.var "x") pLit (.var "x") pLit
def infExpr : FExpr := .div oneLit (.sub (.var "q") (.var "q"))

/-- The result: `+0` below `L`, `e` on `|x| ≤ 87`, `sq` on `[L, -87)` and `(87, H)`, `+∞` from
`H` up, and `x` itself for a NaN. -/
def resultExpr : FExpr :=
  .selectLt lMagLit (.var "nx") zeroLit
    (.selectLt (.var "x") pLit (.selectLt (.var "nx") pLit (.var "e") (.var "sq"))
      (.selectLt (.var "x") hLit (.var "sq") (.selectLt pLit (.var "x") (.var "inf") (.var "x"))))

/-- The middle of the declarations: the clamp, the scaled value and the rest. -/
def tailDecls : List (String × FExpr) :=
  [("tc", tcExpr), ("e", eExpr), ("sq", .mul (.var "e") (.var "e")), ("q", qExpr),
    ("inf", infExpr)]

def program : F32Program where
  params := [("x", .f32)]
  body := []
  decls := [("nx", nxExpr), ("h", hExpr), ("a", aExpr)] ++ expDecls ++ tailDecls
  result := resultExpr

theorem program_checked : program.checked = true := by decide

/-! ## The guard -/

/-- `x` on `|x| ≤ 87`, `+0` otherwise (NaN and infinities included); it reads `nx = 0.0 - x`. -/
def guard : FExpr :=
  .selectLt (.var "x") pLit (.selectLt (.var "nx") pLit (.var "x") zeroLit) zeroLit

/-- The guard followed by `Exp.program`, as a caller splices it: the declarations `nx` and `g`,
and `Exp.program` reading `g`. -/
def guarded : F32Program where
  params := [("x", .f32)]
  body := []
  decls := [("nx", nxExpr), ("a", guard)] ++ expDecls
  result := .mul (.var "e_p") (.ofBits (.shl (.ofF32 "e_t") 23))

theorem guarded_checked : guarded.checked = true := by decide

/-! ## The value over every binary32 interface -/

section Value

variable {F : Type} (ops : Binary32Ops F)

open Exp (litVal tVal kVal rVal pVal sVal)

/-- `0.0 - x`. -/
def nxVal (x : F) : F := ops.sub (litVal ops zeroLit) x

/-- The argument of the splice: `x` when `x < P` and `0 - x < P`, else `x * 0.5`. -/
def argVal (x : F) : F :=
  if ops.lt x (litVal ops pLit) then
    (if ops.lt (nxVal ops x) (litVal ops pLit) then x else ops.mul x (litVal ops halfLit))
  else ops.mul x (litVal ops halfLit)

/-- `t` clamped to `[1, 254]`; `254` for a NaN. -/
def clampVal (t : F) : F :=
  if ops.lt t (litVal ops topLit) then
    (if ops.lt (litVal ops oneLit) t then t else litVal ops oneLit)
  else litVal ops topLit

/-- The splice with the clamp: `p · 2^k` at the argument `a`, where the bit cast has a value. -/
def expC (a : F) : Option F :=
  (sVal ops (clampVal ops (tVal ops a))).map
    (ops.mul (pVal ops (rVal ops a (kVal ops (tVal ops a)))))

/-- `+∞` where it is chosen: `1.0 / (q - q)`, `q = x` if `x < P`, else `P`. -/
def infVal (x : F) : F :=
  ops.div (litVal ops oneLit)
    (ops.sub (if ops.lt x (litVal ops pLit) then x else litVal ops pLit)
      (if ops.lt x (litVal ops pLit) then x else litVal ops pLit))

/-- The result, given the value `e` of the splice. -/
def pick (x e : F) : F :=
  if ops.lt (litVal ops lMagLit) (nxVal ops x) then litVal ops zeroLit
  else if ops.lt x (litVal ops pLit) then
    (if ops.lt (nxVal ops x) (litVal ops pLit) then e else ops.mul e e)
  else if ops.lt x (litVal ops hLit) then ops.mul e e
  else if ops.lt (litVal ops pLit) x then infVal ops x
  else x

/-- The program's value over `ops`. -/
def value (x : F) : Option F := (expC ops (argVal ops x)).map (pick ops x)

/-- The guard's value. -/
def guardVal (x : F) : F :=
  if ops.lt x (litVal ops pLit) then
    (if ops.lt (nxVal ops x) (litVal ops pLit) then x else litVal ops zeroLit)
  else litVal ops zeroLit

/-- The guard's test: `x < P` and `0 - x < P`. -/
def accepts (x : F) : Bool := ops.lt x (litVal ops pLit) && ops.lt (nxVal ops x) (litVal ops pLit)

/-- The `f32` environment before the declaration `e`: the values of `x` up to `tc`. -/
def envBeforeE (x : F) : List (String × F) :=
  [("tc", clampVal ops (tVal ops (argVal ops x))),
   ("e_p", pVal ops (rVal ops (argVal ops x) (kVal ops (tVal ops (argVal ops x))))),
   ("e_r", rVal ops (argVal ops x) (kVal ops (tVal ops (argVal ops x)))),
   ("e_k", kVal ops (tVal ops (argVal ops x))), ("e_t", tVal ops (argVal ops x)),
   ("a", argVal ops x), ("h", ops.mul x (litVal ops halfLit)), ("nx", nxVal ops x), ("x", x)]

/-- The program's value over every binary32 interface is `value`. The declaration `e`
is the only one that can have no value (the conversion and the bit cast); the program is the
bind of it, then of the rest. -/
theorem program_evalWith (x : F) : program.evalWith ops [.inr x] = value ops x := by
  have h : program.evalWith ops [.inr x] =
      (((((ops.toU32 (clampVal ops (tVal ops (argVal ops x)))).bind fun v => pure (v <<< 23)).bind
        ops.ofBits).bind fun s =>
          pure (ops.mul (pVal ops (rVal ops (argVal ops x) (kVal ops (tVal ops (argVal ops x))))) s)).bind
        fun v => execFDecls ops [] (tailDecls.drop 2) (("e", v) :: envBeforeE ops x)).bind
        fun fenv => resultExpr.evalWith ops [] fenv := rfl
  rw [h]
  simp only [value, expC, sVal]
  cases ops.toU32 (clampVal ops (tVal ops (argVal ops x))) with
  | none => rfl
  | some w =>
    show (((ops.ofBits (w <<< 23)).bind fun s => some (ops.mul _ s)).bind _).bind _ =
      ((ops.ofBits (w <<< 23)).map _).map _
    cases ops.ofBits (w <<< 23) <;> rfl

/-- The guarded call's value over every binary32 interface: `Exp.value` of the guard's value. -/
theorem guarded_evalWith (x : F) : guarded.evalWith ops [.inr x] = Exp.value ops (guardVal ops x) := by
  have h : guarded.evalWith ops [.inr x] =
      (((ops.toU32 (tVal ops (guardVal ops x))).bind fun v => pure (v <<< 23)).bind
        ops.ofBits).bind fun s =>
          pure (ops.mul (pVal ops (rVal ops (guardVal ops x)
            (kVal ops (tVal ops (guardVal ops x))))) s) := rfl
  rw [h]
  simp only [Exp.value, sVal]
  cases ops.toU32 (tVal ops (guardVal ops x)) with
  | none => rfl
  | some w =>
    show ((ops.ofBits (w <<< 23)).bind fun s => some (ops.mul _ s)) = (ops.ofBits (w <<< 23)).map _
    cases ops.ofBits (w <<< 23) <;> rfl

end Value

/-- The IR's value of the program, on every bit pattern `x`. -/
theorem program_eval (x : BitVec 32) : program.eval [.inr x] = value Binary32.rne x :=
  program_evalWith Binary32.rne x

theorem guarded_eval (x : BitVec 32) :
    guarded.eval [.inr x] = Exp.value Binary32.rne (guardVal Binary32.rne x) :=
  guarded_evalWith Binary32.rne x


/-! ## Totality and the special values -/

section Total

open Evidentc.Binary32
open Exp (litVal tVal kVal rVal pVal sVal)

/-! ## The constants -/

theorem rne_lt : (rne.lt : BitVec 32 → BitVec 32 → Bool) = lt := rfl

theorem lit_bits : litVal rne pLit = 0x42AE0001 ∧ litVal rne hLit = 0x42B17218 ∧
    litVal rne lMagLit = 0x42CFF1B4 ∧ litVal rne zeroLit = 0x00000000 ∧
    litVal rne halfLit = 0x3F000000 ∧ litVal rne oneLit = 0x3F800000 ∧
    litVal rne topLit = 0x437E0000 := by decide +kernel

theorem su_one : signedUnits (0x3F800000 : BitVec 32) = 2 ^ 149 := by decide +kernel
theorem su_top : signedUnits (0x437E0000 : BitVec 32) = 254 * 2 ^ 149 := by decide +kernel

/-! ## Negation -/

theorem neg_toNat (x : BitVec 32) : (neg x).toNat = (x.toNat + 2 ^ 31) % 2 ^ 32 := by
  unfold neg
  rw [BitVec.toNat_xor]
  have hx := x.isLt
  obtain ⟨b, a, ha, hb, hxe⟩ : ∃ b a, a < 2 ^ 31 ∧ b < 2 ∧ x.toNat = 2 ^ 31 * b + a :=
    ⟨x.toNat / 2 ^ 31, x.toNat % 2 ^ 31, Nat.mod_lt _ (by decide), by omega, by omega⟩
  have hr : (x.toNat + 2 ^ 31) % 2 ^ 32 = 2 ^ 31 * (1 - b) + a := by omega
  rw [hr, hxe]
  apply Nat.eq_of_testBit_eq
  intro i
  have hc : BitVec.toNat (2147483648 : BitVec 32) = 2 ^ 31 := by decide
  rw [hc, Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ ha,
    Nat.testBit_two_pow]
  split
  · have : ¬ 31 = i := by omega
    simp [this]
  · rcases Nat.lt_or_ge 31 i with h | h
    · have h31 : ¬ 31 = i := by omega
      have hp : 2 ≤ 2 ^ (i - 31) := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ i - 31); simpa using this
      rw [Nat.testBit_lt_two_pow (by omega : b < 2 ^ (i - 31)),
        Nat.testBit_lt_two_pow (by omega : 1 - b < 2 ^ (i - 31))]
      simp [h31]
    · have : i = 31 := by omega
      subst this
      obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
      all_goals decide

theorem expField_neg (x : BitVec 32) : expField (neg x) = expField x := by
  have := x.isLt; unfold expField; rw [neg_toNat]; omega

theorem fracField_neg (x : BitVec 32) : fracField (neg x) = fracField x := by
  have := x.isLt; unfold fracField; rw [neg_toNat]; omega

theorem signBit_neg (x : BitVec 32) : signBit (neg x) = !signBit x := by
  have := x.isLt; unfold signBit; rw [neg_toNat]
  by_cases h : 2 ^ 31 ≤ x.toNat
  · have : ¬ 2 ^ 31 ≤ (x.toNat + 2 ^ 31) % 2 ^ 32 := by omega
    simp [h, this]
  · have : 2 ^ 31 ≤ (x.toNat + 2 ^ 31) % 2 ^ 32 := by omega
    simp [h, this]

theorem isNaN_neg (x : BitVec 32) : isNaN (neg x) = isNaN x := by
  simp only [isNaN, expField_neg, fracField_neg]

theorem isInf_neg (x : BitVec 32) : isInf (neg x) = isInf x := by
  simp only [isInf, expField_neg, fracField_neg]

theorem units_neg (x : BitVec 32) : units (neg x) = units x := by
  simp only [units, expField_neg, fracField_neg]

/-- `0 - x` is a NaN for a NaN `x`. -/
theorem isNaN_nxVal {x : BitVec 32} (h : isNaN x = true) : isNaN (nxVal rne x) = true := by
  show isNaN (addWith ofRat (ofDecimal 0 1) (neg x)) = true
  simp only [addWith, isNaN_neg, h, Bool.or_true, if_true]
  decide

/-- `signed true m` has its sign bit set. -/
theorem signBit_signed_true (m : Nat) (hm : m < 2 ^ 31) : signBit (signed true m) = true := by
  simp only [signBit, signed, if_true, BitVec.toNat_ofNat]
  have : (2 ^ 31 + m) % 2 ^ 32 = 2 ^ 31 + m := Nat.mod_eq_of_lt (by omega)
  rw [this]; simp

/-- `0 - x` is negative for a finite `x` with `signBit x = false` and `units x ≠ 0`. -/
theorem signBit_nxVal {x : BitVec 32} (hf : isFinite x = true) (hs : signBit x = false)
    (hu : units x ≠ 0) : signBit (nxVal rne x) = true := by
  have hn : isNaN x = false := not_isNaN_of_isFinite hf
  have hi : isInf x = false := not_isInf_of_isFinite hf
  have hsu : signedUnits (neg x) = -(units x : Int) := by
    simp [signedUnits, signBit_neg, hs, units_neg]
  have h0 : signedUnits (0x00000000 : BitVec 32) = 0 := by decide
  show signBit (addWith ofRat (ofDecimal 0 1) (neg x)) = true
  have hz : ofDecimal 0 1 = 0x00000000 := by decide
  rw [hz]
  simp only [addWith, isNaN_neg, isInf_neg, hn, hi, show isNaN (0x00000000 : BitVec 32) = false by decide,
    show isInf (0x00000000 : BitVec 32) = false by decide, Bool.or_false, Bool.false_eq_true, if_false,
    roundSum, h0, hsu, Int.zero_add]
  rw [if_neg (by omega)]
  have hd : decide (-(units x : Int) < 0) = true := by simp; omega
  simp only [ofRat, hd]
  apply signBit_signed_true
  have : roundMag (-(units x : Int)).natAbs 1 ≤ infMag := Nat.min_le_right _ _
  simp only [infMag] at this; omega

/-! ## The clamp -/

/-- Between `1` and `254` (exclusive), `u32(t)` is between `1` and `253`. -/
theorem toU32_between (t : BitVec 32) (h1 : lt 0x3F800000 t = true) (h2 : lt t 0x437E0000 = true) :
    ∃ n, 1 ≤ n ∧ n ≤ 253 ∧ toU32 t = some (BitVec.ofNat 32 n) := by
  simp only [lt, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, su_one, su_top] at h1 h2
  have h1 := h1.2
  have h2 := h2.2
  cases hb : signBit t
  · simp only [signedUnits, hb, Bool.false_eq_true, if_false] at h1 h2
    have hu1 : 2 ^ 149 < units t := by omega
    have hu2 : units t < 254 * 2 ^ 149 := by omega
    have hfin : isFinite t = true := by
      cases hfe : isFinite t
      · exfalso
        have he : expField t = 255 := by simpa [isFinite] using hfe
        have : 2 ^ 23 * 2 ^ 254 ≤ units t := by
          unfold units; rw [if_neg (by omega), he]
          exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
        have hlt : 254 * 2 ^ 149 < 2 ^ 23 * 2 ^ 254 := by decide
        omega
      · rfl
    refine ⟨units t / 2 ^ 149, ?_, ?_, ?_⟩
    · exact (Nat.le_div_iff_mul_le (by decide)).2 (by omega)
    · exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by decide)).2 (by omega))
    · unfold toU32
      rw [if_neg (by simp [hfin]), if_neg (by simp [hb]), if_pos (by
        have : 254 * 2 ^ 149 < 2 ^ 181 := by decide
        omega)]
  · simp only [signedUnits, hb, if_true] at h1 h2
    omega

/-- The bit cast of `n << 23` has a value for each `n` from `1` to `254`. -/
theorem ofBits_shift_all :
    (List.range 255).all (fun n => n == 0 || (ofBits (BitVec.ofNat 32 n <<< 23)).isSome) = true := by
  decide +kernel

theorem ofBits_shift {n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ 254) :
    ∃ s, ofBits (BitVec.ofNat 32 n <<< 23) = some s := by
  have := List.all_eq_true.1 ofBits_shift_all n (List.mem_range.2 (by omega))
  simp only [Bool.or_eq_true, beq_iff_eq] at this
  rcases this with h | h
  · omega
  · exact Option.isSome_iff_exists.1 h

/-- The scale of the clamped argument has a value on every bit pattern. -/
theorem sVal_clamp (t : BitVec 32) : ∃ s, sVal rne (clampVal rne t) = some s := by
  obtain ⟨-, -, -, -, -, hone, htop⟩ := lit_bits
  simp only [clampVal, rne_lt, hone, htop]
  by_cases h2 : lt t 0x437E0000 = true
  · rw [if_pos h2]
    by_cases h1 : lt 0x3F800000 t = true
    · rw [if_pos h1]
      obtain ⟨n, hn1, hn2, hu⟩ := toU32_between t h1 h2
      obtain ⟨s, hs⟩ := ofBits_shift hn1 (by omega : n ≤ 254)
      exact ⟨s, by show (toU32 t).bind (fun w => ofBits (w <<< 23)) = _; rw [hu]; exact hs⟩
    · rw [if_neg h1]; exact ⟨_, rfl⟩
  · rw [if_neg h2]; exact ⟨_, rfl⟩

/-- The program has a value on every bit pattern. -/
theorem total (x : BitVec 32) : ∃ z, program.eval [.inr x] = some z := by
  rw [program_eval]
  obtain ⟨s, hs⟩ := sVal_clamp (tVal rne (argVal rne x))
  exact ⟨_, by simp only [value, expC, hs]; rfl⟩

/-- `value` is `pick` of the splice's value. -/
theorem value_eq_pick (x : BitVec 32) :
    ∃ e, value rne x = some (pick rne x e) := by
  obtain ⟨s, hs⟩ := sVal_clamp (tVal rne (argVal rne x))
  exact ⟨_, by simp only [value, expC, hs]; rfl⟩

/-! ## The special values -/

/-- A NaN gives itself, the same bits. -/
theorem value_of_isNaN {x : BitVec 32} (h : isNaN x = true) : value rne x = some x := by
  obtain ⟨e, he⟩ := value_eq_pick x
  rw [he]
  have hnx := isNaN_nxVal h
  unfold pick
  rw [rne_lt, lt_of_isNaN_right _ hnx, if_neg Bool.false_ne_true, lt_of_isNaN_left h,
    if_neg Bool.false_ne_true, lt_of_isNaN_left h, if_neg Bool.false_ne_true,
    lt_of_isNaN_right _ h, if_neg Bool.false_ne_true]

/-- `+∞` and `-∞` give `+∞` and `+0` (by the kernel). -/
theorem value_inf : value rne 0x7F800000 = some 0x7F800000 ∧ value rne 0xFF800000 = some 0x00000000 := by
  decide +kernel

/-- `+∞`, and a finite `x` that is not below `H`, give `+∞`. -/
theorem value_of_not_lt_H {x : BitVec 32}
    (h : x = 0x7F800000 ∨ (isFinite x = true ∧ lt x 0x42B17218 = false)) :
    value rne x = some 0x7F800000 := by
  rcases h with rfl | ⟨hf, hH⟩
  · exact value_inf.1
  obtain ⟨hP, hHl, hL, hz, -, hone, -⟩ := lit_bits
  have hn : isNaN x = false := not_isNaN_of_isFinite hf
  have hH0 := hH
  simp only [lt, hn, Bool.not_false, Bool.true_and, decide_eq_false_iff_not, Int.not_lt,
    show isNaN (0x42B17218 : BitVec 32) = false by decide] at hH
  -- `x ≥ H > 0`: positive, nonzero.
  have hpos : 0 < signedUnits x := by
    have : (0 : Int) < signedUnits (0x42B17218 : BitVec 32) := by decide
    omega
  have hs : signBit x = false := by
    cases hb : signBit x
    · rfl
    · simp [signedUnits, hb] at hpos; omega
  have hu : units x ≠ 0 := by
    simp [signedUnits, hs] at hpos; omega
  have hnx := signBit_nxVal hf hs hu
  have hsuP : signedUnits (0x42AE0001 : BitVec 32) < signedUnits (0x42B17218 : BitVec 32) := by decide
  have hxP : lt x 0x42AE0001 = false := by
    simp only [lt, hn, Bool.not_false, Bool.true_and, decide_eq_false_iff_not, Int.not_lt,
      show isNaN (0x42AE0001 : BitVec 32) = false by decide]; omega
  have hPx : lt 0x42AE0001 x = true := by
    simp only [lt, hn, Bool.not_false, Bool.and_true, decide_eq_true_eq,
      show isNaN (0x42AE0001 : BitVec 32) = false by decide, Bool.true_and]; omega
  have hLnx : lt 0x42CFF1B4 (nxVal rne x) = false := by
    simp only [lt, Bool.and_eq_false_iff]
    right
    simp only [decide_eq_false_iff_not, Int.not_lt, signedUnits, hnx, if_true]
    have : (0 : Int) ≤ signedUnits (0x42CFF1B4 : BitVec 32) := by decide
    simp only [signedUnits] at this
    omega
  obtain ⟨e, he⟩ := value_eq_pick x
  rw [he]
  have hinf : infVal rne x = 0x7F800000 := by
    simp only [infVal, rne_lt, hP, hone, hxP, Bool.false_eq_true, if_false]; decide +kernel
  unfold pick
  simp only [rne_lt, hP, hHl, hL, hLnx, hxP, hH0, hPx, hinf, Bool.false_eq_true, if_false, if_true]

/-- `-∞`, and a finite `x` with `-L < 0 - x`, give `+0`. -/
theorem value_of_lt_nx {x : BitVec 32}
    (h : x = 0xFF800000 ∨ (isFinite x = true ∧ lt 0x42CFF1B4 (nxVal rne x) = true)) :
    value rne x = some 0x00000000 := by
  rcases h with rfl | ⟨-, hL⟩
  · exact value_inf.2
  obtain ⟨-, -, hLm, hz, -⟩ := lit_bits
  obtain ⟨e, he⟩ := value_eq_pick x
  rw [he]
  unfold pick
  rw [rne_lt, hLm, hL, if_pos rfl, hz]

/-! ## The clamp where `Exp.program` has a scale -/

/-- Where `u32(t)` is between `1` and `253`, the clamp keeps it. -/
theorem toU32_clamp {t : BitVec 32} {n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ 253)
    (ht : toU32 t = some (BitVec.ofNat 32 n)) : toU32 (clampVal rne t) = some (BitVec.ofNat 32 n) := by
  have hfin : isFinite t = true := by
    cases hf : isFinite t
    · simp [toU32, hf] at ht
    · rfl
  have hs : signBit t = false := by
    cases hb : signBit t
    · rfl
    · simp only [toU32, hfin, hb, Bool.not_true, Bool.false_eq_true, if_false, if_true,
        Option.some.injEq] at ht
      have := congrArg BitVec.toNat ht
      simp at this
      omega
  have hlt : units t < 2 ^ 181 := by
    refine Nat.lt_of_not_le fun hc => ?_
    simp [toU32, hfin, hs, Nat.not_lt.2 hc] at ht
  simp only [toU32, hfin, hs, hlt, Bool.not_true, Bool.false_eq_true, if_false, if_true,
    Option.some.injEq] at ht
  have hq : units t / 2 ^ 149 = n := by
    have := congrArg BitVec.toNat ht
    simp only [BitVec.toNat_ofNat] at this
    have : units t / 2 ^ 149 < 2 ^ 32 := (Nat.div_lt_iff_lt_mul (by decide)).2 (by omega)
    omega
  have hu1 : 2 ^ 149 ≤ units t := by
    have := (Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 149)).1 (hq ▸ h1); omega
  have hu2 : units t < 254 * 2 ^ 149 := by
    have := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 149)).1 (by omega : units t / 2 ^ 149 < 254)
    omega
  have hn : isNaN t = false := not_isNaN_of_isFinite hfin
  have hsu : signedUnits t = units t := by simp [signedUnits, hs]
  obtain ⟨-, -, -, -, -, hone, htop⟩ := lit_bits
  have htop' : lt t 0x437E0000 = true := by
    simp only [lt, hn, su_top, hsu, Bool.not_false, Bool.true_and, decide_eq_true_eq,
      show isNaN (0x437E0000 : BitVec 32) = false by decide]
    omega
  simp only [clampVal, rne_lt, hone, htop, htop', if_true]
  by_cases he : units t = 2 ^ 149
  · have hone' : lt 0x3F800000 t = false := by
      simp only [lt, hn, su_one, hsu, Bool.not_false, Bool.and_true, decide_eq_false_iff_not,
        show isNaN (0x3F800000 : BitVec 32) = false by decide, Bool.true_and]
      omega
    have hn1 : n = 1 := by rw [he] at hq; simpa using hq.symm
    rw [hone', if_neg Bool.false_ne_true, hn1]
    decide
  · have hone' : lt 0x3F800000 t = true := by
      simp only [lt, hn, su_one, hsu, Bool.not_false, Bool.and_true, decide_eq_true_eq,
        show isNaN (0x3F800000 : BitVec 32) = false by decide, Bool.true_and]
      omega
    rw [hone', if_pos rfl]
    simp [toU32, hfin, hs, hlt, hq]

/-- Where `u32(t)` is between `1` and `253`, the clamped splice is `Exp.value`. -/
theorem expC_eq_value {a : BitVec 32} {n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ 253)
    (ht : toU32 (tVal rne a) = some (BitVec.ofNat 32 n)) : expC rne a = Exp.value rne a := by
  have hs : sVal rne (clampVal rne (tVal rne a)) = sVal rne (tVal rne a) := by
    show (toU32 _).bind _ = (toU32 _).bind _
    rw [toU32_clamp h1 h2 ht, ht]
  simp only [expC, Exp.value, hs]

/-- The clamped splice does not have the value of `Exp.value` wherever `Exp.value` has one: at `119.5` (`0x42EF0000`), `u32(t) = 299 = 256 + 43`, whose shifted word is a normal
negative pattern, so `Exp.value` has a value (`-6.8·10^-26`), and the clamp gives another. -/
theorem expC_ne_value : Exp.value rne 0x42EF0000 = some 0x95A92357 ∧
    expC rne 0x42EF0000 ≠ Exp.value rne 0x42EF0000 := by
  decide +kernel

/-- Beyond `87`, `Exp.value` itself has a
value at `88` (`k = 127`) but none at `-88` (`u32(t) = 0`) nor at `H`'s predecessor. -/
theorem exp_value_beyond : Exp.value rne 0x42B00000 = some 0x7EF882B7 ∧
    Exp.value rne 0xC2B00000 = none ∧ Exp.value rne 0x42B17217 = none := by
  decide +kernel

end Total

/-! ## `exp_total` in Rust and WGSL -/
/-- The name of the emitted function. -/
def fnName : String := "exp_total"

def rust : Rust.F32FnDef := program.toRust fnName
def wgsl : Wgsl.F32FnDef := program.toWgsl fnName

theorem toRust?_eq : program.toRust? fnName = .ok rust := by
  unfold Ir.F32Program.toRust?
  rw [if_pos program_checked]
  rfl

theorem toWgsl?_eq : program.toWgsl? fnName = .ok wgsl := by
  unfold Ir.F32Program.toWgsl?
  rw [if_pos program_checked]
  rfl

/-- The Rust AST returns the program's value over every binary32 interface. -/
theorem rust_evalF32 {F : Type} (ops : Binary32Ops F) (x : F) :
    rust.evalF32 ops [.inr x] = value ops x := by
  rw [Ir.F32Program.toRust?_eval ops fnName program rust toRust?_eq, program_evalWith]

/-- The WGSL AST returns the program's value over every binary32 interface. -/
theorem wgsl_evalF32 {F : Type} (ops : Binary32Ops F) (x : F) :
    wgsl.evalF32 ops [.inr x] = value ops x := by
  rw [Ir.F32Program.toWgsl?_eval ops fnName program wgsl toWgsl?_eq, program_evalWith]

/-- No `+`, `-`, `*`, `/` or `trunc` of the WGSL AST is a const-expression. -/
theorem wgsl_noConstArith : wgsl.noConstArith = true :=
  program.toWgsl?_noConstArith fnName wgsl toWgsl?_eq

end Evidentc.Ir.ExpTotal
