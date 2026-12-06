import Evidentc.Ir.Exp

/-!
# `e^x` on every `f32` input, as a program of the IR

`ExpTotal.program` computes `e^x` for every `f32` bit pattern `x` with the IR's own operations
(`PREREGISTRATION.md`, section 2.2):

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

`ExpTotal.guard` is the guard of (B'): `x` on `|x| ≤ 87`, `+0` otherwise.

This module depends on Lean core and evidentc only.
-/

namespace ExpTotal

open Evidentc Evidentc.Ir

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
  | .bitsOf x => .bitsOf (f x)
  | .shl w k => .shl (renameWord f w) k
  | .shr w k => .shr (renameWord f w) k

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

/-! ## The guard of (B') -/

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

/-- **H1**: the program's value over every binary32 interface is `value`. The declaration `e`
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

end ExpTotal
