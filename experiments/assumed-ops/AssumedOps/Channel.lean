import AssumedOps.Lower
import Evidentc.Ir.Exp

/-!
# The model: one Beer–Lambert channel, `paper * wash * exp(0 - v * k)`

`Channel.program` is one colour channel of an ink absorption: the paper's reflectance `paper`,
the wash `wash`, and the transmittance `e^(-v·k)` of an ink layer of amount `v` and absorption
`k`. The IR has no negation and a literal cannot be negative, so `-v·k` is written `0.0 - v·k`.
The exponential is the assumed operation `expOp`:

```
let a: f32 = v * k;
let y: f32 = 0.0 - a;
let ex: f32 = y.exp();        // WGSL: exp(y)
let pw: f32 = paper * wash;
return pw * ex;
```

* `program_checked`: the program passes the check (`decide`).
* `program_permits`: over every binary32 interface and every contract, its permitted results
  are the products `pw * e` for every `e` that the contract permits for `exp` at `y`; the
  declarations other than the call have one value.
* `expNative`: `exp` alone, `let ex: f32 = x.exp(); return ex;`, for the measurements.
* `polyProgram`: the same channel with the library's proven `exp` program
  (`Evidentc.Ir.Exp.program`) inlined at `y` in place of the call, a library program without
  assumed calls; it is generated for the timing only, and its composed bound is not claimed.

This module depends on Lean core, evident-std and evidentc only.
-/

namespace AssumedOps.Channel

open Evidentc Evidentc.Ir

/-- `v * k`. -/
def aExpr : FExpr := .mul (.var "v") (.var "k")

/-- `0.0 - a`: the argument of the exponential. -/
def yExpr : FExpr := .sub (.lit 0 1) (.var "a")

/-- `paper * wash`. -/
def pwExpr : FExpr := .mul (.var "paper") (.var "wash")

/-- `pw * ex`. -/
def resultExpr : FExpr := .mul (.var "pw") (.var "ex")

def params : List (String × Ty) :=
  [("paper", .f32), ("wash", .f32), ("v", .f32), ("k", .f32)]

/-- The channel with the assumed `exp`. -/
def program : AProgram where
  params := params
  body := []
  decls := [.core "a" aExpr, .core "y" yExpr, .call "ex" expOp ["y"], .core "pw" pwExpr]
  result := resultExpr

theorem program_checked : program.checked = true := by decide

/-- `exp` alone, as an assumed call. -/
def expNative : AProgram where
  params := [("x", .f32)]
  body := []
  decls := [.call "ex" expOp ["x"]]
  result := .var "ex"

theorem expNative_checked : expNative.checked = true := by decide

section

variable {F : Type} (ops : Binary32Ops F) (C : Contract F)

/-- **The channel's permitted results.** Over every binary32 interface and every contract, `z`
is permitted on `(paper, wash, v, k)` exactly when `z = (paper * wash) * e` for some `e` that the
contract permits for `exp` at `y = 0.0 - v * k`. -/
theorem program_permits (paper wash v k z : F) :
    program.Permits ops C [.inr paper, .inr wash, .inr v, .inr k] z ↔
      ∃ e, C.allowed expOp [ops.sub (ops.ofDecimal 0 1) (ops.mul v k)] e ∧
        z = ops.mul (ops.mul paper wash) e := by
  constructor
  · rintro ⟨-, env, fenv, env', fenv', hb, hs, hd, hr⟩
    simp only [program, params, bindParams, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    simp only [program, execStmts, Option.some.injEq] at hs
    subst hs
    simp only [program] at hd
    cases hd with
    | core ha hd =>
      cases hd with
      | core hy hd =>
        cases hd with
        | call hargs hal hd =>
          cases hd with
          | core hpw hd =>
            cases hd with
            | nil =>
              simp [aExpr, yExpr, pwExpr, FExpr.evalWith, List.lookup] at ha hy hpw
              subst ha hy hpw
              simp [List.mapM, List.mapM.loop, List.lookup] at hargs
              subst hargs
              simp [program, resultExpr, FExpr.evalWith, List.lookup] at hr
              exact ⟨_, hal, hr.symm⟩
  · rintro ⟨e, hal, rfl⟩
    refine ⟨by decide, [], [("paper", paper), ("wash", wash), ("v", v), ("k", k)], [],
      [("pw", ops.mul paper wash), ("ex", e), ("y", ops.sub (ops.ofDecimal 0 1) (ops.mul v k)),
        ("a", ops.mul v k), ("paper", paper), ("wash", wash), ("v", v), ("k", k)],
      rfl, rfl, ?_, ?_⟩
    · exact .core rfl (.core rfl (.call rfl hal (.core rfl (.nil _))))
    · rfl

end

/-! ## The channel with the library's proven `exp` -/

/-- Rename the variables of a word. -/
def renameWord (f : String → String) : FWord → FWord
  | .ofF32 x => .ofF32 (f x)
  | .bitsOf x => .bitsOf (f x)
  | .shl w k => .shl (renameWord f w) k
  | .shr w k => .shr (renameWord f w) k

/-- Rename the `f32` variables of an expression (the `u32` ones are untouched). -/
def rename (f : String → String) : FExpr → FExpr
  | .var n => .var (f n)
  | .lit m e => .lit m e
  | .add a b => .add (rename f a) (rename f b)
  | .sub a b => .sub (rename f a) (rename f b)
  | .mul a b => .mul (rename f a) (rename f b)
  | .div a b => .div (rename f a) (rename f b)
  | .neg a => .neg (rename f a)
  | .ofU32 a => .ofU32 a
  | .pow x n => .pow (f x) n
  | .sqrt a => .sqrt (rename f a)
  | .trunc a => .trunc (rename f a)
  | .floor a => .floor (rename f a)
  | .ofBits w => .ofBits (renameWord f w)
  | .selectLt a b t g => .selectLt (rename f a) (rename f b) (rename f t) (rename f g)

/-- The names of `Evidentc.Ir.Exp.program` inside the channel: its argument `x` is `y`, and
its declarations get the prefix `e_`. -/
def expName (n : String) : String := if n = "x" then "y" else "e_" ++ n

/-- The channel with the library's `exp` program inlined: `a`, `y`, the declarations of
`Evidentc.Ir.Exp.program` renamed (`expName`), `pw`, and `pw * (p * 2^k)`. -/
def polyProgram : F32Program where
  params := params
  body := []
  decls := [("a", aExpr), ("y", yExpr)] ++
    Exp.program.decls.map (fun (n, e) => (expName n, rename expName e)) ++
    [("ex", rename expName Exp.program.result), ("pw", pwExpr)]
  result := resultExpr

theorem polyProgram_checked : polyProgram.checked = true := by decide

end AssumedOps.Channel
