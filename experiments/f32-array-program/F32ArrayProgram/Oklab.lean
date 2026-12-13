import F32ArrayProgram.Share

/-!
# The OKLab-shaped programs (H4)

Linear sRGB `r`, `g`, `b` to `L`, `a`, `b` with the two matrices of the published OKLab
definition as decimal literals of ten digits, a negative entry the negation of a literal. The
cube root is a stand-in, `root(x) = sqrt(sqrt(x * sqrt(sqrt(x))))` (`x^(5/16)` over the reals):
four square roots and one product, no repeated subexpression of its own, so the `sqrt` nodes
count the roots computed (four per root). Its accuracy as a cube root is not claimed.

R has the roots inline in the results (nine roots), D in nine declarations, one per result and
root, D0 in three declarations read by all results, and S is three single-result
`F32Program`s, each with R's declarations and one of its results.
-/

namespace F32ArrayExp

open Evidentc Evidentc.Ir

def v (n : String) : FExpr := .var n

/-- The stand-in root. -/
def root (x : FExpr) : FExpr := .sqrt (.sqrt (.mul x (.sqrt (.sqrt x))))

/-- `k1·x + k2·y + k3·z`, `ki` the decimal `mi / 10^10`, negated when `si`. -/
def lin (k : List (Bool × Nat)) (x y z : FExpr) : FExpr :=
  let c (i : Nat) : FExpr :=
    match k.getD i (false, 0) with
    | (true, m) => .neg (.lit m 10)
    | (false, m) => .lit m 10
  .add (.add (.mul (c 0) x) (.mul (c 1) y)) (.mul (c 2) z)

def rgb : List (String × Ty) := [("r", .f32), ("g", .f32), ("b", .f32)]

/-- `l`, `m`, `s` from `r`, `g`, `b` (the first matrix). -/
def lmsDecls : List (String × FExpr) :=
  [("l", lin [(false, 4122214708), (false, 5363325363), (false, 514459929)] (v "r") (v "g") (v "b")),
   ("m", lin [(false, 2119034982), (false, 6806995451), (false, 1073969566)] (v "r") (v "g") (v "b")),
   ("s", lin [(false, 883024619), (false, 2817188376), (false, 6299787005)] (v "r") (v "g") (v "b"))]

/-- `L`, `a`, `b` from `l'`, `m'`, `s'` (the second matrix). -/
def outL (x y z : FExpr) : FExpr := lin [(false, 2104542553), (false, 7936177850), (true, 40720468)] x y z
def outA (x y z : FExpr) : FExpr := lin [(false, 19779984951), (true, 24285922050), (false, 4505937099)] x y z
def outB (x y z : FExpr) : FExpr := lin [(false, 259040371), (false, 7827717662), (true, 8086757660)] x y z

def rl : FExpr := root (v "l")
def rm : FExpr := root (v "m")
def rs : FExpr := root (v "s")

/-- R: the roots inline in the results. -/
def oklabR : F32ArrayProgram := ⟨rgb, [], lmsDecls, [outL rl rm rs, outA rl rm rs, outB rl rm rs]⟩

/-- D: one declaration per result and root (names in lower case for Rust's `non_snake_case`). -/
def oklabD : F32ArrayProgram :=
  ⟨rgb, [], lmsDecls ++ [("l_l", rl), ("l_m", rm), ("l_s", rs), ("a_l", rl), ("a_m", rm),
    ("a_s", rs), ("b_l", rl), ("b_m", rm), ("b_s", rs)],
   [outL (v "l_l") (v "l_m") (v "l_s"), outA (v "a_l") (v "a_m") (v "a_s"),
    outB (v "b_l") (v "b_m") (v "b_s")]⟩

/-- D0: each root written once. -/
def oklabD0 : F32ArrayProgram :=
  ⟨rgb, [], lmsDecls ++ [("l_", rl), ("m_", rm), ("s_", rs)],
   [outL (v "l_") (v "m_") (v "s_"), outA (v "l_") (v "m_") (v "s_"), outB (v "l_") (v "m_") (v "s_")]⟩

/-- S: three single-result programs. -/
def oklabL : F32Program := ⟨rgb, [], lmsDecls, outL rl rm rs⟩
def oklabA : F32Program := ⟨rgb, [], lmsDecls, outA rl rm rs⟩
def oklabB : F32Program := ⟨rgb, [], lmsDecls, outB rl rm rs⟩

/-- The roots alone. -/
def roots : F32ArrayProgram := ⟨[("l", .f32), ("m", .f32), ("s", .f32)], [], [], [rl, rm, rs]⟩

/-- The number of `sqrt` nodes of an expression. -/
def sqrts : FExpr → Nat
  | .sqrt a => sqrts a + 1
  | .add a b | .sub a b | .mul a b | .div a b => sqrts a + sqrts b
  | .neg a | .trunc a | .floor a => sqrts a
  | .selectLt a b t f => sqrts a + sqrts b + sqrts t + sqrts f
  | _ => 0

/-- The `sqrt` nodes of the declarations and the results. -/
def progSqrts (p : F32ArrayProgram) : Nat := (p.shareable.map sqrts).sum

/-- Kernel-decided: every variant is checked. -/
theorem oklab_checked :
    oklabR.checked = true ∧ oklabD.checked = true ∧ oklabD0.checked = true ∧ roots.checked = true ∧
      oklabL.checked = true ∧ oklabA.checked = true ∧ oklabB.checked = true := by decide +kernel

/-- Kernel-decided: the rewrites of R and D have 12 `sqrt` nodes (three roots) against 36, and
D0's rewrite is D0. -/
theorem oklab_counts :
    progSqrts oklabR = 36 ∧ progSqrts oklabR.rewrite.1 = 12 ∧ progSqrts oklabD = 36 ∧
      progSqrts oklabD.rewrite.1 = 12 ∧ oklabD0.rewrite.1 = oklabD0 := by decide +kernel

/-- For every interface and arguments, R, D and D0 have the same value, and the components of
R's are the values of the programs of S. -/
theorem oklab_values {F : Type} (ops : Binary32Ops F) (args : List (BitVec 32 ⊕ F)) :
    oklabD.evalWith ops args = oklabR.evalWith ops args ∧
      oklabD0.evalWith ops args = oklabR.evalWith ops args ∧
      oklabR.evalWith ops args = (do
        pure [← oklabL.evalWith ops args, ← oklabA.evalWith ops args, ← oklabB.evalWith ops args]) := by
  simp only [F32ArrayProgram.evalWith, F32Program.evalWith, oklabR, oklabD, oklabD0, oklabL, oklabA,
    oklabB, eq_true (show (rgb.map (·.1)).Nodup by decide), ite_true]
  cases bindParams rgb args with
  | none => simp
  | some ef =>
    obtain ⟨env, fenv⟩ := ef
    simp +decide [execStmts, execFDecls, lmsDecls, lin, outL, outA, outB, rl, rm, rs, root, v, FExpr.evalWith,
      List.lookup]
    cases List.lookup "r" fenv <;> cases List.lookup "g" fenv <;> cases List.lookup "b" fenv <;> simp +decide [List.lookup]

end F32ArrayExp
