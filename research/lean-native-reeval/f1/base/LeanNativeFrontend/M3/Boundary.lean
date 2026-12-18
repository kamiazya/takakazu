import LeanNativeFrontend.M3.R3Lower

/-!
# M3, phase 4: the edges of `Dom 32` and `Dom 64` (Q1), the intermediate sum (Q2, Q3), and
the input widths that give the domain (Q7)

The edge vectors are pinned with `#guard` (finitely many cases); `Emit.lean` in `phase4/` writes
the same vectors for the Rust run (Q6).
-/

namespace LeanNativeFrontend.M3

open LeanNativeFrontend.Models Evidentc

/-- An input of `sum4`. -/
abbrev V := Int × Int × Int × Int

/-- The largest and the smallest value in `n` signed bits. -/
def hiN (n : Nat) : Int := 2 ^ (n - 1) - 1
def loN (n : Nat) : Int := -2 ^ (n - 1)

/-- Edges inside `Dom n`: each input at max and min, then the final sum, `a + b` and
`a + b + c` each at max and min. -/
def inside (n : Nat) : List V :=
  let (M, m) := (hiN n, loN n)
  [(M, 0, 0, 0), (0, M, 0, 0), (0, 0, M, 0), (0, 0, 0, M), (m, 0, 0, 0), (0, m, 0, 0), (0, 0, m, 0),
    (0, 0, 0, m), (M - 1, 0, 0, 1), (m + 1, 0, 0, -1), (M - 1, 1, -1, 0), (m + 1, -1, 1, 0),
    (M - 1, 0, 1, -1), (m + 1, 0, -1, 1)]

/-- Just outside `Dom n`, in the same order: in each, exactly one of its seven conditions fails. -/
def outside (n : Nat) : List V :=
  let (M, m) := (hiN n, loN n)
  [(M + 1, -1, 0, 0), (-1, M + 1, 0, 0), (-1, 0, M + 1, 0), (-1, 0, 0, M + 1), (m - 1, 1, 0, 0),
    (1, m - 1, 0, 0), (1, 0, m - 1, 0), (1, 0, 0, m - 1), (M, 0, 0, 1), (m, 0, 0, -1),
    (M, 1, -1, 0), (m, -1, 1, 0), (M, 0, 1, -1), (m, 0, -1, 1)]

/-- The conditions of `Dom n`, in its order, as booleans. -/
def conds (n : Nat) : V → List Bool
  | (a, b, c, d) => [a, b, c, d, a + b, a + b + c, a + b + c + d].map (decide <| Fits n ·)

def V.runR2 : V → Option Int | (a, b, c, d) => r2 a b c d
def V.runR3 : V → Option Int | (a, b, c, d) => r3 a b c d
def V.sum : V → Int | (a, b, c, d) => sum4 a b c d

/-! ## Q1: the vectors are where they claim to be, and R2 and R3 at them -/

#guard [32, 64].all fun n => (inside n).all fun v => (conds n v).all id
#guard [32, 64].all fun n => (outside n).all fun v => ((conds n v).filter (!·)).length == 1
#guard (inside 32).all fun v => v.runR2 == some v.sum
#guard (outside 32).all fun v => v.runR2 == none
#guard (inside 64).all fun v => v.runR3 == some v.sum
#guard (outside 64).all fun v => v.runR3 == none
-- R3 accepts R2's edges on both sides (they are in `Dom 64`).
#guard (inside 32 ++ outside 32).all fun v => v.runR3 == some v.sum

/-! ## Q2: an intermediate sum outside 32 bits -/

theorem q2_inputs_fit : Fits 32 (2 ^ 31 - 1) ∧ Fits 32 1 ∧ Fits 32 (-1) ∧ Fits 32 0 ∧
    Fits 32 (sum4 (2 ^ 31 - 1) 1 (-1) 0) := by decide

theorem q2_outside : ¬ Dom 32 (2 ^ 31 - 1) 1 (-1) 0 := by decide

theorem q2_r2 : r2 (2 ^ 31 - 1) 1 (-1) 0 = none := r2_refuses q2_outside

theorem q2_r3 : r3 (2 ^ 31 - 1) 1 (-1) 0 = some (2 ^ 31 - 1) := (r3_agrees (by decide)).trans (by decide)

/-! ## Q3: `Dom 32` is stricter than "inputs and final sum fit"; the word sum is still right -/

theorem dom32_stricter : ¬ ∀ a b c d : Int, Fits 32 a → Fits 32 b → Fits 32 c → Fits 32 d →
    Fits 32 (sum4 a b c d) → Dom 32 a b c d := fun h =>
  let ⟨ha, hb, hc, hd, hs⟩ := q2_inputs_fit
  q2_outside (h _ _ _ _ ha hb hc hd hs)

theorem q3_word : (r2Word (enc32 (2 ^ 31 - 1)) (enc32 1) (enc32 (-1)) (enc32 0)).toInt = 2 ^ 31 - 1 :=
  (r2Word_agrees q2_inputs_fit.2.2.2.2).trans (by decide)

theorem q3_program :
    (r2Program.eval [enc32 (2 ^ 31 - 1), enc32 1, enc32 (-1), enc32 0]).map BitVec.toInt = some (2 ^ 31 - 1) := by
  rw [r2Program_eval, Option.map_some, q3_word]

/-! ## Q7: input widths that give the domain -/

theorem dom32_of_fits30 {a b c d : Int} (ha : Fits 30 a) (hb : Fits 30 b) (hc : Fits 30 c)
    (hd : Fits 30 d) : Dom 32 a b c d := by
  simp only [Dom, Fits] at *
  omega

theorem dom64_of_fits62 {a b c d : Int} (ha : Fits 62 a) (hb : Fits 62 b) (hc : Fits 62 c)
    (hd : Fits 62 d) : Dom 64 a b c d := by
  simp only [Dom, Fits] at *
  omega

/-- 31-bit inputs are not enough for `Dom 32`: `a + b + c` leaves it. -/
theorem not_dom32_of_fits31 : ¬ ∀ a b c d : Int, Fits 31 a → Fits 31 b → Fits 31 c → Fits 31 d →
    Dom 32 a b c d := fun h => absurd (h (2 ^ 30 - 1) (2 ^ 30 - 1) (2 ^ 30 - 1) 0 (by decide)
      (by decide) (by decide) (by decide)) (by decide)

/-! ## The lowered programs read back R1 at the edges (pins of Q1 through the IR) -/

#guard (inside 32).all fun v@(a, b, c, d) =>
  (r2Program.eval [enc32 a, enc32 b, enc32 c, enc32 d]).map BitVec.toInt == some v.sum
#guard (inside 64 ++ inside 32 ++ outside 32).all fun v@(a, b, c, d) =>
  (r3Program.eval (W2.args (.ofInt a) (.ofInt b) (.ofInt c) (.ofInt d))).map
    (fun | [h, l] => W2.val ⟨h, l⟩ | _ => 0) == some v.sum

end LeanNativeFrontend.M3
