import F3.Tools

/-! Second re-review attack `Probe3a.lean` (f3-review/attacks), copied as a recorded control (first of two
modules; the check is in `Dup3b.lean`). Module prefix adapted. Pins of the checker v3 are in
`out/review-v3/`. -/
namespace F3.Probe3
-- two unrelated definitions whose elaboration creates an auxiliary proof `… .proof_1 : 3 < 48`
def idxA : Fin 48 := ⟨3, by decide⟩
def tagA : String := "a"
-- two structures with the same field types but different meanings, each deriving Repr and BEq
structure Rgb where
  r : Nat
  g : Nat
  b : Nat
  deriving Repr, BEq
-- two distinct notations / macros
macro "seven" : term => `(7)
-- an instance
instance instFoo : Inhabited (Fin 48) := ⟨⟨3, by decide⟩⟩
end F3.Probe3
