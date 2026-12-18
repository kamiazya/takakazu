import F3.Review.Dup3a

/-! Second re-review attack `Probe3b.lean` (f3-review/attacks), copied as a recorded control. Import and
module prefix adapted; `#guard_msgs in` added before each command that reports. The pinned messages are
the results of the current checker (v4); the v3 results are in `out/review-v3/Dup3b.lean`.
Expected: `idxA`/`idxB` and `instFoo`/`instBar` (copies across modules whose values contain a `by` proof)
are found. `Rgb`/`Yuv` (same field types, other field names and meaning) are grouped too: a false
positive by design, to be judged by hand. -/
namespace F3.Probe3
def idxB : Fin 48 := ⟨3, by decide⟩
def tagB : String := "b"
structure Yuv where
  y : Nat
  u : Nat
  v : Nat
  deriving Repr, BEq
macro "eight" : term => `(7)
instance instBar : Inhabited (Fin 48) := ⟨⟨3, by decide⟩⟩
-- a sorry-free private lemma with an auto-bound name `this` inside a `have`
theorem t1 : (3 : Nat) < 48 := by decide
/--
info: "[F3.Review.Dup3a, F3.Review.Dup3b]: 45 declarations, 3 duplicate groups [[F3.Probe3.Rgb, F3.Probe3.Yuv], [F3.Probe3.idxA, F3.Probe3.idxB], [F3.Probe3.instBar, F3.Probe3.instFoo]]"
-/
#guard_msgs in
#eval Tools.duplicates [`F3.Review.Dup3a, `F3.Review.Dup3b]
/--
info: [F3.Probe3.Rgb, F3.Probe3.Rgb.b, F3.Probe3.Rgb.ctorIdx, F3.Probe3.Rgb.g, F3.Probe3.Rgb.mk, F3.Probe3.Rgb.mk.inj, F3.Probe3.Rgb.mk.injEq, F3.Probe3.Rgb.mk.noConfusion, F3.Probe3.Rgb.mk.sizeOf_spec, F3.Probe3.Rgb.noConfusion, F3.Probe3.Rgb.noConfusionType, F3.Probe3.Rgb.r, F3.Probe3.Rgb.rec, F3.Probe3.Yuv, F3.Probe3.Yuv.ctorIdx, F3.Probe3.Yuv.mk, F3.Probe3.Yuv.mk.inj, F3.Probe3.Yuv.mk.injEq, F3.Probe3.Yuv.mk.noConfusion, F3.Probe3.Yuv.mk.sizeOf_spec, F3.Probe3.Yuv.noConfusion, F3.Probe3.Yuv.noConfusionType, F3.Probe3.Yuv.rec, F3.Probe3.Yuv.u, F3.Probe3.Yuv.v, F3.Probe3.Yuv.y, F3.Probe3._aux_F3_Review_Dup3a___macroRules_F3_Probe3_termSeven_1, F3.Probe3._aux_F3_Review_Dup3b___macroRules_F3_Probe3_termEight_1, F3.Probe3.idxA, F3.Probe3.idxB, F3.Probe3.instBEqRgb, F3.Probe3.instBEqRgb.beq, F3.Probe3.instBEqYuv, F3.Probe3.instBEqYuv.beq, F3.Probe3.instBar, F3.Probe3.instFoo, F3.Probe3.instReprRgb, F3.Probe3.instReprRgb.repr, F3.Probe3.instReprYuv, F3.Probe3.instReprYuv.repr, F3.Probe3.t1, F3.Probe3.tagA, F3.Probe3.tagB, F3.Probe3.termEight, F3.Probe3.termSeven]
-/
#guard_msgs in
#eval show Lean.CoreM Unit from do
  let ds ← Tools.localDecls [`F3.Review.Dup3a, `F3.Review.Dup3b]
  IO.println (ds.toList.map (·.1))
end F3.Probe3
