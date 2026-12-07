import F32MixSmoothstep.Defs

/-!
# H1: a NaN operand gives `nan`

Under `Binary32.rne`, in every environment, for operands that have values: if `a`, `b` or `t`
has a NaN value, `mix a b t` has the value `Binary32.nan` (`mix_nan`); if `lo`, `hi` or `x` has a
NaN value, `smoothstep lo hi x` has the value `Binary32.nan` (`smoothstep_nan`).

The proof follows the NaN through the operations: `+`, `-`, `*` and `/` give `nan` when an
operand is a NaN (`rne_nan_left`, `rne_nan_right`), and `clamp` keeps a NaN value
(`clamp_nan`: both comparisons are false on a NaN, `Binary32.lt_of_isNaN_left` and
`Binary32.lt_of_isNaN_right`).
-/

namespace F32MixSmoothstep

open Evidentc Evidentc.Ir Evidentc.Binary32

theorem isNaN_nan : isNaN nan = true := by decide

/-- `+`, `*`, `/` and `-` in `Binary32.rne` give `nan` when an operand is a NaN. -/
theorem rne_nan_of {x y : BitVec 32} (h : (isNaN x || isNaN y) = true) :
    rne.add x y = nan ∧ rne.mul x y = nan ∧ rne.div x y = nan ∧ rne.sub x y = nan := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show addWith ofRat x y = nan
    unfold addWith; rw [if_pos h]
  · show mulWith ofRat x y = nan
    unfold mulWith; rw [if_pos h]
  · show divWith ofRat x y = nan
    unfold divWith; rw [if_pos h]
  · show addWith ofRat x (neg y) = nan
    unfold addWith; rw [if_pos (by rw [neg_isNaN]; exact h)]

theorem rne_nan_left {x : BitVec 32} (h : isNaN x = true) (y : BitVec 32) :
    rne.add x y = nan ∧ rne.mul x y = nan ∧ rne.div x y = nan ∧ rne.sub x y = nan :=
  rne_nan_of (by simp [h])

theorem rne_nan_right (x : BitVec 32) {y : BitVec 32} (h : isNaN y = true) :
    rne.add x y = nan ∧ rne.mul x y = nan ∧ rne.div x y = nan ∧ rne.sub x y = nan :=
  rne_nan_of (by simp [h])

variable (env : Env) (fenv : List (String × BitVec 32))

/-- `clamp e lo hi` has the value of `e` when that value is a NaN. -/
theorem clamp_nan (e lo hi : FExpr) {v l u : BitVec 32}
    (hv : e.evalWith rne env fenv = some v) (hn : isNaN v = true)
    (hl : lo.evalWith rne env fenv = some l) (hh : hi.evalWith rne env fenv = some u) :
    (FExpr.clamp e lo hi).evalWith rne env fenv = some v := by
  have h1 : rne.lt u v = false := lt_of_isNaN_right u hn
  have h2 : rne.lt v l = false := lt_of_isNaN_left hn l
  rw [FExpr.clamp_evalWith, hv, hl, hh]
  simp [h1, h2]

/-- **H1, `mix`.** A NaN value of `a`, `b` or `t` gives `nan`. -/
theorem mix_nan (a b t : FExpr) {va vb vt : BitVec 32}
    (ha : a.evalWith rne env fenv = some va) (hb : b.evalWith rne env fenv = some vb)
    (ht : t.evalWith rne env fenv = some vt)
    (h : isNaN va = true ∨ isNaN vb = true ∨ isNaN vt = true) :
    (mix a b t).evalWith rne env fenv = some nan := by
  simp only [mix, FExpr.evalWith, ha, hb, ht, Option.bind_eq_bind, Option.some_bind,
    Option.pure_def]
  rcases h with h | h | h
  · rw [(rne_nan_left h _).2.1, (rne_nan_left isNaN_nan _).1]
  · rw [(rne_nan_left h _).2.1, (rne_nan_right _ isNaN_nan).1]
  · rw [(rne_nan_right _ h).2.2.2, (rne_nan_right _ isNaN_nan).2.1,
      (rne_nan_left isNaN_nan _).1]

/-- **H1, `smoothstep`.** A NaN value of `lo`, `hi` or `x` gives `nan`. -/
theorem smoothstep_nan (lo hi x : FExpr) {vl vh vx : BitVec 32}
    (hl : lo.evalWith rne env fenv = some vl) (hh : hi.evalWith rne env fenv = some vh)
    (hx : x.evalWith rne env fenv = some vx)
    (h : isNaN vl = true ∨ isNaN vh = true ∨ isNaN vx = true) :
    (smoothstep lo hi x).evalWith rne env fenv = some nan := by
  have hd : isNaN (rne.div (rne.sub vx vl) (rne.sub vh vl)) = true := by
    rcases h with h | h | h
    · rw [(rne_nan_right _ h).2.2.2, (rne_nan_left isNaN_nan _).2.2.1]; exact isNaN_nan
    · rw [(rne_nan_left h _).2.2.2, (rne_nan_right _ isNaN_nan).2.2.1]; exact isNaN_nan
    · rw [(rne_nan_left h _).2.2.2, (rne_nan_left isNaN_nan _).2.2.1]; exact isNaN_nan
  have hu : (smoothU lo hi x).evalWith rne env fenv =
      some (rne.div (rne.sub vx vl) (rne.sub vh vl)) :=
    clamp_nan env fenv _ _ _ (by simp [FExpr.evalWith, hx, hl, hh]) hd rfl rfl
  simp only [smoothstep, FExpr.evalWith, hu, Option.bind_eq_bind, Option.some_bind,
    Option.pure_def]
  rw [(rne_nan_left hd _).2.1, (rne_nan_left isNaN_nan _).2.1]

end F32MixSmoothstep
