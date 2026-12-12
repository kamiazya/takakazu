import WgslLetBarrier.Functions

/-!
# H2: no exposed chain after the split, on the sixteen functions

PREREGISTRATION.md, section 3.5. For each function, kernel-decided (`decide +kernel`): the
exposure of the original as wgsl-reassociation records it, and `fnExposed` of the let-split
function false, in two parts: (a) `fnExposed` of the core is false, and (b) the guard passes
(`letSplit_eq_core_of_guard`), or, for a function whose core binds nothing, the core binds
nothing (`letSplit_eq_self`) and the original is not exposed. This holds by construction:
`fnExposed` counts a `let`-bound name as a term, so it says nothing about whether an
implementation keeps the order. `fnExposedInlined` is kept (decided on F1–F4 here; the
generator evaluates it on the twelve).
-/

namespace WgslLetBarrier

open Evidentc Evidentc.Ir WgslReassociation

theorem letSplit_eq_self (p : F32Program) (h : p.letSplitCore.2 = []) : p.letSplit = (p, 0) := by
  simp [F32Program.letSplit, h]

/-- The original's exposure is `b`, and the let-split function is not exposed. -/
def Unexposed (n : String) (p : F32Program) (b : Bool) : Prop :=
  fnExposed (p.toWgsl n) = b ∧ fnExposed (p.letSplit.1.toWgsl n) = false

theorem unexposed_of_guard {n : String} {p : F32Program} {b : Bool} (ho : fnExposed (p.toWgsl n) = b)
    (ha : fnExposed (p.letSplitCore.1.toWgsl n) = false)
    (hb : (!p.letSplitCore.2.isEmpty && p.letSplitOk) = true) : Unexposed n p b :=
  ⟨ho, by rw [p.letSplit_eq_core_of_guard hb]; exact ha⟩

theorem unexposed_of_nil {n : String} {p : F32Program} (ho : fnExposed (p.toWgsl n) = false)
    (hb : p.letSplitCore.2 = []) : Unexposed n p false :=
  ⟨ho, by rw [letSplit_eq_self p hb]; exact ho⟩

open TwoSum PosterizeF32 F32Transcendentals in
/-- The four decision functions and the five exposed functions of `examined`: exposed before,
not after; (a) and (b) decided separately. -/
theorem unexposed_exposed :
    Unexposed "cube_lit_diff" f1 true ∧ Unexposed "cube" f2 true ∧
    Unexposed "cube_tenth" f3 true ∧ Unexposed "sum_lit" f4 true ∧
    Unexposed dekkerName dekkerProgram true ∧ Unexposed logFnName Log.program true ∧
    Unexposed SinCos.sinName SinCos.sinProgram true ∧
    Unexposed SinCos.cosName SinCos.cosProgram true ∧
    Unexposed Rings.name Rings.program true :=
  ⟨unexposed_of_guard (by decide +kernel) (by decide +kernel) (by decide +kernel),
    unexposed_of_guard (by decide +kernel) (by decide +kernel) (by decide +kernel),
    unexposed_of_guard (by decide +kernel) (by decide +kernel) (by decide +kernel),
    unexposed_of_guard (by decide +kernel) (by decide +kernel) (by decide +kernel),
    unexposed_of_guard (by decide +kernel) (by decide +kernel) (by decide +kernel),
    unexposed_of_guard (by decide +kernel) (by decide +kernel) (by decide +kernel),
    unexposed_of_guard (by decide +kernel) (by decide +kernel) (by decide +kernel),
    unexposed_of_guard (by decide +kernel) (by decide +kernel) (by decide +kernel),
    unexposed_of_guard (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

open TwoSum PosterizeF32 in
/-- The seven unexposed functions of `examined`: the core binds nothing, so the split returns
the program itself (control C1), which is not exposed. -/
theorem unexposed_unexposed :
    Unexposed fastName fastProgram false ∧ Unexposed twoName twoProgram false ∧
    Unexposed fnName PosterizeF32.program false ∧ Unexposed floorName floorProgram false ∧
    Unexposed fractName fractProgram false ∧ Unexposed "rayleigh" Dimensioned.rayleighIr false ∧
    Unexposed "exp_f32" Ir.Exp.program false :=
  ⟨unexposed_of_nil (by decide +kernel) (by decide +kernel),
    unexposed_of_nil (by decide +kernel) (by decide +kernel),
    unexposed_of_nil (by decide +kernel) (by decide +kernel),
    unexposed_of_nil (by decide +kernel) (by decide +kernel),
    unexposed_of_nil (by decide +kernel) (by decide +kernel),
    unexposed_of_nil (by decide +kernel) (by decide +kernel),
    unexposed_of_nil (by decide +kernel) (by decide +kernel)⟩

/-- The core of F1 is the program printed in section 3.2. -/
theorem f1_core : f1.letSplitCore.1 = ⟨f1.params, [], [
    ("ord_0", .mul (.var "rl") (.var "rl")), ("ord_1", .mul (.var "ord_0") (.var "rl")),
    ("ord_2", .mul (.var "rm") (.var "rm")), ("ord_3", .mul (.var "ord_2") (.var "rm"))],
    .sub (.mul (.var "ord_1") (.lit 40767416621 10)) (.mul (.var "ord_3") (.lit 33077115913 10))⟩ := by
  decide +kernel

/-- `fnExposedInlined` of the let-split F1–F4 equals the original's (true): the chains are
hidden by the `let`s, not removed. -/
theorem inlined_decisions : decisions.all (fun d =>
    fnExposedInlined (d.2.letSplit.1.toWgsl d.1) == fnExposedInlined (d.2.toWgsl d.1) &&
      fnExposedInlined (d.2.toWgsl d.1)) = true := by
  simp only [decisions, List.all_cons, List.all_nil,
    f1.letSplit_eq_core_of_guard (by decide +kernel), f2.letSplit_eq_core_of_guard (by decide +kernel),
    f3.letSplit_eq_core_of_guard (by decide +kernel), f4.letSplit_eq_core_of_guard (by decide +kernel)]
  decide +kernel

end WgslLetBarrier
