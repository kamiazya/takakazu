import AdaptivePredicates.Proof.Adaptive

/-!
# Negative controls: three plausible mistakes, each refuted on a known input

Each definition below differs from the model in one place, and a theorem proves that the
property the model has fails for it, on one input whose bits are computed by the kernel
(`decide +kernel`, no `Lean.ofReduceBool`). The input `ctlA`, `ctlB`, `ctlC` is three nearly
collinear points (found by a search over pseudo-random points near a line) whose exact
orientation is positive, while the binary32 expression rounded to nearest is negative
(`-2^-17`):

* `naiveSign`, the sign of the rounded expression with no error bound, is `neg` there
  (`naive_not_sound`);
* `filterWith smallC absA`, the filter with the coefficient `2^-24` instead of
  `2^-22 + 2^-40` (a quarter of the proven one), accepts `neg` there
  (`smallBound_not_sound`): the bound is part of the soundness, not a formality;
* `filterOrZero`, which reports `zero` when the filter is undecided instead of running the
  exact stage, reports `zero` there (`undecidedAsZero_not_sound`): an unresolved sign is not
  equality.

The model's filter is `undecided` on the same input, and `orient2d` returns `pos` with two
stages, or `exhausted` with a budget of one stage (`ctl_model_bits`). Exactly collinear
points are decided `zero` by the exact stage (`collinear_bits`).
-/

set_option exponentiation.threshold 512

-- `2 ^ k` on `ℝ` must not unfold through `npowRec`: see `Binary32Real/Basic.lean`.
attribute [local irreducible] npowRec

namespace AdaptivePredicates

open Evidentc Evidentc.Binary32 Binary32Real

def ctlA : Point := ⟨0x3F1A73A8, 0x3F47E78E⟩
def ctlB : Point := ⟨0x41463D5B, 0x404212A1⟩
def ctlC : Point := ⟨0x41701146, 0x4062086C⟩

/-- `2^-24`, a quarter of the proven coefficient. -/
def smallC : BitVec 32 := 0x33800000

/-- The sign of the rounded expression, with no error bound. -/
def naiveSign (a b c : Point) : Outcome :=
  let d := (detFast a b c).1
  if isZero d then .zero else if signBit d then .neg else .pos

/-- The filter, with `zero` reported when it is undecided. -/
def filterOrZero (a b c : Point) : Outcome :=
  match filter a b c with
  | .undecided => .zero
  | r => r

/-- The exact orientation of the control input is positive (the exact stage, by the kernel). -/
theorem ctl_exact_pos : 0 < orientReal ctlA ctlB ctlC :=
  (signOf_exactDet ctlA ctlB ctlC).1.1 (by decide +kernel)

/-- The rounded expression is `-2^-17` there, and the three mistakes give `neg`, `neg` and
`zero`. -/
theorem ctl_bits : (detFast ctlA ctlB ctlC).1 = 0xB7000000 ∧ naiveSign ctlA ctlB ctlC = .neg ∧
    filterWith smallC absA ctlA ctlB ctlC = .neg ∧ filterOrZero ctlA ctlB ctlC = .zero := by
  decide +kernel

/-- The model on the same input: the filter is undecided; with two stages the outcome is
`pos`, with one `exhausted`, with none `exhausted`. -/
theorem ctl_model_bits : filter ctlA ctlB ctlC = .undecided ∧
    orient2d 2 ctlA ctlB ctlC = (.pos, 2) ∧ orient2d 1 ctlA ctlB ctlC = (.exhausted, 1) ∧
    orient2d 0 ctlA ctlB ctlC = (.exhausted, 0) := by
  decide +kernel

/-- **The sign of the rounded expression is not sound.** -/
theorem naive_not_sound :
    ¬ ∀ a b c : Point, naiveSign a b c = .neg → orientReal a b c < 0 := by
  intro h
  have := h ctlA ctlB ctlC ctl_bits.2.1
  linarith [ctl_exact_pos]

/-- **A filter with a too small error bound is not sound.** -/
theorem smallBound_not_sound :
    ¬ ∀ a b c : Point, filterWith smallC absA a b c = .neg → orientReal a b c < 0 := by
  intro h
  have := h ctlA ctlB ctlC ctl_bits.2.2.1
  linarith [ctl_exact_pos]

/-- **Reporting an undecided filter as equality is not sound.** -/
theorem undecidedAsZero_not_sound :
    ¬ ∀ a b c : Point, filterOrZero a b c = .zero → orientReal a b c = 0 := by
  intro h
  have := h ctlA ctlB ctlC ctl_bits.2.2.2
  linarith [ctl_exact_pos]

/-- `(1, 1)`, `(2, 2)`, `(3, 3)`: the filter is undecided and the exact stage decides `zero`. -/
theorem collinear_bits :
    filter ⟨0x3F800000, 0x3F800000⟩ ⟨0x40000000, 0x40000000⟩ ⟨0x40400000, 0x40400000⟩ =
        .undecided ∧
      orient2d 2 ⟨0x3F800000, 0x3F800000⟩ ⟨0x40000000, 0x40000000⟩ ⟨0x40400000, 0x40400000⟩ =
        (.zero, 2) := by
  decide +kernel

end AdaptivePredicates
