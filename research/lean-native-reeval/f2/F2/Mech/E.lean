import F2.Bad

/-!
# Mechanism E: binding by the type of the realization theorem

A candidate is a term of `Candidate scale need`; its relation field has the type
`RealizesR scale real tol`, so the model and the need are in the type and the elaborator and the
kernel check them (up to definitional equality). There is no registry: the plan is a term.
-/

namespace F2.E

open F2

def u32Cand : Candidate scale needNoOverflow9 :=
  ⟨u32, 0, u32_rel, u32_sound, u32_compatible_noOverflow9⟩
def u32CheckedCand : Candidate scale needNoOverflow9 :=
  ⟨u32Checked, 0, u32Checked_rel, u32Checked_sound, u32Checked_compatible_noOverflow9⟩
def fixedCand : Candidate scale needSmall12 :=
  ⟨fixed, 1, fixed_rel, fixed_sound, fixed_compatible_small12⟩
def u32CheckedOvfCand : Candidate scale needAll9Overflow :=
  ⟨u32Checked, 0, u32Checked_rel, u32Checked_sound, u32Checked_compatible_all9Overflow⟩

/-- The plan line of E (one per model and need). -/
def plan : Candidate scale needNoOverflow9 := u32Cand

theorem plan_is_u32 : plan.real.name = "u32" := by decide

/-! ## c1 (R-13): the candidate for `needNoOverflow9` offered for `Alt.needNoOverflow9` (same
name string, other content): refused by the elaborator (type mismatch). -/

/--
error: Type mismatch
  u32Cand
has type
  Candidate scale needNoOverflow9
but is expected to have type
  Candidate scale Alt.needNoOverflow9
-/
#guard_msgs in
def c1 : Candidate scale Alt.needNoOverflow9 := u32Cand

/-! ## c2 (R-12): a relation theorem about `half` for `scale`: refused (type mismatch). -/

/--
error: Application type mismatch: The argument
  half_rel
has type
  RealizesR half halfR 0
but is expected to have type
  RealizesR scale u32 0
in the application
  Candidate.mk u32 0 half_rel
-/
#guard_msgs in
def c2 : Candidate scale needNoOverflow9 :=
  ⟨u32, 0, half_rel, u32_sound, u32_compatible_noOverflow9⟩

/-! ## c3: a relation theorem about the copy `scaleCopy` for `scale`: accepted (definitional
unfolding identifies `scaleCopy` with `scale`). -/

def c3 : Candidate scale needNoOverflow9 :=
  ⟨u32, 0, u32_rel_copy, u32_sound, u32_compatible_noOverflow9⟩

/-! ## c6: overlap. Both `u32Cand` and `u32CheckedCand` have the type of the plan; the plan
names one. Nothing reports the other. -/

def planOther : Candidate scale needNoOverflow9 := u32CheckedCand
theorem c6_explicit : plan.real.name = "u32" ∧ planOther.real.name = "u32Checked" := by decide

/-! ## c7: relation theorems closed by `sorry` / an extra axiom. Accepted; no message at the
candidate (the `sorry` warning is at the theorem); `#print axioms` shows them. -/

#guard_msgs in
def c7sorry : Candidate scale needSmall12 :=
  ⟨fixed, 0, fixed_rel_sorry, fixed_sound, fixed_compatible_small12⟩

#guard_msgs in
def c7axiom : Candidate scale needSmall12 :=
  ⟨fixed, 0, fixed_rel_axiom, fixed_sound, fixed_compatible_small12⟩

end F2.E
