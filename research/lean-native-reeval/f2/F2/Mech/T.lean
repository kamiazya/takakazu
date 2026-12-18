import F2.Bad

/-!
# Mechanism T: a type class and its instances (control, as #689 `overlap_silent`, `local_changes`)

`RealizationFor m need` holds one `Candidate m need`. Selection is instance synthesis.
-/

namespace F2.T

open F2

class RealizationFor (m : Nat → Nat) (need : Need Nat Nat) where
  cand : Candidate m need

/-- The realization that instance synthesis selects. -/
def chosen (m : Nat → Nat) (need : Need Nat Nat) [i : RealizationFor m need] : String :=
  i.cand.real.name

instance u32I : RealizationFor scale needNoOverflow9 :=
  ⟨⟨u32, 0, u32_rel, u32_sound, u32_compatible_noOverflow9⟩⟩
instance u32CheckedI : RealizationFor scale needNoOverflow9 :=
  ⟨⟨u32Checked, 0, u32Checked_rel, u32Checked_sound, u32Checked_compatible_noOverflow9⟩⟩
instance fixedI : RealizationFor scale needSmall12 :=
  ⟨⟨fixed, 1, fixed_rel, fixed_sound, fixed_compatible_small12⟩⟩

/-- The plan of T: no line; synthesis chooses. -/
def plan : String := chosen scale needNoOverflow9

/-! ## c6: overlap. Two instances meet `needNoOverflow9`; the one declared last is chosen, with
no message. -/

#guard_msgs in
theorem c6_overlap_silent : plan = "u32Checked" := by decide

/-! ## c5: a local instance attribute changes the choice inside the section, with no message. -/

section
attribute [local instance high] u32I
#guard_msgs in
theorem c5_local_changes : chosen scale needNoOverflow9 = "u32" := by decide
end

section
/-- c5, second form: a `local instance` declared in a section. -/
local instance u32LocalI : RealizationFor scale needNoOverflow9 :=
  ⟨⟨u32, 0, u32_rel, u32_sound, u32_compatible_noOverflow9⟩⟩
theorem c5_local_instance : chosen scale needNoOverflow9 = "u32" := by decide
end

theorem c5_outside_unchanged : chosen scale needNoOverflow9 = "u32Checked" := by decide

/-! ## c1 (R-13): for `Alt.needNoOverflow9` (same name string) no instance is found. -/

/--
error: failed to synthesize
  RealizationFor scale Alt.needNoOverflow9

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
#synth RealizationFor scale Alt.needNoOverflow9

/-! ## c2 (R-12): an instance whose relation theorem is about `half`: refused (type mismatch). -/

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
instance c2I : RealizationFor scale needNoOverflow9 :=
  ⟨⟨u32, 0, half_rel, u32_sound, u32_compatible_noOverflow9⟩⟩

/-! ## c3: an instance for `scale` whose relation is about `scaleCopy` is accepted (and, being
declared last, it is now the one chosen). An instance stated for `scaleCopy` is not found for
`scale`. -/

instance c3I : RealizationFor scale needNoOverflow9 :=
  ⟨⟨u32, 0, u32_rel_copy, u32_sound, u32_compatible_noOverflow9⟩⟩

instance (priority := high) c3CopyI : RealizationFor scaleCopy needNoOverflow9 :=
  ⟨⟨u32Checked, 0, u32Checked_rel, u32Checked_sound, u32Checked_compatible_noOverflow9⟩⟩

theorem c3_copy_instance_not_found_for_scale : chosen scale needNoOverflow9 = "u32" := by decide

/-! ## c7: an instance whose relation is closed by `sorry` / is an axiom: accepted, and as the
last declared it is chosen. -/

#guard_msgs in
instance c7I : RealizationFor scale needSmall12 :=
  ⟨⟨{ fixed with name := "fixedAxiom" }, 0, fixed_rel_axiom, ⟨fixed_sound.1, fixed_sound.2⟩,
    ⟨fixed_compatible_small12.1, fixed_compatible_small12.2, fixed_compatible_small12.3,
      fixed_compatible_small12.4⟩⟩⟩

theorem c7_axiom_instance_chosen : chosen scale needSmall12 = "fixedAxiom" := by decide

end F2.T
