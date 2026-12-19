import F2.Mech.N
import F2.Mech.E
import F2.Mech.S
import F2.Mech.T
import F2.Mech.R

/-!
# c8: adding a fourth realization, `u64` (64-bit wrapping), compatible with `needNoOverflow9`

**Shared by every mechanism (5 declarations):** `u64Impl`, the realization record `u64`, its
soundness, its relation theorem (`RealizesR scale u64 0`) and its compatibility with the need.
Then, per mechanism, the sites marked `c8 site` below. The selection of the existing plans is
checked again at the end.
-/

namespace F2.Fourth

open F2 Evidentc.Outcomes

def word64 : Nat := 18446744073709551616

def u64Impl (x : Nat) : Nat := 7 * x % word64 / 10

def u64 : Realization Nat Nat Unit where
  name := "u64"
  claim := claimOf .proven "F2.Fourth.u64_rel" "7 x < 2^64"
  decl := { space := fun x => decide (7 * x < word64), failures := [],
            success := fun x v => v == scale x, successWitness := some (0, 0) }
  impl x := .ok (u64Impl x)

theorem u64Impl_eq (x : Nat) (h : 7 * x < word64) : u64Impl x = scale x := by
  simp only [u64Impl, scale, Nat.mod_eq_of_lt h]

theorem u64_sound : u64.Sound :=
  ⟨fun _ _ _ _ he => by simp [u64] at he,
   fun x hx v hv => by
    simp only [u64, Outcome.ok.injEq] at hv; subst hv
    simp only [u64, decide_eq_true_eq] at hx
    simp [u64, Decl.expected, firstCase, u64Impl_eq x hx]⟩

-- c8 site (R): the attribute on the shared relation theorem.
@[f2_realizes scale] theorem u64_rel : RealizesR scale u64 0 := by
  intro x hx v hv
  simp only [u64, decide_eq_true_eq] at hx
  simp only [u64, Outcome.ok.injEq] at hv
  subst hv; rw [u64Impl_eq x hx]; omega

-- c8 site (R): the attribute on the shared compatibility theorem.
@[f2_compat] theorem u64_compatible_noOverflow9 : Compatible needNoOverflow9 u64 where
  covers x h := by
    have h1 : 7 * x < word := of_decide_eq_true h
    exact decide_eq_true (show 7 * x < word64 by unfold word64; unfold word at h1; omega)
  failures _ _ _ h := by simp [u64, firstCase] at h
  accuracy x _ _ v h := by
    simp only [u64, beq_iff_eq] at h; subst h; exact scale_within x
  status := by decide

/-! ## Per mechanism -/

-- c8 site (N): one more entry in the table (an edit of `N.table`; here a new list).
def tableN : List (N.Subst Nat Nat Unit) :=
  N.table ++
  [{ src := "scale", need := needNoOverflow9, dst := u64, relation := "F2.Fourth.u64_rel",
     sound := u64_sound, compatible := u64_compatible_noOverflow9 }]

-- c8 site (E): one new candidate.
def u64Cand : Candidate scale needNoOverflow9 :=
  ⟨u64, 0, u64_rel, u64_sound, u64_compatible_noOverflow9⟩

-- c8 site (S): one new bundle, and an edit of `S.scaleBundles` (here a new list).
def u64B : S.Bundle := ⟨scale, u64, 0, u64_rel, u64_sound, needNoOverflow9, u64_compatible_noOverflow9⟩
def scaleBundles : List S.Bundle := S.scaleBundles ++ [u64B]

-- c8 site (T): one new instance. It silently becomes the choice (declared last).
instance u64I : T.RealizationFor scale needNoOverflow9 :=
  ⟨⟨u64, 0, u64_rel, u64_sound, u64_compatible_noOverflow9⟩⟩

/-! ## Effect on the existing selections -/

theorem n_unchanged : N.chosen (N.select tableN "scale" "u32" "no-overflow/0.9") = some "u32" := by
  decide
theorem e_unchanged : E.plan.real.name = "u32" := by decide
theorem s_unchanged :
    ((S.select scaleBundles "u32" "no-overflow/0.9").map (·.real.name)) = some "u32" := by decide

/-- T: the selection changed from `u32Checked` (before, `T.c6_overlap_silent`) to `u64`. -/
theorem t_changed : T.chosen scale needNoOverflow9 = "u64" := by decide

/-- R: the explicit plan is unchanged; the candidate list now includes `u64`, and the automatic
choice is refused as before. -/
theorem r_unchanged : R.planScale.real.name = "u32" := by decide

/--
info: [`F2.Fourth.u64, `F2.u32, `F2.u32Checked]
-/
#guard_msgs in
#eval R.candidates ``scale ``needNoOverflow9

/--
info: "plan F2.R.planScale uses F2.u32"
-/
#guard_msgs in
#eval R.planFor ``scale ``needNoOverflow9

/--
info: "refused (precondition): ambiguous, candidates [F2.Fourth.u64, F2.u32, F2.u32Checked]"
-/
#guard_msgs in
#eval R.autoSelect ``scale ``needNoOverflow9

end F2.Fourth
