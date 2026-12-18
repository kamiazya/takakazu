import V2.Setup
-- Review control (v2): copied from the re-review (lnf/f2-review/v2); only this comment and
-- the `#guard_msgs` lines were added. Messages pinned from observed output.
namespace F2.RV2C
open F2 Evidentc.Outcomes
def big (n : Nat) : Nat := (List.range n).foldl (· + ·) 0
def needH1 : Need Nat Nat := need (toString (big 400)) (fun x => decide (7 * x < word)) [] 9
def needH2 : Need Nat Nat := need (toString (big 401)) (fun x => decide (7 * x < word)) [] 9
theorem cH1 : Compatible needH1 u32 where
  covers _ h := h
  failures _ _ _ h := by simp [u32, firstCase] at h
  accuracy x _ _ v h := by simp only [u32, beq_iff_eq] at h; subst h; exact scale_within x
  status := by decide
theorem cH2 : Compatible needH2 u32 where
  covers _ h := h
  failures _ _ _ h := by simp [u32, firstCase] at h
  accuracy x _ _ v h := by simp only [u32, beq_iff_eq] at h; subst h; exact scale_within x
  status := by decide
#guard_msgs in
attribute [f2v2_compat] cH1 cH2
/--
error: maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
-/
#guard_msgs in
attribute [f2v2_need_tol 0] needH1 needH2
/--
error: maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
-/
#guard_msgs in
@[f2v2_plan] def p1 : Candidate scale needH1 := ⟨u32, 0, u32_rel, u32_sound, cH1⟩
/--
error: maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
-/
#guard_msgs in
@[f2v2_plan] def p2 : Candidate scale needH2 := ⟨u32, 0, u32_rel, u32_sound, cH2⟩
end F2.RV2C
