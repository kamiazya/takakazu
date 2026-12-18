import V2.Setup
-- Review control (v2): copied from the re-review (lnf/f2-review/v2); only this comment and
-- the `#guard_msgs` lines were added. Messages pinned from observed output.
def big (n : Nat) : Nat := (List.range n).foldl (· + ·) 0
def needH1 : F2.Need Nat Nat := F2.need (toString (big 400)) (fun x => decide (7 * x < F2.word)) [] 9
def needH2 : F2.Need Nat Nat := F2.need (toString (big 401)) (fun x => decide (7 * x < F2.word)) [] 9
def needH3 : F2.Need Nat Nat := F2.need (toString (big 3000)) (fun x => decide (7 * x < F2.word)) [] 9
def needH4 : F2.Need Nat Nat := F2.need (toString (big 3001)) (fun x => decide (7 * x < F2.word)) [] 9
/--
error: maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
-/
#guard_msgs in
#eval show Lean.MetaM _ from do
  let t0 ← IO.monoMsNow
  let r ← Lean.Meta.isDefEq (.const ``needH1 []) (.const ``needH2 [])
  return (r, (← IO.monoMsNow) - t0)
/--
error: maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
-/
#guard_msgs in
#eval show Lean.MetaM _ from do
  let t0 ← IO.monoMsNow
  let r ← Lean.Meta.isDefEq (.const ``needH3 []) (.const ``needH4 [])
  return (r, (← IO.monoMsNow) - t0)
