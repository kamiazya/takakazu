import F3.CaseC
open F3 F3.CaseC

/-! Case C measurements on the recorded sample (compiled `Float`, `#eval`): the largest error of each
procedure against the model, as an exact rational and as a binary64 approximation, and mismatch counts. -/

def errAbs (p : Float → Float) (x : Float) : Rat :=
  match floatExact x, floatExact (p x) with
  | some a, some b => let d := b - polyQ a; if d < 0 then -d else d
  | _, _ => 1000

def maxErr (p : Float → Float) : Rat := (sample.map (errAbs p)).foldl max 0

#eval for (n, p) in [("horner", hornerF), ("expand", expandF), ("reassoc", reassocF)] do
  let e := maxErr p
  IO.println s!"{n}: max |error| = {e} ≈ {(e * 10 ^ 18).floor} × 1e-18; mismatches vs reference = {mismatches p} of {refBits.length}"
#eval IO.println s!"expand vs reassoc differ on {(sample.filter fun x => (expandF x).toBits != (reassocF x).toBits).length} of {sample.length}"
#eval IO.println s!"2^-45 ≈ {((1 : Rat) / 2 ^ 45 * 10 ^ 18).floor} × 1e-18, 2^-47 ≈ {((1 : Rat) / 2 ^ 47 * 10 ^ 18).floor} × 1e-18"
