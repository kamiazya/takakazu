import OfferTrial.T5S

/-! The W controls (PREREGISTRATION.md, "Scratch controls"): each registered expected value of
`OfferTrial.expectations`, under the product's profile and under `profileM6`, `profileM7`,
`profileM8`. One line per profile and value: `<profile> <value> holds` or `<profile> <value> FAILS`.
`check.sh` judges which control is caught. Run with `lake env lean --run`. -/

open Evidentc.Realization.Selection (Candidate)
open Evident.Verification

def profiles : List (String × (Assurance.Profile → Candidate → Assurance.Profile)) :=
  [("product", fun p c => c.profile p), ("M6", OfferTrial.profileM6),
   ("M7", OfferTrial.profileM7), ("M8", OfferTrial.profileM8)]

def main : IO Unit := do
  for (pn, prof) in profiles do
    for (en, e) in OfferTrial.expectations do
      IO.println s!"{pn} {en} {if e prof then "holds" else "FAILS"}"
  -- The reasons under each profile, for the record.
  for (pn, prof) in profiles do
    for (mr, ma, mb, n) in [(true, true, true, "ttt"), (false, true, true, "ftt"),
        (true, false, true, "tft"), (true, true, false, "ttf"), (false, false, true, "fft"),
        (false, true, false, "ftf"), (true, false, false, "tff"), (false, false, false, "fff")] do
      IO.println s!"reasons {pn} P4.{n} {(repr (OfferTrial.p4Via prof mr ma mb)).pretty 1000000}"
