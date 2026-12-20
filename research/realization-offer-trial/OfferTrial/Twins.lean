import OfferTrial.Base
import Evidentc.Realization.Select

-- The grid is computed when the executable runs, not when it starts: a compiled program
-- evaluates closed terms at start-up (deviation D7).
set_option compiler.extract_closed false

/-!
# The hand-written twins (P2(c), and the twins of P2(a))

`hD`, `hS`, `hF`: candidates written by hand with the names, the literal subjects and the
values of section D, and **no `own` field written**, so that this module builds at the base
`7a527f6` (where `Selection.Candidate` has no such field) and at C1. P2(c) runs `twinLines`
at both commits and compares the output byte for byte.

The grid is that of oracle A in mode "plain", lists `L1`, `L2` and `L5` only, with `hD`,
`hS`, `hF` in place of `oD`, `oS`, `oF`; each line is the cell's keys and the record of
`selectWith` under the empty profile.
-/

namespace OfferTrial

open Evident.Verification Evidentc.Realization
open Evidentc.Realization.Selection (Candidate Record)

def hD : Candidate :=
  { name := "direct", subject := about "rust" L_direct, values := valuesD, claims := [] }
def hS : Candidate :=
  { name := "split", subject := about "rust" L_split, values := valuesS, claims := [] }
def hF : Candidate :=
  { name := "fixed", subject := about "wgsl" L_fixed, values := valuesF, claims := [] }

/-- The lists `L1`, `L2` and `L5` with the twins. -/
def twinLists : List (String × List Candidate) :=
  [("L1", [hS, hF, hD]), ("L2", [hD, hF, hS]), ("L5", [hD, hS, hD])]

/-- One line per cell: the keys, a tab, and the record on one line. -/
def twinLines (_ : Unit) : List String := Id.run do
  let mut out := #[]
  for (ln, ks) in twinLists do
    for (sn, _) in siteSets do
      for rn in requestNames do
        for (qn, q) in qualities do
          for m in List.range 256 do
            let ks' := ks.map fun c => { c with claims := (subset m).map (·.2) }
            let r : Record := selectWith [] q ks'
            let key := jobj [("claims", jarr ((subset m).map (·.1))), ("list", jstr ln),
              ("mode", jstr "plain"), ("quality", jstr qn), ("request", jstr rn),
              ("sites", jarr sn)]
            out := out.push (key ++ "\t" ++ (repr r).pretty 1000000)
  return out.toList

end OfferTrial
