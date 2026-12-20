import ProductPath.Fixture

/-!
# The selection: predictions P2 to P12

Each record below is evaluated by compiled code (`#guard`), with `pinned`, which also guards
that a copy of the expected record with one field changed is not the record (NC5). The
theorems are checked by the kernel.
-/

namespace ProductPath

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization
open Evident.Computation.Quality (Metric Bound TieRule)
open Evidentc.Realization.Selection (Candidate Record Decision Exclusion Step)

/-! ## Harness -/

/-- Copies of `r`, each with one field changed (NC5). -/
def recordMutants (r : Record) : List Record :=
  [{ r with profile := if r.profile == none then some [] else none },
   { r with considered := r.considered ++ ["mutant"] },
   { r with excluded := r.excluded ++ [("mutant", [])] },
   { r with comparison := r.comparison ++ [{ metric := maxError, best := 9, kept := [] }] },
   { r with decision := if r.decision == .refused then .tie [] else .refused }]

/-- The record is the expected one, and no copy of the expected one with a field changed is. -/
def pinned (actual expected : Record) : Bool :=
  actual == expected && (recordMutants expected).all (· != actual)

/-- The names of a list of facts. -/
def names (fs : List Selection.Facts) : List String := fs.map (·.name)

/-! ## P2: accuracy first -/

def recP2 : Record :=
  { profile := some Pcommon, considered := ["direct", "fixed", "split"], excluded := [],
    comparison := [{ metric := maxError, best := 0, kept := ["direct", "split"] },
      { metric := divisions, best := 1, kept := ["direct"] }],
    decision := .chosen "direct" (some divisions) }

#guard pinned (selectWith Pcommon Q1 cands) recP2

/-! ## P3: fewest divisions -/

#guard pinned (selectWith Pcommon Q2 cands)
  { profile := some Pcommon, considered := ["direct", "fixed", "split"], excluded := [],
    comparison := [{ metric := divisions, best := 0, kept := ["fixed"] }],
    decision := .chosen "fixed" (some divisions) }

/-! ## P4: an upper bound -/

#guard pinned (selectWith Pcommon Q3 cands)
  { profile := some Pcommon, considered := ["direct", "fixed", "split"],
    excluded := [("fixed", [.violates { metric := maxError, limit := 0 } 2])],
    comparison := [{ metric := divisions, best := 1, kept := ["direct"] }],
    decision := .chosen "direct" (some divisions) }

/-- P4: `fixed` has a reason to be excluded under `Q3`. -/
theorem cF_excluded_Q3 : exclusions Q3 (cF.facts Pcommon) ≠ [] := by decide

/-- P4: `fixed` is never chosen under `Q3`, nor named by a tie rule, in any list that contains
it (`selectWith_excluded_not_chosen`). -/
theorem fixed_never_chosen_Q3 (ks : List Candidate) (h : cF ∈ ks) :
    (∀ d, (selectWith Pcommon Q3 ks).decision ≠ .chosen "fixed" d) ∧
      ∀ ns, (selectWith Pcommon Q3 ks).decision ≠ .tieBroken "fixed" ns :=
  selectWith_excluded_not_chosen h cF_excluded_Q3

/-! ## P5: a lower bound, and a missing value -/

#guard pinned (selectWith Pcommon Q4 cands)
  { profile := some Pcommon, considered := ["direct", "fixed", "split"],
    excluded := [("direct", [.violates { metric := inputBits, limit := 30 } 29]),
      ("fixed", [.violates { metric := inputBits, limit := 30 } 16])],
    comparison := [], decision := .chosen "split" none }

/-- `cS` without `inputBits`. -/
def cSnoBits : Candidate := { cS with values := [(maxError, 0), (divisions, 3)] }

#guard pinned (selectWith Pcommon Q4 [cD, cSnoBits, cF])
  { profile := some Pcommon, considered := ["direct", "fixed", "split"],
    excluded := [("direct", [.violates { metric := inputBits, limit := 30 } 29]),
      ("fixed", [.violates { metric := inputBits, limit := 30 } 16]),
      ("split", [.missing inputBits])],
    comparison := [], decision := .refused }

/-! ## P6: a tie is refused by default -/

#guard pinned (selectWith Pcommon Q5 cands)
  { profile := some Pcommon, considered := ["direct", "fixed", "split"], excluded := [],
    comparison := [{ metric := maxError, best := 0, kept := ["direct", "split"] }],
    decision := .tie ["direct", "split"] }

/-- P6, NC4: under `Q5` no list of candidates and no profile gives `tieBroken`
(`selectWith_tie_not_broken`). -/
theorem Q5_never_tieBroken (p : Assurance.Profile) (ks : List Candidate) (n : String)
    (ns : List String) : (selectWith p Q5 ks).decision ≠ .tieBroken n ns :=
  selectWith_tie_not_broken rfl n ns

/-! ## P7: the tie rule `leastName` -/

#guard pinned (selectWith Pcommon Q6 cands)
  { profile := some Pcommon, considered := ["direct", "fixed", "split"], excluded := [],
    comparison := [{ metric := maxError, best := 0, kept := ["direct", "split"] }],
    decision := .tieBroken "direct" ["direct", "split"] }

#guard pinned (selectWith Pcommon { Q1 with tie := .leastName } cands) recP2

/-! ## P8: duplicate names -/

def list8 : List Candidate := [cD, cS, cF, cD2]

#guard allQ.all fun q => pinned (selectWith Pcommon q list8)
  { profile := some Pcommon, considered := ["direct", "direct", "fixed", "split"],
    excluded := [], comparison := [], decision := .duplicateNames ["direct"] }

/-- P8: for every quality requirement, the decision on `list8` is `duplicateNames` with the
repeated names (`selectWith_duplicateNames_iff`); that these are `["direct"]` is evaluated by
the guard above (the kernel does not reduce the sort of `sortNames`). -/
theorem list8_duplicateNames (q : Quality.Requirement) :
    (selectWith Pcommon q list8).decision =
      .duplicateNames (repeated (sortNames (list8.map (·.name)))) :=
  selectWith_duplicateNames_iff.2 ⟨by decide, rfl⟩

/-! ## P9: duplicate subjects -/

def list9 : List Candidate := [cD, cS, { cD with name := "direct-copy" }]

#guard allQ.all fun q => pinned (selectWith Pcommon q list9)
  { profile := some Pcommon, considered := ["direct", "direct-copy", "split"],
    excluded := [], comparison := [], decision := .duplicateSubjects [cD.subject] }

/-- The subjects of `list9` are not distinct: the first and the third are the subject of
`cD`. -/
theorem list9_subjects_not_nodup : ¬ (list9.map (·.subject)).Nodup := fun h =>
  (List.nodup_cons.1 h).1 (List.Mem.tail _ (List.Mem.head _))

/-- P9: for every quality requirement, the decision on `list9` is `duplicateSubjects` with the
repeated subjects (`selectWith_duplicateSubjects_iff`); which subjects these are depends on the
printed text, and is evaluated by the guard above. -/
theorem list9_duplicateSubjects (q : Quality.Requirement) :
    (selectWith Pcommon q list9).decision =
      .duplicateSubjects (repeated (sortNames (list9.map (·.subject)))) :=
  selectWith_duplicateSubjects_iff.2 ⟨by decide, list9_subjects_not_nodup, rfl⟩

/-! ## P10: `bestCandidates` and `admitted` -/

#guard names (bestCandidates Pcommon Q5 cands) == ["direct", "split"]
#guard names (bestCandidates Pcommon Q1 cands) == ["direct"]
#guard names (bestCandidates Pcommon Q3 cands) == ["direct"]
#guard allQ.all fun q => names (bestCandidates Pcommon q list8) == []
#guard allQ.all fun q => names (bestCandidates Pcommon q list9) == []
#guard (admitted Pcommon Q3 cands).map (·.candidate.name) == ["direct", "split"]
#guard allQ.all fun q => (admitted Pcommon q list8).map (·.candidate.name) == []
#guard allQ.all fun q => (admitted Pcommon q list9).map (·.candidate.name) == []

/-! ## P11: an ambiguous value, and an undetermined comparison -/

/-- `cD` listing `maxError` twice. -/
def cDtwice : Candidate := { cD with values := (maxError, 0) :: vD }

#guard pinned (selectWith Pcommon Q1 [cDtwice, cS, cF])
  { profile := some Pcommon, considered := ["direct", "fixed", "split"],
    excluded := [("direct", [.ambiguousValue maxError])],
    comparison := [{ metric := maxError, best := 0, kept := ["split"] }],
    decision := .chosen "split" (some maxError) }

/-- `cF` without `divisions`. -/
def cFuncounted : Candidate := { cF with values := [(maxError, 2), (inputBits, 16)] }

#guard pinned (selectWith Pcommon Q2 [cD, cS, cFuncounted])
  { profile := some Pcommon, considered := ["direct", "fixed", "split"], excluded := [],
    comparison := [], decision := .undetermined ["direct", "fixed", "split"] divisions }

/-! ## P12: evidence in the selection -/

/-- What `Pown id` asks of the candidate `c`, as an exclusion states it. -/
def askedOf (id : String) (c : Candidate) : Assurance.Requirement :=
  { claim := id, required := .proven, subject := some c.subject, domain := some (upTo 65535) }

-- Missing evidence: `split` without a claim is excluded, and `direct` is chosen.
#guard pinned (selectWith Pcommon Q1 [cD, { cS with claims := [] }, cF])
  { profile := some Pcommon, considered := ["direct", "fixed", "split"],
    excluded := [("split", [.unmetAssurance [askedOf "scale.realizes" cS]])],
    comparison := [{ metric := maxError, best := 0, kept := ["direct"] }],
    decision := .chosen "direct" (some maxError) }

-- Every candidate unclaimed: refused.
#guard pinned (selectWith Pcommon Q1 (cands.map fun c => { c with claims := [] }))
  { profile := some Pcommon, considered := ["direct", "fixed", "split"],
    excluded := [("direct", [.unmetAssurance [askedOf "scale.realizes" cD]]),
      ("fixed", [.unmetAssurance [askedOf "scale.realizes" cF]]),
      ("split", [.unmetAssurance [askedOf "scale.realizes" cS]])],
    comparison := [], decision := .refused }

/-- The candidates with the claims `K`, each under its own id. -/
def candsK : List Candidate :=
  [{ cD with claims := [kD] }, { cS with claims := [kS] }, { cF with claims := [kF] }]

-- One profile cannot ask each realization's own id: under the id of `direct`, the others are
-- excluded.
#guard pinned (selectWith (Pown "scale.direct.realizes") Q1 candsK)
  { profile := some (Pown "scale.direct.realizes"), considered := ["direct", "fixed", "split"],
    excluded := [("fixed", [.unmetAssurance [askedOf "scale.direct.realizes" cF]]),
      ("split", [.unmetAssurance [askedOf "scale.direct.realizes" cS]])],
    comparison := [], decision := .chosen "direct" none }

-- The empty profile with no claims: the record of P2, but for the profile it states.
#guard pinned (selectWith P0 Q1 (cands.map fun c => { c with claims := [] }))
  { recP2 with profile := some P0 }
#guard selectWith P0 Q1 (cands.map fun c => { c with claims := [] }) != recP2

end ProductPath
