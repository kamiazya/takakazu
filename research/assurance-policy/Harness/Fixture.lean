import Harness.Path
import PlanV0

/-!
# The fixture and the grid of section 3

The policies, the `D` and `R` kinds, the claim list of a cell and the order of the cells, as
section 3 and Amendment 0 state them, and the JSON encoding of a result that `tools/compare.py`
reads beside the oracle's.
-/

namespace AssurancePolicyTrial.Harness

open Evidentc Evident.Computation Evident.Verification Evidentc.Realization
open Evidentc.Realization.OfferExamples
open Evidentc.Realization.Examples (directRust splitRust claims inputs)

/-! ## Fixture -/

/-- The offers of section 3, in the order it names them. -/
def offers : List O := [directOffer, splitOffer, fixedOffer]

/-- The sites of section 3. -/
def sites : List Site := [.rust, .wgsl]

/-- The name of the function. -/
def fnName : String := "scale"

/-- `Examples.claims` with every record of id `scale.direct.realizes` removed. -/
def base : List Assurance.Claim := claims.filter (·.id != "scale.direct.realizes")

/-- A policy of the grid: `further` is `none` (no further requirement) or the allowed list of
`reviewedAbout`. -/
def policy (evidence : Level) (own : List String) (further : Option (List String)) : Policy :=
  { evidence, ownAllowed := own,
    further := match further with
      | none => []
      | some a => [{ toFurther := reviewedAbout, allowed := a }] }

/-- The 32 policies as section 3 writes them, evidence outermost, further innermost. -/
def policySpecs : List (Level × List String × Option (List String)) := Id.run do
  let mut out := #[]
  for e in [Level.proven, Level.tested] do
    for own in [[], ["h"], ["g"], ["h", "g"]] do
      for fur in [none, some [], some ["h"], some ["r"]] do
        out := out.push (e, own, fur)
  return out.toList

/-- The 32 policies. -/
def policies : List Policy := policySpecs.map fun (e, own, fur) => policy e own fur

/-- The input of `PlanV0.check` for a policy of the grid, built here from the policy as section 3
writes it (Amendment 3, item 4), not with the library's `Policy.request`: its evidence, and
`reviewedAbout` when the policy asks a further requirement. -/
def v0Request (spec : Level × List String × Option (List String)) : Request :=
  { evidence := spec.1, further := if spec.2.2.isSome then [reviewedAbout] else [] }

def statuses : List Assurance.Status := [.proven, .tested, .assumed, .unknown, .refuted]
def assumptionLists : List (List String) := [[], ["h"], ["g"], ["h", "g"]]

/-- `D` kind `i` (0 to 79): status, then assumptions, then subject (`direct`, `split`), then range
(`full`, `half`). -/
def dRecord (i : Nat) : Assurance.Claim :=
  let rng := i % 2
  let subj := (i / 2) % 2
  let as := (i / 4) % 4
  let st := i / 16
  { id := "scale.direct.realizes", status := statuses.getD st .proven, evidence := "",
    scope := "", premises := [], assumptions := assumptionLists.getD as [],
    subject := some (subject .rust (if subj == 0 then directRust else splitRust)),
    domain := some (if rng == 0 then inputs 0 65535 else inputs 0 32767) }

/-- "absent". -/
def absent : Nat := 80

/-- The `D`-lists: the pairs `a ≤ b` of `0..80`, in lexicographic order. -/
def dLists : List (Nat × Nat) := Id.run do
  let mut out := #[]
  for a in List.range (absent + 1) do
    for b in List.range (absent + 1) do
      if a ≤ b then out := out.push (a, b)
  return out.toList

/-- `R` kind `r` (1 to 5); kind 0 is absent. -/
def rRecord : Nat → Option Assurance.Claim
  | 1 => some (review .proven [])
  | 2 => some (review .proven ["h"])
  | 3 => some (review .proven ["r"])
  | 4 => some (review .refuted [])
  | 5 => some (review .tested [])
  | _ => none
where
  review (st : Assurance.Status) (as : List String) : Assurance.Claim :=
    { id := "scale.reviewed", status := st, evidence := "", scope := "", premises := [],
      assumptions := as, subject := some "review" }

def rKinds : Nat := 6

/-- The claims of a cell. -/
def cellClaims (d : Nat × Nat) (r : Nat) : List Assurance.Claim :=
  base ++ ([d.1, d.2].filter (· != absent)).map dRecord ++ (rRecord r).toList

/-! ## JSON -/

def esc (s : String) : String :=
  s.foldl (fun acc c =>
    if c == '"' then acc ++ "\\\""
    else if c == '\\' then acc ++ "\\\\"
    else if c == '\n' then acc ++ "\\n"
    else if c.toNat < 32 then acc ++ "\\u00" ++ (if c.toNat < 16 then "0" else "1") ++
      String.singleton (Nat.toDigits 16 (c.toNat % 16)).head!
    else acc.push c) ""

def js (s : String) : String := "\"" ++ esc s ++ "\""

def jlist (xs : List String) : String := "[" ++ ",".intercalate xs ++ "]"

def jobj (kvs : List (String × String)) : String :=
  "{" ++ ",".intercalate (kvs.map fun (k, v) => js k ++ ":" ++ v) ++ "}"

def jopt (o : Option String) : String := o.getD "null"

def jnames (xs : List String) : String := jlist (xs.map js)

def statusName : Assurance.Status → String
  | .proven => "proven" | .tested => "tested" | .assumed => "assumed"
  | .unknown => "unknown" | .refuted => "refuted"

def levelName : Level → String
  | .proven => "proven" | .tested => "tested"

def jdomain (d : Assurance.Domain) : String :=
  jlist (d.constraints.map fun (v, i) => jlist [js v, toString i.lo, toString i.hi])

def jreq (r : Assurance.Requirement) : String :=
  jobj [("id", js r.claim), ("level", js (statusName r.required)),
        ("subject", jopt (r.subject.map js)), ("range", jopt (r.domain.map jdomain))]

def jareq (r : Assurance.AllowingRequirement) : String :=
  jobj [("id", js r.claim), ("level", js (statusName r.required)),
        ("subject", jopt (r.subject.map js)), ("range", jopt (r.domain.map jdomain)),
        ("allowed", jnames r.allowed)]

def jcode : Code → String
  | .rust f => jobj [("site", js "rust"), ("text", js f.print)]
  | .wgsl f => jobj [("site", js "wgsl"), ("text", js f.print)]

def jrefusal : Refusal → String
  | .unmetAssurance r => jreq r
  | r => jobj [("other", js (toString (repr r)))]

/-- A policy as the oracle writes it: `further` is `null` for no further requirement, the
allowed list for exactly `reviewedAbout`, and anything else is written as `other`. -/
def jpolicy (pol : Policy) : String :=
  jobj [("evidence", js (levelName pol.evidence)), ("ownAllowed", jnames pol.ownAllowed),
        ("further", match pol.further with
          | [] => "null"
          | [f] => if f.requirement == reviewedAbout.requirement && f.level == reviewedAbout.level
              then jnames f.allowed else jobj [("other", js "further")]
          | _ => jobj [("other", js "further")])]

def jdecision : Selection.Decision → String
  | .chosen n d => jobj [("decision", js "chosen"), ("offer", js n),
      ("metric", jopt (d.map fun x => js x.name))]
  | .refused => jobj [("decision", js "refused")]
  | d => jobj [("decision", js "other"), ("repr", js (toString (repr d)))]

def jadopted (a : List (Assurance.AllowingRequirement × List String)) : String :=
  jlist (a.map fun (r, ns) => jlist [jareq r, jnames ns])

def jplan : Except (List Refusal) Generated → String
  | .ok g => jobj [("ok", jobj [("code", jcode g.code), ("adopted", jadopted g.adopted)]),
      ("policy", jpolicy g.policy)]
  | .error rs => jobj [("refused", jlist (rs.map jrefusal))]

def jcheck : Except (List Refusal) Code → String
  | .ok c => jobj [("ok", jcode c)]
  | .error rs => jobj [("refused", jlist (rs.map jrefusal))]

/-! ## One cell -/

/-- The plan of an offer of the fixture, checked by `f`. -/
def withPlan {β : Type} (o : O)
    (f : (p : Plan Examples.scale needBoth) → Lowering wordConvention p.chosen → β) : Option β :=
  match o.fit with
  | .fits hf => some (f ⟨o.chosen, hf⟩ o.lowering)
  | .unfit _ _ => none

def jbyOffer (f : O → String) : String :=
  jobj (offers.map fun o => (o.chosen.name, f o))

/-- A request, for the key of the strict results (`strictJson`). -/
def jrequest (req : Request) : String :=
  jobj [("evidence", js (levelName req.evidence)),
        ("further", jlist (req.further.map fun f =>
          jobj [("requirement", jreq f.requirement), ("level", js (levelName f.level))]))]

/-- The strict entry of the path on the request `req` (the path's `Policy.request`) and
`PlanV0.check` on `v0req` (`v0Request`), for each offer. Both depend on the request and the claims only, so the harness
computes them once per request and claim list. -/
def strictJson (P : PathOps) (req v0req : Request) (cs : List Assurance.Claim) :
    String × String :=
  (jbyOffer fun o =>
    (withPlan o fun p l => jcheck (P.check req cs sites p l boundsBoth fnName)).getD "null",
   jbyOffer fun o =>
    (withPlan o fun p l => jcheck (PlanV0.check v0req cs sites p l boundsBoth fnName)).getD
      "null")

def jselection (s : Offer.PolicySelected Examples.scale needBoth wordConvention) :
    List (String × String) :=
  [("selection", jdecision s.record.record.decision),
   ("selectedOffer", js s.offer.chosen.name),
   ("selPolicy", jpolicy s.policy),
   ("strictView", match s.record.record.profile with
     | none => js "none"
     | some [] => js "some []"
     | some l => js s!"some [{l.length}]"),
   ("recordAdopted", match s.record.adopted with
     | none => "null"
     | some (n, ns) => jobj [("offer", js n), ("names", jnames ns)])]

def jrefusedSelection (d : Selection.Decision) : List (String × String) :=
  [("selection", jdecision d), ("selectedOffer", "null"), ("selPolicy", "null"),
   ("strictView", "null"), ("recordAdopted", "null")]

/-- Every field of one cell under the path `P`, given the strict results (`strictJson`).
The selection is read from what `Offer.generateUnder` returns (the `Offer.PolicySelected` of
`Offer.selectUnder`, or its decision); only when the plan of a chosen offer is refused, which
returns neither, `Offer.selectUnder` is called again on the same arguments. -/
def cellJson (P : PathOps) (index pi : Nat) (d : Nat × Nat) (r : Nat) (reversed : Bool)
    (pol : Policy) (cs : List Assurance.Claim) (strict : String × String) (v0req : String) :
    String :=
  let g := P.generateUnder pol accuracyFirst boundsBoth cs sites fnName offers
  let selFields : List (String × String) := match g with
    | .ok (s, _) => jselection s
    | .error (.inl d) => jrefusedSelection d
    | .error (.inr _) =>
      match P.selectUnder pol accuracyFirst boundsBoth cs sites fnName offers with
      | .ok s => jselection s
      | .error d => jrefusedSelection d
  let gen := match g with
    | .ok (_, g) => jobj [("ok", jobj [("code", jcode g.code), ("policy", jpolicy g.policy),
        ("adopted", jadopted g.adopted)])]
    | .error (.inl .refused) => jobj [("refused", js "selection")]
    | .error (.inl d) => jobj [("selectionOther", js (toString (repr d)))]
    | .error (.inr []) => jobj [("unreachable", "true")]
    | .error (.inr rs) => jobj [("refusedPlan", jlist (rs.map jrefusal))]
  let plans := jbyOffer fun o =>
    (withPlan o fun p l => jplan (P.checkUnder pol cs sites p l boundsBoth fnName)).getD "null"
  jobj ([("index", toString index), ("policyIndex", toString pi),
         ("dList", jlist [toString d.1, toString d.2]), ("rKind", toString r),
         ("reversed", if reversed then "true" else "false")] ++ selFields ++
        [("generate", gen), ("plans", plans), ("strict", strict.1), ("planV0", strict.2),
         ("v0Request", v0req)])

end AssurancePolicyTrial.Harness
