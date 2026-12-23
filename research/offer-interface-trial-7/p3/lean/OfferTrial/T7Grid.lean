import Evidentc.Realization.GenerateExamples

/-!
# Trial 7 at F (`49b2f42`): the grid's inputs and its printer (section 4.3)

The sets of every axis and the rule that combines them are in p3/GRID.md; `tools/grid.py`
writes the cells, and `mains/T7GridPrint.lean` reads them and prints, for each, one JSON object
(the format of GRID.md, read by trial 4's `compare.py`). The printed subject text is compared by
equality only: it is printed as an equality class (`own`: the subject of the offer's own code at
its site; `other`; `-`: no subject).

**The functions the outputs are computed with are a parameter** (`Params`). `Params.F` holds F's
own functions, so the grid of B3 is printed with F's functions and nothing else. The output
mutants of B4 are printed with the same printer and another `Params` (`Out/<row>.lean`;
`OUTPUT-MUTANTS.md`).

Inputs are built from F's examples (`Examples`, `RangeExamples`, `OfferExamples`,
`GenerateExamples`) and from the generic forms below, whose proofs make every range and domain
form sound for any list of intervals. Nothing in this file had been elaborated when it was
written (P3 elaborates nothing; section 7.2 forbids running the grid at F before registration).
-/

-- TODO-P1c: set to 4 times the largest calibrated need, rounded up (DECISIONS.md item 6).
set_option maxRecDepth 8192
-- TODO-P1c: set to 4 times the largest calibrated need, rounded up (DECISIONS.md item 6).
set_option maxHeartbeats 400000

namespace Evidentc.Realization.Trial7.Grid

open Evidentc Evident.Computation Evident.Verification
open Evident.Computation.Quality (TieRule)
open Evidentc.Realization.Selection (Candidate Decision)
open Evidentc.Realization.Examples Evidentc.Realization.RangeExamples
  Evidentc.Realization.OfferExamples Evidentc.Realization.GenerateExamples

/-! ## The functions the outputs are computed with -/

/-- The functions of F that the output mutants of B4 change, as one parameter of the printer.
`generate` returns `none` when the output of a cell is not produced (`OUTPUT-MUTANTS.md`); F's
`generate` always returns `some`. -/
structure Params where
  coverCheck : ∀ {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}
    {c : Contract m need.interface}, RangeForm need conv → DomainForm conv c → Cover need c
  decideFit : ∀ {α : Type} {m : α → Nat} {need : Need Site α} {c : Contract m need.interface},
    Cover need c → (s : Site) → FitDecision need c s
  plan : ∀ {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface},
    (o : Offer m need conv) → o.Member → Option (Plan m need)
  asks : ∀ {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface},
    (o : Offer m need conv) → o.Member → Request → Bounds need conv → Code →
      List Assurance.Requirement
  values : ∀ {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface},
    (o : Offer m need conv) → o.Fitting → List (Quality.Metric × Nat)
  candidateId : ∀ {α : Type} {m : α → Nat} {need : Need Site α}
    {conv : Convention need.interface}, Offer m need conv → CandidateId
  le : CandidateId → CandidateId → Bool
  selectWith : Assurance.Profile → Quality.Requirement → List (Candidate CandidateId) →
    Selection.Record CandidateId
  collect : List (Offer scale needSmall wordConvention) →
    Except (List Collision) (List (Offer scale needSmall wordConvention))
  generate : GenerationInput scale needSmall wordConvention →
    Option (Except Offer.GenerationRefusal (Offer.Generated scale needSmall wordConvention))

/-- F's own functions: the grid of B3. -/
def Params.F : Params where
  coverCheck := coverCheck
  decideFit := decideFit
  plan := Offer.plan?
  asks := Offer.asks
  values := Offer.values
  candidateId := Offer.candidateId
  le := CandidateId.order.le
  selectWith := selectWith CandidateId.order
  collect := Offer.collect
  generate := fun input => some (Offer.generate input)

/-! ## The axis sets (GRID.md) -/

/-- The interval lists: equal (with itself), nested (`[0,9]` in `[0,65535]`), disjoint
(`[65536,4294967295]` and `[0,65535]`), and of a different length (two intervals). -/
def lists : List (List Assurance.Interval) :=
  [[⟨0, 65535⟩], [⟨0, 9⟩], [⟨65536, 4294967295⟩], [⟨0, 65535⟩, ⟨0, 65535⟩]]

def accuracies : List Accuracy := [.exact, .within 0, .within 1, .within 2]

def siteSets : List (Site → Bool) :=
  [fun _ => false, fun s => s == .rust, fun s => s == .wgsl, fun _ => true]

def sites : List Site := [.rust, .wgsl]

def levels : List Level := [.proven, .tested]

def labels : List String := ["a", "b"]

/-! ## Generic range and domain forms over the words -/

/-- The need whose inputs are the words inside the intervals `r`. -/
def needOf (r : List Assurance.Interval) (acc : Accuracy) (ss : Site → Bool) : Need Site Nat where
  interface := wordInterface
  space := fun a => ∃ x : BitVec 32, x.toNat = a ∧ Within r (wordConvention.args x)
  accuracy := acc
  sites := ss

/-- The range form of `needOf r`. With `cmp`, it carries its completeness part (SPEC.md's H4):
every word inside `r` is an input of the need, by `needOf`'s definition (`readIn` is
`BitVec.toNat`, `Plan.lean`:286). -/
def rangeOf (r : List Assurance.Interval) (acc : Accuracy) (ss : Site → Bool) (cmp : Bool) :
    RangeForm (needOf r acc ss) wordConvention where
  intervals := r
  sound := fun x ⟨y, hy, hw⟩ => (BitVec.eq_of_toNat_eq hy) ▸ hw
  represented := fun _ ⟨x, hx, _⟩ => ⟨x, hx⟩
  complete := if cmp then some ⟨fun x h => ⟨x, rfl, h⟩⟩ else none

/-- The contract whose domain is the words inside the intervals `d`. -/
def contractOf (d : List Assurance.Interval) (acc : Accuracy) : Contract scale wordInterface where
  domain := fun a => a < 2 ^ 32 ∧ ∀ x : BitVec 32, x.toNat = a → Within d (wordConvention.args x)
  accuracy := acc

def domainOf (d : List Assurance.Interval) (acc : Accuracy) :
    DomainForm wordConvention (contractOf d acc) where
  intervals := d
  sound := fun x h => ⟨x.isLt, fun y hy => (BitVec.eq_of_toNat_eq hy) ▸ h⟩

/-- `split` is exact on every word, so it holds every `contractOf`. -/
theorem holdsOf (d : List Assurance.Interval) (acc : Accuracy) :
    (contractOf d acc).Holds split.impl.impl := by
  obtain ⟨h1, h2⟩ := split.realizes
  exact ⟨fun a ha => h1 a ha.1,
    fun x hx => Accuracy.implies_sound (p := .exact) rfl (h2 x hx.1)⟩

/-! ## Printers -/

/-- A JSON string literal: `"`, `\`, and the control characters below U+0020 escaped. -/
def jsonStr (s : String) : String :=
  "\"" ++ String.join (s.toList.map fun c =>
    if c == '"' then "\\\"" else if c == '\\' then "\\\\"
    else if c == '\n' then "\\n" else if c == '\t' then "\\t" else if c == '\r' then "\\r"
    else if c.toNat < 32 then
      "\\u00" ++ String.mk [Nat.digitChar (c.toNat / 16), Nat.digitChar (c.toNat % 16)]
    else c.toString) ++ "\""

/-- One output line: the cell's identity in the six keys of trial 4's `compare.py` (`mode`: the
group; `list`: the axis indices; the other four `null`), then the output fields, as strings. -/
def jsonLine (g : String) (ix : List Nat) (fields : List (String × String)) : String :=
  "{\"mode\":" ++ jsonStr g ++ ",\"list\":[" ++ ",".intercalate (ix.map toString) ++
    "],\"sites\":null,\"request\":null,\"quality\":null,\"claims\":null" ++
    String.join (fields.map fun f => "," ++ jsonStr f.1 ++ ":" ++ jsonStr f.2) ++ "}"

def reasonText : FitReason → String
  | .domain => "domain"
  | .accuracy => "accuracy"
  | .site => "site"

def fitText {α : Type} {m : α → Nat} {need : Need Site α} {c : Contract m need.interface}
    {s : Site} : FitDecision need c s → String
  | .fits _ => "fits"
  | .unfit why _ => "unfit " ++ reasonText why
  | .unknown why => "unknown " ++ reasonText why

def siteText : Site → String
  | .rust => "rust"
  | .wgsl => "wgsl"

def classOf (own : Option String) : Option String → String
  | none => "-"
  | some t => if own == some t then "own" else "other"

def reqText (own : Option String) (r : Assurance.Requirement) : String :=
  s!"({r.claim},{reprStr r.required},{classOf own r.subject},{reprStr r.domain})"

def listText {β : Type} (f : β → String) (l : List β) : String :=
  "[" ++ ",".intercalate (l.map f) ++ "]"

def codeOf {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}
    (o : Offer m need conv) : Option Code :=
  match o.code? "scale" with
  | .ok c => some c
  | .error _ => none

def ownSubject {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}
    (o : Offer m need conv) : Option String :=
  (codeOf o).map fun c => subject o.site c.print

/-! ## Group F: fit, plan, asks and values -/

def entryOf (P : Params) (r d : List Assurance.Interval) (accN accC : Accuracy)
    (ss : Site → Bool) (s : Site) (proof cmp : Bool) : Entry scale (needOf r accN ss) split.impl s where
  contract := contractOf d accC
  fit := P.decideFit (P.coverCheck (rangeOf r accN ss cmp) (domainOf d accC)) s
  proof := if proof then some ⟨holdsOf d accC⟩ else none
  claim := "entry"

def offerOf (P : Params) (r d : List Assurance.Interval) (accN accC : Accuracy)
    (ss : Site → Bool) (s : Site) (proof cmp : Bool) (label : String) :
    Offer scale (needOf r accN ss) wordConvention where
  impl := split.impl
  lowering := splitLowering
  site := s
  entries := [entryOf P r d accN accC ss s proof cmp]
  label := label

def cellF (P : Params) (ix : List Nat) : List (String × String) :=
  match ix with
  | [ri, di, ani, aci, ssi, si, pi, li, lbi, ci] =>
    let r := lists.getD ri []
    let d := lists.getD di []
    let accN := accuracies.getD ani .exact
    let accC := accuracies.getD aci .exact
    let ss := siteSets.getD ssi (fun _ => false)
    let s := sites.getD si .rust
    let o := offerOf P r d accN accC ss s (pi == 0) (ci == 1) (labels.getD lbi "a")
    let e : o.Member := ⟨entryOf P r d accN accC ss s (pi == 0) (ci == 1), List.mem_singleton_self _⟩
    let req : Request := { evidence := levels.getD li .proven, further := [] }
    let own := ownSubject o
    let asks := match codeOf o with
      | some c => listText (reqText own) (P.asks o e req (rangeOf r accN ss (ci == 1)).bounds c)
      | none => "notGenerated"
    [("fit", fitText e.1.fit), ("plan", toString (P.plan o e).isSome), ("asks", asks),
      ("values", listText (fun v => toString v.2) ((o.fitting.map (P.values o)).flatten))]
  | _ => [("malformed", "")]

/-! ## Group I: pairs of offers -/

def modelOffer (P : Params) (i : Nat) (s : Site) (label : String) : CandidateId :=
  match i with
  | 0 => P.candidateId ({ impl := direct.impl, lowering := directLowering, site := s, entries := [],
      label } : Offer scale needSmall wordConvention)
  | 1 => P.candidateId ({ impl := split.impl, lowering := splitLowering, site := s, entries := [],
      label } : Offer scale needSmall wordConvention)
  | 2 => P.candidateId ({ impl := fixed.impl, lowering := fixedLowering, site := s, entries := [],
      label } : Offer scale needApprox wordConvention)
  | _ => P.candidateId ({ impl := narrowImpl, lowering := directLowering, site := s, entries := [],
      label } : Offer scale needSmall wordConvention)

def cellI (P : Params) (ix : List Nat) : List (String × String) :=
  match ix with
  | [m1, s1, l1, m2, s2, l2] =>
    let a := modelOffer P m1 (sites.getD s1 .rust) (labels.getD l1 "a")
    let b := modelOffer P m2 (sites.getD s2 .rust) (labels.getD l2 "a")
    [("idEq", toString (decide (a = b))), ("le12", toString (P.le a b)),
      ("le21", toString (P.le b a))]
  | _ => [("malformed", "")]

/-! ## Group S: `selectWith` -/

/-- The four keys: the models of group I in Rust. The fourth (`narrow`) is structurally equal to
the first, so a list with both has one key twice. -/
def keyNames : List (CandidateId × String) :=
  [(modelOffer Params.F 0 .rust "a", "direct"), (modelOffer Params.F 1 .rust "a", "split"),
    (modelOffer Params.F 2 .rust "a", "fixed")]

def keyText (k : CandidateId) : String :=
  match keyNames.find? (·.1 == k) with
  | some (_, n) => n
  | none => "unnamed"

def decisionText : Decision CandidateId → String
  | .chosen k by_ => s!"chosen {keyText k} {(by_.map (·.name)).getD "-"}"
  | .tieBroken k ks => s!"tieBroken {keyText k} {listText keyText ks}"
  | .tie ks => s!"tie {listText keyText ks}"
  | .undetermined ks mt => s!"undetermined {listText keyText ks} {mt.name}"
  | .duplicateKeys ks => s!"duplicateKeys {listText keyText ks}"
  | .duplicateSubjects ss => s!"duplicateSubjects {listText id ss}"
  | .refused => "refused"

/-- The candidate of key `i`. Its subject is `subject-<i>` (order 0) or `subject-<3 - i>` (order
1, the names in the reverse order), so that either key order has a cell where the name order
prefers the greater key (section 6.3, P6). -/
def candOf (ord i : Nat) : Candidate CandidateId :=
  { key := modelOffer Params.F i .rust "a",
    subject := if ord == 0 then s!"subject-{i}" else s!"subject-{3 - i}",
    values := [(errorMetric, 0)], claims := [] }

def ties : List TieRule := [.refuse, .leastName]
def cellS (P : Params) (ix : List Nat) : List (String × String) :=
  match ix with
  | tie :: ord :: _ :: ks =>
    let q : Quality.Requirement :=
      { hard := [], objectives := [errorMetric], tie := ties.getD tie .refuse }
    [("decision", decisionText (P.selectWith [] q (ks.map (candOf ord))).decision)]
  | _ => [("malformed", "")]

/-! ## Group G: collect, feasible selection and generation -/

def otherSite : Site → Site
  | .rust => .wgsl
  | .wgsl => .rust

def splitEntryAt (s : Site) : Entry scale needSmall split.impl s where
  contract := split.contract
  fit := decideFit (coverCheck smallRange splitDomain) s
  proof := some ⟨split.realizes⟩
  claim := "split"

def splitAt (s : Site) : Offer scale needSmall wordConvention where
  impl := split.impl
  lowering := splitLowering
  site := s
  entries := [splitEntryAt s]
  label := "split"

/-- `direct` with a narrower domain (`[0,9]`) and no proof: one `CandidateId` with `directAt s`,
differing in a domain. -/
def directNarrowAt (s : Site) : Offer scale needSmall wordConvention :=
  { directAt s with
    label := "narrow"
    entries := [{ contract := contractOf [⟨0, 9⟩] .exact
                  fit := decideFit (coverCheck smallRange (domainOf [⟨0, 9⟩] .exact)) s
                  proof := none
                  claim := "direct" }] }

def offerLists (s : Site) : List (List (Offer scale needSmall wordConvention)) :=
  [[], [directAt s], [directAt s, splitAt s], [directAt s, splitAt s, directAt (otherSite s)],
    [directAt s, directNarrowAt s], [directAt s, { directAt s with label := "copy" }],
    [directAt s, directAt s]]

def reserveHead : List (Offer scale needSmall wordConvention) → List (Offer scale needSmall wordConvention)
  | [] => []
  | o :: os => { o with entries := o.entries.map fun e => { e with claim := codeLinkClaim } } :: os

def furtherSat : Further := { requirement := { claim := "further-sat", required := .proven }, level := .proven }
def furtherUns : Further := { requirement := { claim := "further-uns", required := .proven }, level := .proven }
def furtherLink : Further := { requirement := { claim := codeLinkClaim, required := .proven }, level := .proven }

def furthers : List (List Further) := [[], [furtherSat], [furtherUns], [furtherLink]]

def textAt (s : Site) : String :=
  match codeOf (directAt s) with
  | some c => c.print
  | none => ""

def claimsOf (s : Site) (link entry further : Bool) : List Assurance.Claim :=
  (if link then [provenAbout codeLinkClaim s (textAt s) 0 65535] else []) ++
  (if entry then [provenAbout "direct" s (textAt s) 0 65535] else []) ++
  (if further then [provenAbout "further-sat" s (textAt s) 0 65535] else [])

def profiles : List Assurance.Profile := [[], [{ claim := "direct", required := .proven }]]

/-- A requirement as the report holds it (section 5.4.1, point 4): its subject is already the
report's form (`rust: sha256:<hex>`, `wgsl: sha256:<hex>`, or `sha256:<hex>` of another text),
printed as it is. -/
def reportedReqText (r : Assurance.Requirement) : String :=
  s!"({r.claim},{reprStr r.required},{(r.subject.map id).getD "-"},{reprStr r.domain})"

/-- A refusal of a printer as the report holds it: the requirement by `reportedReqText`, the
message of `notLowerable` as its reference (`Offer.textRef`), the others by `reprStr`. -/
def refusalOfText : Evidentc.Realization.Refusal → String
  | .unmetAssurance r => s!"unmetAssurance {reportedReqText r}"
  | .notLowerable msg => s!"notLowerable {msg}"
  | r => reprStr r

/-- A drop reason as the report holds it (`Offer.reportDrop`), in full: every failing
requirement with its reported subject and every printer refusal with its reported message. -/
def dropText : DropReason → String
  | .reservedClaim id => s!"reservedClaim {id}"
  | .unfit why => s!"unfit {reasonText why}"
  | .fitUnknown why => s!"fitUnknown {reasonText why}"
  | .noFit => "noFit"
  | .ambiguous n => s!"ambiguous {n}"
  | .siteUnavailable s => s!"siteUnavailable {siteText s}"
  | .noProof => "noProof"
  | .notGenerated r => s!"notGenerated {refusalOfText r}"
  | .unmetAssurance fs => s!"unmetAssurance {listText reportedReqText fs}"

def refusalText : Offer.RefusalReason → String
  | .profileUnsupported => "profileUnsupported"
  | .reservedClaim id => s!"reservedClaim {id}"
  | .missingObjective mt => s!"missingObjective {mt.name}"
  | .notChosen => "notChosen"

/-- The name of a `CandidateId`, by the `CandidateId`s that `P` gives the named offers. -/
def idText (P : Params) (s : Site) (k : CandidateId) : String :=
  if k == P.candidateId (directAt s) then "direct-here"
  else if k == P.candidateId (directAt (otherSite s)) then "direct-other"
  else if k == P.candidateId (splitAt s) then "split-here"
  else "unnamed"

def droppedText (P : Params) (s : Site) (dr : List (CandidateId × DropReason)) : String :=
  listText (fun d => s!"({idText P s d.1},{dropText d.2})") dr

def collisionText (P : Params) (s : Site) (c : Collision) : String :=
  s!"({idText P s c.id},{listText id c.labels})"

def cellG (P : Params) (ix : List Nat) : List (String × String) :=
  match ix with
  | [oi, fi, ri, cl, ce, cf, si, pi] =>
    let s := sites.getD si .rust
    let base := (offerLists s).getD oi []
    let offers := if ri == 0 then base else reserveHead base
    let input : GenerationInput scale needSmall wordConvention :=
      { request := { evidence := .proven, further := furthers.getD fi [] }
        range := smallRange
        claims := claimsOf s (cl == 0) (ce == 0) (cf == 0)
        available := [.rust, .wgsl]
        name := "scale"
        quality := leastFirst
        profile := profiles.getD pi []
        offers }
    let collect := match P.collect offers with
      | .error cs => s!"collisions {listText (collisionText P s) cs}"
      | .ok os => s!"ok {listText (·.label) os}"
    let gen := match P.generate input with
      | none => "not-produced"
      | some (.error (.collisions cs)) => s!"refused collisions {listText (collisionText P s) cs}"
      | some (.error (.selection r dr why)) =>
        s!"refused selection {refusalText why} {decisionText r.decision} {droppedText P s dr}"
      | some (.error .profileUnsupported) => "refused profileUnsupported"
      | some (.ok g) =>
        let own := some (subject g.chosen.offer.site g.code.print)
        s!"chosen {idText P s g.record.chosen} " ++
          s!"support {listText (fun p => s!"({p.1.claim},{reprStr p.1.required},{classOf own p.1.subject})") g.record.support} " ++
          s!"dropped {droppedText P s g.record.dropped} merged {listText id g.record.merged}"
    [("collect", collect), ("generate", gen)]
  | _ => [("malformed", "")]

/-! ## One line -/

/-- The output line of one cell line of `tools/grid.py`, computed with the functions `P`. -/
def cell (P : Params) (line : String) : String :=
  match line.splitOn "\t" with
  | g :: rest =>
    let ix := rest.map String.toNat!
    jsonLine g ix
      (if g == "F" then cellF P ix
      else if g == "I" then cellI P ix
      else if g == "S" then cellS P ix
      else if g == "G" then cellG P ix
      else [("malformed", "")])
  | [] => jsonLine "" [] [("malformed", "")]

end Evidentc.Realization.Trial7.Grid
