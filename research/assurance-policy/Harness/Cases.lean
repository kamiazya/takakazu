import Harness.Fixture

/-!
# The single cases E1 to E13 and the limits L2 to L6

Each case is a function of the path under test with its expected values as parameters with
defaults: `Guards.lean` checks each on the product with `#guard`, each module of `Twins/`
changes one expected value and must fail to elaborate, and the grid harness evaluates E1 to E13
on every path (`grid-<path> cases`). The expected values are those of section 4 (E1 to E13) and
section 5 (L2 to L6).
-/

namespace AssurancePolicyTrial.Harness

open Evidentc Evident.Computation Evident.Verification Evidentc.Realization
open Evidentc.Realization.OfferExamples
open Evidentc.Realization.Examples (directRust splitRust claims inputs provenAbout)

/-- `D(st, as, subj, rng)`. -/
def D (st : Assurance.Status) (as : List String) (direct full : Bool) : Assurance.Claim :=
  { id := "scale.direct.realizes", status := st, evidence := "", scope := "", premises := [],
    assumptions := as, subject := some (subject .rust (if direct then directRust else splitRust)),
    domain := some (if full then inputs 0 65535 else inputs 0 32767) }

/-- `R(st, as)`. -/
def R (st : Assurance.Status) (as : List String) : Assurance.Claim :=
  { id := "scale.reviewed", status := st, evidence := "", scope := "", premises := [],
    assumptions := as, subject := some "review" }

/-- The decision of the path's selection, as text: `chosen <offer> <metric|none>`, `refused`,
or `other`. The chosen offer must be the offer the decision names. -/
def decisionOf (P : PathOps) (pol : Policy) (cs : List Assurance.Claim)
    (os : List O := offers) : String :=
  match P.selectUnder pol accuracyFirst boundsBoth cs sites fnName os with
  | .ok s => match s.record.record.decision with
    | .chosen n d =>
      if s.offer.chosen.name == n then s!"chosen {n} {(d.map (·.name)).getD "none"}" else "other"
    | _ => "other"
  | .error .refused => "refused"
  | .error _ => "other"

/-- The generated text, the adopted names per requirement, and whether the result states the
policy and the selection record adopts the same names (O13). -/
def generated (P : PathOps) (pol : Policy) (cs : List Assurance.Claim) (os : List O := offers) :
    Option (String × List (List String) × Bool) :=
  match P.generateUnder pol accuracyFirst boundsBoth cs sites fnName os with
  | .ok (s, g) =>
    let names := g.adopted.map (·.2)
    let flat := (names.flatMap id).eraseDups
    some (g.code.print, names,
      jpolicy g.policy == jpolicy pol && jpolicy s.policy == jpolicy pol &&
        s.record.adopted.map (·.2) == some flat)
  | .error _ => none

/-- The refusals of the plan of `o` under `pol`, as requirement ids; `none` when it passes. -/
def refusedOn (P : PathOps) (pol : Policy) (cs : List Assurance.Claim) (o : O) :
    Option (List String) :=
  match withPlan o fun p l => P.checkUnder pol cs sites p l boundsBoth fnName with
  | some (.error rs) => some (rs.map fun
      | .unmetAssurance r => r.claim
      | _ => "other")
  | _ => none

/-- A chosen offer with code, the adopted names per requirement and a consistent result. -/
def chosenWith (P : PathOps) (pol : Policy) (cs : List Assurance.Claim) (decision : String)
    (adopted : Option (List (List String))) (code : Option String) : Bool :=
  decisionOf P pol cs == decision &&
    match generated P pol cs with
    | some (t, ns, ok) => ok && (adopted.all (· == ns)) && (code.all (· == t))
    | none => false

def own := "scale.direct.realizes"
def rev := "scale.reviewed"

def e1 (P : PathOps) (decision := "chosen direct divisions") (adopted := [([] : List String)])
    (code := directRust) : Bool :=
  chosenWith P (policy .proven [] none) (base ++ [D .proven [] true true]) decision
    (some adopted) (some code)

def e2 (P : PathOps) (decision := "chosen split maxError") (direct := [own]) : Bool :=
  let pol := policy .proven [] none
  let cs := base ++ [D .proven ["h"] true true]
  chosenWith P pol cs decision none none && refusedOn P pol cs directOffer == some direct

def e3 (P : PathOps) (decision := "chosen direct divisions") (adopted := [["h"]]) : Bool :=
  chosenWith P (policy .proven ["h"] none) (base ++ [D .proven ["h"] true true]) decision
    (some adopted) none

def e4 (P : PathOps) (decision := "chosen split maxError") (direct := [own]) : Bool :=
  let pol := policy .proven ["g"] none
  let cs := base ++ [D .proven ["h"] true true]
  chosenWith P pol cs decision none none && refusedOn P pol cs directOffer == some direct

def e5 (P : PathOps) (decision := "refused") (every := [rev]) : Bool :=
  let pol := policy .proven ["h"] (some [])
  let cs := base ++ [D .proven ["h"] true true, R .proven ["h"]]
  decisionOf P pol cs == decision && offers.all fun o => refusedOn P pol cs o == some every

def e6 (P : PathOps) (decision := "chosen split maxError") (adopted := [[], ["h"]]) : Bool :=
  chosenWith P (policy .proven [] (some ["h"]))
    (base ++ [D .proven ["h"] true true, R .proven ["h"]]) decision (some adopted) none

def e7 (P : PathOps) (decision := "chosen split maxError") (direct := [own]) : Bool :=
  let pol := policy .proven ["h"] none
  let cs := base ++ [D .proven ["h"] false true]
  chosenWith P pol cs decision none none && refusedOn P pol cs directOffer == some direct

def e8 (P : PathOps) (decision := "chosen split maxError") : Bool :=
  chosenWith P (policy .proven ["h", "g"] none)
    (base ++ [D .proven [] true true, D .refuted [] true true]) decision none none

def e9 (P : PathOps) (decision := "chosen split maxError") (direct := [own]) : Bool :=
  let pol := policy .proven ["h"] none
  let cs := base ++ [D .proven ["h"] true false]
  chosenWith P pol cs decision none none && refusedOn P pol cs directOffer == some direct

def e10 (P : PathOps) (decision := "chosen split maxError") (direct := [own]) : Bool :=
  let pol := policy .tested ["h"] none
  let cs := base ++ [D .assumed [] true true]
  chosenWith P pol cs decision none none && refusedOn P pol cs directOffer == some direct

def e11 (P : PathOps) (decision := "chosen direct divisions") (adopted := [[], ["r"]])
    (code := directRust) : Bool :=
  chosenWith P (policy .proven [] (some ["r"]))
    (base ++ [D .proven [] true true, R .proven ["r"]]) decision (some adopted) (some code)

def e12 (P : PathOps) (decision := "refused") (every := [rev]) : Bool :=
  let pol := policy .proven [] (some [])
  let cs := base ++ [D .proven [] true true, R .proven ["r"]]
  decisionOf P pol cs == decision && offers.all fun o => refusedOn P pol cs o == some every

def e13 (P : PathOps) (decision := "chosen split maxError") (direct := [own]) : Bool :=
  let pol := policy .proven [] none
  let cs := base ++ [D .proven [] true true, D .refuted [] true false]
  chosenWith P pol cs decision none none && refusedOn P pol cs directOffer == some direct

/-- E1 to E13, with their default expected values. -/
def cases : List (String × (PathOps → Bool)) :=
  [("E1", (e1 ·)), ("E2", (e2 ·)), ("E3", (e3 ·)), ("E4", (e4 ·)), ("E5", (e5 ·)),
   ("E6", (e6 ·)), ("E7", (e7 ·)), ("E8", (e8 ·)), ("E9", (e9 ·)), ("E10", (e10 ·)),
   ("E11", (e11 ·)), ("E12", (e12 ·)), ("E13", (e13 ·))]

/-! ## Limits (section 5), on the product -/

/-- A claim about nothing in particular, with premises. -/
def lemma (id : String) (st : Assurance.Status) (premises as : List String) : Assurance.Claim :=
  { id, status := st, evidence := "", scope := "", premises, assumptions := as }

/-- L2: a `proven` record with no assumption, on a chain of two premises the first of which
rests on `h`: accepted under the empty policy, nothing adopted. -/
def l2 (P : PathOps) (decision := "chosen direct divisions") (adopted := [([] : List String)]) :
    Bool :=
  let d := { D .proven [] true true with premises := ["lemma.mid"] }
  chosenWith P (policy .proven [] none)
    (base ++ [d, lemma "lemma.mid" .proven ["lemma.h"] [], lemma "lemma.h" .proven [] ["h"]])
    decision (some adopted) none

/-- L3: the #849 hand composition at T: `selectWithAllowing` with `reviewModel` allowed in a
caller profile chooses `direct`; the strict `Plan.check` then refuses its plan. -/
def l3 (decision : Selection.Decision := .chosen "direct" (some Metrics.divisions))
    (refused := true) : Bool :=
  (selectWithAllowing (allowingOf askReviewedAbout ["reviewModel"]) accuracyFirst
    (derive (reviewAssumed :: claims) [splitOffer, fixedOffer, directOffer])).record.decision ==
      decision &&
  (match directOffer.check askReviewedAbout (reviewAssumed :: claims) sites boundsBoth fnName with
   | some (.error _) => true
   | _ => false) == refused

/-- L4: beside `D(proven, [], direct, full)`, a `D(proven, [h], direct, half)` under
`ownAllowed = [h]` gives adopted own `[h]`, while the plain check on the same claims is met. -/
def l4 (P : PathOps) (decision := "chosen direct divisions") (adopted := [["h"]])
    (plainMet := true) : Bool :=
  let pol := policy .proven ["h"] none
  let cs := base ++ [D .proven [] true true, D .proven ["h"] true false]
  chosenWith P pol cs decision (some adopted) none &&
    (match withPlan directOffer fun p l => P.check (P.request pol) cs sites p l boundsBoth fnName
     with
     | some (.ok _) => true
     | _ => false) == plainMet

/-- L5: a record of `split`'s id about `direct`'s text admits the impostor; and an allowed `h`
carried by a full-range claim is accepted although a record of `h` covers `[0, 32767]` only. -/
def l5 (P : PathOps) (impostor := "chosen impostor none")
    (decision := "chosen direct divisions") : Bool :=
  decisionOf P (policy .proven [] none) [provenAbout "scale.split.realizes" .rust directRust 0 65535]
      [impostorOffer] == impostor &&
    chosenWith P (policy .proven ["h"] none)
      (base ++ [D .proven ["h"] true true,
        { lemma "h" .proven [] [] with domain := some (inputs 0 32767) }]) decision none none

/-- L6: under `P(proven, [h], none)`, `D(proven, [h], direct, full)` beside a refuted record
`h` is accepted, and with no record of id `h` at all; and a caller profile requirement of level
`refuted` is met by a refuted claim through `selectWith`. -/
def l6 (P : PathOps) (withRefuted := "chosen direct divisions")
    (withNone := "chosen direct divisions")
    (callerRefuted : Selection.Decision := .chosen "direct" (some Metrics.divisions)) : Bool :=
  let pol := policy .proven ["h"] none
  decisionOf P pol (base ++ [D .proven ["h"] true true, lemma "h" .refuted [] []]) ==
      withRefuted &&
    decisionOf P pol (base ++ [D .proven ["h"] true true]) == withNone &&
    (selectWith [{ claim := "scale.audit", required := .refuted, subject := some "audit" }]
      accuracyFirst
      (derive ({ lemma "scale.audit" .refuted [] [] with subject := some "audit" } :: claims)
        [splitOffer, fixedOffer, directOffer])).decision == callerRefuted

end AssurancePolicyTrial.Harness
