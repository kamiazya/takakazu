import Evidentc.Realization.GenerateExamples

/-!
# Examples: offers derived from an implementation, its proof and the requirement

A prototype, inside this examples module only: every definition below is in the namespace
`Evidentc.Realization.DeriveExamples`, and the one piece of syntax, `derive_offers`, and the
tactic `derive_covers` are `scoped` to it. The library gains no declaration that another
module uses, and `Evidentc.lean` does not import this module (the library builds it by its
globs, so its theorems are listed in the axioms shards).

## What the person writes

For each implementation: the function `f : BitVec 32 → BitVec 32`, its theorem
`Realizes scale BitVec.toNat BitVec.toNat D A f` (the domain `D` and the accuracy `A` are read
from its statement), a name for reports, the claim id, and the sites at which it is offered.
For the use: the requirement as data (`Req`: an interval of inputs `lo ≤ x ≤ hi`, an
accuracy, the sites admitted). The claims, the request, the quality requirement, the sites
available and the function name are written as in `GenerateExamples`.

## What is derived

From those, `derive_offers` and the definitions it calls give, with nothing else written:

* **the lowering**: `model_frontend` reads `f` into a model and its theorem `denote_eq`, and
  `lowerWord` takes them as `Lowering.model` and `Lowering.agrees`, with `arity` by `rfl`;
* **the realization** (`realize`), with `domain` and `accuracy` taken from the type of the
  theorem, and **one copy at each site** given (`atSite`), named `name@site`;
* **the fit decision** (`decideFit`): the accuracy part and the site part are `Bool`
  equations, decided, so a copy that fails either is `.unfit` with its proof of `¬ Fit`
  computed; the cover of the requirement's interval by `D` is proved by `omega`
  (`derive_covers`);
* **the bounds** (`Req.bounds`): the interval `[lo, hi]` and its proof `inside`, once for every
  requirement, by `omega`.

The derivation needs automation at elaboration: `model_frontend` is a command, and the cover is
a proof term found by a tactic, since `Fit` is a `Prop`. `derive_offers` is a macro that runs
both; it is not a function that a search could call at run time.

## What is checked

The derived offers for `scaleReq` (inputs `0 ≤ x ≤ 65535`, within `2`, either site admitted),
each copied only at the site of the hand-written realization, are given to `Offer.generate` in
each case of `GenerateExamples` that does not use the impostor. The result is compared with
the result on the hand-written offers of `FeasibleExamples`: the name chosen, the site and
printed text of the code, each requirement of the support with the ids of its claims, the
whole record of the selection, and the offers left out, after the mark `@site` is removed from
every name (`sameAsHand`). The names differ only by that mark; with the mark kept, the
comparisons of `GenerateExamples` by name would not hold. These are `#guard`s, evaluated by
compiled code, on the listed cases only. The derived frontend models are the hand-written
ones (`directM_eq` and the others) and the derived bounds give the hand-written intervals
(`bounds_eq`), theorems by `rfl`. Copying at every site of the requirement is a separate check
(`everySite`): it gives six offers, and another result.

Negative controls:

1. **An unfit copy is left out.** For the exact requirement `exactReq`, the copy of `fixed`
   is `.unfit .accuracy`, decided; it has no candidate (`fixedExact_no_candidate`, a theorem)
   and is left out with `DropReason.unfit .accuracy`. For `rustOnlyReq`, the copy of `fixed`
   at WGSL is `.unfit .site`.
2. **Copies that keep the same name are refused.** `direct` copied to both sites without the
   mark: with both sites available, `Offer.generate` refuses every candidate with
   `duplicateNames ["direct"]` (pinned). With only Rust available the WGSL copy is left out
   first (`siteUnavailable .wgsl`) and there is no collision.
3. **Marked copies tie.** `Offer.values` reads only the accuracy and the static counts of the
   lowered program, and the site is not a metric, so two copies of one realization are equal
   on every objective. With a claim for the text at each site, the default rule `refuse`
   refuses with `tie ["direct@rust", "direct@wgsl"]` (pinned), for the two copies alone and
   among the six of `everySite`.
4. **A true cover that `omega` cannot prove.** `square` restates the theorem of `split` on the
   domain `a * a < 2 ^ 32`, which covers `0 ≤ a ≤ 65535`. `derive_covers` fails on it
   (`fail_if_success`, with `square` unfolded as for its twin), and the cover is proved by
   hand; with it the copy fits. The twin `triple`, of the same shape on the linear domain
   `3 * a < 2 ^ 32`, is proved by `derive_covers` (`triple_covers`). A failure of
   the tactic is not a proof of `¬ Fit`: nothing is offered, and no reason is recorded.

## What this does not show

* It derives no implementation and no proof: `f` and its `realizes` theorem are written by
  hand, as is the claim id, which ties the evidence to the realization (`Realization.claim`).
  No claim is issued.
* `.unfit` on the domain is not derived (control 4); a proof of `¬ Fit` (as
  `Negative.direct_not_fit_full`) would still be written by hand.
* The requirement is an interval of one argument word under the plain convention
  (`wordInterface`, `wordConvention`). `Req.need` states the interval as a predicate, so the
  need is not the hand-written `needBoth` (whose space is `a < 65536`); the two are compared by
  the results of `Offer.generate`, not as terms.
* Which sites to copy a realization to stays a choice of the person: copying to every admitted
  site changes the result (`everySite`, control 3).

## What would need new public API (not added)

* `Realization.atSite` (`{ r with site := s }`, with or without a mark in the name) and the
  matching copy of a `Lowering`, if per-site copies were offered by the library; and a decision
  on whether the identity of a candidate stays its name (the mark is what avoids
  `duplicateNames`), and on how copies that tie are told apart.
* A `FitDecision` that the library computes (`decideFit` here), and a `DropReason` for a fit
  that was not decided.
* A need whose space is interval data, so that `Bounds` and `Fit.covers` come from the need
  (`Req` here).
* A command such as `derive_offers` in the library.
-/

namespace Evidentc.Realization.DeriveExamples

open Evidentc Evident.Computation Evident.Verification Evidentc.Realization.Examples
open Evidentc.Realization.OfferExamples Evidentc.Realization.FeasibleExamples
open Evidentc.Realization.GenerateExamples (text)
open Selection (Decision Record Exclusion)

/-! ## The requirement as data -/

/-- A requirement on one word: the inputs from `lo` to `hi`, the accuracy, the sites admitted. -/
structure Req where
  lo : Nat
  hi : Nat
  accuracy : Accuracy
  sites : List Site

/-- The need of a requirement, for the plain interface. -/
def Req.need (r : Req) : Need Site Nat where
  interface := wordInterface
  space := fun a => r.lo ≤ a ∧ a ≤ r.hi
  accuracy := r.accuracy
  sites := fun s => r.sites.contains s

/-- **Derived bounds**: the interval of the requirement, proved once for every requirement. -/
def Req.bounds (r : Req) : Bounds r.need wordConvention where
  intervals := [⟨r.lo, r.hi⟩]
  inside := fun x (h : r.lo ≤ x.toNat ∧ x.toNat ≤ r.hi) => within_word x ⟨by omega, by omega⟩

/-! ## The derived parts -/

/-- The realization of a theorem: its domain, accuracy and implementation are read from the
statement. The site is set by the copy. -/
def realize {m : Nat → Nat} {D : Nat → Prop} {A : Accuracy} {f : BitVec 32 → BitVec 32}
    (name claim : String) (h : Realizes m BitVec.toNat BitVec.toNat D A f) :
    Realization Site m wordInterface :=
  { name, site := .rust, claim, domain := D, accuracy := A, impl := f, realizes := h }

/-- The copy of a realization at the site `s`, its name marked by the site. -/
def atSite {m : Nat → Nat} (r : Realization Site m wordInterface) (s : Site) :
    Realization Site m wordInterface :=
  { r with site := s, name := r.name ++ "@" ++ siteName s }

/-- The lowering of a realization from the model of `model_frontend` and its `denote_eq`. -/
def lowerWord {m : Nat → Nat} (r : Realization Site m wordInterface) (M : Frontend.Model)
    (arity : ∀ x, (wordConvention.args x).length = M.params.length)
    (agrees : ∀ x, M.denote [x] = r.impl x) : Lowering wordConvention r :=
  { model := M, arity, agrees }

/-- **The derived fit decision.** The accuracy and the site are decided; the cover is given. -/
def decideFit {m : Nat → Nat} (rq : Req) (r : Realization Site m wordInterface)
    (covers : ∀ a, rq.need.space a → r.domain a) : FitDecision rq.need r :=
  if ha : r.accuracy.implies rq.need.accuracy = true then
    if hs : rq.need.sites r.site = true then .fits ⟨covers, ha, hs⟩
    else .unfit .site fun f => hs f.site
  else .unfit .accuracy fun f => ha f.accuracy

/-- The offers of a realization, one copy at each site of `sites`; `copy` makes the copy, which
keeps the implementation and the domain. -/
def offersWith {m : Nat → Nat}
    (copy : Realization Site m wordInterface → Site → Realization Site m wordInterface)
    (rq : Req) (r : Realization Site m wordInterface) (l : Lowering wordConvention r)
    (covers : ∀ a, rq.need.space a → r.domain a)
    (hcopy : ∀ s, (copy r s).impl = r.impl ∧ (copy r s).domain = r.domain)
    (sites : List Site) : List (Offer m rq.need wordConvention) :=
  sites.map fun s =>
    { chosen := copy r s,
      lowering := { model := l.model, arity := l.arity,
                    agrees := fun x => (hcopy s).1 ▸ l.agrees x },
      fit := decideFit rq (copy r s) fun a h => (hcopy s).2 ▸ covers a h }

/-- The offers of a realization, one copy at each site, marked by the site. -/
def offersOf {m : Nat → Nat} (rq : Req) (r : Realization Site m wordInterface)
    (l : Lowering wordConvention r) (covers : ∀ a, rq.need.space a → r.domain a)
    (sites : List Site) : List (Offer m rq.need wordConvention) :=
  offersWith atSite rq r l covers (fun _ => ⟨rfl, rfl⟩) sites

/-- The cover of the requirement's interval by the domain of the theorem, by `omega`. -/
scoped macro "derive_covers" : tactic =>
  `(tactic| (intro a h; simp only [Req.need, realize] at h ⊢; omega))

/-- `derive_offers o : rq from f by h named "n" claim "c" at sites`: `model_frontend` on `f`
(the model `oModel`), the lowering from it, the realization of `h`, and `o`, its copies at
`sites` for the requirement `rq`, each with its fit decision. -/
scoped syntax "derive_offers " ident " : " ident " from " ident " by " ident " named " str
  " claim " str " at " term : command

scoped macro_rules
  | `(derive_offers $o : $rq from $f by $h named $n claim $c at $sites) => do
    let M := Lean.mkIdentFrom o (o.getId.appendAfter "Model")
    let eq := Lean.mkIdentFrom o (o.getId.appendAfter "Model" ++ `denote_eq)
    `(model_frontend $M from $f
      def $o : List (Offer scale (Req.need $rq) wordConvention) :=
        offersOf $rq (realize $n $c $h)
          (lowerWord (realize $n $c $h) $M (fun _ => rfl) $eq)
          (by unfold $rq:ident; derive_covers) $sites)

/-! ## The derived offers for the use of `GenerateExamples` -/

/-- Inputs from `0` to `65535`, within `2`, at either site: the use of `needBoth`. -/
def scaleReq : Req := { lo := 0, hi := 65535, accuracy := .within 2, sites := [.rust, .wgsl] }

/-- The implementation of `direct`, written again here. -/
def directImpl' (x : BitVec 32) : BitVec 32 := x * 7 / 10
/-- The implementation of `split`, written again here. -/
def splitImpl' (x : BitVec 32) : BitVec 32 := x / 10 * 7 + x % 10 * 7 / 10
/-- The implementation of `fixed`, written again here. -/
def fixedImpl' (x : BitVec 32) : BitVec 32 := (x * 45875) >>> 16

theorem direct_realizes' :
    Realizes scale BitVec.toNat BitVec.toNat (fun a => 7 * a < 2 ^ 32) .exact directImpl' :=
  direct_realizes
theorem split_realizes' :
    Realizes scale BitVec.toNat BitVec.toNat (fun a => a < 2 ^ 32) .exact splitImpl' :=
  split_realizes
theorem fixed_realizes' :
    Realizes scale BitVec.toNat BitVec.toNat (fun a => a < 65536) (.within 2) fixedImpl' :=
  fixed_realizes

derive_offers directD : scaleReq from directImpl' by direct_realizes' named "direct"
  claim "scale.direct.realizes" at [.rust]
derive_offers splitD : scaleReq from splitImpl' by split_realizes' named "split"
  claim "scale.split.realizes" at [.rust]
derive_offers fixedD : scaleReq from fixedImpl' by fixed_realizes' named "fixed"
  claim "scale.fixed.realizes" at [.wgsl]

/-- The derived offers, in the order of `FeasibleExamples.offers`. -/
def derived : List (Offer scale scaleReq.need wordConvention) := splitD ++ fixedD ++ directD

/-- The derived models are the hand-written ones. -/
theorem directM_eq : directDModel = directModel := rfl
theorem splitM_eq : splitDModel = splitModel := rfl
theorem fixedM_eq : fixedDModel = fixedModel := rfl

/-- The derived bounds state the hand-written intervals. -/
theorem bounds_eq : scaleReq.bounds.intervals = boundsBoth.intervals := rfl

-- Every derived copy fits, by decision.
#guard derived.all fun o => o.fit matches .fits _
#guard derived.map (·.chosen.name) == ["split@rust", "fixed@wgsl", "direct@rust"]

/-! ## Same result as the hand-written offers -/

/-- The name without its site mark. -/
def unmark (s : String) : String := (s.takeWhile (· != '@')).toString

/-- The decision with every name unmarked. -/
def unmarkDecision : Decision → Decision
  | .chosen n d => .chosen (unmark n) d
  | .tieBroken n ns => .tieBroken (unmark n) (ns.map unmark)
  | .tie ns => .tie (ns.map unmark)
  | .undetermined ns m => .undetermined (ns.map unmark) m
  | .duplicateNames ns => .duplicateNames (ns.map unmark)
  | d => d

/-- The record with every name unmarked. -/
def unmarkRecord (r : Record) : Record :=
  { r with considered := r.considered.map unmark,
           excluded := r.excluded.map fun (e : String × List Exclusion) => (unmark e.1, e.2),
           comparison := r.comparison.map fun st => { st with kept := st.kept.map unmark },
           decision := unmarkDecision r.decision }

/-- What a generation gives: the name chosen, the site and text of the code, each requirement
of the support with the ids of its claims (none when refused); the record of the selection;
the offers left out. -/
abbrev View :=
  Option (String × (Site × String) × List (Assurance.Requirement × List String)) × Record ×
    List (String × DropReason)

/-- The view of a generation. -/
def view {need : Need Site Nat} {conv : Convention need.interface}
    (r : Except Offer.GenerationRefusal (Offer.Generated scale need conv)) : View :=
  match r with
  | .ok g => (some (g.offer.chosen.name, text g.code,
      g.record.support.map fun (q, cs) => (q, cs.map (·.id))), g.record.selection,
      g.record.dropped)
  | .error e => (none, e.selection, e.dropped)

/-- The view with every name unmarked. -/
def unmarkView (v : View) : View :=
  (v.1.map fun (n, c, s) => (unmark n, c, s), unmarkRecord v.2.1,
    v.2.2.map fun (n, d) => (unmark n, d))

/-- The generation from offers derived for the requirement `rq`. -/
def genD (rq : Req) (req : Request) (cs : List Assurance.Claim) (available : List Site)
    (q : Quality.Requirement) (os : List (Offer scale rq.need wordConvention)) :
    Except Offer.GenerationRefusal (Offer.Generated scale rq.need wordConvention) :=
  Offer.generate req rq.bounds cs available "scale" further q os

/-- The cases of `GenerateExamples` without the impostor. -/
def cases : List (Request × List Assurance.Claim × List Site × Quality.Requirement) :=
  [(askProven, claims, [.rust, .wgsl], cheapestWithin 0),
   (askProven, claims, [.rust, .wgsl], cheapestWithin 2),
   (askProven, claims, [.rust], cheapestWithin 2),
   (askProven, withoutDirect, [.rust, .wgsl], accuracyFirst),
   (askReviewed, claims, [.rust, .wgsl], accuracyFirst),
   (askReviewed, reviewedClaim :: claims, [.rust, .wgsl], accuracyFirst),
   (askProven, claims, [], accuracyFirst),
   (askProven, claims, [.rust, .wgsl], errorOnly .refuse),
   (askProven, claims, [.rust, .wgsl], errorOnly .leastName)]

/-- The derived offers in the order `order` give the hand-written result on the hand-written
offers in the same order, names unmarked. -/
def sameAsHand (order : ∀ {β : Type}, List β → List β)
    (c : Request × List Assurance.Claim × List Site × Quality.Requirement) : Bool :=
  let (req, cs, available, q) := c
  unmarkView (view (genD scaleReq req cs available q (order derived))) ==
    view (GenerateExamples.gen req cs available q (order offers))

#guard cases.length == 9
#guard cases.all (sameAsHand id)
#guard cases.all (sameAsHand List.reverse)

-- Pinned: the first case chooses `direct@rust`, with the Rust text of `direct`.
#guard match genD scaleReq askProven claims [.rust, .wgsl] (cheapestWithin 0) derived with
  | .ok g => g.offer.chosen.name == "direct@rust" && text g.code == (.rust, directRust)
  | .error _ => false

/-! ## Every site of the requirement: another result -/

derive_offers directBoth : scaleReq from directImpl' by direct_realizes' named "direct"
  claim "scale.direct.realizes" at [.rust, .wgsl]
derive_offers splitBoth : scaleReq from splitImpl' by split_realizes' named "split"
  claim "scale.split.realizes" at [.rust, .wgsl]
derive_offers fixedBoth : scaleReq from fixedImpl' by fixed_realizes' named "fixed"
  claim "scale.fixed.realizes" at [.rust, .wgsl]

/-- Each realization at each site of `scaleReq`: six offers. -/
def everySite : List (Offer scale scaleReq.need wordConvention) :=
  splitBoth ++ fixedBoth ++ directBoth

#guard everySite.length == 6 && everySite.all fun o => o.fit matches .fits _

-- With only the claims of `Examples` (one text each), the copies at the other site are
-- excluded on their own requirement, and `direct@rust` is chosen.
#guard match genD scaleReq askProven claims [.rust, .wgsl] accuracyFirst everySite with
  | .ok g => g.offer.chosen.name == "direct@rust" &&
      g.record.selection.excluded.map (·.1) == ["direct@wgsl", "fixed@rust", "split@wgsl"]
  | .error _ => false

/-! ## Control 1: an unfit copy is left out -/

/-- Inputs from `0` to `65535`, exactly, at either site. -/
def exactReq : Req := { lo := 0, hi := 65535, accuracy := .exact, sites := [.rust, .wgsl] }

derive_offers fixedExact : exactReq from fixedImpl' by fixed_realizes' named "fixed"
  claim "scale.fixed.realizes" at [.wgsl]
derive_offers directExact : exactReq from directImpl' by direct_realizes' named "direct"
  claim "scale.direct.realizes" at [.rust]

/-- The copy of `fixed` for the exact requirement has no candidate: its fit is decided unfit. -/
theorem fixedExact_no_candidate (req : Request) (cs : List Assurance.Claim) (name : String) :
    fixedExact.filterMap (Offer.toCandidate req exactReq.bounds cs name) = [] :=
  rfl

#guard fixedExact.all fun o => o.fit matches .unfit .accuracy _

-- Left out before the selection, with the reason decided; `direct@rust` is chosen.
#guard match genD exactReq askProven claims [.rust, .wgsl] accuracyFirst
    (fixedExact ++ directExact) with
  | .ok g => g.offer.chosen.name == "direct@rust" &&
      g.record.dropped == [("fixed@wgsl", .unfit .accuracy)] &&
      g.record.selection.considered == ["direct@rust"]
  | .error _ => false

/-- Inputs from `0` to `65535`, within `2`, in Rust only. -/
def rustOnlyReq : Req := { lo := 0, hi := 65535, accuracy := .within 2, sites := [.rust] }

derive_offers fixedRustOnly : rustOnlyReq from fixedImpl' by fixed_realizes' named "fixed"
  claim "scale.fixed.realizes" at [.wgsl, .rust]

-- At WGSL the copy is unfit on its site; at Rust it fits.
#guard (fixedRustOnly.map fun o => (o.chosen.name, match o.fit with
    | .fits _ => none | .unfit why _ => some why)) ==
  [("fixed@wgsl", some .site), ("fixed@rust", none)]

/-! ## Control 2: copies that keep the same name -/

/-- `direct` at Rust and at WGSL, under one name. -/
def sameName : List (Offer scale scaleReq.need wordConvention) :=
  offersWith (fun r s => { r with site := s }) scaleReq
    (realize "direct" "scale.direct.realizes" direct_realizes')
    (lowerWord (realize "direct" "scale.direct.realizes" direct_realizes') directBothModel
      (fun _ => rfl) directBothModel.denote_eq)
    (by unfold scaleReq; derive_covers) (fun _ => ⟨rfl, rfl⟩) [.rust, .wgsl]

/-- The text printed for `direct` in WGSL under the name `scale`. -/
def directWgsl : String := "fn scale(x: u32) -> u32 {\n    return (x * 7u) / 10u;\n}"

/-- The claim of `direct`, about its WGSL text. -/
def directWgslClaim : Assurance.Claim :=
  provenAbout "scale.direct.realizes" .wgsl directWgsl 0 613566756

-- The WGSL copy prints `directWgsl`.
#guard (directBoth.filterMap fun o => (o.code? "scale").bind fun
    | .ok c => some (text c) | .error _ => none) ==
  [(.rust, directRust), (.wgsl, directWgsl)]

-- Both sites available: both copies are feasible, and the selection refuses on the repeated
-- name, before any comparison.
#guard match genD scaleReq askProven (directWgslClaim :: claims) [.rust, .wgsl] accuracyFirst
    sameName with
  | .error e => e.selection.decision == .duplicateNames ["direct"] && e.dropped.isEmpty
  | .ok _ => false

-- Only Rust available: the WGSL copy is left out first, and there is no collision.
#guard match genD scaleReq askProven (directWgslClaim :: claims) [.rust] accuracyFirst
    sameName with
  | .ok g => g.offer.chosen.name == "direct" &&
      g.record.dropped == [("direct", .siteUnavailable .wgsl)]
  | .error _ => false

/-! ## Control 3: marked copies tie -/

-- The two copies have the same values.
#guard match directBoth with
  | [a, b] => a.values == b.values
  | _ => false

-- With a claim for the text at each site, the default rule refuses the tie: the two copies
-- alone, and among the six offers of `everySite`.
#guard match genD scaleReq askProven (directWgslClaim :: claims) [.rust, .wgsl] accuracyFirst
    directBoth with
  | .error e => e.selection.decision == .tie ["direct@rust", "direct@wgsl"]
  | .ok _ => false

#guard match genD scaleReq askProven (directWgslClaim :: claims) [.rust, .wgsl] accuracyFirst
    everySite with
  | .error e => e.selection.decision == .tie ["direct@rust", "direct@wgsl"]
  | .ok _ => false

/-! ## Control 4: a true cover that `omega` cannot prove -/

/-- The theorem of `split`, on the domain `a * a < 2 ^ 32`. -/
theorem square_realizes :
    Realizes scale BitVec.toNat BitVec.toNat (fun a => a * a < 2 ^ 32) .exact splitImpl' :=
  ⟨fun a h => split_realizes'.1 a (Nat.lt_of_le_of_lt (Nat.le_mul_self a) h),
   fun x h => split_realizes'.2 x (Nat.lt_of_le_of_lt (Nat.le_mul_self _) h)⟩

/-- The realization of `square_realizes`. -/
def square : Realization Site scale wordInterface :=
  realize "square" "scale.split.realizes" square_realizes

/-- The cover holds: `a ≤ 65535` gives `a * a ≤ 65535 * 65535 < 2 ^ 32`. `derive_covers`
fails on it, so it is proved by hand. -/
theorem square_covers : ∀ a, scaleReq.need.space a → square.domain a := by
  fail_if_success (unfold scaleReq square; derive_covers)
  intro a h
  simp only [Req.need, scaleReq, square, realize] at h ⊢
  have := Nat.mul_le_mul h.2 h.2
  omega

/-- With the cover proved by hand, the copy is derived and fits. -/
def squareD : List (Offer scale scaleReq.need wordConvention) :=
  offersOf scaleReq square
    (lowerWord square splitDModel (fun _ => rfl) splitDModel.denote_eq) square_covers
    [.rust]

#guard squareD.all fun o => o.fit matches .fits _

/-- The positive twin: the theorem of `split` on the linear domain `3 * a < 2 ^ 32`. -/
theorem triple_realizes :
    Realizes scale BitVec.toNat BitVec.toNat (fun a => 3 * a < 2 ^ 32) .exact splitImpl' :=
  ⟨fun a h => split_realizes'.1 a (by omega), fun x h => split_realizes'.2 x (by omega)⟩

/-- The realization of `triple_realizes`. -/
def triple : Realization Site scale wordInterface :=
  realize "triple" "scale.split.realizes" triple_realizes

/-- The same shape as `square_covers`, on a linear domain: `derive_covers` proves it. -/
theorem triple_covers : ∀ a, scaleReq.need.space a → triple.domain a := by
  unfold scaleReq triple; derive_covers

end Evidentc.Realization.DeriveExamples
