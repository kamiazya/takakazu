import Evidentc.Realization.DeriveExamples

/-!
# Examples: offers identified by structure, with the site as data

A research model, inside this examples module only: every definition is in the namespace
`Evidentc.Realization.DeriveStructureExamples`, its syntax (`theorem_id%`, `proved_of`,
`derive_cover`) is `scoped`, and no library file is changed. It tests five directions for the
offers of `Offer.generate`, and maps each onto the current API to find where that API forces a
workaround. Line numbers below are those of the library files on the branch
`claude/derive-examples` (after "Document how a caller writes offers and calls generate"), which
the change that adds `DeriveExamples` leaves unchanged.

## The model

* **Identity by structure.** `Key` is the theorem of the realization (its full declaration
  name, resolved at elaboration by `theorem_id%`, unique in the environment and independent of
  the open namespaces), the claim id, the site, the accuracy and the lowered model
  (`Frontend.Model`). The theorem's statement fixes the domain, the accuracy and the
  implementation, on which the fit depends; the model fixes the generated code
  and its static counts. The name for reports is not in the key. The model has no
  `DecidableEq`; `modelBEq` compares it (`modelBEq_sound`, `modelBEq_refl`). `Key.eq_of_beq`
  and `Placed.same_of_key` (theorems): equal keys have the same site and pointwise equal
  implementations (`impl_eq_of_model_eq`, from `Lowering.agrees`).
* **The site on the offer side.** `Proved m` is a realization with its lowering and its theorem
  identity, and no site; `proved_of` builds it from a theorem and a frontend model.
  `Placed m n` is a proof, a site and a verdict. The **provider** (`provider`) turns a proof
  and its cover into the offer at any site; the **enumerator** (`enumerate`) only lists each
  provider at each site. No search is done.
* **Three-way verdict.** `Cover` is `proved`, `refuted` or `unknown`; `Verdict` is `fits`
  (with `Fit`), `unfit` (with `¬ Fit`) or `unknown` (with the part not decided). `verdict`
  decides the accuracy and the site, and takes the cover as given.
* **Predicate and interval.** `Range` holds a predicate, an interval `[lo, hi]`, and the proof
  `inside` that every input of the predicate is in the interval (one direction, so the predicate
  need not be an interval: `rangeEven`, `rangeEven_not_interval`). `INeed.bounds` builds `Bounds`
  from the interval.
* **Generator-built proofs.** `derive_cover [defs]` tries `omega` on the interval (sound for the
  cover since the interval holds the predicate); then a refutation at an end of the interval
  (`Cover.refuteHi`, `Cover.refuteLo`), whose membership in the predicate is proved from the
  predicate itself and whose exclusion from the domain is proved by `omega` or `decide`; and
  otherwise gives `unknown`. It runs at elaboration; the kernel checks its proofs.
* **Selection by key** (`selectByKey`): names for reports with `@` refused and reported;
  `dedup`; unknown verdicts set aside and reported; the rest given to `Offer.generate` under
  boundary names; the decision read back as keys. `dedup` merges only offers with the same
  key, name and verdict kind (with the `FitReason` of an unfit or unknown one: `merged`);
  offers that share a key under another name or with another
  verdict all collide, are set aside and reported (`collisions`). `dedup_keeps` (theorem): an
  offer whose key no other offer has is kept; `dedup_drops_collision` (theorem): an offer that
  collides is not kept.

## What is shown (`#guard` on the listed inputs, compiled code; theorems where named)

* The derived offers at the hand-written sites give the result of `GenerateExamples` on the
  hand-written offers, in the nine cases of `DeriveExamples.cases`, in both orders.
* `everySite` (three providers × two sites) has six distinct keys, none merged or colliding.
  With a claim for each text of `direct`, the default rule refuses a tie; unmarked, the tie
  reads `["direct", "direct"]`, and by key it is two distinct offers. The tie stays a question of
  the tie rule: under `errorOnly .leastName` it is three-way (`split@rust` is exact too) and is
  broken by the boundary name.
* Two theorems for one code (`split`, `triple`): two keys; the library then refuses with
  `duplicateSubjects`, since one claim about the text would count for both. One theorem under
  two names (`split`, `split2`): a collision, reported, in either order. The same offer twice:
  merged and reported. Two codes under one name: by name the library refuses with
  `duplicateNames ["direct"]`; by key the selection decides.
* `square` (domain `a * a < 2 ^ 32`): the cover is true, `derive_cover` gives `unknown`; the
  offer is reported as undecided, is not considered, and is not dropped as unfit
  (`toOffer_unknown`, a theorem: no library offer is made for it). With the cover proved by hand
  it fits; the two verdicts for one key collide.
* On every word, `direct` and `triple` are refuted at the upper end, so `.unfit .domain` is
  derived with its proof and the library drops them as `unfit .domain`. `[triple, split]` gives
  `split` in both orders. On the even words, `direct` is refuted at an even witness.
* `rangeBoth` pairs `needBoth`'s predicate with `[0, 65535]` (`bothN_space`, `bothN_bounds` by
  `rfl`); `half_iff_both`; `no_range_too_narrow`: `[0, 65534]` does not hold it.

## Where the current API forces a workaround

1. Identity is the name. `Offer.toCandidate` and `Offer.feasible?` name the candidate by
   `o.chosen.name` (`Offer.lean:191`, `Feasible.lean:116`); `select` refuses on a repeated name
   (`Select.lean:656-660`); the offer chosen is found by name (`Feasible.lean:133`); drops are
   reported by name (`Generate.lean:206`). The model encodes a key position into the name
   (`boundaryName`) and reads the decision back through a table.
2. The tie rule reads the name. `leastName` takes the least name (`Select.lean:629-632`) after
   `sortByName` (`Select.lean:635-636`), so the encoding of the boundary name decides a broken
   tie.
3. The site is a field of the realization (`std/Evident/Computation/Realization.lean:124`), and
   `Fit.site` reads it (`:160`); `Lowering` is indexed by the realization
   (`Plan.lean:302-310`) and `Plan.code?` reads its site (`Plan.lean:349`). `Proved.at` builds a
   realization per site and name, and the fit is transported field by field (`toOfferNamed`).
4. `FitDecision` has two cases (`Offer.lean:90-92`) and `DropReason` none for an undecided
   fit (`Generate.lean:180-183`). An unknown offer cannot be passed; `Outcome.undecided` holds
   it outside the record of the library.
5. `Need.space` is a predicate (`std/Evident/Computation/Realization.lean:146`) and `Need.sites`
   a function (`:150`); `Bounds.intervals` comes with `inside` only (`Plan.lean:295-298`). The
   interval lives in `Range`, the sites as a list in `INeed`.
6. `Realization` has no identity of its theorem: `name` is for reports
   (`std/Evident/Computation/Realization.lean:121`) and `claim` is free text. The key reads the
   theorem at elaboration (`theorem_id%`).

## What would need public API changes (proposals, not added)

* A key in the selection: `Selection.Candidate.key : κ` with `[BEq κ]`, or
  `selectWith (key : Candidate → κ)`, and `Decision.duplicateKeys (keys : List κ)` in place of
  `duplicateNames`; `Offer.key : Offer m need conv → Key`.
* An identity of the theorem on the realization, e.g. `Realization.source : Lean.Name` set by
  a command, and `DecidableEq Frontend.Model` (or `Frontend.Body`) for the model in a key.
* The site on the offer: `structure Offer … where chosen : Realization m need.interface;
  site : Site; …` with `Realization` without `site`, and `Fit need r s : Prop` taking the site;
  or `Realization.atSite (r) (s : Site) : Realization …` as the smaller change.
* `FitDecision.unknown (why : FitReason) : FitDecision need r` and
  `DropReason.undecided (why : FitReason)`, reported and never a candidate.
* `structure Range (α) where space : α → Prop; intervals : List Assurance.Interval;
  inside : ∀ a, space a → …` in `Need`, with
  `Bounds.ofRange (r : Range …) : Bounds need conv`.
* A tie rule that does not read the name, e.g. `TieRule.byKey (order : κ → κ → Bool)`; this is
  a selection rule question, separate from identity.

## Limits

* One argument word, the plain convention and the model `scale`; the function name is
  `scale` and the profile is `further`.
* The theorem identity is the declaration name, read at elaboration; it is text in the key, and
  `prove` accepts any text. Two declarations with one statement are two keys. Only `proved_of`
  ties the text to the theorem; the kernel does not. A `Proved` built directly (a structure
  literal, or `{ p with domain := …, realizes := … }`) breaks the binding: with the domain
  changed but `thm` kept, under the same name and verdict kind, it is merged silently with `p`.
* A collision sets aside every offer of the key; which of them was meant is not decided.
* `derive_cover` tries the ends of the interval only; it is not a search, and `unknown` means
  only that these attempts failed.
* Names for reports may not contain `@` (`DeriveExamples.unmark` cuts at the first `@`).
* The results are `#guard`s on the listed inputs; the theorems are the ones named above.
-/

namespace Evidentc.Realization.DeriveStructureExamples

open Evidentc Evident.Computation Evident.Verification Evidentc.Realization.Examples
open Evidentc.Realization.OfferExamples Evidentc.Realization.FeasibleExamples
open Selection (Decision)

/-! ## The structural key -/

/-- Equality of two bodies of the frontend, as a `Bool`. `Frontend.Body` derives no
`DecidableEq`; its expressions do. -/
def bodyBEq : {n : Nat} → Frontend.Body n → Frontend.Body n → Bool
  | _, .ret e, .ret e' => e == e'
  | _, .let_ a e r, .let_ a' e' r' => a == a' && e == e' && bodyBEq r r'
  | _, _, _ => false

theorem bodyBEq_sound : {n : Nat} → (b b' : Frontend.Body n) → bodyBEq b b' = true → b = b'
  | _, .ret e, .ret e', h => by
    simp only [bodyBEq, beq_iff_eq] at h
    rw [h]
  | _, .let_ a e r, .let_ a' e' r', h => by
    simp only [bodyBEq, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨ha, he⟩, hr⟩ := h
    rw [ha, he, bodyBEq_sound r r' hr]
  | _, .ret _, .let_ _ _ _, h => by simp [bodyBEq] at h
  | _, .let_ _ _ _, .ret _, h => by simp [bodyBEq] at h

/-- Equality of two models of the frontend, as a `Bool`: the same parameters and bodies. -/
def modelBEq (M M' : Frontend.Model) : Bool :=
  if h : M.params = M'.params then bodyBEq (h ▸ M.body) M'.body else false

theorem modelBEq_sound {M M' : Frontend.Model} (h : modelBEq M M' = true) : M = M' := by
  cases M with
  | mk ps b =>
    cases M' with
    | mk ps' b' =>
      simp only [modelBEq] at h
      split at h
      · rename_i hp
        subst hp
        exact congrArg (Frontend.Model.mk ps) (bodyBEq_sound _ _ h)
      · cases h

theorem bodyBEq_refl : {n : Nat} → (b : Frontend.Body n) → bodyBEq b b = true
  | _, .ret e => by simp [bodyBEq]
  | _, .let_ a e r => by simp [bodyBEq, bodyBEq_refl r]

theorem modelBEq_refl (M : Frontend.Model) : modelBEq M M = true := by
  simp [modelBEq, bodyBEq_refl]

/-- **The structural key of an offer**: the theorem that the realization is (its full
declaration name, `theorem_id%`), the claim id, the site, the accuracy and the lowered model.
The theorem fixes the domain, the accuracy and the implementation; the model fixes the code. -/
structure Key where
  thm : String
  claim : String
  site : Site
  accuracy : Accuracy
  model : Frontend.Model
  deriving Repr

/-- Equality of keys, as a `Bool`. -/
def Key.beq (k k' : Key) : Bool :=
  k.thm == k'.thm && k.claim == k'.claim && k.site == k'.site &&
    k.accuracy == k'.accuracy && modelBEq k.model k'.model

instance : BEq Key := ⟨Key.beq⟩

theorem Key.eq_of_beq {k k' : Key} (h : (k == k') = true) : k = k' := by
  cases k
  cases k'
  simp only [BEq.beq, Key.beq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨ht, hc⟩, hs⟩, ha⟩, hm⟩ := h
  rw [ht, hc, hs, ha, modelBEq_sound hm]

theorem Key.beq_refl (k : Key) : (k == k) = true := by
  simp [BEq.beq, Key.beq, modelBEq_refl]

/-- `theorem_id% h`: the full declaration name of the theorem `h`, as text, read
at elaboration. -/
scoped elab "theorem_id% " h:ident : term => do
  let n ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo h
  return Lean.mkStrLit n.toString

/-! ## A realization without a site, and its lowering -/

/-- **What a provider proves once**: a realization of `m` without a site, with its lowering, and
the identity of its theorem (`theorem_id%`). -/
structure Proved (m : Nat → Nat) where
  name : String
  thm : String
  claim : String
  domain : Nat → Prop
  accuracy : Accuracy
  impl : BitVec 32 → BitVec 32
  realizes : Realizes m BitVec.toNat BitVec.toNat domain accuracy impl
  model : Frontend.Model
  arity : ∀ x, (wordConvention.args x).length = model.params.length
  agrees : ∀ x, model.denote [x] = impl x

variable {m : Nat → Nat}

/-- The realization of the library at the site `s`, under the name `name`. -/
def Proved.at (p : Proved m) (s : Site) (name : String := p.name) :
    Realization Site m wordInterface :=
  { name, site := s, claim := p.claim, domain := p.domain, accuracy := p.accuracy,
    impl := p.impl, realizes := p.realizes }

/-- Its lowering, the same at every site. -/
def Proved.lowering (p : Proved m) (s : Site) (name : String) :
    Lowering wordConvention (p.at s name) :=
  { model := p.model, arity := p.arity, agrees := p.agrees }

/-- Two offers with the same lowered model have the same implementation, pointwise: a key that
compares models compares implementations. -/
theorem impl_eq_of_model_eq {p p' : Proved m} (h : p.model = p'.model) (x : BitVec 32) :
    p.impl x = p'.impl x := by
  rw [← p.agrees x, ← p'.agrees x, h]

/-- A proof for the provider, its domain and accuracy read from the theorem. -/
def prove {D : Nat → Prop} {A : Accuracy} {f : BitVec 32 → BitVec 32} (name thm claim : String)
    (h : Realizes m BitVec.toNat BitVec.toNat D A f) (M : Frontend.Model)
    (arity : ∀ x, (wordConvention.args x).length = M.params.length)
    (agrees : ∀ x, M.denote [x] = f x) : Proved m :=
  { name, thm, claim, domain := D, accuracy := A, impl := f, realizes := h,
    model := M, arity, agrees }

/-- `proved_of "name" "claim" h M`: `prove` with the identity of `h` read by `theorem_id%`, the
lowering from the model `M` of `model_frontend` and its `denote_eq`. -/
scoped syntax "proved_of " str str ident ident : term

scoped macro_rules
  | `(proved_of $n $c $h $M) => do
    let eq := Lean.mkIdentFrom M (M.getId ++ `denote_eq)
    `(prove $n (theorem_id% $h) $c $h $M (fun _ => rfl) $eq)

/-! ## The input range: a predicate and an interval around it -/

/-- **An input range**: a predicate, and an interval `[lo, hi]` that holds every input of the
predicate (`inside`, one direction only). The predicate need not be an interval. -/
structure Range where
  space : Nat → Prop
  lo : Nat
  hi : Nat
  inside : ∀ a, space a → lo ≤ a ∧ a ≤ hi

/-- A need with its range as a predicate and an interval, and the sites as a list. -/
structure INeed where
  range : Range
  accuracy : Accuracy
  sites : List Site

/-- The need of the library. -/
def INeed.need (n : INeed) : Need Site Nat where
  interface := wordInterface
  space := n.range.space
  accuracy := n.accuracy
  sites := fun s => n.sites.contains s

/-- The bounds of the library, from the interval, with `inside` from the range. -/
def INeed.bounds (n : INeed) : Bounds n.need wordConvention where
  intervals := [⟨n.range.lo, n.range.hi⟩]
  inside := fun x h =>
    have h' := n.range.inside x.toNat h
    within_word x ⟨by omega, by omega⟩

/-! ## The three-way verdict -/

/-- What a generator found about the cover: a proof, a refutation, or neither. -/
inductive Cover (n : INeed) (p : Proved m) : Type where
  | proved (h : ∀ a, n.range.space a → p.domain a)
  | refuted (h : ¬ ∀ a, n.range.space a → p.domain a)
  | unknown

/-- A refutation of the cover at the upper end of the interval: an input of the predicate
outside the domain. -/
def Cover.refuteHi {n : INeed} {p : Proved m} (hm : n.range.space n.range.hi)
    (hd : ¬ p.domain n.range.hi) : Cover n p :=
  .refuted fun hc => hd (hc _ hm)

/-- A refutation of the cover at the lower end of the interval. -/
def Cover.refuteLo {n : INeed} {p : Proved m} (hm : n.range.space n.range.lo)
    (hd : ¬ p.domain n.range.lo) : Cover n p :=
  .refuted fun hc => hd (hc _ hm)

/-- **The verdict on an offer**: it fits, with the proof; it does not fit, with the proof; or it
is unknown, with the part that was not decided. -/
inductive Verdict (n : INeed) (p : Proved m) (s : Site) : Type where
  | fits (h : Fit n.need (p.at s))
  | unfit (why : FitReason) (h : ¬ Fit n.need (p.at s))
  | unknown (why : FitReason)

/-- The verdict at the site `s`: the accuracy and the site are decided, the cover is given. -/
def verdict (n : INeed) (p : Proved m) (s : Site) (c : Cover n p) : Verdict n p s :=
  if ha : p.accuracy.implies n.accuracy = true then
    if hs : n.sites.contains s = true then
      match c with
      | .proved h => .fits ⟨h, ha, hs⟩
      | .refuted h => .unfit .domain fun f => h f.covers
      | .unknown => .unknown .domain
    else .unfit .site fun f => hs f.site
  else .unfit .accuracy fun f => ha f.accuracy

/-- **An offer with its site as data.** -/
structure Placed (m : Nat → Nat) (n : INeed) where
  proved : Proved m
  site : Site
  verdict : Verdict n proved site

/-- The key of a placed offer. -/
def Placed.key {n : INeed} (x : Placed m n) : Key :=
  ⟨x.proved.thm, x.proved.claim, x.site, x.proved.accuracy, x.proved.model⟩

/-- The verdict without its proof: its kind (`0` fits, `1` unfit, `2` unknown) and its reason. -/
def Placed.tag {n : INeed} (x : Placed m n) : Nat × Option FitReason :=
  match x.verdict with
  | .fits _ => (0, none)
  | .unfit why _ => (1, some why)
  | .unknown why => (2, some why)

/-- Same key, same site and pointwise the same implementation. -/
theorem Placed.same_of_key {n n' : INeed} {x : Placed m n} {y : Placed m n'}
    (h : (x.key == y.key) = true) :
    x.site = y.site ∧ ∀ v, x.proved.impl v = y.proved.impl v := by
  have := Key.eq_of_beq h
  simp only [Placed.key, Key.mk.injEq] at this
  exact ⟨this.2.2.1, impl_eq_of_model_eq this.2.2.2.2⟩

/-- **The provider**: from a proof and its cover, the offer at any site. -/
def provider (n : INeed) (p : Proved m) (c : Cover n p) (s : Site) : Placed m n :=
  ⟨p, s, verdict n p s c⟩

/-- **The enumerator**: each provider at each site, nothing else. -/
def enumerate {n : INeed} (providers : List (Site → Placed m n)) (sites : List Site) :
    List (Placed m n) :=
  providers.flatMap fun p => sites.map p

/-- A generator of the cover: by `omega` on the interval that holds the predicate; or a
refutation at an end of the interval, whose membership in the predicate is proved from the
predicate itself; or unknown. `ids` are unfolded first. -/
scoped syntax "derive_cover " "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic

scoped macro_rules
  | `(tactic| derive_cover [$ids,*]) => `(tactic| first
    | (refine Cover.proved fun a h => ?_
       have h' := Range.inside _ a h
       simp only [$ids,*] at h' ⊢
       omega)
    | (refine Cover.refuteHi ?_ ?_ <;> simp only [$ids,*] <;> first | omega | decide)
    | (refine Cover.refuteLo ?_ ?_ <;> simp only [$ids,*] <;> first | omega | decide)
    | exact .unknown)

/-! ## At the boundary: the offers of the library -/

/-- The name given to the library: the name for reports, the site, and the position after the
keys were made distinct. Names for reports with `@` are refused before (`selectByKey`), so that
the mark can be removed (`DeriveExamples.unmark`). -/
def boundaryName {n : INeed} (i : Nat) (x : Placed m n) : String :=
  x.proved.name ++ "@" ++ siteName x.site ++ "#" ++ toString i

/-- The offer of the library under the name `nm`, for a placed offer that fits or does not;
none when its verdict is unknown: `FitDecision` has no third case. -/
def toOfferNamed {n : INeed} (nm : String) (x : Placed m n) :
    Option (Offer m n.need wordConvention) :=
  let r := x.proved.at x.site nm
  match x.verdict with
  | .fits h => some ⟨r, x.proved.lowering x.site nm, .fits ⟨h.covers, h.accuracy, h.site⟩⟩
  | .unfit why h =>
    some ⟨r, x.proved.lowering x.site nm,
      .unfit why fun f => h ⟨f.covers, f.accuracy, f.site⟩⟩
  | .unknown _ => none

/-- The offer of the library under the boundary name. -/
def toOffer {n : INeed} (i : Nat) (x : Placed m n) : Option (Offer m n.need wordConvention) :=
  toOfferNamed (boundaryName i x) x

/-- An unknown offer gives no offer to the library: it is neither a candidate nor dropped as
unfit. -/
theorem toOffer_unknown {n : INeed} (i : Nat) (x : Placed m n) (why : FitReason)
    (h : x.verdict = .unknown why) : toOffer i x = none := by
  simp only [toOffer, toOfferNamed, h]

/-- An offer given to the library fits exactly when the verdict was `fits`. -/
theorem toOffer_fit {n : INeed} {i : Nat} {x : Placed m n} {o : Offer m n.need wordConvention}
    (h : toOffer i x = some o) :
    (o.fit matches .fits _) = (x.verdict matches .fits _) := by
  unfold toOffer toOfferNamed at h
  split at h
  · rename_i hv; cases h; rw [hv]
  · rename_i hv; cases h; rw [hv]
  · cases h

/-! ## Distinct keys, with nothing dropped silently -/

variable {n : INeed}

/-- How many offers of `xs` have the key `k`. -/
def keyCount (xs : List (Placed m n)) (k : Key) : Nat := (xs.filter fun y => y.key == k).length

/-- `x` collides in `xs`: another offer has its key, under another name or with another
verdict. -/
def collides (xs : List (Placed m n)) (x : Placed m n) : Bool :=
  xs.any fun y => y.key == x.key && (y.proved.name != x.proved.name || y.tag != x.tag)

/-- The first offer of each key, after the keys in `seen`. -/
def firsts : List Key → List (Placed m n) → List (Placed m n)
  | _, [] => []
  | seen, x :: xs =>
    if seen.any (· == x.key) then firsts seen xs else x :: firsts (x.key :: seen) xs

/-- The keys of the offers that `firsts` merges into an earlier one. -/
def merged : List Key → List (Placed m n) → List Key
  | _, [] => []
  | seen, x :: xs =>
    if seen.any (· == x.key) then x.key :: merged seen xs else merged (x.key :: seen) xs

/-- What `dedup` gives. -/
structure Dedup (m : Nat → Nat) (n : INeed) where
  /-- The offers kept, one for each key. -/
  kept : List (Placed m n)
  /-- The keys of offers with the key, name and verdict kind of an earlier one, merged. -/
  merged : List Key
  /-- The offers that collide, by key and name: none of them is kept. -/
  collisions : List (Key × String)

/-- **Distinct keys**: offers that collide are all set aside and reported; of offers with one key,
name and verdict kind the first is kept and the others are reported as merged. -/
def dedup (xs : List (Placed m n)) : Dedup m n :=
  let ok := xs.filter fun x => !collides xs x
  { kept := firsts [] ok, merged := merged [] ok,
    collisions := (xs.filter (collides xs)).map fun x => (x.key, x.proved.name) }

private theorem eq_of_mem_of_length_le_one {α : Type} :
    ∀ {l : List α} {a b : α}, l.length ≤ 1 → a ∈ l → b ∈ l → a = b
  | [], _, _, _, ha, _ => absurd ha List.not_mem_nil
  | [_], _, _, _, ha, hb => by simp at ha hb; rw [ha, hb]
  | _ :: _ :: _, _, _, h, _, _ => by simp at h

theorem firsts_keeps : ∀ (seen : List Key) (xs : List (Placed m n)) (x : Placed m n),
    x ∈ xs → keyCount xs x.key ≤ 1 → (∀ k ∈ seen, (k == x.key) = false) →
    x ∈ firsts seen xs
  | _, [], _, hx, _, _ => absurd hx List.not_mem_nil
  | seen, y :: ys, x, hx, hc, hs => by
    rcases List.mem_cons.1 hx with rfl | hxs
    · have : seen.any (· == x.key) = false := List.any_eq_false.2 fun k hk => by simp [hs k hk]
      simp [firsts, this]
    · by_cases hyx : (y.key == x.key) = true
      · have h1 : x ∈ ys.filter fun z => z.key == x.key :=
          List.mem_filter.2 ⟨hxs, Key.beq_refl _⟩
        have h2 := List.length_pos_of_mem h1
        simp only [keyCount, List.filter_cons, hyx, ↓reduceIte, List.length_cons] at hc
        omega
      · have hyx' : (y.key == x.key) = false := by simpa using hyx
        have hc' : keyCount ys x.key ≤ 1 := by
          simpa [keyCount, List.filter_cons, hyx'] using hc
        unfold firsts
        split
        · exact firsts_keeps seen ys x hxs hc' hs
        · refine List.mem_cons_of_mem _ (firsts_keeps _ ys x hxs hc' ?_)
          intro k hk
          rcases List.mem_cons.1 hk with rfl | hk
          · exact hyx'
          · exact hs k hk

/-- **`dedup` drops no offer whose key is its own**: an offer of `xs` that no other offer of
`xs` shares the key with is kept. -/
theorem dedup_keeps {xs : List (Placed m n)} {x : Placed m n} (hx : x ∈ xs)
    (hc : keyCount xs x.key ≤ 1) : x ∈ (dedup xs).kept := by
  have hnc : collides xs x = false := List.any_eq_false.2 fun y hy h => by
    have hy' : y ∈ xs.filter fun z => z.key == x.key :=
      List.mem_filter.2 ⟨hy, (Bool.and_eq_true _ _ ▸ h).1⟩
    have hx' : x ∈ xs.filter fun z => z.key == x.key := List.mem_filter.2 ⟨hx, Key.beq_refl _⟩
    have := eq_of_mem_of_length_le_one hc hy' hx'
    subst this
    simp at h
  refine firsts_keeps [] _ x (List.mem_filter.2 ⟨hx, by simp [hnc]⟩) ?_ (by simp)
  exact Nat.le_trans ((List.filter_sublist.filter _).length_le) hc

theorem mem_firsts : ∀ (seen : List Key) (xs : List (Placed m n)) (x : Placed m n),
    x ∈ firsts seen xs → x ∈ xs
  | _, [], _, h => by simp [firsts] at h
  | seen, y :: ys, x, h => by
    unfold firsts at h
    split at h
    · exact List.mem_cons_of_mem _ (mem_firsts _ ys x h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_firsts _ ys x h)

/-- **`dedup` keeps no offer that collides**: it is only reported. -/
theorem dedup_drops_collision {xs : List (Placed m n)} {x : Placed m n}
    (h : collides xs x = true) : x ∉ (dedup xs).kept := fun hk => by
  have := (List.mem_filter.1 (mem_firsts [] _ x hk)).2
  simp [h] at this

/-! ## The selection by key -/

/-- What the selection by key reports. -/
structure Outcome where
  /-- The generation of the library, every name unmarked to the name for reports. -/
  view : DeriveExamples.View
  /-- The names for reports with `@`, refused. -/
  invalidNames : List String
  /-- The keys of offers merged into an earlier one with the same key, name and verdict kind. -/
  merged : List Key
  /-- The offers that collide by key, with their names: none is given to the library. -/
  collisions : List (Key × String)
  /-- The keys whose fit is unknown, with the part not decided: never selected, never unfit. -/
  undecided : List (Key × FitReason)
  /-- The keys of a tie, when the decision is a tie: a question for the tie rule. -/
  tie : List Key
  /-- The key chosen. -/
  chosen : Option Key

/-- The decision of a view. -/
def decisionOf (v : DeriveExamples.View) : Decision := v.2.1.decision

/-- **The selection by key**: names with `@` refused, keys made distinct (`dedup`), unknown
verdicts set aside, the rest given to `Offer.generate` under boundary names, and the names read
back as keys. -/
def selectByKey (n : INeed) (req : Request) (cs : List Assurance.Claim) (available : List Site)
    (q : Quality.Requirement) (xs : List (Placed scale n)) : Outcome :=
  let valid := xs.filter fun x => !x.proved.name.contains '@'
  let d := dedup valid
  let decided := d.kept.filter fun x => !(x.verdict matches .unknown _)
  let indexed := decided.zipIdx
  let keyOf (nm : String) : Option Key :=
    (indexed.find? fun (x, i) => boundaryName i x == nm).map (·.1.key)
  let offers := indexed.filterMap fun (x, i) => toOffer i x
  let r := Offer.generate req n.bounds cs available "scale" further q offers
  let v := DeriveExamples.view r
  { view := DeriveExamples.unmarkView v,
    invalidNames := (xs.filter (·.proved.name.contains '@')).map (·.proved.name),
    merged := d.merged, collisions := d.collisions,
    undecided := d.kept.filterMap fun x => match x.verdict with
      | .unknown why => some (x.key, why)
      | _ => none,
    tie := match decisionOf v with
      | .tie ns => ns.filterMap keyOf
      | .tieBroken _ ns => ns.filterMap keyOf
      | _ => [],
    chosen := v.1.bind fun (nm, _) => keyOf nm }

/-! ## The examples: the providers of `GenerateExamples` -/

/-- `needBoth`'s predicate, with the interval `[0, 65535]`. -/
def rangeBoth : Range where
  space := needBoth.space
  lo := 0
  hi := 65535
  inside := fun a (h : a < 65536) => by omega

/-- Another predicate for the same inputs. -/
def rangeHalf : Range where
  space := fun a => a / 2 < 32768
  lo := 0
  hi := 65535
  inside := fun a h => by omega

theorem half_iff_both (a : Nat) : rangeHalf.space a ↔ needBoth.space a :=
  show a / 2 < 32768 ↔ a < 65536 by omega

/-- An interval too narrow for the predicate: no `Range` pairs them. -/
theorem no_range_too_narrow : ¬ ∀ a, needBoth.space a → a ≤ 65534 := fun h =>
  absurd (h 65535 (show 65535 < 65536 by omega)) (by omega)

/-- A predicate that is not an interval: the even inputs up to `65534`. -/
def rangeEven : Range where
  space := fun a => a % 2 = 0 ∧ a ≤ 65534
  lo := 0
  hi := 65534
  inside := fun a h => by omega

/-- The interval holds inputs outside the predicate. -/
theorem rangeEven_not_interval :
    ¬ ∀ a, rangeEven.lo ≤ a ∧ a ≤ rangeEven.hi → rangeEven.space a :=
  fun h => absurd (h 1 ⟨by decide, by decide⟩).1 (by decide)

/-- The use of `needBoth`, with its sites as a list. -/
def bothN : INeed := { range := rangeBoth, accuracy := .within 2, sites := [.rust, .wgsl] }

theorem bothN_space : bothN.need.space = needBoth.space := rfl
theorem bothN_bounds : bothN.bounds.intervals = boundsBoth.intervals := rfl

def directP : Proved scale :=
  proved_of "direct" "scale.direct.realizes" DeriveExamples.direct_realizes'
    DeriveExamples.directDModel
def splitP : Proved scale :=
  proved_of "split" "scale.split.realizes" DeriveExamples.split_realizes'
    DeriveExamples.splitDModel
def fixedP : Proved scale :=
  proved_of "fixed" "scale.fixed.realizes" DeriveExamples.fixed_realizes'
    DeriveExamples.fixedDModel

#guard splitP.thm == "Evidentc.Realization.DeriveExamples.split_realizes'"

end Evidentc.Realization.DeriveStructureExamples

/-! The same theorem read from another namespace, under its full name: the same key. -/
namespace Evidentc.Elsewhere

open Evidentc.Realization.DeriveStructureExamples in
#guard
  let p : Proved Evidentc.Realization.Examples.scale :=
    proved_of "split" "scale.split.realizes"
      Evidentc.Realization.DeriveExamples.split_realizes'
      Evidentc.Realization.DeriveExamples.splitDModel
  p.thm == splitP.thm && p.claim == splitP.claim && p.accuracy == splitP.accuracy &&
    modelBEq p.model splitP.model

end Evidentc.Elsewhere

namespace Evidentc.Realization.DeriveStructureExamples

open Evidentc Evident.Computation Evident.Verification Evidentc.Realization.Examples
open Evidentc.Realization.OfferExamples Evidentc.Realization.FeasibleExamples
open Selection (Decision)

def directC : Cover bothN directP := by derive_cover [bothN, rangeBoth, directP, prove]
def splitC : Cover bothN splitP := by derive_cover [bothN, rangeBoth, splitP, prove]
def fixedC : Cover bothN fixedP := by derive_cover [bothN, rangeBoth, fixedP, prove]

#guard directC matches .proved _
#guard splitC matches .proved _
#guard fixedC matches .proved _

/-- The three providers. -/
def providers : List (Site → Placed scale bothN) :=
  [provider bothN splitP splitC, provider bothN fixedP fixedC, provider bothN directP directC]

/-- Each provider at the site of the hand-written realization. -/
def atHandSites : List (Placed scale bothN) :=
  enumerate [provider bothN splitP splitC] [.rust] ++
    enumerate [provider bothN fixedP fixedC] [.wgsl] ++
    enumerate [provider bothN directP directC] [.rust]

/-- The selection by key gives the hand-written result, names unmarked. -/
def sameAsHand (order : ∀ {β : Type}, List β → List β)
    (c : Request × List Assurance.Claim × List Site × Quality.Requirement) : Bool :=
  let (req, cs, available, q) := c
  (selectByKey bothN req cs available q (order atHandSites)).view ==
    DeriveExamples.view (GenerateExamples.gen req cs available q (order offers))

#guard DeriveExamples.cases.all (sameAsHand id)
#guard DeriveExamples.cases.all (sameAsHand List.reverse)

/-! ## Per-site copies: distinct by structure; the tie remains -/

/-- Every provider at every site: six placed offers, six keys. -/
def everySite : List (Placed scale bothN) := enumerate providers [.rust, .wgsl]

#guard everySite.length == 6 && (dedup everySite).kept.length == 6 &&
  (dedup everySite).merged.isEmpty && (dedup everySite).collisions.isEmpty

/-- The keys of `direct` and `split` at the two sites. -/
def directRust : Key := (provider bothN directP directC .rust).key
def directWgsl : Key := (provider bothN directP directC .wgsl).key
def splitRust : Key := (provider bothN splitP splitC .rust).key

#guard !(directRust == directWgsl)

-- With a claim for each text of `direct`, the default rule refuses a tie. Unmarked, the tie
-- reads `["direct", "direct"]`; by key it is two distinct offers, with no collision.
#guard
  let o := selectByKey bothN askProven (DeriveExamples.directWgslClaim :: claims) [.rust, .wgsl]
    accuracyFirst everySite
  decisionOf o.view == .tie ["direct", "direct"] && o.tie == [directRust, directWgsl] &&
    o.merged.isEmpty && o.collisions.isEmpty && o.chosen.isNone

-- Under `errorOnly`, only the error is compared, so `split@rust` (exact) joins the tie: three
-- keys. The rule `leastName` breaks it by the boundary name, here an encoding of the key.
#guard
  let o := selectByKey bothN askProven (DeriveExamples.directWgslClaim :: claims) [.rust, .wgsl]
    (errorOnly .leastName) everySite
  o.chosen == some directRust && o.tie == [directRust, directWgsl, splitRust]

-- With the claims of `Examples` only, the WGSL copy is excluded on its own requirement.
#guard
  let o := selectByKey bothN askProven claims [.rust, .wgsl] accuracyFirst everySite
  o.chosen == some directRust && o.tie.isEmpty

/-! ## Two theorems for one code; one theorem under two names; two codes under one name -/

/-- Another theorem for the code of `split`, on the domain `3 * a < 2 ^ 32`. -/
def tripleP : Proved scale :=
  proved_of "triple" "scale.split.realizes" DeriveExamples.triple_realizes
    DeriveExamples.splitDModel
def tripleC : Cover bothN tripleP := by derive_cover [bothN, rangeBoth, tripleP, prove]

/-- `split` and `triple` at Rust: two theorems, one code, one claim id. -/
def twoTheorems : List (Placed scale bothN) :=
  [provider bothN splitP splitC .rust, provider bothN tripleP tripleC .rust]

-- Two keys; the library then refuses on the one subject (one claim would count for both).
#guard
  let o := selectByKey bothN askProven claims [.rust] accuracyFirst twoTheorems
  o.merged.isEmpty && o.collisions.isEmpty && o.chosen.isNone &&
    (decisionOf o.view matches .duplicateSubjects _)

/-- The theorem of `split` under another name. -/
def splitAgainP : Proved scale :=
  proved_of "split2" "scale.split.realizes" DeriveExamples.split_realizes'
    DeriveExamples.splitDModel
def splitAgainC : Cover bothN splitAgainP := by
  derive_cover [bothN, rangeBoth, splitAgainP, prove]

/-- One key, two names. -/
def twoNames : List (Placed scale bothN) :=
  [provider bothN splitP splitC .rust, provider bothN splitAgainP splitAgainC .rust,
   provider bothN directP directC .rust]

-- Both are set aside as a collision and reported, in either order; `direct` is chosen.
#guard [twoNames, twoNames.reverse].all fun xs =>
  let o := selectByKey bothN askProven claims [.rust] accuracyFirst xs
  o.collisions.map (·.1) == [splitRust, splitRust] && o.chosen == some directRust

-- The same offer twice is merged and reported.
#guard
  let o := selectByKey bothN askProven claims [.rust] accuracyFirst
    [provider bothN splitP splitC .rust, provider bothN splitP splitC .rust]
  o.merged == [splitRust] && o.collisions.isEmpty && o.chosen == some splitRust

/-- The code of `split` offered under the name `direct`. -/
def splitAsDirectP : Proved scale :=
  proved_of "direct" "scale.split.realizes" DeriveExamples.split_realizes'
    DeriveExamples.splitDModel
def splitAsDirectC : Cover bothN splitAsDirectP := by
  derive_cover [bothN, rangeBoth, splitAsDirectP, prove]

/-- `direct` and the code of `split` named `direct`, at Rust. -/
def oneName : List (Placed scale bothN) :=
  [provider bothN directP directC .rust, provider bothN splitAsDirectP splitAsDirectC .rust]

-- By name, the library refuses on the repeated name.
#guard match Offer.generate askProven bothN.bounds claims [.rust] "scale" further accuracyFirst
    (oneName.filterMap fun x => toOfferNamed x.proved.name x) with
  | .error e => e.selection.decision == .duplicateNames ["direct"]
  | .ok _ => false

-- By key, they are two offers, and the selection decides between them.
#guard
  let o := selectByKey bothN askProven claims [.rust] accuracyFirst oneName
  o.collisions.isEmpty && o.chosen == some directRust

-- A name for reports with `@` is refused and reported.
#guard
  let p : Proved scale := { directP with name := "dir@ect" }
  let o := selectByKey bothN askProven claims [.rust] accuracyFirst
    [provider bothN p (by derive_cover [bothN, rangeBoth, p, directP, prove]) .rust]
  o.invalidNames == ["dir@ect"] && o.chosen.isNone

/-! ## Unknown is neither fit nor unfit -/

/-- The theorem of `split` on the domain `a * a < 2 ^ 32`: the cover holds, `omega` fails. -/
def squareP : Proved scale :=
  proved_of "square" "scale.split.realizes" DeriveExamples.square_realizes
    DeriveExamples.splitDModel
def squareC : Cover bothN squareP := by derive_cover [bothN, rangeBoth, squareP, prove]

#guard squareC matches .unknown

/-- `square` and `direct`, at Rust. -/
def withUnknown : List (Placed scale bothN) :=
  [provider bothN squareP squareC .rust, provider bothN directP directC .rust]

-- The unknown offer is reported, not considered, not dropped as unfit.
#guard
  let o := selectByKey bothN askProven claims [.rust] accuracyFirst withUnknown
  o.undecided.map (·.2) == [.domain] && o.chosen == some directRust &&
    !(o.view.2.1.considered.contains "square") && !(o.view.2.2.any (·.1 == "square"))

/-- The cover proved by hand. -/
theorem square_covers : ∀ a, bothN.range.space a → squareP.domain a := by
  intro a h
  have h' := bothN.range.inside a h
  simp only [bothN, rangeBoth, squareP, prove] at h' ⊢
  have := Nat.mul_le_mul h'.2 h'.2
  omega

#guard verdict bothN squareP .rust (.proved square_covers) matches .fits _

-- One key with an unknown and a fitting verdict: a collision, reported; neither is selected.
#guard
  let o := selectByKey bothN askProven claims [.rust] accuracyFirst
    [provider bothN squareP squareC .rust, provider bothN squareP (.proved square_covers) .rust]
  o.collisions.length == 2 && o.undecided.isEmpty && o.chosen.isNone

/-! ## Unfit on the domain, derived -/

/-- Every word, exactly, at either site. -/
def fullN : INeed :=
  { range := { space := fun a => a < 2 ^ 32, lo := 0, hi := 4294967295,
               inside := fun a h => by omega },
    accuracy := .exact, sites := [.rust, .wgsl] }

def directFullC : Cover fullN directP := by derive_cover [fullN, directP, prove]
def splitFullC : Cover fullN splitP := by derive_cover [fullN, splitP, prove]
def tripleFullC : Cover fullN tripleP := by derive_cover [fullN, tripleP, prove]

#guard directFullC matches .refuted _
#guard splitFullC matches .proved _
#guard tripleFullC matches .refuted _

-- The refuted cover is a decided unfit, with its proof, and is dropped as such.
#guard
  let o := selectByKey fullN askProven claims [.rust] accuracyFirst
    [provider fullN directP directFullC .rust, provider fullN splitP splitFullC .rust]
  o.view.2.2 == [("direct", .unfit .domain)] && o.undecided.isEmpty

-- `triple` (refuted) and `split` (proved), one code: two keys, in either order `split` is
-- chosen and `triple` is dropped as unfit.
#guard [[provider fullN tripleP tripleFullC .rust, provider fullN splitP splitFullC .rust],
    [provider fullN splitP splitFullC .rust, provider fullN tripleP tripleFullC .rust]].all
  fun xs =>
    let o := selectByKey fullN askProven claims [.rust] accuracyFirst xs
    o.chosen == some (provider fullN splitP splitFullC .rust).key && o.merged.isEmpty &&
      o.collisions.isEmpty && o.view.2.2 == [("triple", .unfit .domain)]

/-- The even words: a predicate that is not an interval. The refutation of `direct` is at the
upper end, an even word that the predicate holds. -/
def fullEvenN : INeed :=
  { range := { space := fun a => a % 2 = 0 ∧ a ≤ 4294967294, lo := 0, hi := 4294967294,
               inside := fun a h => by omega },
    accuracy := .exact, sites := [.rust] }

def directEvenC : Cover fullEvenN directP := by derive_cover [fullEvenN, directP, prove]
def splitEvenC : Cover fullEvenN splitP := by derive_cover [fullEvenN, splitP, prove]
/-- The even words up to `65534`, within `2`, at either site. -/
def evenN : INeed := { range := rangeEven, accuracy := .within 2, sites := [.rust, .wgsl] }

def directSmallEvenC : Cover evenN directP := by derive_cover [evenN, rangeEven, directP, prove]

#guard directEvenC matches .refuted _
#guard splitEvenC matches .proved _
#guard directSmallEvenC matches .proved _

end Evidentc.Realization.DeriveStructureExamples
