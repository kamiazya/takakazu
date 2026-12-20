import ProductPath.Fixture

/-!
# The realization and the plan: predictions P1 and P13 to P18

Theorems are checked by the kernel. The outcomes that depend on the printed text are
evaluated by compiled code (`#guard`): the kernel does not evaluate the printer.
-/

namespace ProductPath

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization
open Evidentc.Realization.Examples (scale direct split fixed directLowering splitLowering
  fixedLowering directRust splitRust fixedWgsl)

/-! ## P1: the realizations and the needs -/

/-- P1: the provided accuracies imply the required one. -/
theorem exact_implies_within2 : Accuracy.exact.implies (.within 2) = true := rfl
theorem within2_implies_within2 : (Accuracy.within 2).implies (.within 2) = true := rfl

/-- P1, NC6: `fixed` does not fit the exact need (its accuracy). -/
theorem fixed_not_fit_exact : ¬ Fit needExact fixed := fun h => absurd h.accuracy (by decide)

/-- P1, NC6: `fixed` does not fit the need at Rust only (its site). -/
theorem fixed_not_fit_rustOnly : ¬ Fit needRustOnly fixed := fun h => absurd h.site (by decide)

/-- P1: by `Fit.serves` for `pF`, every input below `65536` is the value of a word, and the
result of `fixed` on it is within `2` of `scale`. -/
theorem pF_serves (a : Nat) (h : a < 65536) :
    ∃ x : BitVec 32, x.toNat = a ∧
      (fixed.impl x).toNat ≤ scale a + 2 ∧ scale a ≤ (fixed.impl x).toNat + 2 :=
  pF.fit.serves a h

/-- P1: `Fit.meets` for `pD` and `pS`, for every word below `65536`. -/
theorem pD_meets (x : BitVec 32) (h : x.toNat < 65536) :
    (direct.impl x).toNat ≤ scale x.toNat + 2 ∧ scale x.toNat ≤ (direct.impl x).toNat + 2 :=
  pD.fit.meets x h

theorem pS_meets (x : BitVec 32) (h : x.toNat < 65536) :
    (split.impl x).toNat ≤ scale x.toNat + 2 ∧ scale x.toNat ≤ (split.impl x).toNat + 2 :=
  pS.fit.meets x h

/-! ## Harness -/

/-- The check refuses with exactly these refusals. -/
def refuses {β : Type} (r : Except (List Refusal) β) (refusals : List Refusal) : Bool :=
  match r with
  | .error e => e == refusals && (refusals ++ [.invalidName "mutant"]) != e
  | .ok _ => false

/-- The printed text of a returned function, or `"refused"`. -/
def rustText (r : Except (List Refusal) Rust.U32FnDef) : String :=
  match r with
  | .ok f => f.print
  | .error _ => "refused"

def wgslText (r : Except (List Refusal) Wgsl.U32FnDef) : String :=
  match r with
  | .ok f => f.print
  | .error _ => "refused"

/-- The code that `Plan.code?` returns for `p` under `"scale"`. -/
def codeOf? (p : Plan scale needTrial) (l : Lowering wordConvention p.chosen) : Option Code :=
  (p.code? l "scale").toOption

/-- The check of `p` refuses exactly with the requirement on the chosen claim about the code
that `Plan.code?` returns. -/
def refusesOwn (p : Plan scale needTrial) (l : Lowering wordConvention p.chosen)
    (req : Request) (claims : List Assurance.Claim) : Bool :=
  match codeOf? p l with
  | some c => refuses (Plan.check req claims A p l bT "scale")
      [.unmetAssurance (p.claimRequirement req l bT c)]
  | none => false

/-- The check passes. -/
def passes (r : Except (List Refusal) Code) : Bool :=
  match r with
  | .ok _ => true
  | .error _ => false

/-! ## P13: the chosen candidate and the generated code -/

/-- The requirement that P13 expects for the realization `id` and the candidate `c`. -/
def expectedReq (id : String) (c : Selection.Candidate) : Assurance.Requirement :=
  { claim := id, required := .proven, subject := some c.subject,
    domain := some ⟨[("x", ⟨0, 65535⟩)]⟩ }

/-- The requirement is the expected one, and a copy with one field changed is not (NC5). -/
def reqPinned (actual expected : Assurance.Requirement) : Bool :=
  actual == expected &&
    [{ expected with claim := "mutant" }, { expected with required := .tested },
      { expected with subject := none }, { expected with domain := none }].all (· != actual)

#guard (codeOf? pD directLowering).any fun c =>
  reqPinned (pD.claimRequirement Rp directLowering bT c) (expectedReq "scale.direct.realizes" cD)
#guard (codeOf? pS splitLowering).any fun c =>
  reqPinned (pS.claimRequirement Rp splitLowering bT c) (expectedReq "scale.split.realizes" cS)
#guard (codeOf? pF fixedLowering).any fun c =>
  reqPinned (pF.claimRequirement Rp fixedLowering bT c) (expectedReq "scale.fixed.realizes" cF)

/-! ## P14: the check passes with the right claim -/

#guard passes (Plan.check Rp K A pD directLowering bT "scale")
#guard passes (Plan.check Rp K A pS splitLowering bT "scale")
#guard passes (Plan.check Rp K A pF fixedLowering bT "scale")

-- The text returned is the claim's literal and the text of `Examples`, for the realization
-- that the selection chose: `direct` under `Q1` (P2), `split` under `Q4` (P5), `fixed` under
-- `Q2` (P3).
#guard chosenName (selectWith Pcommon Q1 cands).decision == some "direct"
#guard chosenName (selectWith Pcommon Q4 cands).decision == some "split"
#guard chosenName (selectWith Pcommon Q2 cands).decision == some "fixed"
#guard rustText (Plan.toRust? Rp K A pD directLowering bT "scale") == directText
#guard directText == directRust
#guard rustText (Plan.toRust? Rp K A pS splitLowering bT "scale") == splitText
#guard splitText == splitRust
#guard wgslText (Plan.toWgsl? Rp K A pF fixedLowering bT "scale") == fixedText
#guard fixedText == fixedWgsl
#guard rustPath Q1 == some directText
#guard rustPath Q4 == some splitText
#guard wgslPath Q2 == some fixedText
-- NC5 for the texts: one character more is not the text.
#guard rustPath Q1 != some (directText ++ " ")
#guard wgslPath Q2 != some (fixedText ++ " ")

-- A tested claim passes under `Rt`.
#guard passes (Plan.check Rt [{ kD with status := .tested }] A pD directLowering bT "scale")

/-- P14: a Rust function returned for `pD` gives, on every word below `65536`, a value within
`2` of `scale` (`Plan.toRust?_meets` at `pD`, whose need asks `.within 2`). The
preregistration says "exactness" here: see the README, P14. -/
theorem pD_rust_meets {claims : List Assurance.Claim} {available : List Site} {name : String}
    {f : Rust.U32FnDef} (h : Plan.toRust? Rp claims available pD directLowering bT name = .ok f)
    (x : BitVec 32) (hx : x.toNat < 65536) :
    ∃ w, f.eval [x] = some w ∧ w.toNat ≤ scale x.toNat + 2 ∧ scale x.toNat ≤ w.toNat + 2 :=
  Plan.toRust?_meets h x hx

/-- P20: a WGSL function returned for `pF` gives, on every word below `65536`, a value within
`2` of `scale` (`Plan.toWgsl?_meets`, about the syntax tree, not the text). -/
theorem pF_wgsl_meets {claims : List Assurance.Claim} {available : List Site} {name : String}
    {f : Wgsl.U32FnDef} (h : Plan.toWgsl? Rp claims available pF fixedLowering bT name = .ok f)
    (x : BitVec 32) (hx : x.toNat < 65536) :
    ∃ w, f.eval [x] = some w ∧ w.toNat ≤ scale x.toNat + 2 ∧ scale x.toNat ≤ w.toNat + 2 :=
  Plan.toWgsl?_meets h x hx

/-! ## P15: claims about other code -/

/-- The text generated for `direct` under `scale2`. -/
def scale2Subject : String := cD2.subject

#guard scale2Subject != cD.subject
-- The id of `direct` about the text of `split`.
#guard refusesOwn pD directLowering Rp [issued "scale.direct.realizes" .rust splitText]
-- The id of `split` about the text of `direct`.
#guard refusesOwn pS splitLowering Rp [issued "scale.split.realizes" .rust directText]
-- The text of `direct` with one trailing space.
#guard refusesOwn pD directLowering Rp [issued "scale.direct.realizes" .rust (directText ++ " ")]
-- On `pF`, the prefix `rust: ` for `wgsl: `.
#guard refusesOwn pF fixedLowering Rp [issued "scale.fixed.realizes" .rust fixedText]
-- The text generated under `scale2`, while `scale` is asked.
#guard refusesOwn pD directLowering Rp [{ kD with subject := some scale2Subject }]

/-! ## P16: missing, weak or narrow evidence -/

/-- `pD` is refused with the request `req` and the claims `cs`, for every list of sites and
every function name. -/
def RefusedD (req : Request) (cs : List Assurance.Claim) : Prop :=
  ∀ (available : List Site) (name : String) (code : Code),
    Plan.check req cs available pD directLowering bT name ≠ .ok code

theorem pD_no_claim : RefusedD Rp [] :=
  fun a n c => Plan.check_refused (by decide) a n c

theorem pD_tested : RefusedD Rp [{ kD with status := .tested }] :=
  fun a n c => Plan.check_refused (by decide) a n c

theorem pD_narrow : RefusedD Rp [{ kD with domain := some (upTo 65534) }] :=
  fun a n c => Plan.check_refused (by decide) a n c

-- The refusal lists of the same three cases, evaluated.
#guard refusesOwn pD directLowering Rp []
#guard refusesOwn pD directLowering Rp [{ kD with status := .tested }]
#guard refusesOwn pD directLowering Rp [{ kD with domain := some (upTo 65534) }]

/-! ## P17: further requirements -/

/-- A proven claim `scale.nowrap` about `"scale"`, for `x` in `[0, hi]`. -/
def nowrapClaim (hi : Int) : Assurance.Claim :=
  { id := "scale.nowrap", status := .proven, evidence := "", scope := "", premises := [],
    assumptions := [], subject := some "scale", domain := some (upTo hi) }

#guard refuses (Plan.check Rf [kD] A pD directLowering bT "scale")
  [.unmetAssurance nowrap.requirement]
#guard Rf.further.map (·.requirement) == [nowrap.requirement]
#guard passes (Plan.check Rf [kD, nowrapClaim 65535] A pD directLowering bT "scale")
#guard refuses (Plan.check Rf [kD, nowrapClaim 100] A pD directLowering bT "scale")
  [.unmetAssurance nowrap.requirement]

theorem pD_further_missing : RefusedD Rf [kD] :=
  fun a n c => Plan.check_refused_further (f := nowrap) (List.mem_singleton_self _)
    (by decide) a n c

theorem pD_further_narrow : RefusedD Rf [kD, nowrapClaim 100] :=
  fun a n c => Plan.check_refused_further (f := nowrap) (List.mem_singleton_self _)
    (by decide) a n c

/-! ## P18: sites and names -/

#guard (match Plan.check Rp K [.wgsl] pD directLowering bT "scale" with
  | .error e => e == [.siteUnavailable .rust]
  | .ok _ => false)
#guard (match Plan.check Rp K [.rust] pF fixedLowering bT "scale" with
  | .error e => e == [.siteUnavailable .wgsl]
  | .ok _ => false)
#guard refuses (Plan.toWgsl? Rp K A pD directLowering bT "scale") [.siteMismatch .rust .wgsl]
#guard refuses (Plan.toRust? Rp K A pF fixedLowering bT "scale") [.siteMismatch .wgsl .rust]
#guard refuses (Plan.check Rp K A pD directLowering bT "sc-ale") [.invalidName "sc-ale"]

theorem pD_site_unavailable (c : Code) : Plan.check Rp K [.wgsl] pD directLowering bT "scale" ≠ .ok c :=
  Plan.check_refused_site (p := pD) directLowering bT (by decide) "scale" c

theorem pD_invalidName :
    ∃ refusals, Plan.check Rp K A pD directLowering bT "sc-ale" = .error refusals ∧
      Refusal.invalidName "sc-ale" ∈ refusals :=
  Plan.check_invalidName Rp K A pD directLowering bT (by decide)

end ProductPath

namespace ProductPath

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization
open Evidentc.Realization.Examples (scale direct directLowering within_word)

/-! ## Post hoc (after results): exactness of the text of `direct` -/

/-- Post hoc, not preregistered: a plan choosing `direct` for `needExact`. -/
def pDexact : Plan scale needExact :=
  { chosen := direct,
    fit := { covers := fun a (h : a < 65536) => show 7 * a < 2 ^ 32 by omega,
             accuracy := rfl, site := rfl } }

def bExact : Bounds needExact wordConvention where
  intervals := [⟨0, 65535⟩]
  inside := fun x (h : x.toNat < 65536) => within_word x ⟨by omega, by omega⟩

-- Post hoc: the check of `pDexact` returns the same text as that of `pD`, with the claims
-- `K`.
#guard rustText (Plan.toRust? Rp K A pDexact directLowering bExact "scale") == directText

/-- Post hoc: `Plan.toRust?_meets` at `pDexact` gives exactness on every word below
`65536`. -/
theorem pDexact_rust_meets {claims : List Assurance.Claim} {available : List Site}
    {name : String} {f : Rust.U32FnDef}
    (h : Plan.toRust? Rp claims available pDexact directLowering bExact name = .ok f)
    (x : BitVec 32) (hx : x.toNat < 65536) :
    ∃ w, f.eval [x] = some w ∧ w.toNat = scale x.toNat :=
  Plan.toRust?_meets h x hx

end ProductPath
