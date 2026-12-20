import PlanCheck.Fixture

/-!
# The checked plan: predictions H1 to H4 and H8 to H11

Theorems are checked by the kernel. The outcomes that depend on the printed text are
evaluated by compiled code (`#guard`): the kernel does not evaluate the printer.

Every `#guard` is preceded by a line `-- guard <id>`; `controls/N4.lean` holds, under the same
id, a copy with its expected value changed in one field, which `check.sh` elaborates on its own
and requires to fail (N4).
-/

namespace PlanCheck

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization
open Evidentc.Realization.Examples (scale direct split fixed directLowering splitLowering
  fixedLowering directRust splitRust fixedWgsl)

/-! ## Harness -/

/-- The refusals of a refused result, or `none` when it returned a value. -/
def refusalsOf {β : Type} (r : Except (List Refusal) β) : Option (List Refusal) :=
  match r with
  | .error e => some e
  | .ok _ => none

/-- Whether a result returned a value. -/
def isOk {β ε : Type} (r : Except ε β) : Bool :=
  match r with
  | .ok _ => true
  | .error _ => false

/-- The printed text of a returned Rust function, or `none`. -/
def rustText (r : Except (List Refusal) Rust.U32FnDef) : Option String :=
  match r with
  | .ok f => some f.print
  | .error _ => none

/-- The printed text of a returned WGSL function, or `none`. -/
def wgslText (r : Except (List Refusal) Wgsl.U32FnDef) : Option String :=
  match r with
  | .ok f => some f.print
  | .error _ => none

/-- The requirement on the chosen claim of `p` under `Rp`, about the code that `Plan.code?`
returns for `p` under `"scale"` (`none` when it returns none). -/
def reqOf (p : Plan scale needTrial) (l : Lowering wordConvention p.chosen) :
    Option Assurance.Requirement :=
  (p.code? l "scale").toOption.map (p.claimRequirement Rp l bT)

def reqD : Option Assurance.Requirement := reqOf pD directLowering
def reqS : Option Assurance.Requirement := reqOf pS splitLowering
def reqF : Option Assurance.Requirement := reqOf pF fixedLowering

/-- The refusals that a check refused with exactly the requirement `r` would give. -/
def unmet (r : Option Assurance.Requirement) : Option (List Refusal) :=
  r.map fun q => [.unmetAssurance q]

/-- The domain `x ∈ [0, 65535]`, written out. -/
def dom65535 : Option Assurance.Domain := some ⟨[("x", ⟨0, 65535⟩)]⟩

/-! ## H1: the requirement on the chosen claim, against the literal -/

-- guard H1.D.claim
#guard (reqD.map (·.claim)) == some "scale.direct.realizes"
-- guard H1.D.required
#guard (reqD.map (·.required)) == some .proven
-- guard H1.D.subject
#guard (reqD.map (·.subject)) == some (some ("rust: " ++ L_direct))
-- guard H1.D.domain
#guard (reqD.map (·.domain)) == some dom65535
-- guard H1.D.selection
#guard (reqD.map (·.subject)) == some (some cD.subject)

-- guard H1.S.claim
#guard (reqS.map (·.claim)) == some "scale.split.realizes"
-- guard H1.S.required
#guard (reqS.map (·.required)) == some .proven
-- guard H1.S.subject
#guard (reqS.map (·.subject)) == some (some ("rust: " ++ L_split))
-- guard H1.S.domain
#guard (reqS.map (·.domain)) == some dom65535
-- guard H1.S.selection
#guard (reqS.map (·.subject)) == some (some cS.subject)

-- guard H1.F.claim
#guard (reqF.map (·.claim)) == some "scale.fixed.realizes"
-- guard H1.F.required
#guard (reqF.map (·.required)) == some .proven
-- guard H1.F.subject
#guard (reqF.map (·.subject)) == some (some ("wgsl: " ++ L_fixed))
-- guard H1.F.domain
#guard (reqF.map (·.domain)) == some dom65535
-- guard H1.F.selection
#guard (reqF.map (·.subject)) == some (some cF.subject)

/-! ## H2: success and texts -/

-- guard H2.check.pD
#guard isOk (Plan.check Rp K A pD directLowering bT "scale") == true
-- guard H2.check.pS
#guard isOk (Plan.check Rp K A pS splitLowering bT "scale") == true
-- guard H2.check.pF
#guard isOk (Plan.check Rp K A pF fixedLowering bT "scale") == true
-- guard H2.check.pDexact
#guard isOk (Plan.check Rp K A pDexact directLowering bExact "scale") == true
-- guard H2.check.pSexact
#guard isOk (Plan.check Rp K A pSexact splitLowering bExact "scale") == true

-- guard H2.text.pD
#guard rustText (Plan.toRust? Rp K A pD directLowering bT "scale") == some L_direct
-- guard H2.text.pDexact
#guard rustText (Plan.toRust? Rp K A pDexact directLowering bExact "scale") == some L_direct
-- guard H2.text.pS
#guard rustText (Plan.toRust? Rp K A pS splitLowering bT "scale") == some L_split
-- guard H2.text.pSexact
#guard rustText (Plan.toRust? Rp K A pSexact splitLowering bExact "scale") == some L_split
-- guard H2.text.pF
#guard wgslText (Plan.toWgsl? Rp K A pF fixedLowering bT "scale") == some L_fixed

-- guard H2.examples.direct
#guard L_direct == directRust
-- guard H2.examples.split
#guard L_split == splitRust
-- guard H2.examples.fixed
#guard L_fixed == fixedWgsl

-- guard H2.select.Q1
#guard chosenName (selectWith Pcommon Q1 cands).decision == some "direct"
-- guard H2.select.Q4
#guard chosenName (selectWith Pcommon Q4 cands).decision == some "split"
-- guard H2.select.Q2
#guard chosenName (selectWith Pcommon Q2 cands).decision == some "fixed"
-- guard H2.path.Q1
#guard rustPath Q1 == some L_direct
-- guard H2.path.Q4
#guard rustPath Q4 == some L_split
-- guard H2.path.Q2
#guard wgslPath Q2 == some L_fixed

-- guard H2.tested
#guard isOk (Plan.check Rt [{ kD with status := .tested }] A pD directLowering bT "scale") == true

/-! ## H3: the accuracy `within 2` for a need that asks `within 2` -/

/-- H3: a Rust function returned for `pD` gives, on every word below `65536`, a value within
`2` of `scale`. -/
theorem pD_rust_meets {claims : List Assurance.Claim} {available : List Site} {name : String}
    {f : Rust.U32FnDef} (h : Plan.toRust? Rp claims available pD directLowering bT name = .ok f)
    (x : BitVec 32) (hx : x.toNat < 65536) :
    ∃ w, f.eval [x] = some w ∧ w.toNat ≤ scale x.toNat + 2 ∧ scale x.toNat ≤ w.toNat + 2 :=
  Plan.toRust?_meets h x hx

/-- H3: as `pD_rust_meets`, for `pS`. -/
theorem pS_rust_meets {claims : List Assurance.Claim} {available : List Site} {name : String}
    {f : Rust.U32FnDef} (h : Plan.toRust? Rp claims available pS splitLowering bT name = .ok f)
    (x : BitVec 32) (hx : x.toNat < 65536) :
    ∃ w, f.eval [x] = some w ∧ w.toNat ≤ scale x.toNat + 2 ∧ scale x.toNat ≤ w.toNat + 2 :=
  Plan.toRust?_meets h x hx

/-- H3: a WGSL function returned for `pF` gives, on every word below `65536`, a value within
`2` of `scale` (about the syntax tree, not the text). -/
theorem pF_wgsl_meets {claims : List Assurance.Claim} {available : List Site} {name : String}
    {f : Wgsl.U32FnDef} (h : Plan.toWgsl? Rp claims available pF fixedLowering bT name = .ok f)
    (x : BitVec 32) (hx : x.toNat < 65536) :
    ∃ w, f.eval [x] = some w ∧ w.toNat ≤ scale x.toNat + 2 ∧ scale x.toNat ≤ w.toNat + 2 :=
  Plan.toWgsl?_meets h x hx

/-! ## H4: exactness for a need that asks exactness -/

/-- H4: a Rust function returned for `pDexact` gives `scale` exactly on every word below
`65536`. -/
theorem pDexact_rust_meets {claims : List Assurance.Claim} {available : List Site}
    {name : String} {f : Rust.U32FnDef}
    (h : Plan.toRust? Rp claims available pDexact directLowering bExact name = .ok f)
    (x : BitVec 32) (hx : x.toNat < 65536) :
    ∃ w, f.eval [x] = some w ∧ w.toNat = scale x.toNat :=
  Plan.toRust?_meets h x hx

/-- H4: as `pDexact_rust_meets`, for `pSexact`. -/
theorem pSexact_rust_meets {claims : List Assurance.Claim} {available : List Site}
    {name : String} {f : Rust.U32FnDef}
    (h : Plan.toRust? Rp claims available pSexact splitLowering bExact name = .ok f)
    (x : BitVec 32) (hx : x.toNat < 65536) :
    ∃ w, f.eval [x] = some w ∧ w.toNat = scale x.toNat :=
  Plan.toRust?_meets h x hx

/-! ## H8: claims about other code -/

-- guard H8.directIdSplitText
#guard refusalsOf (Plan.check Rp [issued "scale.direct.realizes" .rust L_split] A pD
  directLowering bT "scale") == unmet reqD
-- guard H8.splitIdDirectText
#guard refusalsOf (Plan.check Rp [issued "scale.split.realizes" .rust L_direct] A pS
  splitLowering bT "scale") == unmet reqS
-- guard H8.trailingSpace
#guard refusalsOf (Plan.check Rp [issued "scale.direct.realizes" .rust (L_direct ++ " ")] A pD
  directLowering bT "scale") == unmet reqD
-- guard H8.rustPrefixOnF
#guard refusalsOf (Plan.check Rp [issued "scale.fixed.realizes" .rust L_fixed] A pF
  fixedLowering bT "scale") == unmet reqF
-- guard H8.scale2
#guard refusalsOf (Plan.check Rp [{ kD with subject := some cD2.subject }] A pD
  directLowering bT "scale") == unmet reqD

/-! ## H9: missing, weak or narrow evidence -/

/-- The plan `p` is refused with the request `req` and the claims `cs`, for every list of
sites and every function name. -/
def Refused (p : Plan scale needTrial) (l : Lowering wordConvention p.chosen) (req : Request)
    (cs : List Assurance.Claim) : Prop :=
  ∀ (available : List Site) (name : String) (code : Code),
    Plan.check req cs available p l bT name ≠ .ok code

theorem pS_no_claim : Refused pS splitLowering Rp [] :=
  fun a n c => Plan.check_refused (by decide) a n c

-- For `pS`, the elaborator's evaluation of `Plan.admits` on a claim about the text of `split`
-- reaches the default recursion depth; `decide +kernel` leaves the evaluation to the kernel.
theorem pS_tested : Refused pS splitLowering Rp [{ kS with status := .tested }] :=
  fun a n c => Plan.check_refused (by decide +kernel) a n c

theorem pS_narrow : Refused pS splitLowering Rp [{ kS with domain := some (upTo 65534) }] :=
  fun a n c => Plan.check_refused (by decide +kernel) a n c

theorem pF_no_claim : Refused pF fixedLowering Rp [] :=
  fun a n c => Plan.check_refused (by decide) a n c

theorem pF_tested : Refused pF fixedLowering Rp [{ kF with status := .tested }] :=
  fun a n c => Plan.check_refused (by decide) a n c

theorem pF_narrow : Refused pF fixedLowering Rp [{ kF with domain := some (upTo 65534) }] :=
  fun a n c => Plan.check_refused (by decide) a n c

-- guard H9.pD.noClaim
#guard refusalsOf (Plan.check Rp [] A pD directLowering bT "scale") == unmet reqD
-- guard H9.pD.tested
#guard refusalsOf (Plan.check Rp [{ kD with status := .tested }] A pD directLowering bT
  "scale") == unmet reqD
-- guard H9.pD.narrow
#guard refusalsOf (Plan.check Rp [{ kD with domain := some (upTo 65534) }] A pD
  directLowering bT "scale") == unmet reqD
-- guard H9.pS.noClaim
#guard refusalsOf (Plan.check Rp [] A pS splitLowering bT "scale") == unmet reqS
-- guard H9.pS.tested
#guard refusalsOf (Plan.check Rp [{ kS with status := .tested }] A pS splitLowering bT
  "scale") == unmet reqS
-- guard H9.pS.narrow
#guard refusalsOf (Plan.check Rp [{ kS with domain := some (upTo 65534) }] A pS
  splitLowering bT "scale") == unmet reqS
-- guard H9.pF.noClaim
#guard refusalsOf (Plan.check Rp [] A pF fixedLowering bT "scale") == unmet reqF
-- guard H9.pF.tested
#guard refusalsOf (Plan.check Rp [{ kF with status := .tested }] A pF fixedLowering bT
  "scale") == unmet reqF
-- guard H9.pF.narrow
#guard refusalsOf (Plan.check Rp [{ kF with domain := some (upTo 65534) }] A pF
  fixedLowering bT "scale") == unmet reqF

/-! ## H10: further requirements -/

/-- A proven claim `scale.nowrap` about `"scale"`, for `x` in `[0, hi]`. -/
def nowrapClaim (hi : Int) : Assurance.Claim :=
  { id := "scale.nowrap", status := .proven, evidence := "", scope := "", premises := [],
    assumptions := [], subject := some "scale", domain := some (upTo hi) }

-- guard H10.further0
#guard Rf.further.map (·.requirement) == [nowrap.requirement]
-- guard H10.missing
#guard refusalsOf (Plan.check Rf [kD] A pD directLowering bT "scale") ==
  some [.unmetAssurance nowrap.requirement]
-- guard H10.met
#guard isOk (Plan.check Rf [kD, nowrapClaim 65535] A pD directLowering bT "scale") == true
-- guard H10.narrow
#guard refusalsOf (Plan.check Rf [kD, nowrapClaim 100] A pD directLowering bT "scale") ==
  some [.unmetAssurance nowrap.requirement]

/-! ## H11: sites and names -/

-- guard H11.unavailable.pD
#guard refusalsOf (Plan.check Rp K [.wgsl] pD directLowering bT "scale") ==
  some [.siteUnavailable .rust]
-- guard H11.unavailable.pF
#guard refusalsOf (Plan.check Rp K [.rust] pF fixedLowering bT "scale") ==
  some [.siteUnavailable .wgsl]
-- guard H11.mismatch.pD
#guard refusalsOf (Plan.toWgsl? Rp K A pD directLowering bT "scale") ==
  some [.siteMismatch .rust .wgsl]
-- guard H11.mismatch.pF
#guard refusalsOf (Plan.toRust? Rp K A pF fixedLowering bT "scale") ==
  some [.siteMismatch .wgsl .rust]
-- guard H11.invalidName
#guard refusalsOf (Plan.check Rp K A pD directLowering bT "sc-ale") ==
  some [.invalidName "sc-ale"]

end PlanCheck
