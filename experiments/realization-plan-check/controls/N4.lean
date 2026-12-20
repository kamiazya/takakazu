-- N4 (PREREGISTRATION.md, Negative controls): for every `#guard` of H1, H2 and H8 to H11, a copy
-- with its expected value changed in one field. `controls/n4.py` writes each block below,
-- after the header that precedes the first block, to a file of its own; `check.sh` elaborates
-- each file alone and requires it to fail with the message of a failed guard. This file is not
-- part of the package and is never elaborated as a whole.
import PlanCheck
open PlanCheck Evident.Computation Evident.Verification Evidentc Evidentc.Realization
open Evidentc.Realization.Examples (scale direct split fixed directLowering splitLowering
  fixedLowering directRust splitRust fixedWgsl)

-- control H1.D.claim
#guard (reqD.map (·.claim)) == some "scale.split.realizes"
-- control H1.D.required
#guard (reqD.map (·.required)) == some .tested
-- control H1.D.subject
#guard (reqD.map (·.subject)) == some (some ("wgsl: " ++ L_direct))
-- control H1.D.domain
#guard (reqD.map (·.domain)) == some (some (upTo 65534))
-- control H1.D.selection
#guard (reqD.map (·.subject)) == some (some cS.subject)

-- control H1.S.claim
#guard (reqS.map (·.claim)) == some "scale.direct.realizes"
-- control H1.S.required
#guard (reqS.map (·.required)) == some .tested
-- control H1.S.subject
#guard (reqS.map (·.subject)) == some (some ("rust: " ++ L_direct))
-- control H1.S.domain
#guard (reqS.map (·.domain)) == some (some (upTo 65534))
-- control H1.S.selection
#guard (reqS.map (·.subject)) == some (some cD.subject)

-- control H1.F.claim
#guard (reqF.map (·.claim)) == some "scale.direct.realizes"
-- control H1.F.required
#guard (reqF.map (·.required)) == some .tested
-- control H1.F.subject
#guard (reqF.map (·.subject)) == some (some ("rust: " ++ L_fixed))
-- control H1.F.domain
#guard (reqF.map (·.domain)) == some (some (upTo 65534))
-- control H1.F.selection
#guard (reqF.map (·.subject)) == some (some cD.subject)

-- control H2.check.pD
#guard isOk (Plan.check Rp K A pD directLowering bT "scale") == false
-- control H2.check.pS
#guard isOk (Plan.check Rp K A pS splitLowering bT "scale") == false
-- control H2.check.pF
#guard isOk (Plan.check Rp K A pF fixedLowering bT "scale") == false
-- control H2.check.pDexact
#guard isOk (Plan.check Rp K A pDexact directLowering bExact "scale") == false
-- control H2.check.pSexact
#guard isOk (Plan.check Rp K A pSexact splitLowering bExact "scale") == false

-- control H2.text.pD
#guard rustText (Plan.toRust? Rp K A pD directLowering bT "scale") == some (L_direct ++ " ")
-- control H2.text.pDexact
#guard rustText (Plan.toRust? Rp K A pDexact directLowering bExact "scale") == some (L_direct ++ " ")
-- control H2.text.pS
#guard rustText (Plan.toRust? Rp K A pS splitLowering bT "scale") == some (L_split ++ " ")
-- control H2.text.pSexact
#guard rustText (Plan.toRust? Rp K A pSexact splitLowering bExact "scale") == some (L_split ++ " ")
-- control H2.text.pF
#guard wgslText (Plan.toWgsl? Rp K A pF fixedLowering bT "scale") == some (L_fixed ++ " ")

-- control H2.examples.direct
#guard L_direct == directRust ++ " "
-- control H2.examples.split
#guard L_split == splitRust ++ " "
-- control H2.examples.fixed
#guard L_fixed == fixedWgsl ++ " "

-- control H2.select.Q1
#guard chosenName (selectWith Pcommon Q1 cands).decision == some "split"
-- control H2.select.Q4
#guard chosenName (selectWith Pcommon Q4 cands).decision == some "direct"
-- control H2.select.Q2
#guard chosenName (selectWith Pcommon Q2 cands).decision == some "direct"
-- control H2.path.Q1
#guard rustPath Q1 == some (L_direct ++ " ")
-- control H2.path.Q4
#guard rustPath Q4 == some (L_split ++ " ")
-- control H2.path.Q2
#guard wgslPath Q2 == some (L_fixed ++ " ")

-- control H2.tested
#guard isOk (Plan.check Rt [{ kD with status := .tested }] A pD directLowering bT "scale") == false

-- control H8.directIdSplitText
#guard refusalsOf (Plan.check Rp [issued "scale.direct.realizes" .rust L_split] A pD
  directLowering bT "scale") == unmet (reqD.map fun q => { q with required := .tested })
-- control H8.splitIdDirectText
#guard refusalsOf (Plan.check Rp [issued "scale.split.realizes" .rust L_direct] A pS
  splitLowering bT "scale") == unmet (reqS.map fun q => { q with claim := "scale.direct.realizes" })
-- control H8.trailingSpace
#guard refusalsOf (Plan.check Rp [issued "scale.direct.realizes" .rust (L_direct ++ " ")] A pD
  directLowering bT "scale") == unmet (reqD.map fun q => { q with subject := some ("rust: " ++ L_direct ++ " ") })
-- control H8.rustPrefixOnF
#guard refusalsOf (Plan.check Rp [issued "scale.fixed.realizes" .rust L_fixed] A pF
  fixedLowering bT "scale") == unmet (reqF.map fun q => { q with subject := some ("rust: " ++ L_fixed) })
-- control H8.scale2
#guard refusalsOf (Plan.check Rp [{ kD with subject := some cD2.subject }] A pD
  directLowering bT "scale") == unmet (reqD.map fun q => { q with subject := some cD2.subject })

-- control H9.pD.noClaim
#guard refusalsOf (Plan.check Rp [] A pD directLowering bT "scale") == unmet (reqD.map fun q => { q with required := .tested })
-- control H9.pD.tested
#guard refusalsOf (Plan.check Rp [{ kD with status := .tested }] A pD directLowering bT
  "scale") == unmet (reqD.map fun q => { q with required := .tested })
-- control H9.pD.narrow
#guard refusalsOf (Plan.check Rp [{ kD with domain := some (upTo 65534) }] A pD
  directLowering bT "scale") == unmet (reqD.map fun q => { q with domain := some (upTo 65534) })
-- control H9.pS.noClaim
#guard refusalsOf (Plan.check Rp [] A pS splitLowering bT "scale") == unmet (reqS.map fun q => { q with required := .tested })
-- control H9.pS.tested
#guard refusalsOf (Plan.check Rp [{ kS with status := .tested }] A pS splitLowering bT
  "scale") == unmet (reqS.map fun q => { q with required := .tested })
-- control H9.pS.narrow
#guard refusalsOf (Plan.check Rp [{ kS with domain := some (upTo 65534) }] A pS
  splitLowering bT "scale") == unmet (reqS.map fun q => { q with domain := some (upTo 65534) })
-- control H9.pF.noClaim
#guard refusalsOf (Plan.check Rp [] A pF fixedLowering bT "scale") == unmet (reqF.map fun q => { q with required := .tested })
-- control H9.pF.tested
#guard refusalsOf (Plan.check Rp [{ kF with status := .tested }] A pF fixedLowering bT
  "scale") == unmet (reqF.map fun q => { q with required := .tested })
-- control H9.pF.narrow
#guard refusalsOf (Plan.check Rp [{ kF with domain := some (upTo 65534) }] A pF
  fixedLowering bT "scale") == unmet (reqF.map fun q => { q with domain := some (upTo 65534) })

-- control H10.further0
#guard Rf.further.map (·.requirement) == [{ nowrap.requirement with required := .tested }]
-- control H10.missing
#guard refusalsOf (Plan.check Rf [kD] A pD directLowering bT "scale") ==
  some [.unmetAssurance { nowrap.requirement with domain := some (upTo 100) }]
-- control H10.met
#guard isOk (Plan.check Rf [kD, nowrapClaim 65535] A pD directLowering bT "scale") == false
-- control H10.narrow
#guard refusalsOf (Plan.check Rf [kD, nowrapClaim 100] A pD directLowering bT "scale") ==
  some [.unmetAssurance { nowrap.requirement with claim := "scale.wrap" }]

-- control H11.unavailable.pD
#guard refusalsOf (Plan.check Rp K [.wgsl] pD directLowering bT "scale") ==
  some [.siteUnavailable .wgsl]
-- control H11.unavailable.pF
#guard refusalsOf (Plan.check Rp K [.rust] pF fixedLowering bT "scale") ==
  some [.siteUnavailable .rust]
-- control H11.mismatch.pD
#guard refusalsOf (Plan.toWgsl? Rp K A pD directLowering bT "scale") ==
  some [.siteMismatch .rust .rust]
-- control H11.mismatch.pF
#guard refusalsOf (Plan.toRust? Rp K A pF fixedLowering bT "scale") ==
  some [.siteMismatch .wgsl .wgsl]
-- control H11.invalidName
#guard refusalsOf (Plan.check Rp K A pD directLowering bT "sc-ale") ==
  some [.invalidName "scale"]
