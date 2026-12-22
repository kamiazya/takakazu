# Counter 2, design Y

Primary rule: every written occurrence in a section's declarations (theorem statements included). C2* follows the table marking (subject strings); the broad column adds user params/allowed, whose only relation is to hand-written evidence.

| example | values | U+U0 | C2* | C2* broad |
|---|---|---|---|---|
| E1 | 24 | 2 | 0 | 3 |
| E2 | 63 | 11 | 0 | 6 |
| E3 | 56 | 6 | 0 | 10 |
| E4 | 50 | 6 | 0 | 10 |
| E5 | 100 | 10 | 0 | 16 |
| E6 | 66 | 7 | 0 | 9 |
| E7 | 119 | 11 | 0 | 19 |
| E8 | 97 | 10 | 2 | 19 |
| E9 | 32 | 5 | 0 | 6 |
| E10 | 27 | 3 | 0 | 5 |
| E11 | 36 | 4 | 0 | 7 |
| E12 | 41 | 5 | 0 | 9 |
| total | 711 | 80 | 2 | 119 |

```csv
example,declaration,field,value,class,star,row_or_theorem
E1,e1RecY,RecY5.convName,"""word""",U,,Design Y table: label only
E1,e1RecY,RecY5.params,"[""x""]",C2,,Serves key
E1,e1RecY,RecY5.bounds,boundsFull,C3,,Bounds.inside
E1,e1RecY,RecY5.level,.proven,C2,,Admit at level
E1,e1RecY,RecY5.admit,admit_one rfl rfl (by decide +kernel),C3,,proof
E1,e1RecY,RecY5.need,needFull,C1,,reference
E1,e1RecY,RecY5.conv,wordConvention,C1,,reference
E1,e1RecY,RecY5.impl,implSplit,C1,,reference
E1,e1RecY,RecY5.evs,[kf1E],C1,,reference
E1,E1_outcome,RecY5.need,needFull,C1,,reference
E1,E1_outcome,RecY5.conv,wordConvention,C1,,reference
E1,E1_outcome,RecY5.impl,implSplit,C1,,reference
E1,E1_outcome,RecY5.evs,[kf1E],C1,,reference
E1,E1_outcome,RecY5.convName,"""word""",U,,Design Y table: label only
E1,E1_outcome,RecY5.params,"[""x""]",C2,,Serves key: params
E1,E1_outcome,RecY5.bounds,boundsFull,C3,,Bounds.inside
E1,E1_outcome,RecY5.level,.proven,C2,,Admit at level
E1,E1_outcome,RecY5.allowed,[],C2,,Serves key: env inclusion
E1,implSplit,mkY1.r,split,C1,,reference
E1,implSplit,mkY1.subject,splitSubject,C1,,reference
E1,E1_outcome,mkY1.r,split,C1,,reference
E1,E1_outcome,mkY1.subject,splitSubject,C1,,reference
E1,E1_outcome,mkY2.r,split,C1,,reference
E1,E1_outcome,mkY2_holds,split splitSubject,C1,,reference
E2,e2RecY,RecY5.convName,"""f32""",U,,Design Y table: label only
E2,e2RecY,RecY5.params,"[""x""]",C2,,Serves key
E2,e2RecY,RecY5.bounds,boundsBinade,C3,,Bounds.inside
E2,e2RecY,RecY5.level,.tested,C2,,Admit at level
E2,e2RecY,RecY5.allowed,[toolCompiled],C2,,Serves key
E2,e2RecY,RecY5.admit,admit_of (List.mem_singleton.2 rfl) rfl rfl (by decide +kernel),C3,,proof
E2,e2RecY,RecY5.need,needBinade,C1,,reference
E2,e2RecY,RecY5.conv,f32Convention,C1,,reference
E2,e2RecY,RecY5.impl,implMul,C1,,reference
E2,e2RecY,RecY5.evs,[e2E],C1,,reference
E2,E2_outcome,RecY5.need,needBinade,C1,,reference
E2,E2_outcome,RecY5.conv,f32Convention,C1,,reference
E2,E2_outcome,RecY5.impl,implMul,C1,,reference
E2,E2_outcome,RecY5.evs,[e2E],C1,,reference
E2,E2_outcome,RecY5.convName,"""f32""",U,,Design Y table: label only
E2,E2_outcome,RecY5.params,"[""x""]",C2,,Serves key: params
E2,E2_outcome,RecY5.bounds,boundsBinade,C3,,Bounds.inside
E2,E2_outcome,RecY5.level,.tested,C2,,Admit at level
E2,E2_outcome,RecY5.allowed,[],C2,,Serves key: env inclusion
E2,E2_outcome,RecY5.need,needBinade,C1,,reference
E2,E2_outcome,RecY5.conv,f32Convention,C1,,reference
E2,E2_outcome,RecY5.impl,implMul,C1,,reference
E2,E2_outcome,RecY5.evs,[e2E],C1,,reference
E2,E2_outcome,RecY5.convName,"""f32""",U,,Design Y table: label only
E2,E2_outcome,RecY5.params,"[""x""]",C2,,Serves key: params
E2,E2_outcome,RecY5.bounds,boundsBinade,C3,,Bounds.inside
E2,E2_outcome,RecY5.level,.tested,C2,,Admit at level
E2,E2_outcome,RecY5.allowed,[toolCompiled],C2,,Serves key: env inclusion
E2,mulSubject,"subject fn (site, name)",".rust ""mulThird""",C1,,computed subject
E2,hostSubject,"subject fn (site, name)",".rust ""hostMulThird""",C1,,computed subject
E2,implMul,RecY1.name,"""mulThird""",U,,unread
E2,implMul,RecY1.subject,mulSubject,C1,,reference
E2,implMul,RecY1.site,.rust,U,,unread (table)
E2,implMul,RecY1.run,mulThird,C1,,reference
E2,implHost,RecY1.name,"""hostMulThird""",U,,unread
E2,implHost,RecY1.subject,hostSubject,C1,,reference
E2,implHost,RecY1.site,.rust,U,,unread (table)
E2,implHost,RecY1.run,hostMulThird,C1,,reference
E2,f32Claim,Claim.id,id,C1,,parameter
E2,f32Claim,Claim.status,.tested,C2,,proven_kind
E2,f32Claim,Claim.evidence,"""""",U,,"evidence text, unread"
E2,f32Claim,Claim.scope,"""""",U,,unread
E2,f32Claim,Claim.premises,[],U0,,related to nothing (unsure)
E2,f32Claim,Claim.assumptions,c.env,C1,,computed
E2,f32Claim,Claim.subject,some c.handle.subject,C1,,computed
E2,f32Claim,Claim.domain,some (rangeOf ..),C1,,computed
E2,f32RunE,Evid.contract,c,C1,,builder body
E2,f32RunE,Evid.kind,.exhaustiveRun,C2,,builder body
E2,f32RunE,Evid.claim,f32Claim c id,C1,,builder body
E2,f32RunE,Evid.wf,hwf,C3,,builder body
E2,f32RunE,Evid.proof fields,"rfl x3, by cases x3",C3,,builder body
E2,f32Contract,EContract.handle,h,C1,,parameter
E2,f32Contract,EContract.conv,f32Convention,C1,,reference
E2,f32Contract,EContract.convName,"""f32""",U,,label only
E2,f32Contract,EContract.errorDef,.model,C1,,reference
E2,f32Contract,EContract.accuracy,.within 1,C2,,Serves key
E2,f32Contract,EContract.params,"[""x""]",C2,,Serves key
E2,f32Contract,EContract.range,"[⟨0x3F800000, 0x3FFFFFFF⟩]",C2,,Serves key
E2,f32Contract,EContract.env,env,C1,,parameter
E2,e2E,f32Contract.h,"⟨mulSubject, mulThird⟩",C1,,reference
E2,e2E,f32Contract.env,[toolCompiled],C2,,env_eq; allowed
E2,e2E,f32RunE.id,e2Claim,C1,,reference
E2,e2E,f32RunE.hwf,f32Contract_wf _ _,C3,,proof
E3,e3T1,RecY5.convName,"""word""",U,,Design Y table: label only
E3,e3T1,RecY5.params,"[""x""]",C2,,Serves key
E3,e3T1,RecY5.bounds,boundsApprox,C3,,Bounds.inside
E3,e3T1,RecY5.level,.proven,C2,,Admit at level
E3,e3T1,RecY5.admit,R5_C.1,C3,,proof
E3,e3T1,RecY5.need,needApprox,C1,,reference
E3,e3T1,RecY5.conv,wordConvention,C1,,reference
E3,e3T1,RecY5.impl,implFixed,C1,,reference
E3,e3T1,RecY5.evs,r5Evs,C1,,reference
E3,e3T2,RecY5.convName,"""word""",U,,Design Y table: label only
E3,e3T2,RecY5.params,"[""x""]",C2,,Serves key
E3,e3T2,RecY5.bounds,boundsT2,C3,,Bounds.inside
E3,e3T2,RecY5.level,.tested,C2,,Admit at level
E3,e3T2,RecY5.admit,R5_C.2.1,C3,,proof
E3,e3T2,RecY5.need,needT2,C1,,reference
E3,e3T2,RecY5.conv,wordConvention,C1,,reference
E3,e3T2,RecY5.impl,implFixed,C1,,reference
E3,e3T2,RecY5.evs,r5Evs,C1,,reference
E3,E3_outcome,RecY5.need,needApprox,C1,,reference
E3,E3_outcome,RecY5.conv,wordConvention,C1,,reference
E3,E3_outcome,RecY5.impl,implFixed,C1,,reference
E3,E3_outcome,RecY5.evs,r5Evs,C1,,reference
E3,E3_outcome,RecY5.convName,"""word""",U,,Design Y table: label only
E3,E3_outcome,RecY5.params,"[""x""]",C2,,Serves key: params
E3,E3_outcome,RecY5.bounds,boundsApprox,C3,,Bounds.inside
E3,E3_outcome,RecY5.level,.proven,C2,,Admit at level
E3,E3_outcome,RecY5.allowed,[],C2,,Serves key: env inclusion
E3,E3_outcome,RecY5.need,needT2,C1,,reference
E3,E3_outcome,RecY5.conv,wordConvention,C1,,reference
E3,E3_outcome,RecY5.impl,implFixed,C1,,reference
E3,E3_outcome,RecY5.evs,r5Evs,C1,,reference
E3,E3_outcome,RecY5.convName,"""word""",U,,Design Y table: label only
E3,E3_outcome,RecY5.params,"[""x""]",C2,,Serves key: params
E3,E3_outcome,RecY5.bounds,boundsT2,C3,,Bounds.inside
E3,E3_outcome,RecY5.level,.tested,C2,,Admit at level
E3,E3_outcome,RecY5.allowed,[],C2,,Serves key: env inclusion
E3,E3_outcome,RecY5.need,needT2,C1,,reference
E3,E3_outcome,RecY5.conv,wordConvention,C1,,reference
E3,E3_outcome,RecY5.impl,implFixed,C1,,reference
E3,E3_outcome,RecY5.evs,r5Evs,C1,,reference
E3,E3_outcome,RecY5.convName,"""word""",U,,Design Y table: label only
E3,E3_outcome,RecY5.params,"[""x""]",C2,,Serves key: params
E3,E3_outcome,RecY5.bounds,boundsT2,C3,,Bounds.inside
E3,E3_outcome,RecY5.level,.proven,C2,,Admit at level
E3,E3_outcome,RecY5.allowed,[],C2,,Serves key: env inclusion
E3,E3_outcome,RecY5.need,needT3,C1,,reference
E3,E3_outcome,RecY5.conv,wordConvention,C1,,reference
E3,E3_outcome,RecY5.impl,implFixed,C1,,reference
E3,E3_outcome,RecY5.evs,r5Evs,C1,,reference
E3,E3_outcome,RecY5.convName,"""word""",U,,Design Y table: label only
E3,E3_outcome,RecY5.params,"[""x""]",C2,,Serves key: params
E3,E3_outcome,RecY5.bounds,boundsT3,C3,,Bounds.inside
E3,E3_outcome,RecY5.level,.tested,C2,,Admit at level
E3,E3_outcome,RecY5.allowed,[],C2,,Serves key: env inclusion
E3,implFixed,mkY1.r,fixed,C1,,reference
E3,implFixed,mkY1.subject,fixedSubject,C1,,reference
E4,e4RecY,RecY5.convName,"""f32""",U,,Design Y table: label only
E4,e4RecY,RecY5.params,"[""x""]",C2,,Serves key
E4,e4RecY,RecY5.bounds,boundsBinade,C3,,Bounds.inside
E4,e4RecY,RecY5.level,.tested,C2,,Admit at level
E4,e4RecY,RecY5.allowed,[envFloat32],C2,,Serves key
E4,e4RecY,RecY5.admit,admit_of (List.mem_singleton.2 rfl) rfl rfl (by decide +kernel),C3,,proof
E4,e4RecY,RecY5.need,needBinade,C1,,reference
E4,e4RecY,RecY5.conv,f32Convention,C1,,reference
E4,e4RecY,RecY5.impl,implHost,C1,,reference
E4,e4RecY,RecY5.evs,[e4E],C1,,reference
E4,E4_outcome,RecY5.need,needBinade,C1,,reference
E4,E4_outcome,RecY5.conv,f32Convention,C1,,reference
E4,E4_outcome,RecY5.impl,implHost,C1,,reference
E4,E4_outcome,RecY5.evs,[e4E],C1,,reference
E4,E4_outcome,RecY5.convName,"""f32""",U,,Design Y table: label only
E4,E4_outcome,RecY5.params,"[""x""]",C2,,Serves key: params
E4,E4_outcome,RecY5.bounds,boundsBinade,C3,,Bounds.inside
E4,E4_outcome,RecY5.level,.tested,C2,,Admit at level
E4,E4_outcome,RecY5.allowed,[],C2,,Serves key: env inclusion
E4,E4_outcome,RecY5.need,needBinade,C1,,reference
E4,E4_outcome,RecY5.conv,f32Convention,C1,,reference
E4,E4_outcome,RecY5.impl,implHost,C1,,reference
E4,E4_outcome,RecY5.evs,[e4E],C1,,reference
E4,E4_outcome,RecY5.convName,"""f32""",U,,Design Y table: label only
E4,E4_outcome,RecY5.params,"[""x""]",C2,,Serves key: params
E4,E4_outcome,RecY5.bounds,boundsBinade,C3,,Bounds.inside
E4,E4_outcome,RecY5.level,.tested,C2,,Admit at level
E4,E4_outcome,RecY5.allowed,[envFloat32],C2,,Serves key: env inclusion
E4,E4_outcome,RecY5.need,needBinade,C1,,reference
E4,E4_outcome,RecY5.conv,f32Convention,C1,,reference
E4,E4_outcome,RecY5.impl,implMul,C1,,reference
E4,E4_outcome,RecY5.evs,[e4E],C1,,reference
E4,E4_outcome,RecY5.convName,"""f32""",U,,Design Y table: label only
E4,E4_outcome,RecY5.params,"[""x""]",C2,,Serves key: params
E4,E4_outcome,RecY5.bounds,boundsBinade,C3,,Bounds.inside
E4,E4_outcome,RecY5.level,.tested,C2,,Admit at level
E4,E4_outcome,RecY5.allowed,[envFloat32],C2,,Serves key: env inclusion
E4,E4_outcome,RecY5.need,needBinade,C1,,reference
E4,E4_outcome,RecY5.conv,f32Convention,C1,,reference
E4,E4_outcome,RecY5.impl,implHost,C1,,reference
E4,E4_outcome,RecY5.evs,[e2E],C1,,reference
E4,E4_outcome,RecY5.convName,"""f32""",U,,Design Y table: label only
E4,E4_outcome,RecY5.params,"[""x""]",C2,,Serves key: params
E4,E4_outcome,RecY5.bounds,boundsBinade,C3,,Bounds.inside
E4,E4_outcome,RecY5.level,.tested,C2,,Admit at level
E4,E4_outcome,RecY5.allowed,[toolCompiled],C2,,Serves key: env inclusion
E4,e4E,f32Contract.h,"⟨hostSubject, hostMulThird⟩",C1,,reference
E4,e4E,f32Contract.env,[envFloat32],C2,,env_eq; allowed
E4,e4E,f32RunE.id,"""third.hostMulThird.within1""",U0,,claim id
E4,e4E,f32RunE.hwf,f32Contract_wf _ _,C3,,proof
E5,e5D,proofE.contract,(cthDirect.exact0613566756),C1,,builder call (args listed separately)
E5,e5D,proofE.id,idD,C1,,reference
E5,e5D,proofE.wf,wfW,C3,,proof
E5,e5D,proofE.hs,(direct_holds(Int.le_refl_)),C3,,proof
E5,e5D,ct.handle,hDirect,C1,,reference
E5,e5D,ct.accuracy,.exact,C2,,Serves key
E5,e5D,ct.lo,0,C2,,Serves key: range
E5,e5D,ct.hi,613566756,C2,,Serves key: range
E5,e5Split,RecY5.convName,"""word""",U,,Design Y table: label only
E5,e5Split,RecY5.params,"[""x""]",C2,,Serves key
E5,e5Split,RecY5.bounds,boundsFull,C3,,Bounds.inside
E5,e5Split,RecY5.level,.proven,C2,,Admit at level
E5,e5Split,RecY5.admit,admit_of (e := kf1E) (List.Mem.head _) rfl rfl (by decide +kernel),C3,,proof
E5,e5Split,RecY5.need,needFull,C1,,reference
E5,e5Split,RecY5.conv,wordConvention,C1,,reference
E5,e5Split,RecY5.impl,implSplit,C1,,reference
E5,e5Split,RecY5.evs,evs5,C1,,reference
E5,e5Direct,RecY5.convName,"""word""",U,,Design Y table: label only
E5,e5Direct,RecY5.params,"[""x""]",C2,,Serves key
E5,e5Direct,RecY5.bounds,boundsSmall,C3,,Bounds.inside
E5,e5Direct,RecY5.level,.proven,C2,,Admit at level
E5,e5Direct,RecY5.admit,admit_of (e := e5D) (List.Mem.tail _ (List.Mem.head _)) rfl rfl (by decide +kernel),C3,,proof
E5,e5Direct,RecY5.need,needSmall,C1,,reference
E5,e5Direct,RecY5.conv,wordConvention,C1,,reference
E5,e5Direct,RecY5.impl,implDirect,C1,,reference
E5,e5Direct,RecY5.evs,evs5,C1,,reference
E5,e5Fixed,RecY5.convName,"""word""",U,,Design Y table: label only
E5,e5Fixed,RecY5.params,"[""x""]",C2,,Serves key
E5,e5Fixed,RecY5.bounds,boundsApprox,C3,,Bounds.inside
E5,e5Fixed,RecY5.level,.proven,C2,,Admit at level
E5,e5Fixed,RecY5.admit,admit_of (e := r4E) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) rfl rfl (by decide +kernel),C3,,proof
E5,e5Fixed,RecY5.need,needApprox,C1,,reference
E5,e5Fixed,RecY5.conv,wordConvention,C1,,reference
E5,e5Fixed,RecY5.impl,implFixed,C1,,reference
E5,e5Fixed,RecY5.evs,evs5,C1,,reference
E5,e5FixedRun,RecY5.convName,"""word""",U,,Design Y table: label only
E5,e5FixedRun,RecY5.params,"[""x""]",C2,,Serves key
E5,e5FixedRun,RecY5.bounds,boundsApprox,C3,,Bounds.inside
E5,e5FixedRun,RecY5.level,.tested,C2,,Admit at level
E5,e5FixedRun,RecY5.admit,admit_one rfl rfl (by decide +kernel),C3,,proof
E5,e5FixedRun,RecY5.need,needApprox,C1,,reference
E5,e5FixedRun,RecY5.conv,wordConvention,C1,,reference
E5,e5FixedRun,RecY5.impl,implFixed,C1,,reference
E5,e5FixedRun,RecY5.evs,[k1e],C1,,reference
E5,E5_outcome,RecY5.need,needFull,C1,,reference
E5,E5_outcome,RecY5.conv,wordConvention,C1,,reference
E5,E5_outcome,RecY5.impl,implSplit,C1,,reference
E5,E5_outcome,RecY5.evs,evs5,C1,,reference
E5,E5_outcome,RecY5.convName,"""word""",U,,Design Y table: label only
E5,E5_outcome,RecY5.params,"[""x""]",C2,,Serves key: params
E5,E5_outcome,RecY5.bounds,boundsFull,C3,,Bounds.inside
E5,E5_outcome,RecY5.level,.proven,C2,,Admit at level
E5,E5_outcome,RecY5.allowed,[],C2,,Serves key: env inclusion
E5,E5_outcome,RecY5.need,needSmall,C1,,reference
E5,E5_outcome,RecY5.conv,wordConvention,C1,,reference
E5,E5_outcome,RecY5.impl,implDirect,C1,,reference
E5,E5_outcome,RecY5.evs,evs5,C1,,reference
E5,E5_outcome,RecY5.convName,"""word""",U,,Design Y table: label only
E5,E5_outcome,RecY5.params,"[""x""]",C2,,Serves key: params
E5,E5_outcome,RecY5.bounds,boundsSmall,C3,,Bounds.inside
E5,E5_outcome,RecY5.level,.proven,C2,,Admit at level
E5,E5_outcome,RecY5.allowed,[],C2,,Serves key: env inclusion
E5,E5_outcome,RecY5.need,needFull,C1,,reference
E5,E5_outcome,RecY5.conv,wordConvention,C1,,reference
E5,E5_outcome,RecY5.impl,implDirect,C1,,reference
E5,E5_outcome,RecY5.evs,evs5,C1,,reference
E5,E5_outcome,RecY5.convName,"""word""",U,,Design Y table: label only
E5,E5_outcome,RecY5.params,"[""x""]",C2,,Serves key: params
E5,E5_outcome,RecY5.bounds,boundsFull,C3,,Bounds.inside
E5,E5_outcome,RecY5.level,.proven,C2,,Admit at level
E5,E5_outcome,RecY5.allowed,[],C2,,Serves key: env inclusion
E5,E5_outcome,RecY5.need,needApprox,C1,,reference
E5,E5_outcome,RecY5.conv,wordConvention,C1,,reference
E5,E5_outcome,RecY5.impl,implFixed,C1,,reference
E5,E5_outcome,RecY5.evs,evs5,C1,,reference
E5,E5_outcome,RecY5.convName,"""word""",U,,Design Y table: label only
E5,E5_outcome,RecY5.params,"[""x""]",C2,,Serves key: params
E5,E5_outcome,RecY5.bounds,boundsApprox,C3,,Bounds.inside
E5,E5_outcome,RecY5.level,.proven,C2,,Admit at level
E5,E5_outcome,RecY5.allowed,[],C2,,Serves key: env inclusion
E5,E5_outcome,RecY5.need,needApprox,C1,,reference
E5,E5_outcome,RecY5.conv,wordConvention,C1,,reference
E5,E5_outcome,RecY5.impl,implFixed,C1,,reference
E5,E5_outcome,RecY5.evs,[k1e],C1,,reference
E5,E5_outcome,RecY5.convName,"""word""",U,,Design Y table: label only
E5,E5_outcome,RecY5.params,"[""x""]",C2,,Serves key: params
E5,E5_outcome,RecY5.bounds,boundsApprox,C3,,Bounds.inside
E5,E5_outcome,RecY5.level,.proven,C2,,Admit at level
E5,E5_outcome,RecY5.allowed,[],C2,,Serves key: env inclusion
E5,E5_outcome,RecY5.need,needApprox,C1,,reference
E5,E5_outcome,RecY5.conv,wordConvention,C1,,reference
E5,E5_outcome,RecY5.impl,implFixed,C1,,reference
E5,E5_outcome,RecY5.evs,[k1e],C1,,reference
E5,E5_outcome,RecY5.convName,"""word""",U,,Design Y table: label only
E5,E5_outcome,RecY5.params,"[""x""]",C2,,Serves key: params
E5,E5_outcome,RecY5.bounds,boundsApprox,C3,,Bounds.inside
E5,E5_outcome,RecY5.level,.tested,C2,,Admit at level
E5,E5_outcome,RecY5.allowed,[],C2,,Serves key: env inclusion
E5,implDirect,mkY1.r,direct,C1,,reference
E5,implDirect,mkY1.subject,directSubject,C1,,reference
E6,e6Est,estimateE.contract,(cthFixed(.within1)065535),C1,,builder call (args listed separately)
E6,e6Est,estimateE.id,idF,C1,,reference
E6,e6Est,estimateE.wf,wfW,C3,,proof
E6,e6Est,ct.handle,hFixed,C1,,reference
E6,e6Est,ct.accuracy,(.within1),C2,,Serves key
E6,e6Est,ct.lo,0,C2,,Serves key: range
E6,e6Est,ct.hi,65535,C2,,Serves key: range
E6,E6_outcome,RecY5.need,needW1,C1,,reference
E6,E6_outcome,RecY5.conv,wordConvention,C1,,reference
E6,E6_outcome,RecY5.impl,implFixed,C1,,reference
E6,E6_outcome,RecY5.evs,evs6,C1,,reference
E6,E6_outcome,RecY5.convName,"""word""",U,,Design Y table: label only
E6,E6_outcome,RecY5.params,"[""x""]",C2,,Serves key: params
E6,E6_outcome,RecY5.bounds,boundsW1,C3,,Bounds.inside
E6,E6_outcome,RecY5.level,.tested,C2,,Admit at level
E6,E6_outcome,RecY5.allowed,[],C2,,Serves key: env inclusion
E6,E6_outcome,RecY5.need,needW1,C1,,reference
E6,E6_outcome,RecY5.conv,wordConvention,C1,,reference
E6,E6_outcome,RecY5.impl,implFixed,C1,,reference
E6,E6_outcome,RecY5.evs,[e6Est],C1,,reference
E6,E6_outcome,RecY5.convName,"""word""",U,,Design Y table: label only
E6,E6_outcome,RecY5.params,"[""x""]",C2,,Serves key: params
E6,E6_outcome,RecY5.bounds,boundsW1,C3,,Bounds.inside
E6,E6_outcome,RecY5.level,.tested,C2,,Admit at level
E6,E6_outcome,RecY5.allowed,[],C2,,Serves key: env inclusion
E6,e6RunD,runE.contract,(cthFixed(.within1)065535),C1,,builder call (args listed separately)
E6,e6RunD,runE.id,"""scale.fixed.run""",U0,,claim id copied into ask
E6,e6RunD,runE.wf,wfW,C3,,proof
E6,e6RunD,ct.handle,hFixed,C1,,reference
E6,e6RunD,ct.accuracy,(.within1),C2,,Serves key
E6,e6RunD,ct.lo,0,C2,,Serves key: range
E6,e6RunD,ct.hi,65535,C2,,Serves key: range
E6,e6EstD,estimateE.contract,(cthFixed(.within1)065535),C1,,builder call (args listed separately)
E6,e6EstD,estimateE.id,"""scale.fixed.estimate""",U0,,claim id copied into ask
E6,e6EstD,estimateE.wf,wfW,C3,,proof
E6,e6EstD,ct.handle,hFixed,C1,,reference
E6,e6EstD,ct.accuracy,(.within1),C2,,Serves key
E6,e6EstD,ct.lo,0,C2,,Serves key: range
E6,e6EstD,ct.hi,65535,C2,,Serves key: range
E6,e6RecY,RecY5.convName,"""word""",U,,Design Y table: label only
E6,e6RecY,RecY5.params,"[""x""]",C2,,Serves key
E6,e6RecY,RecY5.bounds,boundsW1,C3,,Bounds.inside
E6,e6RecY,RecY5.level,.tested,C2,,Admit at level
E6,e6RecY,RecY5.admit,admit_of (e := e6RunD) (List.Mem.tail _ (List.Mem.head _)) rfl rfl (by decide +kernel),C3,,proof
E6,e6RecY,RecY5.need,needW1,C1,,reference
E6,e6RecY,RecY5.conv,wordConvention,C1,,reference
E6,e6RecY,RecY5.impl,implFixed,C1,,reference
E6,e6RecY,RecY5.evs,evs6D,C1,,reference
E6,E6_distinct,RecY5.need,needW1,C1,,reference
E6,E6_distinct,RecY5.conv,wordConvention,C1,,reference
E6,E6_distinct,RecY5.impl,implFixed,C1,,reference
E6,E6_distinct,RecY5.evs,evs6D,C1,,reference
E6,E6_distinct,RecY5.convName,"""word""",U,,Design Y table: label only
E6,E6_distinct,RecY5.params,"[""x""]",C2,,Serves key: params
E6,E6_distinct,RecY5.bounds,boundsW1,C3,,Bounds.inside
E6,E6_distinct,RecY5.level,.tested,C2,,Admit at level
E6,E6_distinct,RecY5.allowed,[],C2,,Serves key: env inclusion
E6,E6_distinct,RecY5.need,needW1,C1,,reference
E6,E6_distinct,RecY5.conv,wordConvention,C1,,reference
E6,E6_distinct,RecY5.impl,implFixed,C1,,reference
E6,E6_distinct,RecY5.evs,[e6EstD],C1,,reference
E6,E6_distinct,RecY5.convName,"""word""",U,,Design Y table: label only
E6,E6_distinct,RecY5.params,"[""x""]",C2,,Serves key: params
E6,E6_distinct,RecY5.bounds,boundsW1,C3,,Bounds.inside
E6,E6_distinct,RecY5.level,.tested,C2,,Admit at level
E6,E6_distinct,RecY5.allowed,[],C2,,Serves key: env inclusion
E7,e7a,runE.contract,"(cthFixed(.within2)6553693623[""env:a""])",C1,,builder call (args listed separately)
E7,e7a,runE.id,idF,C1,,reference
E7,e7a,runE.wf,wfW,C3,,proof
E7,e7a,ct.handle,hFixed,C1,,reference
E7,e7a,ct.accuracy,(.within2),C2,,Serves key
E7,e7a,ct.lo,65536,C2,,Serves key: range
E7,e7a,ct.hi,93623,C2,,Serves key: range
E7,e7a,ct.env,"[""env:a""]",C2,,env_eq; allowed
E7,e7b,runE.contract,"(cthFixed(.within2)6553693623[""env:b""])",C1,,builder call (args listed separately)
E7,e7b,runE.id,idF,C1,,reference
E7,e7b,runE.wf,wfW,C3,,proof
E7,e7b,runE.k,.sampledRun,C2,,proven_kind/estimate_unknown
E7,e7b,ct.handle,hFixed,C1,,reference
E7,e7b,ct.accuracy,(.within2),C2,,Serves key
E7,e7b,ct.lo,65536,C2,,Serves key: range
E7,e7b,ct.hi,93623,C2,,Serves key: range
E7,e7b,ct.env,"[""env:b""]",C2,,env_eq; allowed
E7,e7T1,RecY5.convName,"""word""",U,,Design Y table: label only
E7,e7T1,RecY5.params,"[""x""]",C2,,Serves key
E7,e7T1,RecY5.bounds,boundsApprox,C3,,Bounds.inside
E7,e7T1,RecY5.level,.proven,C2,,Admit at level
E7,e7T1,RecY5.admit,admit_of (e := r4E) (List.Mem.head _) rfl rfl (by decide +kernel),C3,,proof
E7,e7T1,RecY5.need,needApprox,C1,,reference
E7,e7T1,RecY5.conv,wordConvention,C1,,reference
E7,e7T1,RecY5.impl,implFixed,C1,,reference
E7,e7T1,RecY5.evs,evs7,C1,,reference
E7,e7Both,RecY5.convName,"""word""",U,,Design Y table: label only
E7,e7Both,RecY5.params,"[""x""]",C2,,Serves key
E7,e7Both,RecY5.bounds,boundsT2,C3,,Bounds.inside
E7,e7Both,RecY5.level,.tested,C2,,Admit at level
E7,e7Both,RecY5.allowed,"[""env:a"", ""env:b""]",C2,,Serves key
E7,e7Both,RecY5.admit,admit_of (e := e7a) (List.Mem.tail _ (List.Mem.head _)) rfl rfl (by decide +kernel),C3,,proof
E7,e7Both,RecY5.need,needT2,C1,,reference
E7,e7Both,RecY5.conv,wordConvention,C1,,reference
E7,e7Both,RecY5.impl,implFixed,C1,,reference
E7,e7Both,RecY5.evs,evs7,C1,,reference
E7,E7_outcome,RecY5.need,needApprox,C1,,reference
E7,E7_outcome,RecY5.conv,wordConvention,C1,,reference
E7,E7_outcome,RecY5.impl,implFixed,C1,,reference
E7,E7_outcome,RecY5.evs,evs7,C1,,reference
E7,E7_outcome,RecY5.convName,"""word""",U,,Design Y table: label only
E7,E7_outcome,RecY5.params,"[""x""]",C2,,Serves key: params
E7,E7_outcome,RecY5.bounds,boundsApprox,C3,,Bounds.inside
E7,E7_outcome,RecY5.level,.proven,C2,,Admit at level
E7,E7_outcome,RecY5.allowed,[],C2,,Serves key: env inclusion
E7,E7_outcome,RecY5.need,needT2,C1,,reference
E7,E7_outcome,RecY5.conv,wordConvention,C1,,reference
E7,E7_outcome,RecY5.impl,implFixed,C1,,reference
E7,E7_outcome,RecY5.evs,evs7,C1,,reference
E7,E7_outcome,RecY5.convName,"""word""",U,,Design Y table: label only
E7,E7_outcome,RecY5.params,"[""x""]",C2,,Serves key: params
E7,E7_outcome,RecY5.bounds,boundsT2,C3,,Bounds.inside
E7,E7_outcome,RecY5.level,.tested,C2,,Admit at level
E7,E7_outcome,RecY5.allowed,[],C2,,Serves key: env inclusion
E7,E7_outcome,RecY5.need,needT2,C1,,reference
E7,E7_outcome,RecY5.conv,wordConvention,C1,,reference
E7,E7_outcome,RecY5.impl,implFixed,C1,,reference
E7,E7_outcome,RecY5.evs,evs7,C1,,reference
E7,E7_outcome,RecY5.convName,"""word""",U,,Design Y table: label only
E7,E7_outcome,RecY5.params,"[""x""]",C2,,Serves key: params
E7,E7_outcome,RecY5.bounds,boundsT2,C3,,Bounds.inside
E7,E7_outcome,RecY5.level,.tested,C2,,Admit at level
E7,E7_outcome,RecY5.allowed,"[""env:a""]",C2,,Serves key: env inclusion
E7,E7_outcome,RecY5.need,needT2,C1,,reference
E7,E7_outcome,RecY5.conv,wordConvention,C1,,reference
E7,E7_outcome,RecY5.impl,implFixed,C1,,reference
E7,E7_outcome,RecY5.evs,evs7,C1,,reference
E7,E7_outcome,RecY5.convName,"""word""",U,,Design Y table: label only
E7,E7_outcome,RecY5.params,"[""x""]",C2,,Serves key: params
E7,E7_outcome,RecY5.bounds,boundsT2,C3,,Bounds.inside
E7,E7_outcome,RecY5.level,.tested,C2,,Admit at level
E7,E7_outcome,RecY5.allowed,"[""env:a"", ""env:b""]",C2,,Serves key: env inclusion
E7,e7bD,runE.contract,"(cthFixed(.within2)6553693623[""env:b""])",C1,,builder call (args listed separately)
E7,e7bD,runE.id,"""scale.fixed.sampled""",U0,,claim id copied into ask
E7,e7bD,runE.wf,wfW,C3,,proof
E7,e7bD,runE.k,.sampledRun,C2,,proven_kind/estimate_unknown
E7,e7bD,ct.handle,hFixed,C1,,reference
E7,e7bD,ct.accuracy,(.within2),C2,,Serves key
E7,e7bD,ct.lo,65536,C2,,Serves key: range
E7,e7bD,ct.hi,93623,C2,,Serves key: range
E7,e7bD,ct.env,"[""env:b""]",C2,,env_eq; allowed
E7,e7RecY,RecY5.convName,"""word""",U,,Design Y table: label only
E7,e7RecY,RecY5.params,"[""x""]",C2,,Serves key
E7,e7RecY,RecY5.bounds,boundsT2,C3,,Bounds.inside
E7,e7RecY,RecY5.level,.tested,C2,,Admit at level
E7,e7RecY,RecY5.allowed,"[""env:a""]",C2,,Serves key
E7,e7RecY,RecY5.admit,admit_of (e := e7a) (List.Mem.tail _ (List.Mem.head _)) rfl rfl (by decide +kernel),C3,,proof
E7,e7RecY,RecY5.need,needT2,C1,,reference
E7,e7RecY,RecY5.conv,wordConvention,C1,,reference
E7,e7RecY,RecY5.impl,implFixed,C1,,reference
E7,e7RecY,RecY5.evs,evs7D,C1,,reference
E7,E7_distinct,RecY5.need,needApprox,C1,,reference
E7,E7_distinct,RecY5.conv,wordConvention,C1,,reference
E7,E7_distinct,RecY5.impl,implFixed,C1,,reference
E7,E7_distinct,RecY5.evs,evs7D,C1,,reference
E7,E7_distinct,RecY5.convName,"""word""",U,,Design Y table: label only
E7,E7_distinct,RecY5.params,"[""x""]",C2,,Serves key: params
E7,E7_distinct,RecY5.bounds,boundsApprox,C3,,Bounds.inside
E7,E7_distinct,RecY5.level,.proven,C2,,Admit at level
E7,E7_distinct,RecY5.allowed,[],C2,,Serves key: env inclusion
E7,E7_distinct,RecY5.need,needT2,C1,,reference
E7,E7_distinct,RecY5.conv,wordConvention,C1,,reference
E7,E7_distinct,RecY5.impl,implFixed,C1,,reference
E7,E7_distinct,RecY5.evs,evs7D,C1,,reference
E7,E7_distinct,RecY5.convName,"""word""",U,,Design Y table: label only
E7,E7_distinct,RecY5.params,"[""x""]",C2,,Serves key: params
E7,E7_distinct,RecY5.bounds,boundsT2,C3,,Bounds.inside
E7,E7_distinct,RecY5.level,.tested,C2,,Admit at level
E7,E7_distinct,RecY5.allowed,[],C2,,Serves key: env inclusion
E7,E7_distinct,RecY5.need,needT2,C1,,reference
E7,E7_distinct,RecY5.conv,wordConvention,C1,,reference
E7,E7_distinct,RecY5.impl,implFixed,C1,,reference
E7,E7_distinct,RecY5.evs,evs7D,C1,,reference
E7,E7_distinct,RecY5.convName,"""word""",U,,Design Y table: label only
E7,E7_distinct,RecY5.params,"[""x""]",C2,,Serves key: params
E7,E7_distinct,RecY5.bounds,boundsT2,C3,,Bounds.inside
E7,E7_distinct,RecY5.level,.tested,C2,,Admit at level
E7,E7_distinct,RecY5.allowed,"[""env:a""]",C2,,Serves key: env inclusion
E7,E7_distinct,RecY5.admit,admit_of ..,C3,,proof
E8,e8E,proofE.contract,(cth8(.within2)065535),C1,,builder call (args listed separately)
E8,e8E,proofE.id,"""e8.fixed""",U0,,claim id copied into ask
E8,e8E,proofE.wf,wfW,C3,,proof
E8,e8E,proofE.hs,(fixed_holds(bydecide)),C3,,proof
E8,e8E,ct.handle,h8,C1,,reference
E8,e8E,ct.accuracy,(.within2),C2,,Serves key
E8,e8E,ct.lo,0,C2,,Serves key: range
E8,e8E,ct.hi,65535,C2,,Serves key: range
E8,e8RecY,RecY5.convName,"""word""",U,,Design Y table: label only
E8,e8RecY,RecY5.params,"[""x""]",C2,,Serves key
E8,e8RecY,RecY5.bounds,boundsApprox,C3,,Bounds.inside
E8,e8RecY,RecY5.level,.proven,C2,,Admit at level
E8,e8RecY,RecY5.admit,admit_of (e := e8E) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl (by decide +kernel),C3,,proof
E8,e8RecY,RecY5.need,needApprox,C1,,reference
E8,e8RecY,RecY5.conv,wordConvention,C1,,reference
E8,e8RecY,RecY5.impl,implFixed8,C1,,reference
E8,e8RecY,RecY5.evs,evs8,C1,,reference
E8,E8_outcome,RecY5.need,needFull,C1,,reference
E8,E8_outcome,RecY5.conv,wordConvention,C1,,reference
E8,E8_outcome,RecY5.impl,implSplit,C1,,reference
E8,E8_outcome,RecY5.evs,evs8,C1,,reference
E8,E8_outcome,RecY5.convName,"""word""",U,,Design Y table: label only
E8,E8_outcome,RecY5.params,"[""x""]",C2,,Serves key: params
E8,E8_outcome,RecY5.bounds,boundsFull,C3,,Bounds.inside
E8,E8_outcome,RecY5.level,.proven,C2,,Admit at level
E8,E8_outcome,RecY5.allowed,[],C2,,Serves key: env inclusion
E8,E8_outcome,RecY5.need,needSmall,C1,,reference
E8,E8_outcome,RecY5.conv,wordConvention,C1,,reference
E8,E8_outcome,RecY5.impl,implDirect,C1,,reference
E8,E8_outcome,RecY5.evs,evs8,C1,,reference
E8,E8_outcome,RecY5.convName,"""word""",U,,Design Y table: label only
E8,E8_outcome,RecY5.params,"[""x""]",C2,,Serves key: params
E8,E8_outcome,RecY5.bounds,boundsSmall,C3,,Bounds.inside
E8,E8_outcome,RecY5.level,.proven,C2,,Admit at level
E8,E8_outcome,RecY5.allowed,[],C2,,Serves key: env inclusion
E8,E8_outcome,RecY5.need,needFull,C1,,reference
E8,E8_outcome,RecY5.conv,wordConvention,C1,,reference
E8,E8_outcome,RecY5.impl,implDirect,C1,,reference
E8,E8_outcome,RecY5.evs,evs8,C1,,reference
E8,E8_outcome,RecY5.convName,"""word""",U,,Design Y table: label only
E8,E8_outcome,RecY5.params,"[""x""]",C2,,Serves key: params
E8,E8_outcome,RecY5.bounds,boundsFull,C3,,Bounds.inside
E8,E8_outcome,RecY5.level,.proven,C2,,Admit at level
E8,E8_outcome,RecY5.allowed,[],C2,,Serves key: env inclusion
E8,E8_outcome,RecY5.need,needApprox,C1,,reference
E8,E8_outcome,RecY5.conv,wordConvention,C1,,reference
E8,E8_outcome,RecY5.impl,implFixed,C1,,reference
E8,E8_outcome,RecY5.evs,evs8,C1,,reference
E8,E8_outcome,RecY5.convName,"""word""",U,,Design Y table: label only
E8,E8_outcome,RecY5.params,"[""x""]",C2,,Serves key: params
E8,E8_outcome,RecY5.bounds,boundsApprox,C3,,Bounds.inside
E8,E8_outcome,RecY5.level,.proven,C2,,Admit at level
E8,E8_outcome,RecY5.allowed,[],C2,,Serves key: env inclusion
E8,E8_outcome,RecY5.need,needApprox,C1,,reference
E8,E8_outcome,RecY5.conv,wordConvention,C1,,reference
E8,E8_outcome,RecY5.impl,implFixed,C1,,reference
E8,E8_outcome,RecY5.evs,"[k1e, e8E]",C1,,reference
E8,E8_outcome,RecY5.convName,"""word""",U,,Design Y table: label only
E8,E8_outcome,RecY5.params,"[""x""]",C2,,Serves key: params
E8,E8_outcome,RecY5.bounds,boundsApprox,C3,,Bounds.inside
E8,E8_outcome,RecY5.level,.proven,C2,,Admit at level
E8,E8_outcome,RecY5.allowed,[],C2,,Serves key: env inclusion
E8,E8_outcome,RecY5.need,needApprox,C1,,reference
E8,E8_outcome,RecY5.conv,wordConvention,C1,,reference
E8,E8_outcome,RecY5.impl,implFixed,C1,,reference
E8,E8_outcome,RecY5.evs,"[k1e, e8E]",C1,,reference
E8,E8_outcome,RecY5.convName,"""word""",U,,Design Y table: label only
E8,E8_outcome,RecY5.params,"[""x""]",C2,,Serves key: params
E8,E8_outcome,RecY5.bounds,boundsApprox,C3,,Bounds.inside
E8,E8_outcome,RecY5.level,.tested,C2,,Admit at level
E8,E8_outcome,RecY5.allowed,[],C2,,Serves key: env inclusion
E8,E8_outcome,RecY5.need,needApprox,C1,,reference
E8,E8_outcome,RecY5.conv,wordConvention,C1,,reference
E8,E8_outcome,RecY5.impl,implFixed8,C1,,reference
E8,E8_outcome,RecY5.evs,evs8,C1,,reference
E8,E8_outcome,RecY5.convName,"""word""",U,,Design Y table: label only
E8,E8_outcome,RecY5.params,"[""x""]",C2,,Serves key: params
E8,E8_outcome,RecY5.bounds,boundsApprox,C3,,Bounds.inside
E8,E8_outcome,RecY5.level,.proven,C2,,Admit at level
E8,E8_outcome,RecY5.allowed,[],C2,,Serves key: env inclusion
E8,E8_outcome,RecY5.need,needApprox,C1,,reference
E8,E8_outcome,RecY5.conv,wordConvention,C1,,reference
E8,E8_outcome,RecY5.impl,implFixed8,C1,,reference
E8,E8_outcome,RecY5.evs,[r4E],C1,,reference
E8,E8_outcome,RecY5.convName,"""word""",U,,Design Y table: label only
E8,E8_outcome,RecY5.params,"[""x""]",C2,,Serves key: params
E8,E8_outcome,RecY5.bounds,boundsApprox,C3,,Bounds.inside
E8,E8_outcome,RecY5.level,.proven,C2,,Admit at level
E8,E8_outcome,RecY5.allowed,[],C2,,Serves key: env inclusion
E8,E8_outcome,RecY5.admit,admit_of ..,C3,,proof
E8,E8_outcome,RecY5.admit,admit_of ..,C3,,proof
E8,E8_outcome,RecY5.admit,admit_of ..,C3,,proof
E8,E8_outcome,RecY5.admit,admit_of ..,C3,,proof
E8,implFixed8,mkY1.r,fixed,C1,,reference
E8,implFixed8,mkY1.subject,"""e8:fixedImpl""",C2,C2*,handle equality
E8,h8,Handle.subject,"""e8:fixedImpl""",C2,C2*,handle equality
E8,h8,Handle.run,fixedImpl,C1,,reference
E9,E9_outcome,RecY5.need,needApprox,C1,,reference
E9,E9_outcome,RecY5.conv,wordConvention,C1,,reference
E9,E9_outcome,RecY5.impl,implMixed,C1,,reference
E9,E9_outcome,RecY5.evs,[k1e],C1,,reference
E9,E9_outcome,RecY5.convName,"""word""",U,,Design Y table: label only
E9,E9_outcome,RecY5.params,"[""x""]",C2,,Serves key: params
E9,E9_outcome,RecY5.bounds,boundsApprox,C3,,Bounds.inside
E9,E9_outcome,RecY5.level,.tested,C2,,Admit at level
E9,E9_outcome,RecY5.allowed,[],C2,,Serves key: env inclusion
E9,E9_outcome,RecY5.need,needApprox,C1,,reference
E9,E9_outcome,RecY5.conv,wordConvention,C1,,reference
E9,E9_outcome,RecY5.impl,implFixed,C1,,reference
E9,E9_outcome,RecY5.evs,[k1e],C1,,reference
E9,E9_outcome,RecY5.convName,"""word""",U,,Design Y table: label only
E9,E9_outcome,RecY5.params,"[""x""]",C2,,Serves key: params
E9,E9_outcome,RecY5.bounds,boundsApprox,C3,,Bounds.inside
E9,E9_outcome,RecY5.level,.tested,C2,,Admit at level
E9,E9_outcome,RecY5.allowed,[],C2,,Serves key: env inclusion
E9,E9_outcome,RecY5.admit,admit_of ..,C3,,proof
E9,T8_subject_alone,RecY5.need,needApprox,C1,,reference
E9,T8_subject_alone,RecY5.conv,wordConvention,C1,,reference
E9,T8_subject_alone,RecY5.impl,implMixed,C1,,reference
E9,T8_subject_alone,RecY5.evs,[k1e],C1,,reference
E9,T8_subject_alone,RecY5.convName,"""word""",U,,Design Y table: label only
E9,T8_subject_alone,RecY5.params,"[""x""]",C2,,Serves key: params
E9,T8_subject_alone,RecY5.bounds,boundsApprox,C3,,Bounds.inside
E9,T8_subject_alone,RecY5.level,.tested,C2,,Admit at level
E9,T8_subject_alone,RecY5.allowed,[],C2,,Serves key: env inclusion
E9,implMixed,RecY1.name,"""mixed""",U,,table / reference
E9,implMixed,RecY1.subject,fixedSubject,C1,,table / reference
E9,implMixed,RecY1.site,.wgsl,U,,table / reference
E9,implMixed,RecY1.run,splitImpl,C1,,table / reference
E10,e10RecY,RecY5.convName,"""flip""",U,,Design Y table: label only
E10,e10RecY,RecY5.params,"[""x""]",C2,,Serves key
E10,e10RecY,RecY5.bounds,boundsFlip,C3,,Bounds.inside
E10,e10RecY,RecY5.level,.tested,C2,,Admit at level
E10,e10RecY,RecY5.admit,admit_of (List.mem_singleton.2 rfl) rfl rfl (by decide +kernel),C3,,proof
E10,e10RecY,RecY5.need,needFlip,C1,,reference
E10,e10RecY,RecY5.conv,flipConvention,C1,,reference
E10,e10RecY,RecY5.impl,implFixed,C1,,reference
E10,e10RecY,RecY5.evs,[k6e],C1,,reference
E10,E10_outcome,RecY5.need,needApprox,C1,,reference
E10,E10_outcome,RecY5.conv,wordConvention,C1,,reference
E10,E10_outcome,RecY5.impl,implFixed,C1,,reference
E10,E10_outcome,RecY5.evs,[k6e],C1,,reference
E10,E10_outcome,RecY5.convName,"""word""",U,,Design Y table: label only
E10,E10_outcome,RecY5.params,"[""x""]",C2,,Serves key: params
E10,E10_outcome,RecY5.bounds,boundsApprox,C3,,Bounds.inside
E10,E10_outcome,RecY5.level,.tested,C2,,Admit at level
E10,E10_outcome,RecY5.allowed,[],C2,,Serves key: env inclusion
E10,E10_outcome,RecY5.need,needFlip,C1,,reference
E10,E10_outcome,RecY5.conv,flipConvention,C1,,reference
E10,E10_outcome,RecY5.impl,implFixed,C1,,reference
E10,E10_outcome,RecY5.evs,[k6e],C1,,reference
E10,E10_outcome,RecY5.convName,"""flip""",U,,Design Y table: label only
E10,E10_outcome,RecY5.params,"[""x""]",C2,,Serves key: params
E10,E10_outcome,RecY5.bounds,boundsFlip,C3,,Bounds.inside
E10,E10_outcome,RecY5.level,.tested,C2,,Admit at level
E10,E10_outcome,RecY5.allowed,[],C2,,Serves key: env inclusion
E11,e11RecY,RecY5.convName,"""word""",U,,Design Y table: label only
E11,e11RecY,RecY5.params,"[""x""]",C2,,Serves key
E11,e11RecY,RecY5.bounds,boundsFullW2,C3,,Bounds.inside
E11,e11RecY,RecY5.level,.proven,C2,,Admit at level
E11,e11RecY,RecY5.admit,R1_C,C3,,proof
E11,e11RecY,RecY5.need,needFullW2,C1,,reference
E11,e11RecY,RecY5.conv,wordConvention,C1,,reference
E11,e11RecY,RecY5.impl,implSplit,C1,,reference
E11,e11RecY,RecY5.evs,[kf1E],C1,,reference
E11,E11_outcome,RecY5.need,needFullW2,C1,,reference
E11,E11_outcome,RecY5.conv,wordConvention,C1,,reference
E11,E11_outcome,RecY5.impl,implSplit,C1,,reference
E11,E11_outcome,RecY5.evs,[kf1E],C1,,reference
E11,E11_outcome,RecY5.convName,"""word""",U,,Design Y table: label only
E11,E11_outcome,RecY5.params,"[""x""]",C2,,Serves key: params
E11,E11_outcome,RecY5.bounds,boundsFullW2,C3,,Bounds.inside
E11,E11_outcome,RecY5.level,.proven,C2,,Admit at level
E11,E11_outcome,RecY5.allowed,[],C2,,Serves key: env inclusion
E11,E11_outcome,RecY5.need,needSmall,C1,,reference
E11,E11_outcome,RecY5.conv,wordConvention,C1,,reference
E11,E11_outcome,RecY5.impl,implFixed,C1,,reference
E11,E11_outcome,RecY5.evs,[k1e],C1,,reference
E11,E11_outcome,RecY5.convName,"""word""",U,,Design Y table: label only
E11,E11_outcome,RecY5.params,"[""x""]",C2,,Serves key: params
E11,E11_outcome,RecY5.bounds,boundsSmall,C3,,Bounds.inside
E11,E11_outcome,RecY5.level,.tested,C2,,Admit at level
E11,E11_outcome,RecY5.allowed,[],C2,,Serves key: env inclusion
E11,E11_outcome,RecY5.need,needSmall,C1,,reference
E11,E11_outcome,RecY5.conv,wordConvention,C1,,reference
E11,E11_outcome,RecY5.impl,implFixed,C1,,reference
E11,E11_outcome,RecY5.evs,[k1e],C1,,reference
E11,E11_outcome,RecY5.convName,"""word""",U,,Design Y table: label only
E11,E11_outcome,RecY5.params,"[""x""]",C2,,Serves key: params
E11,E11_outcome,RecY5.bounds,boundsSmall,C3,,Bounds.inside
E11,E11_outcome,RecY5.level,.proven,C2,,Admit at level
E11,E11_outcome,RecY5.allowed,[],C2,,Serves key: env inclusion
E12,e12RecY,RecY5.convName,"""word""",U,,Design Y table: label only
E12,e12RecY,RecY5.params,"[""x""]",C2,,Serves key
E12,e12RecY,RecY5.bounds,boundsD,C3,,Bounds.inside
E12,e12RecY,RecY5.level,.proven,C2,,Admit at level
E12,e12RecY,RecY5.admit,admit_one rfl rfl (by decide +kernel),C3,,proof
E12,e12RecY,RecY5.need,needD,C1,,reference
E12,e12RecY,RecY5.conv,wordConvention,C1,,reference
E12,e12RecY,RecY5.impl,implDirect,C1,,reference
E12,e12RecY,RecY5.evs,[e5D],C1,,reference
E12,E12_outcome,RecY5.need,needD,C1,,reference
E12,E12_outcome,RecY5.conv,wordConvention,C1,,reference
E12,E12_outcome,RecY5.impl,implDirect,C1,,reference
E12,E12_outcome,RecY5.evs,[e5D],C1,,reference
E12,E12_outcome,RecY5.convName,"""word""",U,,Design Y table: label only
E12,E12_outcome,RecY5.params,"[""x""]",C2,,Serves key: params
E12,E12_outcome,RecY5.bounds,boundsD,C3,,Bounds.inside
E12,E12_outcome,RecY5.level,.proven,C2,,Admit at level
E12,E12_outcome,RecY5.allowed,[],C2,,Serves key: env inclusion
E12,E12_outcome,RecY5.need,needFull,C1,,reference
E12,E12_outcome,RecY5.conv,wordConvention,C1,,reference
E12,E12_outcome,RecY5.impl,implDirect,C1,,reference
E12,E12_outcome,RecY5.evs,[e5D],C1,,reference
E12,E12_outcome,RecY5.convName,"""word""",U,,Design Y table: label only
E12,E12_outcome,RecY5.params,"[""x""]",C2,,Serves key: params
E12,E12_outcome,RecY5.bounds,boundsFull,C3,,Bounds.inside
E12,E12_outcome,RecY5.level,.proven,C2,,Admit at level
E12,E12_outcome,RecY5.allowed,[],C2,,Serves key: env inclusion
E12,E12_outcome,reqY.need,needFull,C1,,reference
E12,E12_outcome,reqY.conv,wordConvention,C1,,reference
E12,E12_outcome,reqY.record,implDirect,C1,,reference
E12,E12_outcome,reqY.convName,"""word""",U,,EContract.convName: label only
E12,E12_outcome,reqY.params,"[""x""]",C2,,Serves key
E12,E12_outcome,reqY.bounds,boundsFull,C3,,Bounds.inside
E12,E12_outcome,reqY.allowed,[],C2,,Serves key
E12,E12_outcome,reqY.need,needFull,C1,,reference
E12,E12_outcome,reqY.conv,wordConvention,C1,,reference
E12,E12_outcome,reqY.record,implDirect,C1,,reference
E12,E12_outcome,reqY.convName,"""word""",U,,EContract.convName: label only
E12,E12_outcome,reqY.params,"[""x""]",C2,,Serves key
E12,E12_outcome,reqY.bounds,boundsFull,C3,,Bounds.inside
E12,E12_outcome,reqY.allowed,[],C2,,Serves key
```
