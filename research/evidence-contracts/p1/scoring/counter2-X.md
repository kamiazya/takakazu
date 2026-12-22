# Counter 2, design X

Primary rule: every written occurrence in a section's declarations (theorem statements included). C2* follows the table marking (subject strings); the broad column adds user params/allowed, whose only relation is to hand-written evidence.

| example | values | U+U0 | C2* | C2* broad |
|---|---|---|---|---|
| E1 | 25 | 2 | 0 | 4 |
| E2 | 60 | 7 | 1 | 9 |
| E3 | 78 | 9 | 0 | 16 |
| E4 | 66 | 7 | 1 | 11 |
| E5 | 108 | 10 | 0 | 20 |
| E6 | 75 | 8 | 0 | 12 |
| E7 | 113 | 10 | 0 | 18 |
| E8 | 52 | 3 | 1 | 7 |
| E9 | 9 | 1 | 0 | 2 |
| E10 | 40 | 5 | 0 | 8 |
| E11 | 29 | 3 | 0 | 6 |
| E12 | 51 | 6 | 0 | 12 |
| total | 706 | 71 | 3 | 125 |

```csv
example,declaration,field,value,class,star,row_or_theorem
E1,E1_adopted,RecX3.need,needFull,C1,,reference
E1,E1_adopted,RecX3.conv,wordConvention,C1,,reference
E1,E1_adopted,RecX3.evs,[kf1E],C1,,reference
E1,E1_adopted,RecX3.chosen,splitX,C1,,reference
E1,E1_adopted,RecX3.convName,"""word""",U,,Design X table: label only
E1,E1_adopted,RecX3.params,"[""x""]",C2,,Serves key: params
E1,E1_adopted,RecX3.bounds,boundsFull,C3,,Bounds.inside
E1,E1_adopted,RecX3.level,.proven,C2,,Admit at level
E1,E1_adopted,RecX3.allowed,[],C2,,Serves key: env inclusion
E1,E1_adopted,RecX3.fit,E1_fit,C3,,proof
E1,E1_adopted,RecX3.admit,admit_of (e := kf1E) ..,C3,,proof
E1,E1_outcome,RecX3.need,needFull,C1,,reference
E1,E1_outcome,RecX3.conv,wordConvention,C1,,reference
E1,E1_outcome,RecX3.evs,[kf1E],C1,,reference
E1,E1_outcome,RecX3.chosen,splitX,C1,,reference
E1,E1_outcome,RecX3.convName,"""word""",U,,Design X table: label only
E1,E1_outcome,RecX3.params,"[""x""]",C2,,Serves key: params
E1,E1_outcome,RecX3.bounds,boundsFull,C3,,Bounds.inside
E1,E1_outcome,RecX3.level,.proven,C2,,Admit at level
E1,E1_outcome,RecX3.allowed,[],C2,,Serves key: env inclusion
E1,E1_fit,FitX.covers,fun _ h => h,C3,,proof
E1,E1_fit,FitX.accuracy,rfl,C3,,proof
E1,E1_fit,FitX.site,rfl,C3,,proof
E1,E1_outcome,subX.r,split,C1,,reference
E1,E1_outcome,subX.subject,splitSubject,C1,,reference
E2,E2_refused,RecX3.need,needBinade,C1,,reference
E2,E2_refused,RecX3.conv,f32Convention,C1,,reference
E2,E2_refused,RecX3.evs,[e2E],C1,,reference
E2,E2_refused,RecX3.chosen,mulThirdC,C1,,reference
E2,E2_refused,RecX3.convName,"""f32""",U,,Design X table: label only
E2,E2_refused,RecX3.params,"[""x""]",C2,,Serves key: params
E2,E2_refused,RecX3.bounds,boundsBinade,C3,,Bounds.inside
E2,E2_refused,RecX3.level,.tested,C2,,Admit at level
E2,E2_refused,RecX3.allowed,[],C2,,Serves key: env inclusion
E2,E2_adopted,RecX3.need,needBinade,C1,,reference
E2,E2_adopted,RecX3.conv,f32Convention,C1,,reference
E2,E2_adopted,RecX3.evs,[e2E],C1,,reference
E2,E2_adopted,RecX3.chosen,mulThirdC,C1,,reference
E2,E2_adopted,RecX3.convName,"""f32""",U,,Design X table: label only
E2,E2_adopted,RecX3.params,"[""x""]",C2,,Serves key: params
E2,E2_adopted,RecX3.bounds,boundsBinade,C3,,Bounds.inside
E2,E2_adopted,RecX3.level,.tested,C2,,Admit at level
E2,E2_adopted,RecX3.allowed,[toolCompiled],C2,,Serves key: env inclusion
E2,E2_adopted,RecX3.fit,binadeFit,C3,,proof
E2,E2_adopted,RecX3.admit,admit_of (e := e2E) ..,C3,,proof
E2,E2_outcome,RecX3.need,needBinade,C1,,reference
E2,E2_outcome,RecX3.conv,f32Convention,C1,,reference
E2,E2_outcome,RecX3.evs,[e2E],C1,,reference
E2,E2_outcome,RecX3.chosen,mulThirdC,C1,,reference
E2,E2_outcome,RecX3.convName,"""f32""",U,,Design X table: label only
E2,E2_outcome,RecX3.params,"[""x""]",C2,,Serves key: params
E2,E2_outcome,RecX3.bounds,boundsBinade,C3,,Bounds.inside
E2,E2_outcome,RecX3.level,.tested,C2,,Admit at level
E2,E2_outcome,RecX3.allowed,[],C2,,Serves key: env inclusion
E2,E2_outcome,RecX3.need,needBinade,C1,,reference
E2,E2_outcome,RecX3.conv,f32Convention,C1,,reference
E2,E2_outcome,RecX3.evs,[e2E],C1,,reference
E2,E2_outcome,RecX3.chosen,mulThirdC,C1,,reference
E2,E2_outcome,RecX3.convName,"""f32""",U,,Design X table: label only
E2,E2_outcome,RecX3.params,"[""x""]",C2,,Serves key: params
E2,E2_outcome,RecX3.bounds,boundsBinade,C3,,Bounds.inside
E2,E2_outcome,RecX3.level,.tested,C2,,Admit at level
E2,E2_outcome,RecX3.allowed,[toolCompiled],C2,,Serves key: env inclusion
E2,binadeFit,FitX.covers,proof,C3,,proof
E2,binadeFit,FitX.accuracy,proof,C3,,proof
E2,binadeFit,FitX.site,proof,C3,,proof
E2,mulThirdSubject,RecX1.subject (literal),"""e2:mulThird""",C2,C2*,handle equality
E2,mulThirdC,RecX1.name,"""mulThird""",U,,unread
E2,mulThirdC,RecX1.site,.rust,C2,,FitX.site
E2,mulThirdC,RecX1.subject,mulThirdSubject,C1,,reference
E2,mulThirdC,RecX1.claim,e2Claim,C1,,reference
E2,mulThirdC,RecX1.domain,needBinade.space,C1,,reference
E2,mulThirdC,RecX1.accuracy,.within 1,U,,unread on the core
E2,mulThirdC,RecX1.impl,mulThird,C1,,reference
E2,e2Contract,EContract.handle,"⟨mulThirdSubject, mulThird⟩",C1,,reference
E2,e2Contract,EContract.conv,f32Convention,C1,,reference
E2,e2Contract,EContract.convName,"""f32""",U,,label only
E2,e2Contract,EContract.errorDef,.model,C1,,reference
E2,e2Contract,EContract.accuracy,.within 1,C2,,Serves key
E2,e2Contract,EContract.params,"[""x""]",C2,,Serves key
E2,e2Contract,EContract.range,"[⟨0x3F800000, 0x3FFFFFFF⟩]",C2,,Serves key
E2,e2Contract,EContract.env,[toolCompiled],C2,,env_eq; allowed
E2,e2E,runG.c,e2Contract,C1,,reference
E2,e2E,runG.id,e2Claim,C1,,reference
E2,e2E,runG.hwf,e2Contract_wf,C3,,proof
E3,E3_t1,RecX3.need,needApprox,C1,,reference
E3,E3_t1,RecX3.conv,wordConvention,C1,,reference
E3,E3_t1,RecX3.evs,r5Evs,C1,,reference
E3,E3_t1,RecX3.chosen,fixedX,C1,,reference
E3,E3_t1,RecX3.convName,"""word""",U,,Design X table: label only
E3,E3_t1,RecX3.params,"[""x""]",C2,,Serves key: params
E3,E3_t1,RecX3.bounds,boundsApprox,C3,,Bounds.inside
E3,E3_t1,RecX3.level,.proven,C2,,Admit at level
E3,E3_t1,RecX3.allowed,[],C2,,Serves key: env inclusion
E3,E3_t1,RecX3.fit,"⟨fun _ h => h, rfl, rfl⟩",C3,,proof
E3,E3_t1,RecX3.admit,admit_of (e := r4E) ..,C3,,proof
E3,E3_t2,RecX3.need,needT2,C1,,reference
E3,E3_t2,RecX3.conv,wordConvention,C1,,reference
E3,E3_t2,RecX3.evs,r5Evs,C1,,reference
E3,E3_t2,RecX3.chosen,fixedWideX,C1,,reference
E3,E3_t2,RecX3.convName,"""word""",U,,Design X table: label only
E3,E3_t2,RecX3.params,"[""x""]",C2,,Serves key: params
E3,E3_t2,RecX3.bounds,boundsT2,C3,,Bounds.inside
E3,E3_t2,RecX3.level,.tested,C2,,Admit at level
E3,E3_t2,RecX3.allowed,[],C2,,Serves key: env inclusion
E3,E3_t2,RecX3.fit,"⟨fun _ h => h.2, rfl, rfl⟩",C3,,proof
E3,E3_t2,RecX3.admit,admit_of (e := r5T2) ..,C3,,proof
E3,E3_t2_proven,RecX3.need,needT2,C1,,reference
E3,E3_t2_proven,RecX3.conv,wordConvention,C1,,reference
E3,E3_t2_proven,RecX3.evs,r5Evs,C1,,reference
E3,E3_t2_proven,RecX3.chosen,fixedWideX,C1,,reference
E3,E3_t2_proven,RecX3.convName,"""word""",U,,Design X table: label only
E3,E3_t2_proven,RecX3.params,"[""x""]",C2,,Serves key: params
E3,E3_t2_proven,RecX3.bounds,boundsT2,C3,,Bounds.inside
E3,E3_t2_proven,RecX3.level,.proven,C2,,Admit at level
E3,E3_t2_proven,RecX3.allowed,[],C2,,Serves key: env inclusion
E3,E3_t3,RecX3.need,needT3,C1,,reference
E3,E3_t3,RecX3.conv,wordConvention,C1,,reference
E3,E3_t3,RecX3.evs,r5Evs,C1,,reference
E3,E3_t3,RecX3.chosen,fixedT3X,C1,,reference
E3,E3_t3,RecX3.convName,"""word""",U,,Design X table: label only
E3,E3_t3,RecX3.params,"[""x""]",C2,,Serves key: params
E3,E3_t3,RecX3.bounds,boundsT3,C3,,Bounds.inside
E3,E3_t3,RecX3.level,.tested,C2,,Admit at level
E3,E3_t3,RecX3.allowed,[],C2,,Serves key: env inclusion
E3,E3_outcome,RecX3.need,needApprox,C1,,reference
E3,E3_outcome,RecX3.conv,wordConvention,C1,,reference
E3,E3_outcome,RecX3.evs,r5Evs,C1,,reference
E3,E3_outcome,RecX3.chosen,fixedX,C1,,reference
E3,E3_outcome,RecX3.convName,"""word""",U,,Design X table: label only
E3,E3_outcome,RecX3.params,"[""x""]",C2,,Serves key: params
E3,E3_outcome,RecX3.bounds,boundsApprox,C3,,Bounds.inside
E3,E3_outcome,RecX3.level,.proven,C2,,Admit at level
E3,E3_outcome,RecX3.allowed,[],C2,,Serves key: env inclusion
E3,E3_outcome,RecX3.need,needT2,C1,,reference
E3,E3_outcome,RecX3.conv,wordConvention,C1,,reference
E3,E3_outcome,RecX3.evs,r5Evs,C1,,reference
E3,E3_outcome,RecX3.chosen,fixedWideX,C1,,reference
E3,E3_outcome,RecX3.convName,"""word""",U,,Design X table: label only
E3,E3_outcome,RecX3.params,"[""x""]",C2,,Serves key: params
E3,E3_outcome,RecX3.bounds,boundsT2,C3,,Bounds.inside
E3,E3_outcome,RecX3.level,.tested,C2,,Admit at level
E3,E3_outcome,RecX3.allowed,[],C2,,Serves key: env inclusion
E3,E3_outcome,RecX3.need,needT2,C1,,reference
E3,E3_outcome,RecX3.conv,wordConvention,C1,,reference
E3,E3_outcome,RecX3.evs,r5Evs,C1,,reference
E3,E3_outcome,RecX3.chosen,fixedWideX,C1,,reference
E3,E3_outcome,RecX3.convName,"""word""",U,,Design X table: label only
E3,E3_outcome,RecX3.params,"[""x""]",C2,,Serves key: params
E3,E3_outcome,RecX3.bounds,boundsT2,C3,,Bounds.inside
E3,E3_outcome,RecX3.level,.proven,C2,,Admit at level
E3,E3_outcome,RecX3.allowed,[],C2,,Serves key: env inclusion
E3,E3_outcome,RecX3.need,needT3,C1,,reference
E3,E3_outcome,RecX3.conv,wordConvention,C1,,reference
E3,E3_outcome,RecX3.evs,r5Evs,C1,,reference
E3,E3_outcome,RecX3.chosen,fixedT3X,C1,,reference
E3,E3_outcome,RecX3.convName,"""word""",U,,Design X table: label only
E3,E3_outcome,RecX3.params,"[""x""]",C2,,Serves key: params
E3,E3_outcome,RecX3.bounds,boundsT3,C3,,Bounds.inside
E3,E3_outcome,RecX3.level,.tested,C2,,Admit at level
E3,E3_outcome,RecX3.allowed,[],C2,,Serves key: env inclusion
E3,fixedT3X,RecX1.(base),fixedX,C1,,reference
E3,fixedT3X,RecX1.domain,fun a => a ≤ 93624,U,,unread on the core
E4,E4_adopted,RecX3.need,needBinade,C1,,reference
E4,E4_adopted,RecX3.conv,f32Convention,C1,,reference
E4,E4_adopted,RecX3.evs,[e4E],C1,,reference
E4,E4_adopted,RecX3.chosen,hostC,C1,,reference
E4,E4_adopted,RecX3.convName,"""f32""",U,,Design X table: label only
E4,E4_adopted,RecX3.params,"[""x""]",C2,,Serves key: params
E4,E4_adopted,RecX3.bounds,boundsBinade,C3,,Bounds.inside
E4,E4_adopted,RecX3.level,.tested,C2,,Admit at level
E4,E4_adopted,RecX3.allowed,[envFloat32],C2,,Serves key: env inclusion
E4,E4_adopted,RecX3.fit,hostFit,C3,,proof
E4,E4_adopted,RecX3.admit,admit_of (e := e4E) ..,C3,,proof
E4,E4_outcome,RecX3.need,needBinade,C1,,reference
E4,E4_outcome,RecX3.conv,f32Convention,C1,,reference
E4,E4_outcome,RecX3.evs,[e4E],C1,,reference
E4,E4_outcome,RecX3.chosen,hostC,C1,,reference
E4,E4_outcome,RecX3.convName,"""f32""",U,,Design X table: label only
E4,E4_outcome,RecX3.params,"[""x""]",C2,,Serves key: params
E4,E4_outcome,RecX3.bounds,boundsBinade,C3,,Bounds.inside
E4,E4_outcome,RecX3.level,.tested,C2,,Admit at level
E4,E4_outcome,RecX3.allowed,[toolCompiled],C2,,Serves key: env inclusion
E4,E4_outcome,RecX3.need,needBinade,C1,,reference
E4,E4_outcome,RecX3.conv,f32Convention,C1,,reference
E4,E4_outcome,RecX3.evs,[e4E],C1,,reference
E4,E4_outcome,RecX3.chosen,hostC,C1,,reference
E4,E4_outcome,RecX3.convName,"""f32""",U,,Design X table: label only
E4,E4_outcome,RecX3.params,"[""x""]",C2,,Serves key: params
E4,E4_outcome,RecX3.bounds,boundsBinade,C3,,Bounds.inside
E4,E4_outcome,RecX3.level,.tested,C2,,Admit at level
E4,E4_outcome,RecX3.allowed,[envFloat32],C2,,Serves key: env inclusion
E4,E4_outcome,RecX3.need,needBinade,C1,,reference
E4,E4_outcome,RecX3.conv,f32Convention,C1,,reference
E4,E4_outcome,RecX3.evs,[e4E],C1,,reference
E4,E4_outcome,RecX3.chosen,mulThirdC,C1,,reference
E4,E4_outcome,RecX3.convName,"""f32""",U,,Design X table: label only
E4,E4_outcome,RecX3.params,"[""x""]",C2,,Serves key: params
E4,E4_outcome,RecX3.bounds,boundsBinade,C3,,Bounds.inside
E4,E4_outcome,RecX3.level,.tested,C2,,Admit at level
E4,E4_outcome,RecX3.allowed,"[envFloat32, toolCompiled]",C2,,Serves key: env inclusion
E4,E4_outcome,RecX3.need,needBinade,C1,,reference
E4,E4_outcome,RecX3.conv,f32Convention,C1,,reference
E4,E4_outcome,RecX3.evs,[e2E],C1,,reference
E4,E4_outcome,RecX3.chosen,hostC,C1,,reference
E4,E4_outcome,RecX3.convName,"""f32""",U,,Design X table: label only
E4,E4_outcome,RecX3.params,"[""x""]",C2,,Serves key: params
E4,E4_outcome,RecX3.bounds,boundsBinade,C3,,Bounds.inside
E4,E4_outcome,RecX3.level,.tested,C2,,Admit at level
E4,E4_outcome,RecX3.allowed,"[envFloat32, toolCompiled]",C2,,Serves key: env inclusion
E4,hostFit,FitX.covers,proof,C3,,proof
E4,hostFit,FitX.accuracy,proof,C3,,proof
E4,hostFit,FitX.site,proof,C3,,proof
E4,hostSubject,RecX1.subject (literal),"""e4:hostMulThird""",C2,C2*,handle equality
E4,hostC,RecX1.(base),mulThirdC,C1,,reference
E4,hostC,RecX1.name,"""hostMulThird""",U,,unread
E4,hostC,RecX1.subject,hostSubject,C1,,reference
E4,hostC,RecX1.impl,hostMulThird,C1,,reference
E4,e4Contract,EContract.handle,"⟨hostSubject, hostMulThird⟩",C1,,reference
E4,e4Contract,EContract.conv,f32Convention,C1,,reference
E4,e4Contract,EContract.convName,"""f32""",U,,label only
E4,e4Contract,EContract.errorDef,.model,C1,,reference
E4,e4Contract,EContract.accuracy,.within 1,C2,,Serves key
E4,e4Contract,EContract.params,"[""x""]",C2,,Serves key
E4,e4Contract,EContract.range,"[⟨0x3F800000, 0x3FFFFFFF⟩]",C2,,Serves key
E4,e4Contract,EContract.env,[envFloat32],C2,,env_eq; allowed
E4,e4E,runG.c,e4Contract,C1,,reference
E4,e4E,runG.id,e2Claim,C1,,reference
E4,e4E,runG.hwf,e4Contract_wf,C3,,proof
E5,e5Direct,proofE.contract,(cthDirect.exact0613566756),C1,,builder call (args listed separately)
E5,e5Direct,proofE.id,idD,C1,,reference
E5,e5Direct,proofE.wf,wfW,C3,,proof
E5,e5Direct,proofE.hs,(direct_holds(Int.le_refl_)),C3,,proof
E5,e5Direct,ct.handle,hDirect,C1,,reference
E5,e5Direct,ct.accuracy,.exact,C2,,Serves key
E5,e5Direct,ct.lo,0,C2,,Serves key: range
E5,e5Direct,ct.hi,613566756,C2,,Serves key: range
E5,E5_split,RecX3.need,needFull,C1,,reference
E5,E5_split,RecX3.conv,wordConvention,C1,,reference
E5,E5_split,RecX3.evs,e5Evs,C1,,reference
E5,E5_split,RecX3.chosen,splitX,C1,,reference
E5,E5_split,RecX3.convName,"""word""",U,,Design X table: label only
E5,E5_split,RecX3.params,"[""x""]",C2,,Serves key: params
E5,E5_split,RecX3.bounds,boundsFull,C3,,Bounds.inside
E5,E5_split,RecX3.level,.proven,C2,,Admit at level
E5,E5_split,RecX3.allowed,[],C2,,Serves key: env inclusion
E5,E5_split,RecX3.fit,E1_fit,C3,,proof
E5,E5_split,RecX3.admit,admit_of (e := kf1E) ..,C3,,proof
E5,E5_direct,RecX3.need,needSmall,C1,,reference
E5,E5_direct,RecX3.conv,wordConvention,C1,,reference
E5,E5_direct,RecX3.evs,e5Evs,C1,,reference
E5,E5_direct,RecX3.chosen,directX,C1,,reference
E5,E5_direct,RecX3.convName,"""word""",U,,Design X table: label only
E5,E5_direct,RecX3.params,"[""x""]",C2,,Serves key: params
E5,E5_direct,RecX3.bounds,boundsSmall,C3,,Bounds.inside
E5,E5_direct,RecX3.level,.proven,C2,,Admit at level
E5,E5_direct,RecX3.allowed,[],C2,,Serves key: env inclusion
E5,E5_direct,RecX3.fit,"⟨fun a (h : a < 65536) => show 7 * a < 2 ^ 32 by omega, rfl, rfl⟩",C3,,proof
E5,E5_direct,RecX3.admit,admit_of (e := e5Direct) ..,C3,,proof
E5,E5_fixed,RecX3.need,needApprox,C1,,reference
E5,E5_fixed,RecX3.conv,wordConvention,C1,,reference
E5,E5_fixed,RecX3.evs,e5Evs,C1,,reference
E5,E5_fixed,RecX3.chosen,fixedX,C1,,reference
E5,E5_fixed,RecX3.convName,"""word""",U,,Design X table: label only
E5,E5_fixed,RecX3.params,"[""x""]",C2,,Serves key: params
E5,E5_fixed,RecX3.bounds,boundsApprox,C3,,Bounds.inside
E5,E5_fixed,RecX3.level,.proven,C2,,Admit at level
E5,E5_fixed,RecX3.allowed,[],C2,,Serves key: env inclusion
E5,E5_fixed,RecX3.fit,"⟨fun _ h => h, rfl, rfl⟩",C3,,proof
E5,E5_fixed,RecX3.admit,admit_of (e := r4E) ..,C3,,proof
E5,E5_fixedRun,RecX3.need,needApprox,C1,,reference
E5,E5_fixedRun,RecX3.conv,wordConvention,C1,,reference
E5,E5_fixedRun,RecX3.evs,[k1e],C1,,reference
E5,E5_fixedRun,RecX3.chosen,fixedX,C1,,reference
E5,E5_fixedRun,RecX3.convName,"""word""",U,,Design X table: label only
E5,E5_fixedRun,RecX3.params,"[""x""]",C2,,Serves key: params
E5,E5_fixedRun,RecX3.bounds,boundsApprox,C3,,Bounds.inside
E5,E5_fixedRun,RecX3.level,.tested,C2,,Admit at level
E5,E5_fixedRun,RecX3.allowed,[],C2,,Serves key: env inclusion
E5,E5_fixedRun,RecX3.fit,"⟨fun _ h => h, rfl, rfl⟩",C3,,proof
E5,E5_fixedRun,RecX3.admit,admit_of (e := k1e) ..,C3,,proof
E5,E5Outcomes,RecX3.need,needFull,C1,,reference
E5,E5Outcomes,RecX3.conv,wordConvention,C1,,reference
E5,E5Outcomes,RecX3.evs,evs,C1,,reference
E5,E5Outcomes,RecX3.chosen,splitX,C1,,reference
E5,E5Outcomes,RecX3.convName,"""word""",U,,Design X table: label only
E5,E5Outcomes,RecX3.params,"[""x""]",C2,,Serves key: params
E5,E5Outcomes,RecX3.bounds,boundsFull,C3,,Bounds.inside
E5,E5Outcomes,RecX3.level,.proven,C2,,Admit at level
E5,E5Outcomes,RecX3.allowed,[],C2,,Serves key: env inclusion
E5,E5Outcomes,RecX3.need,needSmall,C1,,reference
E5,E5Outcomes,RecX3.conv,wordConvention,C1,,reference
E5,E5Outcomes,RecX3.evs,evs,C1,,reference
E5,E5Outcomes,RecX3.chosen,directX,C1,,reference
E5,E5Outcomes,RecX3.convName,"""word""",U,,Design X table: label only
E5,E5Outcomes,RecX3.params,"[""x""]",C2,,Serves key: params
E5,E5Outcomes,RecX3.bounds,boundsSmall,C3,,Bounds.inside
E5,E5Outcomes,RecX3.level,.proven,C2,,Admit at level
E5,E5Outcomes,RecX3.allowed,[],C2,,Serves key: env inclusion
E5,E5Outcomes,RecX3.need,needFull,C1,,reference
E5,E5Outcomes,RecX3.conv,wordConvention,C1,,reference
E5,E5Outcomes,RecX3.evs,evs,C1,,reference
E5,E5Outcomes,RecX3.chosen,directX,C1,,reference
E5,E5Outcomes,RecX3.convName,"""word""",U,,Design X table: label only
E5,E5Outcomes,RecX3.params,"[""x""]",C2,,Serves key: params
E5,E5Outcomes,RecX3.bounds,boundsFull,C3,,Bounds.inside
E5,E5Outcomes,RecX3.level,.proven,C2,,Admit at level
E5,E5Outcomes,RecX3.allowed,[],C2,,Serves key: env inclusion
E5,E5Outcomes,RecX3.need,needApprox,C1,,reference
E5,E5Outcomes,RecX3.conv,wordConvention,C1,,reference
E5,E5Outcomes,RecX3.evs,evs,C1,,reference
E5,E5Outcomes,RecX3.chosen,fixedX,C1,,reference
E5,E5Outcomes,RecX3.convName,"""word""",U,,Design X table: label only
E5,E5Outcomes,RecX3.params,"[""x""]",C2,,Serves key: params
E5,E5Outcomes,RecX3.bounds,boundsApprox,C3,,Bounds.inside
E5,E5Outcomes,RecX3.level,.proven,C2,,Admit at level
E5,E5Outcomes,RecX3.allowed,[],C2,,Serves key: env inclusion
E5,E5_outcome,RecX3.need,needApprox,C1,,reference
E5,E5_outcome,RecX3.conv,wordConvention,C1,,reference
E5,E5_outcome,RecX3.evs,[k1e],C1,,reference
E5,E5_outcome,RecX3.chosen,fixedX,C1,,reference
E5,E5_outcome,RecX3.convName,"""word""",U,,Design X table: label only
E5,E5_outcome,RecX3.params,"[""x""]",C2,,Serves key: params
E5,E5_outcome,RecX3.bounds,boundsApprox,C3,,Bounds.inside
E5,E5_outcome,RecX3.level,.proven,C2,,Admit at level
E5,E5_outcome,RecX3.allowed,[],C2,,Serves key: env inclusion
E5,E5_outcome,RecX3.need,needApprox,C1,,reference
E5,E5_outcome,RecX3.conv,wordConvention,C1,,reference
E5,E5_outcome,RecX3.evs,[k1e],C1,,reference
E5,E5_outcome,RecX3.chosen,fixedX,C1,,reference
E5,E5_outcome,RecX3.convName,"""word""",U,,Design X table: label only
E5,E5_outcome,RecX3.params,"[""x""]",C2,,Serves key: params
E5,E5_outcome,RecX3.bounds,boundsApprox,C3,,Bounds.inside
E5,E5_outcome,RecX3.level,.tested,C2,,Admit at level
E5,E5_outcome,RecX3.allowed,[],C2,,Serves key: env inclusion
E5,directX,mkX1.r,direct,C1,,reference
E5,directX,mkX1.subject,directSubject,C1,,reference
E6,e6Est,estimateE.contract,(cthFixed(.within1)065535),C1,,builder call (args listed separately)
E6,e6Est,estimateE.id,idF,C1,,reference
E6,e6Est,estimateE.wf,wfW,C3,,proof
E6,e6Est,ct.handle,hFixed,C1,,reference
E6,e6Est,ct.accuracy,(.within1),C2,,Serves key
E6,e6Est,ct.lo,0,C2,,Serves key: range
E6,e6Est,ct.hi,65535,C2,,Serves key: range
E6,e6EstD,estimateE.contract,(cthFixed(.within1)065535),C1,,builder call (args listed separately)
E6,e6EstD,estimateE.id,"""scale.fixed.estimate""",U0,,claim id copied into ask
E6,e6EstD,estimateE.wf,wfW,C3,,proof
E6,e6EstD,ct.handle,hFixed,C1,,reference
E6,e6EstD,ct.accuracy,(.within1),C2,,Serves key
E6,e6EstD,ct.lo,0,C2,,Serves key: range
E6,e6EstD,ct.hi,65535,C2,,Serves key: range
E6,E6_distinct,RecX3.need,needW1,C1,,reference
E6,E6_distinct,RecX3.conv,wordConvention,C1,,reference
E6,E6_distinct,RecX3.evs,e6EvsD,C1,,reference
E6,E6_distinct,RecX3.chosen,fixedW1X,C1,,reference
E6,E6_distinct,RecX3.convName,"""word""",U,,Design X table: label only
E6,E6_distinct,RecX3.params,"[""x""]",C2,,Serves key: params
E6,E6_distinct,RecX3.bounds,boundsW1,C3,,Bounds.inside
E6,E6_distinct,RecX3.level,.tested,C2,,Admit at level
E6,E6_distinct,RecX3.allowed,[],C2,,Serves key: env inclusion
E6,E6_distinct,RecX3.fit,E6_fit,C3,,proof
E6,E6_distinct,RecX3.admit,admit_of (e := r2E) ..,C3,,proof
E6,E6_outcome,RecX3.need,needW1,C1,,reference
E6,E6_outcome,RecX3.conv,wordConvention,C1,,reference
E6,E6_outcome,RecX3.evs,e6Evs,C1,,reference
E6,E6_outcome,RecX3.chosen,fixedW1X,C1,,reference
E6,E6_outcome,RecX3.convName,"""word""",U,,Design X table: label only
E6,E6_outcome,RecX3.params,"[""x""]",C2,,Serves key: params
E6,E6_outcome,RecX3.bounds,boundsW1,C3,,Bounds.inside
E6,E6_outcome,RecX3.level,.tested,C2,,Admit at level
E6,E6_outcome,RecX3.allowed,[],C2,,Serves key: env inclusion
E6,E6_outcome,RecX3.need,needW1,C1,,reference
E6,E6_outcome,RecX3.conv,wordConvention,C1,,reference
E6,E6_outcome,RecX3.evs,e6EvsD,C1,,reference
E6,E6_outcome,RecX3.chosen,fixedW1X,C1,,reference
E6,E6_outcome,RecX3.convName,"""word""",U,,Design X table: label only
E6,E6_outcome,RecX3.params,"[""x""]",C2,,Serves key: params
E6,E6_outcome,RecX3.bounds,boundsW1,C3,,Bounds.inside
E6,E6_outcome,RecX3.level,.tested,C2,,Admit at level
E6,E6_outcome,RecX3.allowed,[],C2,,Serves key: env inclusion
E6,E6_outcome,RecX3.need,needW1,C1,,reference
E6,E6_outcome,RecX3.conv,wordConvention,C1,,reference
E6,E6_outcome,RecX3.evs,[e6Est],C1,,reference
E6,E6_outcome,RecX3.chosen,fixedW1X,C1,,reference
E6,E6_outcome,RecX3.convName,"""word""",U,,Design X table: label only
E6,E6_outcome,RecX3.params,"[""x""]",C2,,Serves key: params
E6,E6_outcome,RecX3.bounds,boundsW1,C3,,Bounds.inside
E6,E6_outcome,RecX3.level,.tested,C2,,Admit at level
E6,E6_outcome,RecX3.allowed,[],C2,,Serves key: env inclusion
E6,E6_outcome,RecX3.need,needW1,C1,,reference
E6,E6_outcome,RecX3.conv,wordConvention,C1,,reference
E6,E6_outcome,RecX3.evs,[e6Est],C1,,reference
E6,E6_outcome,RecX3.chosen,fixedW1X,C1,,reference
E6,E6_outcome,RecX3.convName,"""word""",U,,Design X table: label only
E6,E6_outcome,RecX3.params,"[""x""]",C2,,Serves key: params
E6,E6_outcome,RecX3.bounds,boundsW1,C3,,Bounds.inside
E6,E6_outcome,RecX3.level,.proven,C2,,Admit at level
E6,E6_outcome,RecX3.allowed,[],C2,,Serves key: env inclusion
E6,E6_outcome,RecX3.need,needW1,C1,,reference
E6,E6_outcome,RecX3.conv,wordConvention,C1,,reference
E6,E6_outcome,RecX3.evs,[e6EstD],C1,,reference
E6,E6_outcome,RecX3.chosen,fixedW1X,C1,,reference
E6,E6_outcome,RecX3.convName,"""word""",U,,Design X table: label only
E6,E6_outcome,RecX3.params,"[""x""]",C2,,Serves key: params
E6,E6_outcome,RecX3.bounds,boundsW1,C3,,Bounds.inside
E6,E6_outcome,RecX3.level,.tested,C2,,Admit at level
E6,E6_outcome,RecX3.allowed,[],C2,,Serves key: env inclusion
E6,fixedW1X,RecX1.(base),fixedX,C1,,reference
E6,fixedW1X,RecX1.accuracy,.within 1,U,,unread on the core
E6,E6_fit,FitX.covers,proof,C3,,proof
E6,E6_fit,FitX.accuracy,proof,C3,,proof
E6,E6_fit,FitX.site,proof,C3,,proof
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
E7,e7bD,runE.contract,"(cthFixed(.within2)6553693623[""env:b""])",C1,,builder call (args listed separately)
E7,e7bD,runE.id,"""scale.fixed.sampled""",U0,,claim id copied into ask
E7,e7bD,runE.wf,wfW,C3,,proof
E7,e7bD,runE.k,.sampledRun,C2,,proven_kind/estimate_unknown
E7,e7bD,ct.handle,hFixed,C1,,reference
E7,e7bD,ct.accuracy,(.within2),C2,,Serves key
E7,e7bD,ct.lo,65536,C2,,Serves key: range
E7,e7bD,ct.hi,93623,C2,,Serves key: range
E7,e7bD,ct.env,"[""env:b""]",C2,,env_eq; allowed
E7,E7_t1,RecX3.need,needApprox,C1,,reference
E7,E7_t1,RecX3.conv,wordConvention,C1,,reference
E7,E7_t1,RecX3.evs,e7Evs,C1,,reference
E7,E7_t1,RecX3.chosen,fixedX,C1,,reference
E7,E7_t1,RecX3.convName,"""word""",U,,Design X table: label only
E7,E7_t1,RecX3.params,"[""x""]",C2,,Serves key: params
E7,E7_t1,RecX3.bounds,boundsApprox,C3,,Bounds.inside
E7,E7_t1,RecX3.level,.proven,C2,,Admit at level
E7,E7_t1,RecX3.allowed,[],C2,,Serves key: env inclusion
E7,E7_t1,RecX3.fit,"⟨fun _ h => h, rfl, rfl⟩",C3,,proof
E7,E7_t1,RecX3.admit,admit_of (e := r4E) ..,C3,,proof
E7,E7_both,RecX3.need,needT2,C1,,reference
E7,E7_both,RecX3.conv,wordConvention,C1,,reference
E7,E7_both,RecX3.evs,e7Evs,C1,,reference
E7,E7_both,RecX3.chosen,fixedWideX,C1,,reference
E7,E7_both,RecX3.convName,"""word""",U,,Design X table: label only
E7,E7_both,RecX3.params,"[""x""]",C2,,Serves key: params
E7,E7_both,RecX3.bounds,boundsT2,C3,,Bounds.inside
E7,E7_both,RecX3.level,.tested,C2,,Admit at level
E7,E7_both,RecX3.allowed,"[""env:a"", ""env:b""]",C2,,Serves key: env inclusion
E7,E7_both,RecX3.fit,"⟨fun _ h => h.2, rfl, rfl⟩",C3,,proof
E7,E7_both,RecX3.admit,admit_of (e := e7a) ..,C3,,proof
E7,E7_distinct,RecX3.need,needT2,C1,,reference
E7,E7_distinct,RecX3.conv,wordConvention,C1,,reference
E7,E7_distinct,RecX3.evs,e7EvsD,C1,,reference
E7,E7_distinct,RecX3.chosen,fixedWideX,C1,,reference
E7,E7_distinct,RecX3.convName,"""word""",U,,Design X table: label only
E7,E7_distinct,RecX3.params,"[""x""]",C2,,Serves key: params
E7,E7_distinct,RecX3.bounds,boundsT2,C3,,Bounds.inside
E7,E7_distinct,RecX3.level,.tested,C2,,Admit at level
E7,E7_distinct,RecX3.allowed,"[""env:a""]",C2,,Serves key: env inclusion
E7,E7_distinct,RecX3.fit,"⟨fun _ h => h.2, rfl, rfl⟩",C3,,proof
E7,E7_distinct,RecX3.admit,admit_of (e := e7a) ..,C3,,proof
E7,E7_outcome,RecX3.need,needApprox,C1,,reference
E7,E7_outcome,RecX3.conv,wordConvention,C1,,reference
E7,E7_outcome,RecX3.evs,e7Evs,C1,,reference
E7,E7_outcome,RecX3.chosen,fixedX,C1,,reference
E7,E7_outcome,RecX3.convName,"""word""",U,,Design X table: label only
E7,E7_outcome,RecX3.params,"[""x""]",C2,,Serves key: params
E7,E7_outcome,RecX3.bounds,boundsApprox,C3,,Bounds.inside
E7,E7_outcome,RecX3.level,.proven,C2,,Admit at level
E7,E7_outcome,RecX3.allowed,[],C2,,Serves key: env inclusion
E7,E7_outcome,RecX3.need,needT2,C1,,reference
E7,E7_outcome,RecX3.conv,wordConvention,C1,,reference
E7,E7_outcome,RecX3.evs,e7Evs,C1,,reference
E7,E7_outcome,RecX3.chosen,fixedWideX,C1,,reference
E7,E7_outcome,RecX3.convName,"""word""",U,,Design X table: label only
E7,E7_outcome,RecX3.params,"[""x""]",C2,,Serves key: params
E7,E7_outcome,RecX3.bounds,boundsT2,C3,,Bounds.inside
E7,E7_outcome,RecX3.level,.tested,C2,,Admit at level
E7,E7_outcome,RecX3.allowed,[],C2,,Serves key: env inclusion
E7,E7_outcome,RecX3.need,needT2,C1,,reference
E7,E7_outcome,RecX3.conv,wordConvention,C1,,reference
E7,E7_outcome,RecX3.evs,e7Evs,C1,,reference
E7,E7_outcome,RecX3.chosen,fixedWideX,C1,,reference
E7,E7_outcome,RecX3.convName,"""word""",U,,Design X table: label only
E7,E7_outcome,RecX3.params,"[""x""]",C2,,Serves key: params
E7,E7_outcome,RecX3.bounds,boundsT2,C3,,Bounds.inside
E7,E7_outcome,RecX3.level,.tested,C2,,Admit at level
E7,E7_outcome,RecX3.allowed,"[""env:a""]",C2,,Serves key: env inclusion
E7,E7_outcome,RecX3.need,needT2,C1,,reference
E7,E7_outcome,RecX3.conv,wordConvention,C1,,reference
E7,E7_outcome,RecX3.evs,e7Evs,C1,,reference
E7,E7_outcome,RecX3.chosen,fixedWideX,C1,,reference
E7,E7_outcome,RecX3.convName,"""word""",U,,Design X table: label only
E7,E7_outcome,RecX3.params,"[""x""]",C2,,Serves key: params
E7,E7_outcome,RecX3.bounds,boundsT2,C3,,Bounds.inside
E7,E7_outcome,RecX3.level,.tested,C2,,Admit at level
E7,E7_outcome,RecX3.allowed,"[""env:a"", ""env:b""]",C2,,Serves key: env inclusion
E7,E7_outcome,RecX3.need,needT2,C1,,reference
E7,E7_outcome,RecX3.conv,wordConvention,C1,,reference
E7,E7_outcome,RecX3.evs,e7EvsD,C1,,reference
E7,E7_outcome,RecX3.chosen,fixedWideX,C1,,reference
E7,E7_outcome,RecX3.convName,"""word""",U,,Design X table: label only
E7,E7_outcome,RecX3.params,"[""x""]",C2,,Serves key: params
E7,E7_outcome,RecX3.bounds,boundsT2,C3,,Bounds.inside
E7,E7_outcome,RecX3.level,.tested,C2,,Admit at level
E7,E7_outcome,RecX3.allowed,[],C2,,Serves key: env inclusion
E7,E7_outcome,RecX3.need,needT2,C1,,reference
E7,E7_outcome,RecX3.conv,wordConvention,C1,,reference
E7,E7_outcome,RecX3.evs,e7EvsD,C1,,reference
E7,E7_outcome,RecX3.chosen,fixedWideX,C1,,reference
E7,E7_outcome,RecX3.convName,"""word""",U,,Design X table: label only
E7,E7_outcome,RecX3.params,"[""x""]",C2,,Serves key: params
E7,E7_outcome,RecX3.bounds,boundsT2,C3,,Bounds.inside
E7,E7_outcome,RecX3.level,.tested,C2,,Admit at level
E7,E7_outcome,RecX3.allowed,"[""env:a""]",C2,,Serves key: env inclusion
E8,e8_holds,ct.handle,hE8,C1,,reference
E8,e8_holds,ct.accuracy,(.within2),C2,,Serves key
E8,e8_holds,ct.lo,0,C2,,Serves key: range
E8,e8_holds,ct.hi,65535,C2,,Serves key: range
E8,e8E,proofE.contract,(cthE8(.within2)065535),C1,,builder call (args listed separately)
E8,e8E,proofE.id,idF,C1,,reference
E8,e8E,proofE.wf,wfW,C3,,proof
E8,e8E,proofE.hs,e8_holds,C3,,proof
E8,e8E,ct.handle,hE8,C1,,reference
E8,e8E,ct.accuracy,(.within2),C2,,Serves key
E8,e8E,ct.lo,0,C2,,Serves key: range
E8,e8E,ct.hi,65535,C2,,Serves key: range
E8,E8_fourth,RecX3.need,needApprox,C1,,reference
E8,E8_fourth,RecX3.conv,wordConvention,C1,,reference
E8,E8_fourth,RecX3.evs,e8Evs,C1,,reference
E8,E8_fourth,RecX3.chosen,e8X,C1,,reference
E8,E8_fourth,RecX3.convName,"""word""",U,,Design X table: label only
E8,E8_fourth,RecX3.params,"[""x""]",C2,,Serves key: params
E8,E8_fourth,RecX3.bounds,boundsApprox,C3,,Bounds.inside
E8,E8_fourth,RecX3.level,.proven,C2,,Admit at level
E8,E8_fourth,RecX3.allowed,[],C2,,Serves key: env inclusion
E8,E8_fourth,RecX3.fit,"⟨fun _ h => h, rfl, rfl⟩",C3,,proof
E8,E8_fourth,RecX3.admit,admit_of (e := e8E) ..,C3,,proof
E8,E8_outcome,RecX3.need,needApprox,C1,,reference
E8,E8_outcome,RecX3.conv,wordConvention,C1,,reference
E8,E8_outcome,RecX3.evs,e8Evs,C1,,reference
E8,E8_outcome,RecX3.chosen,e8X,C1,,reference
E8,E8_outcome,RecX3.convName,"""word""",U,,Design X table: label only
E8,E8_outcome,RecX3.params,"[""x""]",C2,,Serves key: params
E8,E8_outcome,RecX3.bounds,boundsApprox,C3,,Bounds.inside
E8,E8_outcome,RecX3.level,.proven,C2,,Admit at level
E8,E8_outcome,RecX3.allowed,[],C2,,Serves key: env inclusion
E8,E8_outcome,RecX3.need,needApprox,C1,,reference
E8,E8_outcome,RecX3.conv,wordConvention,C1,,reference
E8,E8_outcome,RecX3.evs,[r4E],C1,,reference
E8,E8_outcome,RecX3.chosen,e8X,C1,,reference
E8,E8_outcome,RecX3.convName,"""word""",U,,Design X table: label only
E8,E8_outcome,RecX3.params,"[""x""]",C2,,Serves key: params
E8,E8_outcome,RecX3.bounds,boundsApprox,C3,,Bounds.inside
E8,E8_outcome,RecX3.level,.proven,C2,,Admit at level
E8,E8_outcome,RecX3.allowed,[],C2,,Serves key: env inclusion
E8,E8_outcome,RecX3.fit,E1_fit,C3,,proof
E8,E8_outcome,RecX3.fit,"⟨fun a (h : a < 65536) => show 7 * a < 2 ^ 32 by omega, rfl, rfl⟩",C3,,proof
E8,E8_outcome,RecX3.fit,"⟨fun _ h => h, rfl, rfl⟩",C3,,proof
E8,E8_outcome,RecX3.admit,admit_of (e := kf1E) ..,C3,,proof
E8,E8_outcome,RecX3.admit,admit_of (e := e5Direct) ..,C3,,proof
E8,E8_outcome,RecX3.admit,admit_of (e := r4E) ..,C3,,proof
E8,e8Subject,subject (literal),"""e8:fixedImpl""",C2,C2*,handle equality
E8,hE8,Handle.subject,e8Subject,C1,,reference
E8,hE8,Handle.run,fixedImpl,C1,,reference
E8,e8X,mkX1.r,fixed,C1,,reference
E8,e8X,mkX1.subject,e8Subject,C1,,reference
E9,E9_outcome,RecX3.need,needApprox,C1,,reference
E9,E9_outcome,RecX3.conv,wordConvention,C1,,reference
E9,E9_outcome,RecX3.evs,[k1e],C1,,reference
E9,E9_outcome,RecX3.chosen,mixedX,C1,,reference
E9,E9_outcome,RecX3.convName,"""word""",U,,Design X table: label only
E9,E9_outcome,RecX3.params,"[""x""]",C2,,Serves key: params
E9,E9_outcome,RecX3.bounds,boundsApprox,C3,,Bounds.inside
E9,E9_outcome,RecX3.level,.tested,C2,,Admit at level
E9,E9_outcome,RecX3.allowed,[],C2,,Serves key: env inclusion
E10,E10_flip,RecX3.need,needFlip,C1,,reference
E10,E10_flip,RecX3.conv,flipConvention,C1,,reference
E10,E10_flip,RecX3.evs,[k6e],C1,,reference
E10,E10_flip,RecX3.chosen,fixedFlipX,C1,,reference
E10,E10_flip,RecX3.convName,"""flip""",U,,Design X table: label only
E10,E10_flip,RecX3.params,"[""x""]",C2,,Serves key: params
E10,E10_flip,RecX3.bounds,boundsFlip,C3,,Bounds.inside
E10,E10_flip,RecX3.level,.tested,C2,,Admit at level
E10,E10_flip,RecX3.allowed,[],C2,,Serves key: env inclusion
E10,E10_flip,RecX3.fit,"⟨fun _ h => h, rfl, rfl⟩",C3,,proof
E10,E10_flip,RecX3.admit,admit_of (e := k6e) ..,C3,,proof
E10,E10_outcome,RecX3.need,needApprox,C1,,reference
E10,E10_outcome,RecX3.conv,wordConvention,C1,,reference
E10,E10_outcome,RecX3.evs,[k6e],C1,,reference
E10,E10_outcome,RecX3.chosen,fixedX,C1,,reference
E10,E10_outcome,RecX3.convName,"""word""",U,,Design X table: label only
E10,E10_outcome,RecX3.params,"[""x""]",C2,,Serves key: params
E10,E10_outcome,RecX3.bounds,boundsApprox,C3,,Bounds.inside
E10,E10_outcome,RecX3.level,.tested,C2,,Admit at level
E10,E10_outcome,RecX3.allowed,[],C2,,Serves key: env inclusion
E10,E10_outcome,RecX3.need,needFlip,C1,,reference
E10,E10_outcome,RecX3.conv,flipConvention,C1,,reference
E10,E10_outcome,RecX3.evs,[k6e],C1,,reference
E10,E10_outcome,RecX3.chosen,fixedFlipX,C1,,reference
E10,E10_outcome,RecX3.convName,"""flip""",U,,Design X table: label only
E10,E10_outcome,RecX3.params,"[""x""]",C2,,Serves key: params
E10,E10_outcome,RecX3.bounds,boundsFlip,C3,,Bounds.inside
E10,E10_outcome,RecX3.level,.tested,C2,,Admit at level
E10,E10_outcome,RecX3.allowed,[],C2,,Serves key: env inclusion
E10,E10_outcome,RecX3.need,needApprox,C1,,reference
E10,E10_outcome,RecX3.conv,flipConvention,C1,,reference
E10,E10_outcome,RecX3.evs,[k6e],C1,,reference
E10,E10_outcome,RecX3.chosen,fixedX,C1,,reference
E10,E10_outcome,RecX3.convName,"""flip""",U,,Design X table: label only
E10,E10_outcome,RecX3.params,"[""x""]",C2,,Serves key: params
E10,E10_outcome,RecX3.bounds,boundsApproxFlip,C3,,Bounds.inside
E10,E10_outcome,RecX3.level,.tested,C2,,Admit at level
E10,E10_outcome,RecX3.allowed,[],C2,,Serves key: env inclusion
E10,fixedFlipX,RecX1.(base),fixedX,C1,,reference
E10,fixedFlipX,RecX1.domain,fun a => 4294901760 ≤ a,U,,unread on the core
E11,E11_adopted,RecX3.need,needFullW2,C1,,reference
E11,E11_adopted,RecX3.conv,wordConvention,C1,,reference
E11,E11_adopted,RecX3.evs,[kf1E],C1,,reference
E11,E11_adopted,RecX3.chosen,splitX,C1,,reference
E11,E11_adopted,RecX3.convName,"""word""",U,,Design X table: label only
E11,E11_adopted,RecX3.params,"[""x""]",C2,,Serves key: params
E11,E11_adopted,RecX3.bounds,boundsFullW2,C3,,Bounds.inside
E11,E11_adopted,RecX3.level,.proven,C2,,Admit at level
E11,E11_adopted,RecX3.allowed,[],C2,,Serves key: env inclusion
E11,E11_adopted,RecX3.fit,"⟨fun _ h => h, rfl, rfl⟩",C3,,proof
E11,E11_adopted,RecX3.admit,admit_of (e := kf1E) ..,C3,,proof
E11,E11_outcome,RecX3.need,needFullW2,C1,,reference
E11,E11_outcome,RecX3.conv,wordConvention,C1,,reference
E11,E11_outcome,RecX3.evs,[kf1E],C1,,reference
E11,E11_outcome,RecX3.chosen,splitX,C1,,reference
E11,E11_outcome,RecX3.convName,"""word""",U,,Design X table: label only
E11,E11_outcome,RecX3.params,"[""x""]",C2,,Serves key: params
E11,E11_outcome,RecX3.bounds,boundsFullW2,C3,,Bounds.inside
E11,E11_outcome,RecX3.level,.proven,C2,,Admit at level
E11,E11_outcome,RecX3.allowed,[],C2,,Serves key: env inclusion
E11,E11_outcome,RecX3.need,needSmall,C1,,reference
E11,E11_outcome,RecX3.conv,wordConvention,C1,,reference
E11,E11_outcome,RecX3.evs,[k1e],C1,,reference
E11,E11_outcome,RecX3.chosen,fixedX,C1,,reference
E11,E11_outcome,RecX3.convName,"""word""",U,,Design X table: label only
E11,E11_outcome,RecX3.params,"[""x""]",C2,,Serves key: params
E11,E11_outcome,RecX3.bounds,boundsSmall,C3,,Bounds.inside
E11,E11_outcome,RecX3.level,.tested,C2,,Admit at level
E11,E11_outcome,RecX3.allowed,[],C2,,Serves key: env inclusion
E12,E12_adopted,RecX3.need,needDirect,C1,,reference
E12,E12_adopted,RecX3.conv,wordConvention,C1,,reference
E12,E12_adopted,RecX3.evs,[e12E],C1,,reference
E12,E12_adopted,RecX3.chosen,directX,C1,,reference
E12,E12_adopted,RecX3.convName,"""word""",U,,Design X table: label only
E12,E12_adopted,RecX3.params,"[""x""]",C2,,Serves key: params
E12,E12_adopted,RecX3.bounds,boundsDirect,C3,,Bounds.inside
E12,E12_adopted,RecX3.level,.proven,C2,,Admit at level
E12,E12_adopted,RecX3.allowed,[],C2,,Serves key: env inclusion
E12,E12_adopted,RecX3.fit,"⟨fun a (h : a ≤ 613566756) => show 7 * a < 2 ^ 32 by omega, rfl, rfl⟩",C3,,proof
E12,E12_adopted,RecX3.admit,admit_of (e := e12E) ..,C3,,proof
E12,E12_no_proof,reqX.need,needFull,C1,,reference
E12,E12_no_proof,reqX.conv,wordConvention,C1,,reference
E12,E12_no_proof,reqX.record,directX,C1,,reference
E12,E12_no_proof,reqX.convName,"""word""",U,,EContract.convName: label only
E12,E12_no_proof,reqX.params,"[""x""]",C2,,Serves key
E12,E12_no_proof,reqX.bounds,boundsFull,C3,,Bounds.inside
E12,E12_no_proof,reqX.allowed,[],C2,,Serves key
E12,E12_outcome,RecX3.need,needDirect,C1,,reference
E12,E12_outcome,RecX3.conv,wordConvention,C1,,reference
E12,E12_outcome,RecX3.evs,[e12E],C1,,reference
E12,E12_outcome,RecX3.chosen,directX,C1,,reference
E12,E12_outcome,RecX3.convName,"""word""",U,,Design X table: label only
E12,E12_outcome,RecX3.params,"[""x""]",C2,,Serves key: params
E12,E12_outcome,RecX3.bounds,boundsDirect,C3,,Bounds.inside
E12,E12_outcome,RecX3.level,.proven,C2,,Admit at level
E12,E12_outcome,RecX3.allowed,[],C2,,Serves key: env inclusion
E12,E12_outcome,RecX3.need,needFull,C1,,reference
E12,E12_outcome,RecX3.conv,wordConvention,C1,,reference
E12,E12_outcome,RecX3.evs,[e12E],C1,,reference
E12,E12_outcome,RecX3.chosen,directX,C1,,reference
E12,E12_outcome,RecX3.convName,"""word""",U,,Design X table: label only
E12,E12_outcome,RecX3.params,"[""x""]",C2,,Serves key: params
E12,E12_outcome,RecX3.bounds,boundsFull,C3,,Bounds.inside
E12,E12_outcome,RecX3.level,.proven,C2,,Admit at level
E12,E12_outcome,RecX3.allowed,[],C2,,Serves key: env inclusion
E12,E12_outcome,reqX.need,needFull,C1,,reference
E12,E12_outcome,reqX.conv,wordConvention,C1,,reference
E12,E12_outcome,reqX.record,directX,C1,,reference
E12,E12_outcome,reqX.convName,"""word""",U,,EContract.convName: label only
E12,E12_outcome,reqX.params,"[""x""]",C2,,Serves key
E12,E12_outcome,reqX.bounds,boundsFull,C3,,Bounds.inside
E12,E12_outcome,reqX.allowed,[],C2,,Serves key
E12,E12_outcome,reqX.need,needFull,C1,,reference
E12,E12_outcome,reqX.conv,wordConvention,C1,,reference
E12,E12_outcome,reqX.record,directX,C1,,reference
E12,E12_outcome,reqX.convName,"""word""",U,,EContract.convName: label only
E12,E12_outcome,reqX.params,"[""x""]",C2,,Serves key
E12,E12_outcome,reqX.bounds,boundsFull,C3,,Bounds.inside
E12,E12_outcome,reqX.allowed,[],C2,,Serves key
E12,e12E,Evid,e5Direct,C1,,reference
```
