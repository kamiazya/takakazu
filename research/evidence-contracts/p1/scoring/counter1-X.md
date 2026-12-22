# Counter 1, design X

## Per-example totals

example | written values | U | U0 | U+U0 | C2*
---|---|---|---|---|---
E1 | 27 | 2 | 0 | 2 | 0
E2 | 64 | 7 | 0 | 7 | 1
E3 | 78 | 9 | 0 | 9 | 0
E4 | 70 | 7 | 0 | 7 | 1
E5 | 109 | 10 | 0 | 10 | 0
E6 | 77 | 7 | 1 | 8 | 0
E7 | 112 | 9 | 1 | 10 | 0
E8 | 46 | 3 | 0 | 3 | 1
E9 | 9 | 1 | 0 | 1 | 0
E10 | 40 | 5 | 0 | 5 | 0
E11 | 29 | 3 | 0 | 3 | 0
E12 | 51 | 6 | 0 | 6 | 0
total | 712 | 69 | 2 | 71 | 3

## Conventions

- Every textual occurrence in a section counts, including Adoption arguments repeated in theorem statements and reqX/reqY calls.
- Need and Bounds literals (product records) are not listed. C3 proof terms are listed once per field per declaration.
- `bounds*` = the named Bounds value for that need.
- C2* only on hand-written subject literals.

## Rows

```
example;declaration;field;value;class;basis
E1;E1_fit;FitX.need;needFull;C1;reference by name / definition
E1;E1_fit;FitX.c;splitX;C1;reference by name / definition
E1;E1_fit;FitX.covers;(proof);C3;proof term
E1;E1_fit;FitX.accuracy;(proof);C3;proof term
E1;E1_fit;FitX.site;(proof);C3;proof term
E1;E1_adopted;Adoption.need;needFull;C1;reference by name / definition
E1;E1_adopted;Adoption.conv;wordConvention;C1;reference by name / definition
E1;E1_adopted;Adoption.chosen;splitX;C1;reference by name / definition
E1;E1_adopted;Adoption.evs;[kf1E];C1;reference by name / definition
E1;E1_adopted;Adoption.convName;"word";U;RecX3.convName: label only
E1;E1_adopted;Adoption.params;["x"];C2;params: Serves key
E1;E1_adopted;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E1;E1_adopted;Adoption.level;.proven;C2;level: Admit
E1;E1_adopted;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E1;E1_adopted;fit;(proof);C3;proof term
E1;E1_adopted;admit;(proof);C3;proof term
E1;E1_outcome;Adoption.need;needFull;C1;reference by name / definition
E1;E1_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E1;E1_outcome;Adoption.chosen;splitX;C1;reference by name / definition
E1;E1_outcome;Adoption.evs;[kf1E];C1;reference by name / definition
E1;E1_outcome;Adoption.convName;"word";U;RecX3.convName: label only
E1;E1_outcome;Adoption.params;["x"];C2;params: Serves key
E1;E1_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E1;E1_outcome;Adoption.level;.proven;C2;level: Admit
E1;E1_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E1;E1_outcome;subX.r;split;C1;reference by name / definition
E1;E1_outcome;subX.subject;splitSubject;C1;reference by name / definition
E2;mulThirdSubject;RecX1.subject (literal);"e2:mulThird";C2*;handle equality
E2;mulThirdC;RecX1.name;"mulThird";U;RecX1.name
E2;mulThirdC;RecX1.site;.rust;C2;FitX.site
E2;mulThirdC;RecX1.subject;mulThirdSubject;C1;reference by name / definition
E2;mulThirdC;RecX1.claim;e2Claim;C1;reference by name / definition
E2;mulThirdC;RecX1.domain;needBinade.space;C1;reference by name / definition
E2;mulThirdC;RecX1.impl;mulThird;C1;reference by name / definition
E2;mulThirdC;RecX1.accuracy;.within 1;U;RecX1.accuracy unread on core
E2;binadeFit;FitX.need;needBinade;C1;reference by name / definition
E2;binadeFit;FitX.c;mulThirdC;C1;reference by name / definition
E2;binadeFit;FitX.covers;(proof);C3;proof term
E2;binadeFit;FitX.accuracy;(proof);C3;proof term
E2;binadeFit;FitX.site;(proof);C3;proof term
E2;e2Contract;EContract.handle.subject;mulThirdSubject;C1;reference by name / definition
E2;e2Contract;EContract.handle.run;mulThird;C1;reference by name / definition
E2;e2Contract;EContract.conv;f32Convention;C1;reference by name / definition
E2;e2Contract;EContract.env;[toolCompiled];C1;reference by name / definition
E2;e2Contract;EContract.convName;"f32";U;convName label only
E2;e2Contract;EContract.errorDef;.model;C2;Serves key
E2;e2Contract;EContract.accuracy;.within 1;C2;Serves key
E2;e2Contract;EContract.params;["x"];C2;Serves key
E2;e2Contract;EContract.range;[0x3F800000..0x3FFFFFFF];C2;Serves key
E2;e2Contract_wf;WF;(proof);C3;proof term
E2;e2E;runG.c;e2Contract;C1;reference by name / definition
E2;e2E;runG.id;e2Claim;C1;reference by name / definition
E2;e2E;runG.hwf;(proof);C3;proof term
E2;E2_refused;Adoption.need;needBinade;C1;reference by name / definition
E2;E2_refused;Adoption.conv;f32Convention;C1;reference by name / definition
E2;E2_refused;Adoption.chosen;mulThirdC;C1;reference by name / definition
E2;E2_refused;Adoption.evs;[e2E];C1;reference by name / definition
E2;E2_refused;Adoption.convName;"f32";U;RecX3.convName: label only
E2;E2_refused;Adoption.params;["x"];C2;params: Serves key
E2;E2_refused;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E2;E2_refused;Adoption.level;.tested;C2;level: Admit
E2;E2_refused;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E2;E2_adopted;Adoption.need;needBinade;C1;reference by name / definition
E2;E2_adopted;Adoption.conv;f32Convention;C1;reference by name / definition
E2;E2_adopted;Adoption.chosen;mulThirdC;C1;reference by name / definition
E2;E2_adopted;Adoption.evs;[e2E];C1;reference by name / definition
E2;E2_adopted;Adoption.convName;"f32";U;RecX3.convName: label only
E2;E2_adopted;Adoption.params;["x"];C2;params: Serves key
E2;E2_adopted;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E2;E2_adopted;Adoption.level;.tested;C2;level: Admit
E2;E2_adopted;Adoption.allowed;[toolCompiled];C2;allowed: Serves key env inclusion
E2;E2_adopted;fit;(proof);C3;proof term
E2;E2_adopted;admit;(proof);C3;proof term
E2;E2_outcome;Adoption.need;needBinade;C1;reference by name / definition
E2;E2_outcome;Adoption.conv;f32Convention;C1;reference by name / definition
E2;E2_outcome;Adoption.chosen;mulThirdC;C1;reference by name / definition
E2;E2_outcome;Adoption.evs;[e2E];C1;reference by name / definition
E2;E2_outcome;Adoption.convName;"f32";U;RecX3.convName: label only
E2;E2_outcome;Adoption.params;["x"];C2;params: Serves key
E2;E2_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E2;E2_outcome;Adoption.level;.tested;C2;level: Admit
E2;E2_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E2;E2_outcome;Adoption.need;needBinade;C1;reference by name / definition
E2;E2_outcome;Adoption.conv;f32Convention;C1;reference by name / definition
E2;E2_outcome;Adoption.chosen;mulThirdC;C1;reference by name / definition
E2;E2_outcome;Adoption.evs;[e2E];C1;reference by name / definition
E2;E2_outcome;Adoption.convName;"f32";U;RecX3.convName: label only
E2;E2_outcome;Adoption.params;["x"];C2;params: Serves key
E2;E2_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E2;E2_outcome;Adoption.level;.tested;C2;level: Admit
E2;E2_outcome;Adoption.allowed;[toolCompiled];C2;allowed: Serves key env inclusion
E3;fixedT3X;RecX1 base;fixedX;C1;reference by name / definition
E3;fixedT3X;RecX1.domain;fun a => a <= 93624;U;RecX1.domain unread on core
E3;E3_t1;Adoption.need;needApprox;C1;reference by name / definition
E3;E3_t1;Adoption.conv;wordConvention;C1;reference by name / definition
E3;E3_t1;Adoption.chosen;fixedX;C1;reference by name / definition
E3;E3_t1;Adoption.evs;r5Evs;C1;reference by name / definition
E3;E3_t1;Adoption.convName;"word";U;RecX3.convName: label only
E3;E3_t1;Adoption.params;["x"];C2;params: Serves key
E3;E3_t1;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E3;E3_t1;Adoption.level;.proven;C2;level: Admit
E3;E3_t1;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E3;E3_t1;fit;(proof);C3;proof term
E3;E3_t1;admit;(proof);C3;proof term
E3;E3_t2;Adoption.need;needT2;C1;reference by name / definition
E3;E3_t2;Adoption.conv;wordConvention;C1;reference by name / definition
E3;E3_t2;Adoption.chosen;fixedWideX;C1;reference by name / definition
E3;E3_t2;Adoption.evs;r5Evs;C1;reference by name / definition
E3;E3_t2;Adoption.convName;"word";U;RecX3.convName: label only
E3;E3_t2;Adoption.params;["x"];C2;params: Serves key
E3;E3_t2;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E3;E3_t2;Adoption.level;.tested;C2;level: Admit
E3;E3_t2;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E3;E3_t2;fit;(proof);C3;proof term
E3;E3_t2;admit;(proof);C3;proof term
E3;E3_t2_proven;Adoption.need;needT2;C1;reference by name / definition
E3;E3_t2_proven;Adoption.conv;wordConvention;C1;reference by name / definition
E3;E3_t2_proven;Adoption.chosen;fixedWideX;C1;reference by name / definition
E3;E3_t2_proven;Adoption.evs;r5Evs;C1;reference by name / definition
E3;E3_t2_proven;Adoption.convName;"word";U;RecX3.convName: label only
E3;E3_t2_proven;Adoption.params;["x"];C2;params: Serves key
E3;E3_t2_proven;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E3;E3_t2_proven;Adoption.level;.proven;C2;level: Admit
E3;E3_t2_proven;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E3;E3_t3;Adoption.need;needT3;C1;reference by name / definition
E3;E3_t3;Adoption.conv;wordConvention;C1;reference by name / definition
E3;E3_t3;Adoption.chosen;fixedT3X;C1;reference by name / definition
E3;E3_t3;Adoption.evs;r5Evs;C1;reference by name / definition
E3;E3_t3;Adoption.convName;"word";U;RecX3.convName: label only
E3;E3_t3;Adoption.params;["x"];C2;params: Serves key
E3;E3_t3;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E3;E3_t3;Adoption.level;.tested;C2;level: Admit
E3;E3_t3;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E3;E3_outcome;Adoption.need;needApprox;C1;reference by name / definition
E3;E3_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E3;E3_outcome;Adoption.chosen;fixedX;C1;reference by name / definition
E3;E3_outcome;Adoption.evs;r5Evs;C1;reference by name / definition
E3;E3_outcome;Adoption.convName;"word";U;RecX3.convName: label only
E3;E3_outcome;Adoption.params;["x"];C2;params: Serves key
E3;E3_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E3;E3_outcome;Adoption.level;.proven;C2;level: Admit
E3;E3_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E3;E3_outcome;Adoption.need;needT2;C1;reference by name / definition
E3;E3_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E3;E3_outcome;Adoption.chosen;fixedWideX;C1;reference by name / definition
E3;E3_outcome;Adoption.evs;r5Evs;C1;reference by name / definition
E3;E3_outcome;Adoption.convName;"word";U;RecX3.convName: label only
E3;E3_outcome;Adoption.params;["x"];C2;params: Serves key
E3;E3_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E3;E3_outcome;Adoption.level;.tested;C2;level: Admit
E3;E3_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E3;E3_outcome;Adoption.need;needT2;C1;reference by name / definition
E3;E3_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E3;E3_outcome;Adoption.chosen;fixedWideX;C1;reference by name / definition
E3;E3_outcome;Adoption.evs;r5Evs;C1;reference by name / definition
E3;E3_outcome;Adoption.convName;"word";U;RecX3.convName: label only
E3;E3_outcome;Adoption.params;["x"];C2;params: Serves key
E3;E3_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E3;E3_outcome;Adoption.level;.proven;C2;level: Admit
E3;E3_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E3;E3_outcome;Adoption.need;needT3;C1;reference by name / definition
E3;E3_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E3;E3_outcome;Adoption.chosen;fixedT3X;C1;reference by name / definition
E3;E3_outcome;Adoption.evs;r5Evs;C1;reference by name / definition
E3;E3_outcome;Adoption.convName;"word";U;RecX3.convName: label only
E3;E3_outcome;Adoption.params;["x"];C2;params: Serves key
E3;E3_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E3;E3_outcome;Adoption.level;.tested;C2;level: Admit
E3;E3_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E4;hostSubject;RecX1.subject (literal);"e4:hostMulThird";C2*;handle equality
E4;hostC;RecX1 base;mulThirdC;C1;reference by name / definition
E4;hostC;RecX1.subject;hostSubject;C1;reference by name / definition
E4;hostC;RecX1.impl;hostMulThird;C1;reference by name / definition
E4;hostC;RecX1.name;"hostMulThird";U;RecX1.name
E4;hostFit;FitX.need;needBinade;C1;reference by name / definition
E4;hostFit;FitX.c;hostC;C1;reference by name / definition
E4;hostFit;FitX.covers;(proof);C3;proof term
E4;hostFit;FitX.accuracy;(proof);C3;proof term
E4;hostFit;FitX.site;(proof);C3;proof term
E4;e4Contract;EContract.handle.subject;hostSubject;C1;reference by name / definition
E4;e4Contract;EContract.handle.run;hostMulThird;C1;reference by name / definition
E4;e4Contract;EContract.conv;f32Convention;C1;reference by name / definition
E4;e4Contract;EContract.env;[envFloat32];C1;reference by name / definition
E4;e4Contract;EContract.convName;"f32";U;convName label only
E4;e4Contract;EContract.errorDef;.model;C2;Serves key
E4;e4Contract;EContract.accuracy;.within 1;C2;Serves key
E4;e4Contract;EContract.params;["x"];C2;Serves key
E4;e4Contract;EContract.range;[0x3F800000..0x3FFFFFFF];C2;Serves key
E4;e4Contract_wf;WF;(proof);C3;proof term
E4;e4E;runG.c;e4Contract;C1;reference by name / definition
E4;e4E;runG.id;e2Claim;C1;reference by name / definition
E4;e4E;runG.hwf;(proof);C3;proof term
E4;E4_adopted;Adoption.need;needBinade;C1;reference by name / definition
E4;E4_adopted;Adoption.conv;f32Convention;C1;reference by name / definition
E4;E4_adopted;Adoption.chosen;hostC;C1;reference by name / definition
E4;E4_adopted;Adoption.evs;[e4E];C1;reference by name / definition
E4;E4_adopted;Adoption.convName;"f32";U;RecX3.convName: label only
E4;E4_adopted;Adoption.params;["x"];C2;params: Serves key
E4;E4_adopted;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E4;E4_adopted;Adoption.level;.tested;C2;level: Admit
E4;E4_adopted;Adoption.allowed;[envFloat32];C2;allowed: Serves key env inclusion
E4;E4_adopted;fit;(proof);C3;proof term
E4;E4_adopted;admit;(proof);C3;proof term
E4;E4_outcome;Adoption.need;needBinade;C1;reference by name / definition
E4;E4_outcome;Adoption.conv;f32Convention;C1;reference by name / definition
E4;E4_outcome;Adoption.chosen;hostC;C1;reference by name / definition
E4;E4_outcome;Adoption.evs;[e4E];C1;reference by name / definition
E4;E4_outcome;Adoption.convName;"f32";U;RecX3.convName: label only
E4;E4_outcome;Adoption.params;["x"];C2;params: Serves key
E4;E4_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E4;E4_outcome;Adoption.level;.tested;C2;level: Admit
E4;E4_outcome;Adoption.allowed;[toolCompiled];C2;allowed: Serves key env inclusion
E4;E4_outcome;Adoption.need;needBinade;C1;reference by name / definition
E4;E4_outcome;Adoption.conv;f32Convention;C1;reference by name / definition
E4;E4_outcome;Adoption.chosen;hostC;C1;reference by name / definition
E4;E4_outcome;Adoption.evs;[e4E];C1;reference by name / definition
E4;E4_outcome;Adoption.convName;"f32";U;RecX3.convName: label only
E4;E4_outcome;Adoption.params;["x"];C2;params: Serves key
E4;E4_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E4;E4_outcome;Adoption.level;.tested;C2;level: Admit
E4;E4_outcome;Adoption.allowed;[envFloat32];C2;allowed: Serves key env inclusion
E4;E4_outcome;Adoption.need;needBinade;C1;reference by name / definition
E4;E4_outcome;Adoption.conv;f32Convention;C1;reference by name / definition
E4;E4_outcome;Adoption.chosen;mulThirdC;C1;reference by name / definition
E4;E4_outcome;Adoption.evs;[e4E];C1;reference by name / definition
E4;E4_outcome;Adoption.convName;"f32";U;RecX3.convName: label only
E4;E4_outcome;Adoption.params;["x"];C2;params: Serves key
E4;E4_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E4;E4_outcome;Adoption.level;.tested;C2;level: Admit
E4;E4_outcome;Adoption.allowed;[envFloat32, toolCompiled];C2;allowed: Serves key env inclusion
E4;E4_outcome;Adoption.need;needBinade;C1;reference by name / definition
E4;E4_outcome;Adoption.conv;f32Convention;C1;reference by name / definition
E4;E4_outcome;Adoption.chosen;hostC;C1;reference by name / definition
E4;E4_outcome;Adoption.evs;[e2E];C1;reference by name / definition
E4;E4_outcome;Adoption.convName;"f32";U;RecX3.convName: label only
E4;E4_outcome;Adoption.params;["x"];C2;params: Serves key
E4;E4_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E4;E4_outcome;Adoption.level;.tested;C2;level: Admit
E4;E4_outcome;Adoption.allowed;[envFloat32, toolCompiled];C2;allowed: Serves key env inclusion
E5;directX;mkX1.r;direct;C1;reference by name / definition
E5;directX;mkX1.subject;directSubject;C1;reference by name / definition
E5;e5Direct;ct.handle;hDirect;C1;reference by name / definition
E5;e5Direct;ct.accuracy;.exact;C2;interval/accuracy in evidence: Serves key
E5;e5Direct;ct.lo;0;C2;interval/accuracy in evidence: Serves key
E5;e5Direct;ct.hi;613566756;C2;interval/accuracy in evidence: Serves key
E5;e5Direct;proofE.id;idD;C1;reference by name / definition
E5;e5Direct;proofE.hwf;(proof);C3;proof term
E5;e5Direct;proofE.hs;(proof);C3;proof term
E5;e5Evs;evs;[e5Direct, kf1E, r4E];C1;reference by name / definition
E5;E5_split;Adoption.need;needFull;C1;reference by name / definition
E5;E5_split;Adoption.conv;wordConvention;C1;reference by name / definition
E5;E5_split;Adoption.chosen;splitX;C1;reference by name / definition
E5;E5_split;Adoption.evs;e5Evs;C1;reference by name / definition
E5;E5_split;Adoption.convName;"word";U;RecX3.convName: label only
E5;E5_split;Adoption.params;["x"];C2;params: Serves key
E5;E5_split;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E5;E5_split;Adoption.level;.proven;C2;level: Admit
E5;E5_split;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E5;E5_split;fit;(proof);C3;proof term
E5;E5_split;admit;(proof);C3;proof term
E5;E5_direct;Adoption.need;needSmall;C1;reference by name / definition
E5;E5_direct;Adoption.conv;wordConvention;C1;reference by name / definition
E5;E5_direct;Adoption.chosen;directX;C1;reference by name / definition
E5;E5_direct;Adoption.evs;e5Evs;C1;reference by name / definition
E5;E5_direct;Adoption.convName;"word";U;RecX3.convName: label only
E5;E5_direct;Adoption.params;["x"];C2;params: Serves key
E5;E5_direct;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E5;E5_direct;Adoption.level;.proven;C2;level: Admit
E5;E5_direct;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E5;E5_direct;fit;(proof);C3;proof term
E5;E5_direct;admit;(proof);C3;proof term
E5;E5_fixed;Adoption.need;needApprox;C1;reference by name / definition
E5;E5_fixed;Adoption.conv;wordConvention;C1;reference by name / definition
E5;E5_fixed;Adoption.chosen;fixedX;C1;reference by name / definition
E5;E5_fixed;Adoption.evs;e5Evs;C1;reference by name / definition
E5;E5_fixed;Adoption.convName;"word";U;RecX3.convName: label only
E5;E5_fixed;Adoption.params;["x"];C2;params: Serves key
E5;E5_fixed;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E5;E5_fixed;Adoption.level;.proven;C2;level: Admit
E5;E5_fixed;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E5;E5_fixed;fit;(proof);C3;proof term
E5;E5_fixed;admit;(proof);C3;proof term
E5;E5_fixedRun;Adoption.need;needApprox;C1;reference by name / definition
E5;E5_fixedRun;Adoption.conv;wordConvention;C1;reference by name / definition
E5;E5_fixedRun;Adoption.chosen;fixedX;C1;reference by name / definition
E5;E5_fixedRun;Adoption.evs;[k1e];C1;reference by name / definition
E5;E5_fixedRun;Adoption.convName;"word";U;RecX3.convName: label only
E5;E5_fixedRun;Adoption.params;["x"];C2;params: Serves key
E5;E5_fixedRun;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E5;E5_fixedRun;Adoption.level;.tested;C2;level: Admit
E5;E5_fixedRun;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E5;E5_fixedRun;fit;(proof);C3;proof term
E5;E5_fixedRun;admit;(proof);C3;proof term
E5;E5Outcomes;Adoption.need;needFull;C1;reference by name / definition
E5;E5Outcomes;Adoption.conv;wordConvention;C1;reference by name / definition
E5;E5Outcomes;Adoption.chosen;splitX;C1;reference by name / definition
E5;E5Outcomes;Adoption.evs;evs;C1;reference by name / definition
E5;E5Outcomes;Adoption.convName;"word";U;RecX3.convName: label only
E5;E5Outcomes;Adoption.params;["x"];C2;params: Serves key
E5;E5Outcomes;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E5;E5Outcomes;Adoption.level;.proven;C2;level: Admit
E5;E5Outcomes;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E5;E5Outcomes;Adoption.need;needSmall;C1;reference by name / definition
E5;E5Outcomes;Adoption.conv;wordConvention;C1;reference by name / definition
E5;E5Outcomes;Adoption.chosen;directX;C1;reference by name / definition
E5;E5Outcomes;Adoption.evs;evs;C1;reference by name / definition
E5;E5Outcomes;Adoption.convName;"word";U;RecX3.convName: label only
E5;E5Outcomes;Adoption.params;["x"];C2;params: Serves key
E5;E5Outcomes;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E5;E5Outcomes;Adoption.level;.proven;C2;level: Admit
E5;E5Outcomes;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E5;E5Outcomes;Adoption.need;needFull;C1;reference by name / definition
E5;E5Outcomes;Adoption.conv;wordConvention;C1;reference by name / definition
E5;E5Outcomes;Adoption.chosen;directX;C1;reference by name / definition
E5;E5Outcomes;Adoption.evs;evs;C1;reference by name / definition
E5;E5Outcomes;Adoption.convName;"word";U;RecX3.convName: label only
E5;E5Outcomes;Adoption.params;["x"];C2;params: Serves key
E5;E5Outcomes;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E5;E5Outcomes;Adoption.level;.proven;C2;level: Admit
E5;E5Outcomes;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E5;E5Outcomes;Adoption.need;needApprox;C1;reference by name / definition
E5;E5Outcomes;Adoption.conv;wordConvention;C1;reference by name / definition
E5;E5Outcomes;Adoption.chosen;fixedX;C1;reference by name / definition
E5;E5Outcomes;Adoption.evs;evs;C1;reference by name / definition
E5;E5Outcomes;Adoption.convName;"word";U;RecX3.convName: label only
E5;E5Outcomes;Adoption.params;["x"];C2;params: Serves key
E5;E5Outcomes;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E5;E5Outcomes;Adoption.level;.proven;C2;level: Admit
E5;E5Outcomes;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E5;E5_outcome;E5Outcomes.evs;e5Evs;C1;reference by name / definition
E5;E5_outcome;Adoption.need;needApprox;C1;reference by name / definition
E5;E5_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E5;E5_outcome;Adoption.chosen;fixedX;C1;reference by name / definition
E5;E5_outcome;Adoption.evs;[k1e];C1;reference by name / definition
E5;E5_outcome;Adoption.convName;"word";U;RecX3.convName: label only
E5;E5_outcome;Adoption.params;["x"];C2;params: Serves key
E5;E5_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E5;E5_outcome;Adoption.level;.proven;C2;level: Admit
E5;E5_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E5;E5_outcome;Adoption.need;needApprox;C1;reference by name / definition
E5;E5_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E5;E5_outcome;Adoption.chosen;fixedX;C1;reference by name / definition
E5;E5_outcome;Adoption.evs;[k1e];C1;reference by name / definition
E5;E5_outcome;Adoption.convName;"word";U;RecX3.convName: label only
E5;E5_outcome;Adoption.params;["x"];C2;params: Serves key
E5;E5_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E5;E5_outcome;Adoption.level;.tested;C2;level: Admit
E5;E5_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E6;fixedW1X;RecX1 base;fixedX;C1;reference by name / definition
E6;fixedW1X;RecX1.accuracy;.within 1;U;RecX1.accuracy unread on core
E6;e6Est;ct.handle;hFixed;C1;reference by name / definition
E6;e6Est;ct.accuracy;.within 1;C2;interval/accuracy in evidence: Serves key
E6;e6Est;ct.lo;0;C2;interval/accuracy in evidence: Serves key
E6;e6Est;ct.hi;65535;C2;interval/accuracy in evidence: Serves key
E6;e6Est;estimateE.id;idF;C1;reference by name / definition
E6;e6Est;estimateE.hwf;(proof);C3;proof term
E6;e6Evs;evs;[r4E, r2E, e6Est];C1;reference by name / definition
E6;e6EstD;ct.handle;hFixed;C1;reference by name / definition
E6;e6EstD;ct.accuracy;.within 1;C2;interval/accuracy in evidence: Serves key
E6;e6EstD;ct.lo;0;C2;interval/accuracy in evidence: Serves key
E6;e6EstD;ct.hi;65535;C2;interval/accuracy in evidence: Serves key
E6;e6EstD;estimateE.id;"scale.fixed.estimate";U0;claim id string in evidence
E6;e6EstD;estimateE.hwf;(proof);C3;proof term
E6;e6EvsD;evs;[r4E, r2E, e6EstD];C1;reference by name / definition
E6;E6_fit;FitX.need;needW1;C1;reference by name / definition
E6;E6_fit;FitX.c;fixedW1X;C1;reference by name / definition
E6;E6_fit;FitX.covers;(proof);C3;proof term
E6;E6_fit;FitX.accuracy;(proof);C3;proof term
E6;E6_fit;FitX.site;(proof);C3;proof term
E6;E6_distinct;Adoption.need;needW1;C1;reference by name / definition
E6;E6_distinct;Adoption.conv;wordConvention;C1;reference by name / definition
E6;E6_distinct;Adoption.chosen;fixedW1X;C1;reference by name / definition
E6;E6_distinct;Adoption.evs;e6EvsD;C1;reference by name / definition
E6;E6_distinct;Adoption.convName;"word";U;RecX3.convName: label only
E6;E6_distinct;Adoption.params;["x"];C2;params: Serves key
E6;E6_distinct;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E6;E6_distinct;Adoption.level;.tested;C2;level: Admit
E6;E6_distinct;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E6;E6_distinct;fit;(proof);C3;proof term
E6;E6_distinct;admit;(proof);C3;proof term
E6;E6_outcome;Adoption.need;needW1;C1;reference by name / definition
E6;E6_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E6;E6_outcome;Adoption.chosen;fixedW1X;C1;reference by name / definition
E6;E6_outcome;Adoption.evs;e6Evs;C1;reference by name / definition
E6;E6_outcome;Adoption.convName;"word";U;RecX3.convName: label only
E6;E6_outcome;Adoption.params;["x"];C2;params: Serves key
E6;E6_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E6;E6_outcome;Adoption.level;.tested;C2;level: Admit
E6;E6_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E6;E6_outcome;Adoption.need;needW1;C1;reference by name / definition
E6;E6_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E6;E6_outcome;Adoption.chosen;fixedW1X;C1;reference by name / definition
E6;E6_outcome;Adoption.evs;e6EvsD;C1;reference by name / definition
E6;E6_outcome;Adoption.convName;"word";U;RecX3.convName: label only
E6;E6_outcome;Adoption.params;["x"];C2;params: Serves key
E6;E6_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E6;E6_outcome;Adoption.level;.tested;C2;level: Admit
E6;E6_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E6;E6_outcome;Adoption.need;needW1;C1;reference by name / definition
E6;E6_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E6;E6_outcome;Adoption.chosen;fixedW1X;C1;reference by name / definition
E6;E6_outcome;Adoption.evs;[e6Est];C1;reference by name / definition
E6;E6_outcome;Adoption.convName;"word";U;RecX3.convName: label only
E6;E6_outcome;Adoption.params;["x"];C2;params: Serves key
E6;E6_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E6;E6_outcome;Adoption.level;.tested;C2;level: Admit
E6;E6_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E6;E6_outcome;Adoption.need;needW1;C1;reference by name / definition
E6;E6_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E6;E6_outcome;Adoption.chosen;fixedW1X;C1;reference by name / definition
E6;E6_outcome;Adoption.evs;[e6Est];C1;reference by name / definition
E6;E6_outcome;Adoption.convName;"word";U;RecX3.convName: label only
E6;E6_outcome;Adoption.params;["x"];C2;params: Serves key
E6;E6_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E6;E6_outcome;Adoption.level;.proven;C2;level: Admit
E6;E6_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E6;E6_outcome;Adoption.need;needW1;C1;reference by name / definition
E6;E6_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E6;E6_outcome;Adoption.chosen;fixedW1X;C1;reference by name / definition
E6;E6_outcome;Adoption.evs;[e6EstD];C1;reference by name / definition
E6;E6_outcome;Adoption.convName;"word";U;RecX3.convName: label only
E6;E6_outcome;Adoption.params;["x"];C2;params: Serves key
E6;E6_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E6;E6_outcome;Adoption.level;.tested;C2;level: Admit
E6;E6_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E7;e7a;ct.handle;hFixed;C1;reference by name / definition
E7;e7a;ct.accuracy;.within 2;C2;interval/accuracy in evidence: Serves key
E7;e7a;ct.lo;65536;C2;interval/accuracy in evidence: Serves key
E7;e7a;ct.hi;93623;C2;interval/accuracy in evidence: Serves key
E7;e7a;ct.env;["env:a"];C2;assumption name: env_eq
E7;e7a;runE.id;idF;C1;reference by name / definition
E7;e7a;runE.hwf;(proof);C3;proof term
E7;e7b;ct.handle;hFixed;C1;reference by name / definition
E7;e7b;ct.accuracy;.within 2;C2;interval/accuracy in evidence: Serves key
E7;e7b;ct.lo;65536;C2;interval/accuracy in evidence: Serves key
E7;e7b;ct.hi;93623;C2;interval/accuracy in evidence: Serves key
E7;e7b;ct.env;["env:b"];C2;assumption name: env_eq
E7;e7b;runE.id;idF;C1;reference by name / definition
E7;e7b;runE.hwf;(proof);C3;proof term
E7;e7b;runE.k;.sampledRun;C2;Kind: proven_kind/estimate_unknown
E7;e7Evs;evs;[r4E, e7a, e7b];C1;reference by name / definition
E7;e7bD;ct.handle;hFixed;C1;reference by name / definition
E7;e7bD;ct.accuracy;.within 2;C2;interval/accuracy in evidence: Serves key
E7;e7bD;ct.lo;65536;C2;interval/accuracy in evidence: Serves key
E7;e7bD;ct.hi;93623;C2;interval/accuracy in evidence: Serves key
E7;e7bD;ct.env;["env:b"];C2;assumption name: env_eq
E7;e7bD;runE.id;"scale.fixed.sampled";U0;claim id string in evidence
E7;e7bD;runE.hwf;(proof);C3;proof term
E7;e7bD;runE.k;.sampledRun;C2;Kind: proven_kind/estimate_unknown
E7;e7EvsD;evs;[r4E, e7a, e7bD];C1;reference by name / definition
E7;E7_t1;Adoption.need;needApprox;C1;reference by name / definition
E7;E7_t1;Adoption.conv;wordConvention;C1;reference by name / definition
E7;E7_t1;Adoption.chosen;fixedX;C1;reference by name / definition
E7;E7_t1;Adoption.evs;e7Evs;C1;reference by name / definition
E7;E7_t1;Adoption.convName;"word";U;RecX3.convName: label only
E7;E7_t1;Adoption.params;["x"];C2;params: Serves key
E7;E7_t1;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E7;E7_t1;Adoption.level;.proven;C2;level: Admit
E7;E7_t1;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E7;E7_t1;fit;(proof);C3;proof term
E7;E7_t1;admit;(proof);C3;proof term
E7;E7_both;Adoption.need;needT2;C1;reference by name / definition
E7;E7_both;Adoption.conv;wordConvention;C1;reference by name / definition
E7;E7_both;Adoption.chosen;fixedWideX;C1;reference by name / definition
E7;E7_both;Adoption.evs;e7Evs;C1;reference by name / definition
E7;E7_both;Adoption.convName;"word";U;RecX3.convName: label only
E7;E7_both;Adoption.params;["x"];C2;params: Serves key
E7;E7_both;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E7;E7_both;Adoption.level;.tested;C2;level: Admit
E7;E7_both;Adoption.allowed;["env:a","env:b"];C2;allowed: Serves key env inclusion
E7;E7_both;fit;(proof);C3;proof term
E7;E7_both;admit;(proof);C3;proof term
E7;E7_distinct;Adoption.need;needT2;C1;reference by name / definition
E7;E7_distinct;Adoption.conv;wordConvention;C1;reference by name / definition
E7;E7_distinct;Adoption.chosen;fixedWideX;C1;reference by name / definition
E7;E7_distinct;Adoption.evs;e7EvsD;C1;reference by name / definition
E7;E7_distinct;Adoption.convName;"word";U;RecX3.convName: label only
E7;E7_distinct;Adoption.params;["x"];C2;params: Serves key
E7;E7_distinct;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E7;E7_distinct;Adoption.level;.tested;C2;level: Admit
E7;E7_distinct;Adoption.allowed;["env:a"];C2;allowed: Serves key env inclusion
E7;E7_distinct;fit;(proof);C3;proof term
E7;E7_distinct;admit;(proof);C3;proof term
E7;E7_outcome;Adoption.need;needApprox;C1;reference by name / definition
E7;E7_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E7;E7_outcome;Adoption.chosen;fixedX;C1;reference by name / definition
E7;E7_outcome;Adoption.evs;e7Evs;C1;reference by name / definition
E7;E7_outcome;Adoption.convName;"word";U;RecX3.convName: label only
E7;E7_outcome;Adoption.params;["x"];C2;params: Serves key
E7;E7_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E7;E7_outcome;Adoption.level;.proven;C2;level: Admit
E7;E7_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E7;E7_outcome;Adoption.need;needT2;C1;reference by name / definition
E7;E7_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E7;E7_outcome;Adoption.chosen;fixedWideX;C1;reference by name / definition
E7;E7_outcome;Adoption.evs;e7Evs;C1;reference by name / definition
E7;E7_outcome;Adoption.convName;"word";U;RecX3.convName: label only
E7;E7_outcome;Adoption.params;["x"];C2;params: Serves key
E7;E7_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E7;E7_outcome;Adoption.level;.tested;C2;level: Admit
E7;E7_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E7;E7_outcome;Adoption.need;needT2;C1;reference by name / definition
E7;E7_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E7;E7_outcome;Adoption.chosen;fixedWideX;C1;reference by name / definition
E7;E7_outcome;Adoption.evs;e7Evs;C1;reference by name / definition
E7;E7_outcome;Adoption.convName;"word";U;RecX3.convName: label only
E7;E7_outcome;Adoption.params;["x"];C2;params: Serves key
E7;E7_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E7;E7_outcome;Adoption.level;.tested;C2;level: Admit
E7;E7_outcome;Adoption.allowed;["env:a"];C2;allowed: Serves key env inclusion
E7;E7_outcome;Adoption.need;needT2;C1;reference by name / definition
E7;E7_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E7;E7_outcome;Adoption.chosen;fixedWideX;C1;reference by name / definition
E7;E7_outcome;Adoption.evs;e7Evs;C1;reference by name / definition
E7;E7_outcome;Adoption.convName;"word";U;RecX3.convName: label only
E7;E7_outcome;Adoption.params;["x"];C2;params: Serves key
E7;E7_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E7;E7_outcome;Adoption.level;.tested;C2;level: Admit
E7;E7_outcome;Adoption.allowed;["env:a","env:b"];C2;allowed: Serves key env inclusion
E7;E7_outcome;Adoption.need;needT2;C1;reference by name / definition
E7;E7_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E7;E7_outcome;Adoption.chosen;fixedWideX;C1;reference by name / definition
E7;E7_outcome;Adoption.evs;e7EvsD;C1;reference by name / definition
E7;E7_outcome;Adoption.convName;"word";U;RecX3.convName: label only
E7;E7_outcome;Adoption.params;["x"];C2;params: Serves key
E7;E7_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E7;E7_outcome;Adoption.level;.tested;C2;level: Admit
E7;E7_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E7;E7_outcome;Adoption.need;needT2;C1;reference by name / definition
E7;E7_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E7;E7_outcome;Adoption.chosen;fixedWideX;C1;reference by name / definition
E7;E7_outcome;Adoption.evs;e7EvsD;C1;reference by name / definition
E7;E7_outcome;Adoption.convName;"word";U;RecX3.convName: label only
E7;E7_outcome;Adoption.params;["x"];C2;params: Serves key
E7;E7_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E7;E7_outcome;Adoption.level;.tested;C2;level: Admit
E7;E7_outcome;Adoption.allowed;["env:a"];C2;allowed: Serves key env inclusion
E8;e8Subject;subject (literal);"e8:fixedImpl";C2*;handle equality
E8;hE8;Handle.subject;e8Subject;C1;reference by name / definition
E8;hE8;Handle.run;fixedImpl;C1;reference by name / definition
E8;e8X;mkX1.r;fixed;C1;reference by name / definition
E8;e8X;mkX1.subject;e8Subject;C1;reference by name / definition
E8;e8_holds;ct (statement of a proof);(proof);C3;proof term
E8;e8E;ct.handle;hE8;C1;reference by name / definition
E8;e8E;ct.accuracy;.within 2;C2;interval/accuracy in evidence: Serves key
E8;e8E;ct.lo;0;C2;interval/accuracy in evidence: Serves key
E8;e8E;ct.hi;65535;C2;interval/accuracy in evidence: Serves key
E8;e8E;proofE.id;idF;C1;reference by name / definition
E8;e8E;proofE.hwf;(proof);C3;proof term
E8;e8E;proofE.hs;(proof);C3;proof term
E8;e8Evs;evs;e5Evs ++ [e8E];C1;reference by name / definition
E8;E8_fourth;Adoption.need;needApprox;C1;reference by name / definition
E8;E8_fourth;Adoption.conv;wordConvention;C1;reference by name / definition
E8;E8_fourth;Adoption.chosen;e8X;C1;reference by name / definition
E8;E8_fourth;Adoption.evs;e8Evs;C1;reference by name / definition
E8;E8_fourth;Adoption.convName;"word";U;RecX3.convName: label only
E8;E8_fourth;Adoption.params;["x"];C2;params: Serves key
E8;E8_fourth;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E8;E8_fourth;Adoption.level;.proven;C2;level: Admit
E8;E8_fourth;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E8;E8_fourth;fit;(proof);C3;proof term
E8;E8_fourth;admit;(proof);C3;proof term
E8;E8_outcome;E5Outcomes.evs;e8Evs;C1;reference by name / definition
E8;E8_outcome;fit;(proof);C3;proof term
E8;E8_outcome;admit;(proof);C3;proof term
E8;E8_outcome;Adoption.need;needApprox;C1;reference by name / definition
E8;E8_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E8;E8_outcome;Adoption.chosen;e8X;C1;reference by name / definition
E8;E8_outcome;Adoption.evs;e8Evs;C1;reference by name / definition
E8;E8_outcome;Adoption.convName;"word";U;RecX3.convName: label only
E8;E8_outcome;Adoption.params;["x"];C2;params: Serves key
E8;E8_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E8;E8_outcome;Adoption.level;.proven;C2;level: Admit
E8;E8_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E8;E8_outcome;Adoption.need;needApprox;C1;reference by name / definition
E8;E8_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E8;E8_outcome;Adoption.chosen;e8X;C1;reference by name / definition
E8;E8_outcome;Adoption.evs;[r4E];C1;reference by name / definition
E8;E8_outcome;Adoption.convName;"word";U;RecX3.convName: label only
E8;E8_outcome;Adoption.params;["x"];C2;params: Serves key
E8;E8_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E8;E8_outcome;Adoption.level;.proven;C2;level: Admit
E8;E8_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E9;E9_outcome;Adoption.need;needApprox;C1;reference by name / definition
E9;E9_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E9;E9_outcome;Adoption.chosen;mixedX;C1;reference by name / definition
E9;E9_outcome;Adoption.evs;[k1e];C1;reference by name / definition
E9;E9_outcome;Adoption.convName;"word";U;RecX3.convName: label only
E9;E9_outcome;Adoption.params;["x"];C2;params: Serves key
E9;E9_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E9;E9_outcome;Adoption.level;.tested;C2;level: Admit
E9;E9_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E10;fixedFlipX;RecX1 base;fixedX;C1;reference by name / definition
E10;fixedFlipX;RecX1.domain;fun a => 4294901760 <= a;U;RecX1.domain unread on core
E10;E10_flip;Adoption.need;needFlip;C1;reference by name / definition
E10;E10_flip;Adoption.conv;flipConvention;C1;reference by name / definition
E10;E10_flip;Adoption.chosen;fixedFlipX;C1;reference by name / definition
E10;E10_flip;Adoption.evs;[k6e];C1;reference by name / definition
E10;E10_flip;Adoption.convName;"flip";U;RecX3.convName: label only
E10;E10_flip;Adoption.params;["x"];C2;params: Serves key
E10;E10_flip;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E10;E10_flip;Adoption.level;.tested;C2;level: Admit
E10;E10_flip;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E10;E10_flip;fit;(proof);C3;proof term
E10;E10_flip;admit;(proof);C3;proof term
E10;E10_outcome;Adoption.need;needApprox;C1;reference by name / definition
E10;E10_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E10;E10_outcome;Adoption.chosen;fixedX;C1;reference by name / definition
E10;E10_outcome;Adoption.evs;[k6e];C1;reference by name / definition
E10;E10_outcome;Adoption.convName;"word";U;RecX3.convName: label only
E10;E10_outcome;Adoption.params;["x"];C2;params: Serves key
E10;E10_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E10;E10_outcome;Adoption.level;.tested;C2;level: Admit
E10;E10_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E10;E10_outcome;Adoption.need;needFlip;C1;reference by name / definition
E10;E10_outcome;Adoption.conv;flipConvention;C1;reference by name / definition
E10;E10_outcome;Adoption.chosen;fixedFlipX;C1;reference by name / definition
E10;E10_outcome;Adoption.evs;[k6e];C1;reference by name / definition
E10;E10_outcome;Adoption.convName;"flip";U;RecX3.convName: label only
E10;E10_outcome;Adoption.params;["x"];C2;params: Serves key
E10;E10_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E10;E10_outcome;Adoption.level;.tested;C2;level: Admit
E10;E10_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E10;E10_outcome;Adoption.need;needApprox;C1;reference by name / definition
E10;E10_outcome;Adoption.conv;flipConvention;C1;reference by name / definition
E10;E10_outcome;Adoption.chosen;fixedX;C1;reference by name / definition
E10;E10_outcome;Adoption.evs;[k6e];C1;reference by name / definition
E10;E10_outcome;Adoption.convName;"flip";U;RecX3.convName: label only
E10;E10_outcome;Adoption.params;["x"];C2;params: Serves key
E10;E10_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E10;E10_outcome;Adoption.level;.tested;C2;level: Admit
E10;E10_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E11;E11_adopted;Adoption.need;needFullW2;C1;reference by name / definition
E11;E11_adopted;Adoption.conv;wordConvention;C1;reference by name / definition
E11;E11_adopted;Adoption.chosen;splitX;C1;reference by name / definition
E11;E11_adopted;Adoption.evs;[kf1E];C1;reference by name / definition
E11;E11_adopted;Adoption.convName;"word";U;RecX3.convName: label only
E11;E11_adopted;Adoption.params;["x"];C2;params: Serves key
E11;E11_adopted;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E11;E11_adopted;Adoption.level;.proven;C2;level: Admit
E11;E11_adopted;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E11;E11_adopted;fit;(proof);C3;proof term
E11;E11_adopted;admit;(proof);C3;proof term
E11;E11_outcome;Adoption.need;needFullW2;C1;reference by name / definition
E11;E11_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E11;E11_outcome;Adoption.chosen;splitX;C1;reference by name / definition
E11;E11_outcome;Adoption.evs;[kf1E];C1;reference by name / definition
E11;E11_outcome;Adoption.convName;"word";U;RecX3.convName: label only
E11;E11_outcome;Adoption.params;["x"];C2;params: Serves key
E11;E11_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E11;E11_outcome;Adoption.level;.proven;C2;level: Admit
E11;E11_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E11;E11_outcome;Adoption.need;needSmall;C1;reference by name / definition
E11;E11_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E11;E11_outcome;Adoption.chosen;fixedX;C1;reference by name / definition
E11;E11_outcome;Adoption.evs;[k1e];C1;reference by name / definition
E11;E11_outcome;Adoption.convName;"word";U;RecX3.convName: label only
E11;E11_outcome;Adoption.params;["x"];C2;params: Serves key
E11;E11_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E11;E11_outcome;Adoption.level;.tested;C2;level: Admit
E11;E11_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E12;e12E;evidence;e5Direct;C1;reference by name / definition
E12;E12_adopted;Adoption.need;needDirect;C1;reference by name / definition
E12;E12_adopted;Adoption.conv;wordConvention;C1;reference by name / definition
E12;E12_adopted;Adoption.chosen;directX;C1;reference by name / definition
E12;E12_adopted;Adoption.evs;[e12E];C1;reference by name / definition
E12;E12_adopted;Adoption.convName;"word";U;RecX3.convName: label only
E12;E12_adopted;Adoption.params;["x"];C2;params: Serves key
E12;E12_adopted;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E12;E12_adopted;Adoption.level;.proven;C2;level: Admit
E12;E12_adopted;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E12;E12_adopted;fit;(proof);C3;proof term
E12;E12_adopted;admit;(proof);C3;proof term
E12;E12_no_proof;req.need;needFull;C1;reference by name / definition
E12;E12_no_proof;req.conv;wordConvention;C1;reference by name / definition
E12;E12_no_proof;req.c;directX;C1;reference by name / definition
E12;E12_no_proof;req.convName;"word";U;convName label only
E12;E12_no_proof;req.params;["x"];C2;Serves key
E12;E12_no_proof;req.bounds;boundsFull;C3;Bounds.inside
E12;E12_no_proof;req.allowed;[];C2;Serves key env
E12;E12_outcome;Adoption.need;needDirect;C1;reference by name / definition
E12;E12_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E12;E12_outcome;Adoption.chosen;directX;C1;reference by name / definition
E12;E12_outcome;Adoption.evs;[e12E];C1;reference by name / definition
E12;E12_outcome;Adoption.convName;"word";U;RecX3.convName: label only
E12;E12_outcome;Adoption.params;["x"];C2;params: Serves key
E12;E12_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E12;E12_outcome;Adoption.level;.proven;C2;level: Admit
E12;E12_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E12;E12_outcome;Adoption.need;needFull;C1;reference by name / definition
E12;E12_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E12;E12_outcome;Adoption.chosen;directX;C1;reference by name / definition
E12;E12_outcome;Adoption.evs;[e12E];C1;reference by name / definition
E12;E12_outcome;Adoption.convName;"word";U;RecX3.convName: label only
E12;E12_outcome;Adoption.params;["x"];C2;params: Serves key
E12;E12_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E12;E12_outcome;Adoption.level;.proven;C2;level: Admit
E12;E12_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E12;E12_outcome (reqX .Holds);req.need;needFull;C1;reference by name / definition
E12;E12_outcome (reqX .Holds);req.conv;wordConvention;C1;reference by name / definition
E12;E12_outcome (reqX .Holds);req.c;directX;C1;reference by name / definition
E12;E12_outcome (reqX .Holds);req.convName;"word";U;convName label only
E12;E12_outcome (reqX .Holds);req.params;["x"];C2;Serves key
E12;E12_outcome (reqX .Holds);req.bounds;boundsFull;C3;Bounds.inside
E12;E12_outcome (reqX .Holds);req.allowed;[];C2;Serves key env
E12;E12_outcome (exists e);req.need;needFull;C1;reference by name / definition
E12;E12_outcome (exists e);req.conv;wordConvention;C1;reference by name / definition
E12;E12_outcome (exists e);req.c;directX;C1;reference by name / definition
E12;E12_outcome (exists e);req.convName;"word";U;convName label only
E12;E12_outcome (exists e);req.params;["x"];C2;Serves key
E12;E12_outcome (exists e);req.bounds;boundsFull;C3;Bounds.inside
E12;E12_outcome (exists e);req.allowed;[];C2;Serves key env
```
