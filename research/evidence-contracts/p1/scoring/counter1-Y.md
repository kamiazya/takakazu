# Counter 1, design Y

## Per-example totals

example | written values | U | U0 | U+U0 | C2*
---|---|---|---|---|---
E1 | 24 | 2 | 0 | 2 | 0
E2 | 64 | 10 | 1 | 11 | 0
E3 | 56 | 6 | 0 | 6 | 0
E4 | 52 | 5 | 1 | 6 | 0
E5 | 100 | 10 | 0 | 10 | 0
E6 | 65 | 5 | 2 | 7 | 0
E7 | 117 | 10 | 1 | 11 | 0
E8 | 93 | 9 | 1 | 10 | 2
E9 | 31 | 5 | 0 | 5 | 0
E10 | 27 | 3 | 0 | 3 | 0
E11 | 36 | 4 | 0 | 4 | 0
E12 | 41 | 5 | 0 | 5 | 0
total | 706 | 74 | 6 | 80 | 2

## Conventions

- Every textual occurrence in a section counts, including Adoption arguments repeated in theorem statements and reqX/reqY calls.
- Need and Bounds literals (product records) are not listed. C3 proof terms are listed once per field per declaration.
- `bounds*` = the named Bounds value for that need.
- C2* only on hand-written subject literals.

## Rows

```
example;declaration;field;value;class;basis
E1;implSplit;mkY1.r;split;C1;reference by name / definition
E1;implSplit;mkY1.subject;splitSubject;C1;reference by name / definition
E1;e1RecY;RecY5.need;needFull;C1;reference by name / definition
E1;e1RecY;RecY5.conv;wordConvention;C1;reference by name / definition
E1;e1RecY;RecY5.impl;implSplit;C1;reference by name / definition
E1;e1RecY;RecY5.evs;[kf1E];C1;reference by name / definition
E1;e1RecY;RecY5.convName;"word";U;RecY5.convName: label only
E1;e1RecY;RecY5.params;["x"];C2;Serves key
E1;e1RecY;RecY5.bounds;bounds*;C3;Bounds.inside
E1;e1RecY;RecY5.level;.proven;C2;Admit
E1;e1RecY;RecY5.admit;(proof);C3;proof term
E1;E1_outcome;Adoption.need;needFull;C1;reference by name / definition
E1;E1_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E1;E1_outcome;Adoption.impl;implSplit;C1;reference by name / definition
E1;E1_outcome;Adoption.evs;[kf1E];C1;reference by name / definition
E1;E1_outcome;Adoption.convName;"word";U;RecY5.convName: label only
E1;E1_outcome;Adoption.params;["x"];C2;params: Serves key
E1;E1_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E1;E1_outcome;Adoption.level;.proven;C2;level: Admit
E1;E1_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E1;E1_outcome;mkY1.r;split;C1;reference by name / definition
E1;E1_outcome;mkY1.subject;splitSubject;C1;reference by name / definition
E1;E1_outcome;mkY2.r;split;C1;reference by name / definition
E1;E1_outcome;ofY.h;(proof);C3;proof term
E2;mulSubject;subject(.rust, "mulThird");subject .rust "mulThird";C1;reference by name / definition
E2;hostSubject;subject(.rust, "hostMulThird");subject .rust "hostMulThird";C1;reference by name / definition
E2;implMul;RecY1.name;"mulThird";U;RecY1.name
E2;implMul;RecY1.subject;mulSubject;C1;reference by name / definition
E2;implMul;RecY1.run;mulThird;C1;reference by name / definition
E2;implMul;RecY1.site;.rust;U;RecY1.site
E2;implHost;RecY1.name;"hostMulThird";U;RecY1.name
E2;implHost;RecY1.subject;hostSubject;C1;reference by name / definition
E2;implHost;RecY1.run;hostMulThird;C1;reference by name / definition
E2;implHost;RecY1.site;.rust;U;RecY1.site
E2;f32Claim;Claim.status;.tested;C2;status: proven_kind
E2;f32Claim;Claim.evidence;"";U;evidence text: not read
E2;f32Claim;Claim.scope;"";U;no table row; assumed not read
E2;f32Claim;Claim.premises;[];U0;no table row; assumed read, related to nothing
E2;f32Claim;Claim.id;id;C1;reference by name / definition
E2;f32Claim;Claim.assumptions;c.env;C1;reference by name / definition
E2;f32Claim;Claim.subject;c.handle.subject;C1;reference by name / definition
E2;f32Claim;Claim.domain;rangeOf c.params c.range;C1;reference by name / definition
E2;f32RunE;Evid.kind;.exhaustiveRun;C2;Kind: proven_kind
E2;f32RunE;Evid.contract;c;C1;reference by name / definition
E2;f32RunE;Evid.claim;f32Claim c id;C1;reference by name / definition
E2;f32RunE;Evid invariants;(proof);C3;proof term
E2;f32Contract;EContract.handle;h;C1;reference by name / definition
E2;f32Contract;EContract.conv;f32Convention;C1;reference by name / definition
E2;f32Contract;EContract.env;env;C1;reference by name / definition
E2;f32Contract;EContract.convName;"f32";U;convName label only
E2;f32Contract;EContract.errorDef;.model;C2;Serves key
E2;f32Contract;EContract.accuracy;.within 1;C2;Serves key
E2;f32Contract;EContract.params;["x"];C2;Serves key
E2;f32Contract;EContract.range;[0x3F800000..0x3FFFFFFF];C2;Serves key
E2;f32Contract_wf;WF;(proof);C3;proof term
E2;e2E;Handle.subject;mulSubject;C1;reference by name / definition
E2;e2E;Handle.run;mulThird;C1;reference by name / definition
E2;e2E;f32Contract.env;[toolCompiled];C1;reference by name / definition
E2;e2E;f32RunE.id;e2Claim;C1;reference by name / definition
E2;e2E;f32RunE.hwf;(proof);C3;proof term
E2;e2RecY;RecY5.need;needBinade;C1;reference by name / definition
E2;e2RecY;RecY5.conv;f32Convention;C1;reference by name / definition
E2;e2RecY;RecY5.impl;implMul;C1;reference by name / definition
E2;e2RecY;RecY5.evs;[e2E];C1;reference by name / definition
E2;e2RecY;RecY5.convName;"f32";U;RecY5.convName: label only
E2;e2RecY;RecY5.params;["x"];C2;Serves key
E2;e2RecY;RecY5.bounds;bounds*;C3;Bounds.inside
E2;e2RecY;RecY5.level;.tested;C2;Admit
E2;e2RecY;RecY5.allowed;[toolCompiled];C2;Serves key env
E2;e2RecY;RecY5.admit;(proof);C3;proof term
E2;E2_outcome;Adoption.need;needBinade;C1;reference by name / definition
E2;E2_outcome;Adoption.conv;f32Convention;C1;reference by name / definition
E2;E2_outcome;Adoption.impl;implMul;C1;reference by name / definition
E2;E2_outcome;Adoption.evs;[e2E];C1;reference by name / definition
E2;E2_outcome;Adoption.convName;"f32";U;RecY5.convName: label only
E2;E2_outcome;Adoption.params;["x"];C2;params: Serves key
E2;E2_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E2;E2_outcome;Adoption.level;.tested;C2;level: Admit
E2;E2_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E2;E2_outcome;Adoption.need;needBinade;C1;reference by name / definition
E2;E2_outcome;Adoption.conv;f32Convention;C1;reference by name / definition
E2;E2_outcome;Adoption.impl;implMul;C1;reference by name / definition
E2;E2_outcome;Adoption.evs;[e2E];C1;reference by name / definition
E2;E2_outcome;Adoption.convName;"f32";U;RecY5.convName: label only
E2;E2_outcome;Adoption.params;["x"];C2;params: Serves key
E2;E2_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E2;E2_outcome;Adoption.level;.tested;C2;level: Admit
E2;E2_outcome;Adoption.allowed;[toolCompiled];C2;allowed: Serves key env inclusion
E3;implFixed;mkY1.r;fixed;C1;reference by name / definition
E3;implFixed;mkY1.subject;fixedSubject;C1;reference by name / definition
E3;e3T1;RecY5.need;needApprox;C1;reference by name / definition
E3;e3T1;RecY5.conv;wordConvention;C1;reference by name / definition
E3;e3T1;RecY5.impl;implFixed;C1;reference by name / definition
E3;e3T1;RecY5.evs;r5Evs;C1;reference by name / definition
E3;e3T1;RecY5.convName;"word";U;RecY5.convName: label only
E3;e3T1;RecY5.params;["x"];C2;Serves key
E3;e3T1;RecY5.bounds;bounds*;C3;Bounds.inside
E3;e3T1;RecY5.level;.proven;C2;Admit
E3;e3T1;RecY5.admit;(proof);C3;proof term
E3;e3T2;RecY5.need;needT2;C1;reference by name / definition
E3;e3T2;RecY5.conv;wordConvention;C1;reference by name / definition
E3;e3T2;RecY5.impl;implFixed;C1;reference by name / definition
E3;e3T2;RecY5.evs;r5Evs;C1;reference by name / definition
E3;e3T2;RecY5.convName;"word";U;RecY5.convName: label only
E3;e3T2;RecY5.params;["x"];C2;Serves key
E3;e3T2;RecY5.bounds;bounds*;C3;Bounds.inside
E3;e3T2;RecY5.level;.tested;C2;Admit
E3;e3T2;RecY5.admit;(proof);C3;proof term
E3;E3_outcome;Adoption.need;needApprox;C1;reference by name / definition
E3;E3_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E3;E3_outcome;Adoption.impl;implFixed;C1;reference by name / definition
E3;E3_outcome;Adoption.evs;r5Evs;C1;reference by name / definition
E3;E3_outcome;Adoption.convName;"word";U;RecY5.convName: label only
E3;E3_outcome;Adoption.params;["x"];C2;params: Serves key
E3;E3_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E3;E3_outcome;Adoption.level;.proven;C2;level: Admit
E3;E3_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E3;E3_outcome;Adoption.need;needT2;C1;reference by name / definition
E3;E3_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E3;E3_outcome;Adoption.impl;implFixed;C1;reference by name / definition
E3;E3_outcome;Adoption.evs;r5Evs;C1;reference by name / definition
E3;E3_outcome;Adoption.convName;"word";U;RecY5.convName: label only
E3;E3_outcome;Adoption.params;["x"];C2;params: Serves key
E3;E3_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E3;E3_outcome;Adoption.level;.tested;C2;level: Admit
E3;E3_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E3;E3_outcome;Adoption.need;needT2;C1;reference by name / definition
E3;E3_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E3;E3_outcome;Adoption.impl;implFixed;C1;reference by name / definition
E3;E3_outcome;Adoption.evs;r5Evs;C1;reference by name / definition
E3;E3_outcome;Adoption.convName;"word";U;RecY5.convName: label only
E3;E3_outcome;Adoption.params;["x"];C2;params: Serves key
E3;E3_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E3;E3_outcome;Adoption.level;.proven;C2;level: Admit
E3;E3_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E3;E3_outcome;Adoption.need;needT3;C1;reference by name / definition
E3;E3_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E3;E3_outcome;Adoption.impl;implFixed;C1;reference by name / definition
E3;E3_outcome;Adoption.evs;r5Evs;C1;reference by name / definition
E3;E3_outcome;Adoption.convName;"word";U;RecY5.convName: label only
E3;E3_outcome;Adoption.params;["x"];C2;params: Serves key
E3;E3_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E3;E3_outcome;Adoption.level;.tested;C2;level: Admit
E3;E3_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E4;e4E;Handle.subject;hostSubject;C1;reference by name / definition
E4;e4E;Handle.run;hostMulThird;C1;reference by name / definition
E4;e4E;f32Contract.env;[envFloat32];C1;reference by name / definition
E4;e4E;f32RunE.id;"third.hostMulThird.within1";U0;claim id string in evidence
E4;e4E;f32RunE.hwf;(proof);C3;proof term
E4;e4RecY;RecY5.need;needBinade;C1;reference by name / definition
E4;e4RecY;RecY5.conv;f32Convention;C1;reference by name / definition
E4;e4RecY;RecY5.impl;implHost;C1;reference by name / definition
E4;e4RecY;RecY5.evs;[e4E];C1;reference by name / definition
E4;e4RecY;RecY5.convName;"f32";U;RecY5.convName: label only
E4;e4RecY;RecY5.params;["x"];C2;Serves key
E4;e4RecY;RecY5.bounds;bounds*;C3;Bounds.inside
E4;e4RecY;RecY5.level;.tested;C2;Admit
E4;e4RecY;RecY5.allowed;[envFloat32];C2;Serves key env
E4;e4RecY;RecY5.admit;(proof);C3;proof term
E4;host_ne_mul;Handle literals in a theorem;(proof);C3;proof term
E4;E4_outcome;Adoption.need;needBinade;C1;reference by name / definition
E4;E4_outcome;Adoption.conv;f32Convention;C1;reference by name / definition
E4;E4_outcome;Adoption.impl;implHost;C1;reference by name / definition
E4;E4_outcome;Adoption.evs;[e4E];C1;reference by name / definition
E4;E4_outcome;Adoption.convName;"f32";U;RecY5.convName: label only
E4;E4_outcome;Adoption.params;["x"];C2;params: Serves key
E4;E4_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E4;E4_outcome;Adoption.level;.tested;C2;level: Admit
E4;E4_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E4;E4_outcome;Adoption.need;needBinade;C1;reference by name / definition
E4;E4_outcome;Adoption.conv;f32Convention;C1;reference by name / definition
E4;E4_outcome;Adoption.impl;implHost;C1;reference by name / definition
E4;E4_outcome;Adoption.evs;[e4E];C1;reference by name / definition
E4;E4_outcome;Adoption.convName;"f32";U;RecY5.convName: label only
E4;E4_outcome;Adoption.params;["x"];C2;params: Serves key
E4;E4_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E4;E4_outcome;Adoption.level;.tested;C2;level: Admit
E4;E4_outcome;Adoption.allowed;[envFloat32];C2;allowed: Serves key env inclusion
E4;E4_outcome;Adoption.need;needBinade;C1;reference by name / definition
E4;E4_outcome;Adoption.conv;f32Convention;C1;reference by name / definition
E4;E4_outcome;Adoption.impl;implMul;C1;reference by name / definition
E4;E4_outcome;Adoption.evs;[e4E];C1;reference by name / definition
E4;E4_outcome;Adoption.convName;"f32";U;RecY5.convName: label only
E4;E4_outcome;Adoption.params;["x"];C2;params: Serves key
E4;E4_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E4;E4_outcome;Adoption.level;.tested;C2;level: Admit
E4;E4_outcome;Adoption.allowed;[envFloat32];C2;allowed: Serves key env inclusion
E4;E4_outcome;Adoption.need;needBinade;C1;reference by name / definition
E4;E4_outcome;Adoption.conv;f32Convention;C1;reference by name / definition
E4;E4_outcome;Adoption.impl;implHost;C1;reference by name / definition
E4;E4_outcome;Adoption.evs;[e2E];C1;reference by name / definition
E4;E4_outcome;Adoption.convName;"f32";U;RecY5.convName: label only
E4;E4_outcome;Adoption.params;["x"];C2;params: Serves key
E4;E4_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E4;E4_outcome;Adoption.level;.tested;C2;level: Admit
E4;E4_outcome;Adoption.allowed;[toolCompiled];C2;allowed: Serves key env inclusion
E5;implDirect;mkY1.r;direct;C1;reference by name / definition
E5;implDirect;mkY1.subject;directSubject;C1;reference by name / definition
E5;e5D;ct.handle;hDirect;C1;reference by name / definition
E5;e5D;ct.accuracy;.exact;C2;interval/accuracy in evidence: Serves key
E5;e5D;ct.lo;0;C2;interval/accuracy in evidence: Serves key
E5;e5D;ct.hi;613566756;C2;interval/accuracy in evidence: Serves key
E5;e5D;proofE.id;idD;C1;reference by name / definition
E5;e5D;proofE.hwf;(proof);C3;proof term
E5;e5D;proofE.hs;(proof);C3;proof term
E5;evs5;evs;[kf1E, e5D, r4E];C1;reference by name / definition
E5;e5Split;RecY5.need;needFull;C1;reference by name / definition
E5;e5Split;RecY5.conv;wordConvention;C1;reference by name / definition
E5;e5Split;RecY5.impl;implSplit;C1;reference by name / definition
E5;e5Split;RecY5.evs;evs5;C1;reference by name / definition
E5;e5Split;RecY5.convName;"word";U;RecY5.convName: label only
E5;e5Split;RecY5.params;["x"];C2;Serves key
E5;e5Split;RecY5.bounds;bounds*;C3;Bounds.inside
E5;e5Split;RecY5.level;.proven;C2;Admit
E5;e5Split;RecY5.admit;(proof);C3;proof term
E5;e5Direct;RecY5.need;needSmall;C1;reference by name / definition
E5;e5Direct;RecY5.conv;wordConvention;C1;reference by name / definition
E5;e5Direct;RecY5.impl;implDirect;C1;reference by name / definition
E5;e5Direct;RecY5.evs;evs5;C1;reference by name / definition
E5;e5Direct;RecY5.convName;"word";U;RecY5.convName: label only
E5;e5Direct;RecY5.params;["x"];C2;Serves key
E5;e5Direct;RecY5.bounds;bounds*;C3;Bounds.inside
E5;e5Direct;RecY5.level;.proven;C2;Admit
E5;e5Direct;RecY5.admit;(proof);C3;proof term
E5;e5Fixed;RecY5.need;needApprox;C1;reference by name / definition
E5;e5Fixed;RecY5.conv;wordConvention;C1;reference by name / definition
E5;e5Fixed;RecY5.impl;implFixed;C1;reference by name / definition
E5;e5Fixed;RecY5.evs;evs5;C1;reference by name / definition
E5;e5Fixed;RecY5.convName;"word";U;RecY5.convName: label only
E5;e5Fixed;RecY5.params;["x"];C2;Serves key
E5;e5Fixed;RecY5.bounds;bounds*;C3;Bounds.inside
E5;e5Fixed;RecY5.level;.proven;C2;Admit
E5;e5Fixed;RecY5.admit;(proof);C3;proof term
E5;e5FixedRun;RecY5.need;needApprox;C1;reference by name / definition
E5;e5FixedRun;RecY5.conv;wordConvention;C1;reference by name / definition
E5;e5FixedRun;RecY5.impl;implFixed;C1;reference by name / definition
E5;e5FixedRun;RecY5.evs;[k1e];C1;reference by name / definition
E5;e5FixedRun;RecY5.convName;"word";U;RecY5.convName: label only
E5;e5FixedRun;RecY5.params;["x"];C2;Serves key
E5;e5FixedRun;RecY5.bounds;bounds*;C3;Bounds.inside
E5;e5FixedRun;RecY5.level;.tested;C2;Admit
E5;e5FixedRun;RecY5.admit;(proof);C3;proof term
E5;E5_outcome;Adoption.need;needFull;C1;reference by name / definition
E5;E5_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E5;E5_outcome;Adoption.impl;implSplit;C1;reference by name / definition
E5;E5_outcome;Adoption.evs;evs5;C1;reference by name / definition
E5;E5_outcome;Adoption.convName;"word";U;RecY5.convName: label only
E5;E5_outcome;Adoption.params;["x"];C2;params: Serves key
E5;E5_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E5;E5_outcome;Adoption.level;.proven;C2;level: Admit
E5;E5_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E5;E5_outcome;Adoption.need;needSmall;C1;reference by name / definition
E5;E5_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E5;E5_outcome;Adoption.impl;implDirect;C1;reference by name / definition
E5;E5_outcome;Adoption.evs;evs5;C1;reference by name / definition
E5;E5_outcome;Adoption.convName;"word";U;RecY5.convName: label only
E5;E5_outcome;Adoption.params;["x"];C2;params: Serves key
E5;E5_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E5;E5_outcome;Adoption.level;.proven;C2;level: Admit
E5;E5_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E5;E5_outcome;Adoption.need;needFull;C1;reference by name / definition
E5;E5_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E5;E5_outcome;Adoption.impl;implDirect;C1;reference by name / definition
E5;E5_outcome;Adoption.evs;evs5;C1;reference by name / definition
E5;E5_outcome;Adoption.convName;"word";U;RecY5.convName: label only
E5;E5_outcome;Adoption.params;["x"];C2;params: Serves key
E5;E5_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E5;E5_outcome;Adoption.level;.proven;C2;level: Admit
E5;E5_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E5;E5_outcome;Adoption.need;needApprox;C1;reference by name / definition
E5;E5_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E5;E5_outcome;Adoption.impl;implFixed;C1;reference by name / definition
E5;E5_outcome;Adoption.evs;evs5;C1;reference by name / definition
E5;E5_outcome;Adoption.convName;"word";U;RecY5.convName: label only
E5;E5_outcome;Adoption.params;["x"];C2;params: Serves key
E5;E5_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E5;E5_outcome;Adoption.level;.proven;C2;level: Admit
E5;E5_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E5;E5_outcome;Adoption.need;needApprox;C1;reference by name / definition
E5;E5_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E5;E5_outcome;Adoption.impl;implFixed;C1;reference by name / definition
E5;E5_outcome;Adoption.evs;[k1e];C1;reference by name / definition
E5;E5_outcome;Adoption.convName;"word";U;RecY5.convName: label only
E5;E5_outcome;Adoption.params;["x"];C2;params: Serves key
E5;E5_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E5;E5_outcome;Adoption.level;.proven;C2;level: Admit
E5;E5_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E5;E5_outcome;Adoption.need;needApprox;C1;reference by name / definition
E5;E5_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E5;E5_outcome;Adoption.impl;implFixed;C1;reference by name / definition
E5;E5_outcome;Adoption.evs;[k1e];C1;reference by name / definition
E5;E5_outcome;Adoption.convName;"word";U;RecY5.convName: label only
E5;E5_outcome;Adoption.params;["x"];C2;params: Serves key
E5;E5_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E5;E5_outcome;Adoption.level;.tested;C2;level: Admit
E5;E5_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E6;e6Est;ct.handle;hFixed;C1;reference by name / definition
E6;e6Est;ct.accuracy;.within 1;C2;interval/accuracy in evidence: Serves key
E6;e6Est;ct.lo;0;C2;interval/accuracy in evidence: Serves key
E6;e6Est;ct.hi;65535;C2;interval/accuracy in evidence: Serves key
E6;e6Est;estimateE.id;idF;C1;reference by name / definition
E6;e6Est;estimateE.hwf;(proof);C3;proof term
E6;evs6;evs;[r4E, r2E, e6Est];C1;reference by name / definition
E6;E6_outcome;Adoption.need;needW1;C1;reference by name / definition
E6;E6_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E6;E6_outcome;Adoption.impl;implFixed;C1;reference by name / definition
E6;E6_outcome;Adoption.evs;evs6;C1;reference by name / definition
E6;E6_outcome;Adoption.convName;"word";U;RecY5.convName: label only
E6;E6_outcome;Adoption.params;["x"];C2;params: Serves key
E6;E6_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E6;E6_outcome;Adoption.level;.tested;C2;level: Admit
E6;E6_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E6;E6_outcome;Adoption.need;needW1;C1;reference by name / definition
E6;E6_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E6;E6_outcome;Adoption.impl;implFixed;C1;reference by name / definition
E6;E6_outcome;Adoption.evs;[e6Est];C1;reference by name / definition
E6;E6_outcome;Adoption.convName;"word";U;RecY5.convName: label only
E6;E6_outcome;Adoption.params;["x"];C2;params: Serves key
E6;E6_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E6;E6_outcome;Adoption.level;.tested;C2;level: Admit
E6;E6_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E6;e6RunD;ct.handle;hFixed;C1;reference by name / definition
E6;e6RunD;ct.accuracy;.within 1;C2;interval/accuracy in evidence: Serves key
E6;e6RunD;ct.lo;0;C2;interval/accuracy in evidence: Serves key
E6;e6RunD;ct.hi;65535;C2;interval/accuracy in evidence: Serves key
E6;e6RunD;runE.id;"scale.fixed.run";U0;claim id string in evidence
E6;e6RunD;runE.hwf;(proof);C3;proof term
E6;e6EstD;ct.handle;hFixed;C1;reference by name / definition
E6;e6EstD;ct.accuracy;.within 1;C2;interval/accuracy in evidence: Serves key
E6;e6EstD;ct.lo;0;C2;interval/accuracy in evidence: Serves key
E6;e6EstD;ct.hi;65535;C2;interval/accuracy in evidence: Serves key
E6;e6EstD;estimateE.id;"scale.fixed.estimate";U0;claim id string in evidence
E6;e6EstD;estimateE.hwf;(proof);C3;proof term
E6;evs6D;evs;[r4E, e6RunD, e6EstD];C1;reference by name / definition
E6;e6RecY;RecY5.need;needW1;C1;reference by name / definition
E6;e6RecY;RecY5.conv;wordConvention;C1;reference by name / definition
E6;e6RecY;RecY5.impl;implFixed;C1;reference by name / definition
E6;e6RecY;RecY5.evs;evs6D;C1;reference by name / definition
E6;e6RecY;RecY5.convName;"word";U;RecY5.convName: label only
E6;e6RecY;RecY5.params;["x"];C2;Serves key
E6;e6RecY;RecY5.bounds;bounds*;C3;Bounds.inside
E6;e6RecY;RecY5.level;.tested;C2;Admit
E6;e6RecY;RecY5.admit;(proof);C3;proof term
E6;E6_distinct;Adoption.need;needW1;C1;reference by name / definition
E6;E6_distinct;Adoption.conv;wordConvention;C1;reference by name / definition
E6;E6_distinct;Adoption.impl;implFixed;C1;reference by name / definition
E6;E6_distinct;Adoption.evs;evs6D;C1;reference by name / definition
E6;E6_distinct;Adoption.convName;"word";U;RecY5.convName: label only
E6;E6_distinct;Adoption.params;["x"];C2;params: Serves key
E6;E6_distinct;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E6;E6_distinct;Adoption.level;.tested;C2;level: Admit
E6;E6_distinct;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E6;E6_distinct;Adoption.need;needW1;C1;reference by name / definition
E6;E6_distinct;Adoption.conv;wordConvention;C1;reference by name / definition
E6;E6_distinct;Adoption.impl;implFixed;C1;reference by name / definition
E6;E6_distinct;Adoption.evs;[e6EstD];C1;reference by name / definition
E6;E6_distinct;Adoption.convName;"word";U;RecY5.convName: label only
E6;E6_distinct;Adoption.params;["x"];C2;params: Serves key
E6;E6_distinct;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E6;E6_distinct;Adoption.level;.tested;C2;level: Admit
E6;E6_distinct;Adoption.allowed;[];C2;allowed: Serves key env inclusion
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
E7;e7b;runE.k;.sampledRun;C2;Kind
E7;evs7;evs;[r4E, e7a, e7b];C1;reference by name / definition
E7;e7T1;RecY5.need;needApprox;C1;reference by name / definition
E7;e7T1;RecY5.conv;wordConvention;C1;reference by name / definition
E7;e7T1;RecY5.impl;implFixed;C1;reference by name / definition
E7;e7T1;RecY5.evs;evs7;C1;reference by name / definition
E7;e7T1;RecY5.convName;"word";U;RecY5.convName: label only
E7;e7T1;RecY5.params;["x"];C2;Serves key
E7;e7T1;RecY5.bounds;bounds*;C3;Bounds.inside
E7;e7T1;RecY5.level;.proven;C2;Admit
E7;e7T1;RecY5.admit;(proof);C3;proof term
E7;e7Both;RecY5.need;needT2;C1;reference by name / definition
E7;e7Both;RecY5.conv;wordConvention;C1;reference by name / definition
E7;e7Both;RecY5.impl;implFixed;C1;reference by name / definition
E7;e7Both;RecY5.evs;evs7;C1;reference by name / definition
E7;e7Both;RecY5.convName;"word";U;RecY5.convName: label only
E7;e7Both;RecY5.params;["x"];C2;Serves key
E7;e7Both;RecY5.bounds;bounds*;C3;Bounds.inside
E7;e7Both;RecY5.level;.tested;C2;Admit
E7;e7Both;RecY5.allowed;["env:a","env:b"];C2;Serves key env
E7;e7Both;RecY5.admit;(proof);C3;proof term
E7;E7_outcome;Adoption.need;needApprox;C1;reference by name / definition
E7;E7_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E7;E7_outcome;Adoption.impl;implFixed;C1;reference by name / definition
E7;E7_outcome;Adoption.evs;evs7;C1;reference by name / definition
E7;E7_outcome;Adoption.convName;"word";U;RecY5.convName: label only
E7;E7_outcome;Adoption.params;["x"];C2;params: Serves key
E7;E7_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E7;E7_outcome;Adoption.level;.proven;C2;level: Admit
E7;E7_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E7;E7_outcome;Adoption.need;needT2;C1;reference by name / definition
E7;E7_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E7;E7_outcome;Adoption.impl;implFixed;C1;reference by name / definition
E7;E7_outcome;Adoption.evs;evs7;C1;reference by name / definition
E7;E7_outcome;Adoption.convName;"word";U;RecY5.convName: label only
E7;E7_outcome;Adoption.params;["x"];C2;params: Serves key
E7;E7_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E7;E7_outcome;Adoption.level;.tested;C2;level: Admit
E7;E7_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E7;E7_outcome;Adoption.need;needT2;C1;reference by name / definition
E7;E7_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E7;E7_outcome;Adoption.impl;implFixed;C1;reference by name / definition
E7;E7_outcome;Adoption.evs;evs7;C1;reference by name / definition
E7;E7_outcome;Adoption.convName;"word";U;RecY5.convName: label only
E7;E7_outcome;Adoption.params;["x"];C2;params: Serves key
E7;E7_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E7;E7_outcome;Adoption.level;.tested;C2;level: Admit
E7;E7_outcome;Adoption.allowed;["env:a"];C2;allowed: Serves key env inclusion
E7;E7_outcome;Adoption.need;needT2;C1;reference by name / definition
E7;E7_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E7;E7_outcome;Adoption.impl;implFixed;C1;reference by name / definition
E7;E7_outcome;Adoption.evs;evs7;C1;reference by name / definition
E7;E7_outcome;Adoption.convName;"word";U;RecY5.convName: label only
E7;E7_outcome;Adoption.params;["x"];C2;params: Serves key
E7;E7_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E7;E7_outcome;Adoption.level;.tested;C2;level: Admit
E7;E7_outcome;Adoption.allowed;["env:a","env:b"];C2;allowed: Serves key env inclusion
E7;e7bD;ct.handle;hFixed;C1;reference by name / definition
E7;e7bD;ct.accuracy;.within 2;C2;interval/accuracy in evidence: Serves key
E7;e7bD;ct.lo;65536;C2;interval/accuracy in evidence: Serves key
E7;e7bD;ct.hi;93623;C2;interval/accuracy in evidence: Serves key
E7;e7bD;ct.env;["env:b"];C2;assumption name: env_eq
E7;e7bD;runE.id;"scale.fixed.sampled";U0;claim id string in evidence
E7;e7bD;runE.hwf;(proof);C3;proof term
E7;e7bD;runE.k;.sampledRun;C2;Kind
E7;evs7D;evs;[r4E, e7a, e7bD];C1;reference by name / definition
E7;e7RecY;RecY5.need;needT2;C1;reference by name / definition
E7;e7RecY;RecY5.conv;wordConvention;C1;reference by name / definition
E7;e7RecY;RecY5.impl;implFixed;C1;reference by name / definition
E7;e7RecY;RecY5.evs;evs7D;C1;reference by name / definition
E7;e7RecY;RecY5.convName;"word";U;RecY5.convName: label only
E7;e7RecY;RecY5.params;["x"];C2;Serves key
E7;e7RecY;RecY5.bounds;bounds*;C3;Bounds.inside
E7;e7RecY;RecY5.level;.tested;C2;Admit
E7;e7RecY;RecY5.allowed;["env:a"];C2;Serves key env
E7;e7RecY;RecY5.admit;(proof);C3;proof term
E7;E7_distinct;Adoption.need;needApprox;C1;reference by name / definition
E7;E7_distinct;Adoption.conv;wordConvention;C1;reference by name / definition
E7;E7_distinct;Adoption.impl;implFixed;C1;reference by name / definition
E7;E7_distinct;Adoption.evs;evs7D;C1;reference by name / definition
E7;E7_distinct;Adoption.convName;"word";U;RecY5.convName: label only
E7;E7_distinct;Adoption.params;["x"];C2;params: Serves key
E7;E7_distinct;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E7;E7_distinct;Adoption.level;.proven;C2;level: Admit
E7;E7_distinct;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E7;E7_distinct;Adoption.need;needT2;C1;reference by name / definition
E7;E7_distinct;Adoption.conv;wordConvention;C1;reference by name / definition
E7;E7_distinct;Adoption.impl;implFixed;C1;reference by name / definition
E7;E7_distinct;Adoption.evs;evs7D;C1;reference by name / definition
E7;E7_distinct;Adoption.convName;"word";U;RecY5.convName: label only
E7;E7_distinct;Adoption.params;["x"];C2;params: Serves key
E7;E7_distinct;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E7;E7_distinct;Adoption.level;.tested;C2;level: Admit
E7;E7_distinct;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E7;E7_distinct;Adoption.need;needT2;C1;reference by name / definition
E7;E7_distinct;Adoption.conv;wordConvention;C1;reference by name / definition
E7;E7_distinct;Adoption.impl;implFixed;C1;reference by name / definition
E7;E7_distinct;Adoption.evs;evs7D;C1;reference by name / definition
E7;E7_distinct;Adoption.convName;"word";U;RecY5.convName: label only
E7;E7_distinct;Adoption.params;["x"];C2;params: Serves key
E7;E7_distinct;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E7;E7_distinct;Adoption.level;.tested;C2;level: Admit
E7;E7_distinct;Adoption.allowed;["env:a"];C2;allowed: Serves key env inclusion
E8;implFixed8;mkY1.r;fixed;C1;reference by name / definition
E8;implFixed8;mkY1.subject;"e8:fixedImpl";C2*;handle equality
E8;h8;Handle.subject;"e8:fixedImpl";C2*;handle equality
E8;h8;Handle.run;fixedImpl;C1;reference by name / definition
E8;e8E;ct.handle;h8;C1;reference by name / definition
E8;e8E;ct.accuracy;.within 2;C2;interval/accuracy in evidence: Serves key
E8;e8E;ct.lo;0;C2;interval/accuracy in evidence: Serves key
E8;e8E;ct.hi;65535;C2;interval/accuracy in evidence: Serves key
E8;e8E;proofE.id;"e8.fixed";U0;claim id string in evidence
E8;e8E;proofE.hwf;(proof);C3;proof term
E8;e8E;proofE.hs;(proof);C3;proof term
E8;evs8;evs;evs5 ++ [e8E];C1;reference by name / definition
E8;e8RecY;RecY5.need;needApprox;C1;reference by name / definition
E8;e8RecY;RecY5.conv;wordConvention;C1;reference by name / definition
E8;e8RecY;RecY5.impl;implFixed8;C1;reference by name / definition
E8;e8RecY;RecY5.evs;evs8;C1;reference by name / definition
E8;e8RecY;RecY5.convName;"word";U;RecY5.convName: label only
E8;e8RecY;RecY5.params;["x"];C2;Serves key
E8;e8RecY;RecY5.bounds;bounds*;C3;Bounds.inside
E8;e8RecY;RecY5.level;.proven;C2;Admit
E8;e8RecY;RecY5.admit;(proof);C3;proof term
E8;E8_outcome;Adoption.need;needFull;C1;reference by name / definition
E8;E8_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E8;E8_outcome;Adoption.impl;implSplit;C1;reference by name / definition
E8;E8_outcome;Adoption.evs;evs8;C1;reference by name / definition
E8;E8_outcome;Adoption.convName;"word";U;RecY5.convName: label only
E8;E8_outcome;Adoption.params;["x"];C2;params: Serves key
E8;E8_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E8;E8_outcome;Adoption.level;.proven;C2;level: Admit
E8;E8_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E8;E8_outcome;Adoption.need;needSmall;C1;reference by name / definition
E8;E8_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E8;E8_outcome;Adoption.impl;implDirect;C1;reference by name / definition
E8;E8_outcome;Adoption.evs;evs8;C1;reference by name / definition
E8;E8_outcome;Adoption.convName;"word";U;RecY5.convName: label only
E8;E8_outcome;Adoption.params;["x"];C2;params: Serves key
E8;E8_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E8;E8_outcome;Adoption.level;.proven;C2;level: Admit
E8;E8_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E8;E8_outcome;Adoption.need;needFull;C1;reference by name / definition
E8;E8_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E8;E8_outcome;Adoption.impl;implDirect;C1;reference by name / definition
E8;E8_outcome;Adoption.evs;evs8;C1;reference by name / definition
E8;E8_outcome;Adoption.convName;"word";U;RecY5.convName: label only
E8;E8_outcome;Adoption.params;["x"];C2;params: Serves key
E8;E8_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E8;E8_outcome;Adoption.level;.proven;C2;level: Admit
E8;E8_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E8;E8_outcome;Adoption.need;needApprox;C1;reference by name / definition
E8;E8_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E8;E8_outcome;Adoption.impl;implFixed;C1;reference by name / definition
E8;E8_outcome;Adoption.evs;evs8;C1;reference by name / definition
E8;E8_outcome;Adoption.convName;"word";U;RecY5.convName: label only
E8;E8_outcome;Adoption.params;["x"];C2;params: Serves key
E8;E8_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E8;E8_outcome;Adoption.level;.proven;C2;level: Admit
E8;E8_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E8;E8_outcome;Adoption.need;needApprox;C1;reference by name / definition
E8;E8_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E8;E8_outcome;Adoption.impl;implFixed;C1;reference by name / definition
E8;E8_outcome;Adoption.evs;[k1e, e8E];C1;reference by name / definition
E8;E8_outcome;Adoption.convName;"word";U;RecY5.convName: label only
E8;E8_outcome;Adoption.params;["x"];C2;params: Serves key
E8;E8_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E8;E8_outcome;Adoption.level;.proven;C2;level: Admit
E8;E8_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E8;E8_outcome;Adoption.need;needApprox;C1;reference by name / definition
E8;E8_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E8;E8_outcome;Adoption.impl;implFixed;C1;reference by name / definition
E8;E8_outcome;Adoption.evs;[k1e, e8E];C1;reference by name / definition
E8;E8_outcome;Adoption.convName;"word";U;RecY5.convName: label only
E8;E8_outcome;Adoption.params;["x"];C2;params: Serves key
E8;E8_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E8;E8_outcome;Adoption.level;.tested;C2;level: Admit
E8;E8_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E8;E8_outcome;Adoption.need;needApprox;C1;reference by name / definition
E8;E8_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E8;E8_outcome;Adoption.impl;implFixed8;C1;reference by name / definition
E8;E8_outcome;Adoption.evs;evs8;C1;reference by name / definition
E8;E8_outcome;Adoption.convName;"word";U;RecY5.convName: label only
E8;E8_outcome;Adoption.params;["x"];C2;params: Serves key
E8;E8_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E8;E8_outcome;Adoption.level;.proven;C2;level: Admit
E8;E8_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E8;E8_outcome;Adoption.need;needApprox;C1;reference by name / definition
E8;E8_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E8;E8_outcome;Adoption.impl;implFixed8;C1;reference by name / definition
E8;E8_outcome;Adoption.evs;[r4E];C1;reference by name / definition
E8;E8_outcome;Adoption.convName;"word";U;RecY5.convName: label only
E8;E8_outcome;Adoption.params;["x"];C2;params: Serves key
E8;E8_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E8;E8_outcome;Adoption.level;.proven;C2;level: Admit
E8;E8_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E9;implMixed;RecY1.name;"mixed";U;RecY1.name
E9;implMixed;RecY1.subject;fixedSubject;C1;reference by name / definition
E9;implMixed;RecY1.run;splitImpl;C1;reference by name / definition
E9;implMixed;RecY1.site;.wgsl;U;RecY1.site
E9;E9_outcome;Adoption.need;needApprox;C1;reference by name / definition
E9;E9_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E9;E9_outcome;Adoption.impl;implMixed;C1;reference by name / definition
E9;E9_outcome;Adoption.evs;[k1e];C1;reference by name / definition
E9;E9_outcome;Adoption.convName;"word";U;RecY5.convName: label only
E9;E9_outcome;Adoption.params;["x"];C2;params: Serves key
E9;E9_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E9;E9_outcome;Adoption.level;.tested;C2;level: Admit
E9;E9_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E9;E9_outcome;Adoption.need;needApprox;C1;reference by name / definition
E9;E9_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E9;E9_outcome;Adoption.impl;implFixed;C1;reference by name / definition
E9;E9_outcome;Adoption.evs;[k1e];C1;reference by name / definition
E9;E9_outcome;Adoption.convName;"word";U;RecY5.convName: label only
E9;E9_outcome;Adoption.params;["x"];C2;params: Serves key
E9;E9_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E9;E9_outcome;Adoption.level;.tested;C2;level: Admit
E9;E9_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E9;T8_subject_alone;Adoption.need;needApprox;C1;reference by name / definition
E9;T8_subject_alone;Adoption.conv;wordConvention;C1;reference by name / definition
E9;T8_subject_alone;Adoption.impl;implMixed;C1;reference by name / definition
E9;T8_subject_alone;Adoption.evs;[k1e];C1;reference by name / definition
E9;T8_subject_alone;Adoption.convName;"word";U;RecY5.convName: label only
E9;T8_subject_alone;Adoption.params;["x"];C2;params: Serves key
E9;T8_subject_alone;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E9;T8_subject_alone;Adoption.level;.tested;C2;level: Admit
E9;T8_subject_alone;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E10;e10RecY;RecY5.need;needFlip;C1;reference by name / definition
E10;e10RecY;RecY5.conv;flipConvention;C1;reference by name / definition
E10;e10RecY;RecY5.impl;implFixed;C1;reference by name / definition
E10;e10RecY;RecY5.evs;[k6e];C1;reference by name / definition
E10;e10RecY;RecY5.convName;"flip";U;RecY5.convName: label only
E10;e10RecY;RecY5.params;["x"];C2;Serves key
E10;e10RecY;RecY5.bounds;bounds*;C3;Bounds.inside
E10;e10RecY;RecY5.level;.tested;C2;Admit
E10;e10RecY;RecY5.admit;(proof);C3;proof term
E10;E10_outcome;Adoption.need;needApprox;C1;reference by name / definition
E10;E10_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E10;E10_outcome;Adoption.impl;implFixed;C1;reference by name / definition
E10;E10_outcome;Adoption.evs;[k6e];C1;reference by name / definition
E10;E10_outcome;Adoption.convName;"word";U;RecY5.convName: label only
E10;E10_outcome;Adoption.params;["x"];C2;params: Serves key
E10;E10_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E10;E10_outcome;Adoption.level;.tested;C2;level: Admit
E10;E10_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E10;E10_outcome;Adoption.need;needFlip;C1;reference by name / definition
E10;E10_outcome;Adoption.conv;flipConvention;C1;reference by name / definition
E10;E10_outcome;Adoption.impl;implFixed;C1;reference by name / definition
E10;E10_outcome;Adoption.evs;[k6e];C1;reference by name / definition
E10;E10_outcome;Adoption.convName;"flip";U;RecY5.convName: label only
E10;E10_outcome;Adoption.params;["x"];C2;params: Serves key
E10;E10_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E10;E10_outcome;Adoption.level;.tested;C2;level: Admit
E10;E10_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E11;e11RecY;RecY5.need;needFullW2;C1;reference by name / definition
E11;e11RecY;RecY5.conv;wordConvention;C1;reference by name / definition
E11;e11RecY;RecY5.impl;implSplit;C1;reference by name / definition
E11;e11RecY;RecY5.evs;[kf1E];C1;reference by name / definition
E11;e11RecY;RecY5.convName;"word";U;RecY5.convName: label only
E11;e11RecY;RecY5.params;["x"];C2;Serves key
E11;e11RecY;RecY5.bounds;bounds*;C3;Bounds.inside
E11;e11RecY;RecY5.level;.proven;C2;Admit
E11;e11RecY;RecY5.admit;(proof);C3;proof term
E11;E11_outcome;Adoption.need;needFullW2;C1;reference by name / definition
E11;E11_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E11;E11_outcome;Adoption.impl;implSplit;C1;reference by name / definition
E11;E11_outcome;Adoption.evs;[kf1E];C1;reference by name / definition
E11;E11_outcome;Adoption.convName;"word";U;RecY5.convName: label only
E11;E11_outcome;Adoption.params;["x"];C2;params: Serves key
E11;E11_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E11;E11_outcome;Adoption.level;.proven;C2;level: Admit
E11;E11_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E11;E11_outcome;Adoption.need;needSmall;C1;reference by name / definition
E11;E11_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E11;E11_outcome;Adoption.impl;implFixed;C1;reference by name / definition
E11;E11_outcome;Adoption.evs;[k1e];C1;reference by name / definition
E11;E11_outcome;Adoption.convName;"word";U;RecY5.convName: label only
E11;E11_outcome;Adoption.params;["x"];C2;params: Serves key
E11;E11_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E11;E11_outcome;Adoption.level;.tested;C2;level: Admit
E11;E11_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E11;E11_outcome;Adoption.need;needSmall;C1;reference by name / definition
E11;E11_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E11;E11_outcome;Adoption.impl;implFixed;C1;reference by name / definition
E11;E11_outcome;Adoption.evs;[k1e];C1;reference by name / definition
E11;E11_outcome;Adoption.convName;"word";U;RecY5.convName: label only
E11;E11_outcome;Adoption.params;["x"];C2;params: Serves key
E11;E11_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E11;E11_outcome;Adoption.level;.proven;C2;level: Admit
E11;E11_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E12;e12RecY;RecY5.need;needD;C1;reference by name / definition
E12;e12RecY;RecY5.conv;wordConvention;C1;reference by name / definition
E12;e12RecY;RecY5.impl;implDirect;C1;reference by name / definition
E12;e12RecY;RecY5.evs;[e5D];C1;reference by name / definition
E12;e12RecY;RecY5.convName;"word";U;RecY5.convName: label only
E12;e12RecY;RecY5.params;["x"];C2;Serves key
E12;e12RecY;RecY5.bounds;bounds*;C3;Bounds.inside
E12;e12RecY;RecY5.level;.proven;C2;Admit
E12;e12RecY;RecY5.admit;(proof);C3;proof term
E12;E12_outcome;Adoption.need;needD;C1;reference by name / definition
E12;E12_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E12;E12_outcome;Adoption.impl;implDirect;C1;reference by name / definition
E12;E12_outcome;Adoption.evs;[e5D];C1;reference by name / definition
E12;E12_outcome;Adoption.convName;"word";U;RecY5.convName: label only
E12;E12_outcome;Adoption.params;["x"];C2;params: Serves key
E12;E12_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E12;E12_outcome;Adoption.level;.proven;C2;level: Admit
E12;E12_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E12;E12_outcome;Adoption.need;needFull;C1;reference by name / definition
E12;E12_outcome;Adoption.conv;wordConvention;C1;reference by name / definition
E12;E12_outcome;Adoption.impl;implDirect;C1;reference by name / definition
E12;E12_outcome;Adoption.evs;[e5D];C1;reference by name / definition
E12;E12_outcome;Adoption.convName;"word";U;RecY5.convName: label only
E12;E12_outcome;Adoption.params;["x"];C2;params: Serves key
E12;E12_outcome;Adoption.bounds;bounds*;C3;bounds: Bounds.inside
E12;E12_outcome;Adoption.level;.proven;C2;level: Admit
E12;E12_outcome;Adoption.allowed;[];C2;allowed: Serves key env inclusion
E12;E12_outcome (reqY .Holds);req.need;needFull;C1;reference by name / definition
E12;E12_outcome (reqY .Holds);req.conv;wordConvention;C1;reference by name / definition
E12;E12_outcome (reqY .Holds);req.c;implDirect;C1;reference by name / definition
E12;E12_outcome (reqY .Holds);req.convName;"word";U;convName label only
E12;E12_outcome (reqY .Holds);req.params;["x"];C2;Serves key
E12;E12_outcome (reqY .Holds);req.bounds;boundsFull;C3;Bounds.inside
E12;E12_outcome (reqY .Holds);req.allowed;[];C2;Serves key env
E12;E12_outcome (forall e);req.need;needFull;C1;reference by name / definition
E12;E12_outcome (forall e);req.conv;wordConvention;C1;reference by name / definition
E12;E12_outcome (forall e);req.c;implDirect;C1;reference by name / definition
E12;E12_outcome (forall e);req.convName;"word";U;convName label only
E12;E12_outcome (forall e);req.params;["x"];C2;Serves key
E12;E12_outcome (forall e);req.bounds;boundsFull;C3;Bounds.inside
E12;E12_outcome (forall e);req.allowed;[];C2;Serves key env
```
