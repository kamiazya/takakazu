# Counter 3 (third counter)

## Alignment summary

Rows were aligned on (example, declaration, field, value): first exactly, after normalising quotes, spaces and bounds names; then on (example, declaration, field). Pure naming differences at one position were then aligned by hand: `RecX1 base` / `RecX1.(base)`; `req.c` / `reqX.record`, `reqY.record`; `evidence` / `Evid`; `hwf` / `wf`; `subject(..)` / `subject fn`; `Evid invariants` / `Evid.proof fields`; `ofY.h` / `mkY2_holds`. A handle pair written `<subject, run>` that one counter listed as one row and the other as two is expanded to two aligned values.

| design | counter 1 rows | counter 2 rows | listed by either | classed alike | class differs | only counter 1 | only counter 2 | agreement | strict (no hand alignment) |
|---|---|---|---|---|---|---|---|---|---|
| X | 712 | 706 (708 expanded) | 727 | 689 | 4 | 19 | 15 | 94.8% (689/727) | 90.1% (670/744) |
| Y | 706 | 711 (713 expanded) | 721 | 694 | 4 | 8 | 15 | 96.3% (694/721) | 91.9% (677/737) |

No disagreement involves a `U` or `U0` value or a `C2*` mark, so the decisions below cannot change UUF or C2*. The two counters' per-example U+U0 and C2* are identical in every example of both designs.

## Disagreements and decisions

"Not a value" means the row is not a separate written value under the procedure.

### Design X (38)

| n | example, declaration, field, value | counter 1 / counter 2 | decision | reason |
|---|---|---|---|---|
| 1 | E2 e2Contract env [toolCompiled] | C1 / C2 | C2 | shared row: an assumption name in evidence is C2 |
| 2 | E2 e2Contract errorDef .model | C2 / C1 | C2 | related to the ask by the Serves key, as other enum literals are |
| 3 | E4 e4Contract env [envFloat32] | C1 / C2 | C2 | shared row: an assumption name in evidence is C2 |
| 4 | E4 e4Contract errorDef .model | C2 / C1 | C2 | related to the ask by the Serves key, as other enum literals are |
| 5 | E1 E1_fit FitX.need needFull | C1 / - | C1 | written at an argument position of a design record (FitX need c) |
| 6 | E1 E1_fit FitX.c splitX | C1 / - | C1 | written at an argument position of a design record (FitX need c) |
| 7 | E2 binadeFit FitX.need needBinade | C1 / - | C1 | written at an argument position of a design record (FitX need c) |
| 8 | E2 binadeFit FitX.c mulThirdC | C1 / - | C1 | written at an argument position of a design record (FitX need c) |
| 9 | E4 hostFit FitX.need needBinade | C1 / - | C1 | written at an argument position of a design record (FitX need c) |
| 10 | E4 hostFit FitX.c hostC | C1 / - | C1 | written at an argument position of a design record (FitX need c) |
| 11 | E6 E6_fit FitX.need needW1 | C1 / - | C1 | written at an argument position of a design record (FitX need c) |
| 12 | E6 E6_fit FitX.c fixedW1X | C1 / - | C1 | written at an argument position of a design record (FitX need c) |
| 13 | E2 e2Contract_wf WF proof | C3 / - | not a value | a proof is listed at the field that takes it (runG.hwf, already counted) |
| 14 | E4 e4Contract_wf WF proof | C3 / - | not a value | a proof is listed at the field that takes it (runG.hwf, already counted) |
| 15 | E5 e5Evs evidence list | C1 / - | not a value | a list definition body is at no field or argument position; its use is counted |
| 16 | E6 e6Evs evidence list | C1 / - | not a value | a list definition body is at no field or argument position; its use is counted |
| 17 | E6 e6EvsD evidence list | C1 / - | not a value | a list definition body is at no field or argument position; its use is counted |
| 18 | E7 e7Evs evidence list | C1 / - | not a value | a list definition body is at no field or argument position; its use is counted |
| 19 | E7 e7EvsD evidence list | C1 / - | not a value | a list definition body is at no field or argument position; its use is counted |
| 20 | E8 e8Evs evidence list | C1 / - | not a value | a list definition body is at no field or argument position; its use is counted |
| 21 | E5 E5_outcome E5Outcomes.evs | C1 / - | not a value | argument of a user Prop, not of a record, ask or evidence builder |
| 22 | E8 E8_outcome E5Outcomes.evs | C1 / - | not a value | argument of a user Prop, not of a record, ask or evidence builder |
| 23 | E8 e8_holds contract statement, one row | C3 / - | not a value | a theorem statement is not a proof term; its values are counted one by one (next four) |
| 24 | E8 e8_holds ct.handle hE8 | - / C1 | C1 | written at a contract-builder position, classed as in e8E |
| 25 | E8 e8_holds ct.accuracy .within 2 | - / C2 | C2 | written at a contract-builder position, classed as in e8E |
| 26 | E8 e8_holds ct.lo 0 | - / C2 | C2 | written at a contract-builder position, classed as in e8E |
| 27 | E8 e8_holds ct.hi 65535 | - / C2 | C2 | written at a contract-builder position, classed as in e8E |
| 28 | E5 e5Direct builder contract argument ct(..) | - / C1 | C1 | an argument of an evidence builder, produced by a definition |
| 29 | E6 e6Est builder contract argument ct(..) | - / C1 | C1 | an argument of an evidence builder, produced by a definition |
| 30 | E6 e6EstD builder contract argument ct(..) | - / C1 | C1 | an argument of an evidence builder, produced by a definition |
| 31 | E7 e7a builder contract argument ct(..) | - / C1 | C1 | an argument of an evidence builder, produced by a definition |
| 32 | E7 e7b builder contract argument ct(..) | - / C1 | C1 | an argument of an evidence builder, produced by a definition |
| 33 | E7 e7bD builder contract argument ct(..) | - / C1 | C1 | an argument of an evidence builder, produced by a definition |
| 34 | E8 e8E builder contract argument ct(..) | - / C1 | C1 | an argument of an evidence builder, produced by a definition |
| 35 | E8 E8_outcome fit (2nd) | - / C3 | not a value | proof terms are listed once per field per declaration |
| 36 | E8 E8_outcome fit (3rd) | - / C3 | not a value | proof terms are listed once per field per declaration |
| 37 | E8 E8_outcome admit (2nd) | - / C3 | not a value | proof terms are listed once per field per declaration |
| 38 | E8 E8_outcome admit (3rd) | - / C3 | not a value | proof terms are listed once per field per declaration |

### Design Y (27)

| n | example, declaration, field, value | counter 1 / counter 2 | decision | reason |
|---|---|---|---|---|
| 1 | E1 E1_outcome proof argument of ofY (mkY2_holds split splitSubject) | C3 / C1 | C3 | a proof term |
| 2 | E2 e2E env [toolCompiled] | C1 / C2 | C2 | shared row: an assumption name in evidence is C2 |
| 3 | E4 e4E env [envFloat32] | C1 / C2 | C2 | same |
| 4 | E2 f32Contract errorDef .model | C2 / C1 | C2 | related by the Serves key |
| 5 | E5 evs5 evidence list | C1 / - | not a value | a list definition body is at no field or argument position |
| 6 | E6 evs6 evidence list | C1 / - | not a value | a list definition body is at no field or argument position |
| 7 | E6 evs6D evidence list | C1 / - | not a value | a list definition body is at no field or argument position |
| 8 | E7 evs7 evidence list | C1 / - | not a value | a list definition body is at no field or argument position |
| 9 | E7 evs7D evidence list | C1 / - | not a value | a list definition body is at no field or argument position |
| 10 | E8 evs8 evidence list | C1 / - | not a value | a list definition body is at no field or argument position |
| 11 | E2 f32Contract_wf WF proof | C3 / - | not a value | counted at the field that takes it (hwf) |
| 12 | E4 host_ne_mul handle literals | C3 / - | not a value | a lemma about core handles, not a record, ask or evidence builder position |
| 13 | E5 e5D builder contract argument ct(..) | - / C1 | C1 | an argument of an evidence builder, produced by a definition |
| 14 | E6 e6Est builder contract argument ct(..) | - / C1 | C1 | an argument of an evidence builder, produced by a definition |
| 15 | E6 e6RunD builder contract argument ct(..) | - / C1 | C1 | an argument of an evidence builder, produced by a definition |
| 16 | E6 e6EstD builder contract argument ct(..) | - / C1 | C1 | an argument of an evidence builder, produced by a definition |
| 17 | E7 e7a builder contract argument ct(..) | - / C1 | C1 | an argument of an evidence builder, produced by a definition |
| 18 | E7 e7b builder contract argument ct(..) | - / C1 | C1 | an argument of an evidence builder, produced by a definition |
| 19 | E7 e7bD builder contract argument ct(..) | - / C1 | C1 | an argument of an evidence builder, produced by a definition |
| 20 | E8 e8E builder contract argument ct(..) | - / C1 | C1 | an argument of an evidence builder, produced by a definition |
| 21 | E2 f32RunE Evid.wf hwf | - / C3 | C3 | a proof field of the evidence record, distinct from the other proof fields |
| 22 | E7 E7_distinct admit | - / C3 | C3 | the only admit proof listed for that declaration |
| 23 | E8 E8_outcome admit (1st) | - / C3 | C3 | first admit proof of the declaration |
| 24 | E8 E8_outcome admit (2nd) | - / C3 | not a value | listed once per field per declaration |
| 25 | E8 E8_outcome admit (3rd) | - / C3 | not a value | listed once per field per declaration |
| 26 | E8 E8_outcome admit (4th) | - / C3 | not a value | listed once per field per declaration |
| 27 | E9 E9_outcome admit | - / C3 | C3 | the only admit proof of the declaration |

## Final totals

| example | X U+U0 | X C2* | Y U+U0 | Y C2* |
|---|---|---|---|---|
| E1 | 2 | 0 | 2 | 0 |
| E2 | 7 | 1 | 11 | 0 |
| E3 | 9 | 0 | 6 | 0 |
| E4 | 7 | 1 | 6 | 0 |
| E5 | 10 | 0 | 10 | 0 |
| E6 | 8 | 0 | 7 | 0 |
| E7 | 10 | 0 | 11 | 0 |
| E8 | 3 | 1 | 10 | 2 |
| E9 | 1 | 0 | 5 | 0 |
| E10 | 5 | 0 | 3 | 0 |
| E11 | 3 | 0 | 4 | 0 |
| E12 | 6 | 0 | 5 | 0 |
| total | 71 | 3 | 80 | 2 |

## Notes

- C2* here is the primary count both counters gave (hand-written subject strings only). Counter 2 also reports a broader column (X 125, Y 119) that adds user params and allowed lists; counter 1 has no counterpart, and it is not used here. The procedure's wording of C2* could be read to include them.
- Agreed classes were not re-judged. Both counters marked the Y `f32Claim` premises `[]` (U0) and scope `""` (U) although the table has no row for them; both are in Y's total.
- The procedure does not settle the granularity of composite arguments, evidence-list definitions or repeated proofs; the decisions above are mine and affect only non-UUF rows.
- The mechanical cross-check in the procedure was not run (not part of this task).
