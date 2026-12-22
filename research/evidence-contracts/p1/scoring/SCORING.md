# P1-b comprehension scoring (experimenter, 2026-12-22T11:29Z)

Sealed files checked before scoring: RENAMING.md f3c949f0…7d7c, QUESTIONS-KEY.md af469f7e…742b (both equal SEALED.md).

Harness run 1 (sealed text as is, `lake env lean` on P0's package, 11:26:20Z): one error, at Q10 (`decide` proved the
positive item false); every other item compiled. Harness run 2 (Q10 negated to `¬ Admit … := not_admit_of (by decide +kernel)`,
11:28:02Z): rc=0. Under the sealed rule, Q10's scoring value is "no" and the prediction "yes" is reported as missed.
The cause is the shared-id weakest-record rule (the exhaustive run `e7a`, env:a, same id and range, defeats `e7b`):
the same mechanism behind both builders' E6/E7 SPEC MISMATCH.

Scoring values: 1 yes, 2 b, 3 no, 4 yes, 5 yes, 6 yes, 7 yes, 8 yes, 9 no, 10 no, 11 no, 12 yes.

| reviewer | answers | score |
|---|---|---|
| X1 | yes b no yes yes yes yes yes no no no yes | 12 |
| X2 | same | 12 |
| X3 | same | 12 |
| Y1 | same | 12 |
| Y2 | same | 12 |
| Y3 | same | 12 |

Design scores: X 12.0, Y 12.0 (tie). All six readers answered every question alike, so the test hit its ceiling and
does not discriminate the designs. Five readers noted that the product's `Requirement`/`serves` definitions were not in
the packet and answered Q5/Q8/Q10 from comments and examples (threat to validity: the packet, not the design, carried
the weakest-record rule).
