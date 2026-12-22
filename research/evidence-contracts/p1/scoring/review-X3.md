# Review X3 (design X)

1. yes — that is `fixedX`, and `E5_fixedRun` admits it at `tested` for `needApprox` from `[k1e]`, which is E9's evidence.
2. b — `Serves` requires an equal handle (subject and function), so only evidence recorded for `split`'s function under `fixed`'s subject matches; ids, range and allowed names do not change the handle.
3. no — `Serves` compares the conventions themselves, not the `"word"` label, so the flipped record does not match (`K6_C.2`).
4. yes — the two conventions are the same function and `servesKey` ignores `convName`, so differing labels do not block admission.
5. yes — the handle and convention match, exact implies within 2 (`R1_C`), and `[0, 65535]` lies inside every word.
6. yes — `Accuracy.implies` takes within 0 to exact, as `R6_C` shows at `proven` on every word.
7. yes — the proof `r4E` covers exactly `[0, 65535]`, and `proven` satisfies a `tested` ask.
8. yes — the run `r5T2` over `[65536, 93623]` covers `[70000, 80000]`, and the refutation at 93624 lies outside it.
9. no — `Admit` needs one record whose range covers the whole requirement, and neither `[0, 65535]` nor `[65536, 93623]` covers `[0, 93623]`.
10. no — under the shared id, the `env:a` run over the same range carries a disallowed name, and the weakest-record rule then defeats the `env:b` run (the mirror of E7's stated mismatch).
11. no — the only records over that range are `tested` runs, and the only proof covers `[0, 65535]`.
12. yes — the proof of `direct` exact on `[0, 613566756]` covers the narrower range `[0, 65535]` with the same handle and convention.
