# P1-b specification

Written 2026-12-22T09:05Z, before any P1-b build. This is the one written specification that every P1-b design
is built from. It is normative for the builder. Where it and any other text disagree, this file wins.

## 1. What you are given

Your tree holds these, and you must not edit any of them:

- **The product.** The whole product tree. In particular:
  - `Evidentc.Realization` (`Need`, `Fit`, `Bounds`, `Convention`, `Realization`, `Level`);
  - `Evident.Verification.Assurance` (`Status`, `Claim`, `checkAllowing`);
  - `Evidentc.Realization.Examples` (`scale`, `directImpl`, `splitImpl`, `fixedImpl`, the realizations `direct`,
    `split` and `fixed`, `wordInterface`, `wordConvention`, the needs and bounds).
- **The common core**, in `research/p1b/EvidenceContracts/`:
  - `Core`: `Handle`, `EContract` (with `WF` and `Holds`), `Serves`, `Kind`, `Evid`, `Admit`, and the theorems
    `serves_sound`, `Admit.product`, `Admit.holds_of_proven`, `admit_antimono`, `admit_of_append`;
  - `Schemes`: the claim-id functions;
  - `Fixtures`: the handles `hFixed`, `hSplit`, `hDirect`, `hMixed`, `hSplitFixed`, the second convention
    `flipConvention`, the contract builder `ct`, the evidence builders `runE`, `proofE`, `estimateE`, and the
    proofs `split_holds`, `fixed_holds`, `fixedWide_holds`, `direct_holds`;
  - `Controls`: the controls on the core, with their data:
    - the controls: K1–K7, K5a, K5b, KREF, KREF2, KREF3, KF1, KSUP, KSR, KID, KCONV, KFUN, KSAMP and R1–R6;
    - their data: `k1e`, `k1r`, `k3r`, `k5br`, `k6e`, `k6be`, `kf1E`, `r1Req`, `r4E`, `r5T2`, `r5Evs`, `r5T1`,
      `r5T2r`, `r5T3r`, `r6E`, `r6Req`, `krefE`, `krefR`, and so on.
- **Your design**: `P1Design/Own.lean`. These are the design's records.
- **Your design's adapter**: `P1Design/OwnAdapter.lean`. It is the one normative map from your design's records
  to the core. It defines:
  - a function computing the required `EContract` from your records, the use's `Convention` and `Bounds`, the
    need's accuracy and the allowed names;
  - one adoption record carrying an `Admit` proof;
  - an EC8 theorem (`…meets_of_proven`);
  - some controls restated on your design.

**What a record means.** Each core type has one meaning:

- **`EContract`**: a statement that one implementation (a `Handle`: a subject string and a function), called
  through one convention, meets one accuracy on one box of inputs, under a list of assumption names.
- **`Evid`**: a record that such a statement was established, and how: by proof, by an exhaustive run, by a
  sampled run, or as an estimate. It carries the claim that the product reads.
- **`Admit evs r lv`**: some record in `evs` serves `r`, and the product admits it at level `lv`. To serve means
  the same handle, the same convention, and a key that is at least as strong.

## 2. What you build

One or more Lean files under `research/p1b/P1b/`, in the namespace `EvidenceContracts.P1b`. They import only:

- the product;
- `EvidenceContracts.*`;
- `RealizationEvidence.*` as present in your tree;
- `P1Design.*`.

**Rules.**

- No `sorry`, no `axiom`, and no `native_decide`.
- `decide +kernel` is allowed.
- Every theorem must build with `lake build` in your tree.

**What the user writes, and what is computed.** Write each example as a user of your design would write it:

- construct your design's own records;
- reach the core only through your adapter;
- use your design's own helper functions where they exist (for example, a conversion from a product
  `Realization`).

Never construct an `EContract` for a requirement by hand when your adapter computes it. Evidence (`Evid`) may be
built with the core's fixture builders, because evidence is the issuer's, not the design's.

## 3. Meaning sentences and `denote_iff`

For every record type of your design that an example constructs:

1. Write one docstring sentence on what an inhabitant means.
2. Write a theorem `<Type>.denote_iff` that states, as an `↔`, the core proposition that an inhabitant amounts
   to. Typically this is `Nonempty (…) ↔ Admit evs (adapter requirement) lv ∧ <the design's other fields>`.

If the `↔` cannot be stated, write a comment `-- denote_iff: not expressible: <reason>` in its place.

## 4. Required theorems (T1–T8)

Each is a named theorem in `P1b`. A missing one is written as a comment `-- Tn: not expressible: <reason>`.

| # | name | statement |
|---|---|---|
| T1 | `T1_roundtrip` | converting a product `Realization` into your design's implementation record and back gives the same `Realization`, by `rfl` |
| T2 | `T2_fit_iff` | your design's fit data for a need amounts to the product's `Fit` for that need (an `↔`) |
| T3 | `T3_meets` | at `proven`, the need's accuracy holds on every input the use supplies (the conclusion of `Fit.meets`), from your adoption record |
| T4 | `T4_evidence` | from your adoption record, a record in the evidence list serves the adapter's requirement and the product admits it |
| T5 | `T5_inside` | every input in the need's space lies inside the adapter's requirement range under the use's convention (the `Bounds` correspondence) |
| T6 | `T6_no_refusal` | your adoption record exists iff the product gives no refusal for the computed ask |
| T7 | `T7_contract` | the adapter's requirement is well formed and its handle, convention and range are those of your records (EC1–EC6 through the adapter) |
| T8 | `T8_subject_alone` | a subject string alone cannot reuse evidence: for E9's data, no adoption record exists |

You may add convenience theorems. They are counted in their own column.

## 5. Examples E1–E12

Each example is a section `section Ek` holding:

- the records a user writes;
- one theorem `Ek_outcome`, the conjunction of the outcomes listed.

"Admitted" means: construct your adoption record with these data. "Refused" means: prove that no adoption record
with these data exists (`¬ Nonempty …` or `IsEmpty …`).

Every range is of the one argument `x`, and every accuracy is the need's.

| | data | outcomes |
|---|---|---|
| E1 | `split` (product), proof that it is exact on every word (`kf1E`'s contract), need: exact on every word | admitted at `proven`; T1 holds for `split` |
| E2 | the binary32 interface of `RealizationEvidence.F32` (`f32Interface`, `thirdModel`, `needBinade`, `boundsBinade`), implementation `mulThird`; one exhaustive-run record, `within 1` on the binade, with assumption `tool:lean-compiled-evaluation` | refused at `tested` when the requirement allows no names; admitted at `tested` when it allows `tool:lean-compiled-evaluation` |
| E3 | `fixedImpl`, evidence `r5Evs` (a proof on `[0, 65535]`, a run on `[65536, 93623]`, and the refutation record at 93624) | `[0, 65535]` admitted at `proven`; `[65536, 93623]` admitted at `tested` and refused at `proven`; `[65536, 93624]` refused at `tested` |
| E4 | E2's interface, implementation `hostMulThird`; one exhaustive-run record, `within 1` on the binade, with assumption `envFloat32` | refused at `tested` when the requirement does not allow `envFloat32`; admitted at `tested` when it does; the record does not admit `mulThird`, and E2's record does not admit `hostMulThird` |
| E5 | `direct`, `split`, `fixed` (product) with proof evidence of each over its honest range | `split` admitted for exact on every word; `direct` admitted for exact on `[0, 65535]` only; `fixed` admitted for `within 2` on `[0, 65535]`; `fixed` with run evidence only: refused at `proven`, admitted at `tested` |
| E6 | `fixedImpl`: a proof of `within 2` on `[0, 65535]`, a run of `within 1` on `[0, 65535]`, and an estimate of `within 1` | `within 1` on `[0, 65535]` admitted at `tested` (from the run); the estimate alone admits nothing |
| E7 | one implementation, `fixedImpl`, with three records: a proof on `[0, 65535]`; an `exhaustiveRun` on `[65536, 93623]` with assumption `env:a`; a `sampledRun` on `[65536, 93623]` with assumption `env:b`. Admission only, no selection | `[0, 65535]` admitted at `proven`; `[65536, 93623]` refused at `tested` when no names are allowed; admitted at `tested` when `env:a` is allowed |
| E8 | E5 plus a fourth implementation: `fixedImpl` under the new subject string `"e8:fixedImpl"`, with a proof on `[0, 65535]` (`fixed_holds`) | E5's outcomes unchanged; the fourth admitted for `within 2` on `[0, 65535]` at `proven`; `fixed`'s evidence does not admit the fourth |
| E9 | two implementations with one subject string: `hMixed` (`fixed`'s subject, `split`'s function), evidence `[k1e]` | refused at `tested` for `within 2` on `[0, 65535]` (P0 K5b) |
| E10 | `fixedImpl` under two conventions, `wordConvention` and `flipConvention`, each with its own `Bounds`; evidence `k6e` (recorded under `flipConvention`) | refused under `wordConvention` (P0 K6); admitted at `tested` under `flipConvention` |
| E11 | `split`, exact proof on every word (`kf1E`), need: `within 2` on every word | admitted at `proven` (P0 R1); and the reverse, `within 2` evidence `k1e` for an exact need on `[0, 65535]`, is refused (P0 K1) |
| E12 | `direct`, a proof of exact on `[0, 613566756]` (`direct_holds`) | admitted at `proven` on `[0, 613566756]`; refused at `proven` on every word; the contract "exact on every word" does not hold (P0 `EC7_range`), so no proof record for it can be built |

If an outcome above disagrees with what Lean proves, state what Lean proves. Keep the theorem, and add a
comment `-- SPEC MISMATCH: <what holds instead>`. Do not change the data to fit the outcome.

## 6. Controls through your adapter

Restate each of the following `Controls` theorems, or the stated part of one, through your adapter. Use the name
`<control>_own`, and skip any your adapter file already restates:

- `K2_C`, `K3_C`, `K4_C`, `K5a_C`, `K7_C`;
- `KREF_C`, `KREF_C_limit`, `KREF2_C`, `KREF3_C`, `KF1_C`;
- `KSR`, in its last conjunct only (`Admit [ksrE, ksrD, ksrF] ksrReq .proven`). `KID` concerns scheme D only and
  is not restated;
- `KSAMP_limit`;
- the first conjunct, the `Admit` one, of each of `KREF3_C_distinct`, `KF1_C_distinct`, `KCONV` and `KFUN`;
- `R1_C`, `R2_C`, `R3_C`, `R4_C`, and every conjunct of `R5_C`.

Your adapter file already restates K1, K5b, K6, KSUP, R5's second tier and R6. Write a refused control as "no adoption
record exists", and an admitted one as a constructed record. A control you cannot state through the adapter is
written as `-- <control>_own: not expressible: <reason>`.

## 7. Shared mutants

For each mutant below, write a variant of the relevant record of your design (a copy of the structure or
function, named `M_<name>`). Then add one theorem `M_<name>_killed`: a control that the original refuses is
accepted by the mutant, or a property that the original proves fails for the mutant. If a mutant cannot be
formed in your design, write `-- M_<name>: not applicable: <reason>`.

| name | meaning |
|---|---|
| `dropProof` | the proof obligation at `proven` is removed |
| `freeConv` | the convention is no longer tied to the use's convention |
| `freeSubject` | the subject is no longer tied to the function |
| `handRange` | the ask's range is written by hand rather than computed from `Bounds` |
| `assumedAsTested` | `assumed` is counted as `tested` |
| `reuseId` | one id is reused between two contracts |
| `noRange` | a `proven` value is accepted without a range |
| `wildcard` | the allowed list is read as a wildcard |

## 8. What you report

At the end, list:

- every declaration you added, with one line for each;
- every "not expressible", "not applicable" and "SPEC MISMATCH" item, with its reason;
- the files you read.
