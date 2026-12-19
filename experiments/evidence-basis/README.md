# evidence-basis: evidence kept apart from the realization method, connected to `selectWith`

The question, the predictions P1 to P8, their falsification conditions and the negative
controls were written before any code, in [PREREGISTRATION.md](PREREGISTRATION.md). No
prediction was changed after a result; there is no amendment.

## Question

Design C keeps the realization method apart from its evidence: the evidence is a separate
value (`Basis f`, indexed by the generated function `f`) whose kind decides the level (proof
gives `proven`, measurement gives `tested`), with assumptions taken from a registered
enumeration and measurement records whose kind and count are checked when they are built. Can
it connect, through a research adapter only, to the candidate selection `selectWith`, and how
does the selection of one fixed method change when only its evidence changes?

Result: **refuted as registered.** The preregistration records the whole connection as
refuted if P1, P3, P5 or P6 is falsified, and P3 is falsified by the empty profile: under it
`selectWith` chooses the candidate with a proof under an assumption, and also the one with no
evidence (documented behaviour of `selectWith`, below). P2 is refuted as worded for the same
reason. **Restricted to non-empty profiles**, the adapter connects to `selectWith` without
changing it and the eight properties hold for the candidates it builds (theorems where stated,
pinned evaluations for the fixture); this restriction is a reading after the result, not a
registered criterion. The strong form of P4 is false, as predicted. Five limits of the current
selection and assurance model were found (below); none is a change made here. The registered
assumption `inputsBelow65536` is a false proposition (see Limits), so the proof under it
(E3) is vacuous.

## Fixed commits

- Candidate selection: `37f3d92`. Realization plan: `4b42ed1`. Built on their merge
  `36197ad`. Neither is on `main` (`e4d2205`) when this was written.
- Not changed: `std/Evident/Computation/Realization.lean`, `Evidentc/Realization/*.lean`,
  `std/Evident/Verification/Assurance.lean`, `Evidentc/Claim.lean`.

## What is here

- `EvidenceBasis/Basis.lean`: the adapter. `Assumed` (the registry: name and proposition,
  `Assumed.name_injective`), `Spec` (what a proof about a generated function states),
  `Exhaustive` and `Sampled` (records checked at construction), `Basis`, `Basis.status`
  (the derived level), `Basis.claims` (claims about `subject .rust f.print`, over ranges on the
  parameter names of `f`; a record whose stated subject is not that of `f` gives none; a sample
  gives one claim per point), `Method` and `Method.candidate` (the `Selection.Candidate` of a
  method), `allowing` (allowed assumptions by registered names), and the general theorems.
- `EvidenceBasis/Cases.lean`: the fixture (the function generated for `direct` by `Plan.code?`,
  under `scale` and under `scale2`; that of `split`), the proofs E3 and E4 from `Fit.meets`
  through `Lowering.meets`, the kernel refutation of E3's statement without its assumption,
  and the pinned tables.
- `EvidenceBasis/Controls.lean`: the inputs that must not elaborate, with their messages, and
  the pinned statements of `Fit.meets`, `Fit.serves` and `Realizes`.
- `Emit.lean`, `main.rs`, `oracle.py`: the printed text and the records, the driver and an
  oracle that computes `7 * x // 10` itself.

## Results

Selection of the method `M` alone (`chosen` / `-` excluded), quality requirement: fewest
divisions. `Pp`: proven over `[0, 65535]`; `Pt`: tested over `[0, 65535]`; `Px`: tested at
`10`. Pinned by `#guard table`; the same rows with the candidate `split` (proven) beside it are
pinned by `#guard table2` (`split` is chosen exactly where `M` is excluded).

| Evidence of `M` | `Pp` | `Pt` | `Px` |
|---|---|---|---|
| E0 none | - | - | - |
| E1 sampled, 5 points | - | - | chosen |
| E2 exhaustive, 65536 inputs | - | chosen | chosen |
| E3 proof assuming `inputs_below_65536`, full word range | - | - | - |
| E4 proof over `[0, 65535]` | chosen | chosen | chosen |
| E2 + E4 | **-** | chosen | chosen |
| E1 + E4 | chosen | chosen | chosen |

| Property | Result | Where |
|---|---|---|
| 1 measurement never becomes a proof | supported | `measured_tested`, `measured_not_chosen`, `proof_proven`; controls: no `status` field, no `level` argument, three kind/count mismatches (`Controls`) |
| 2 allowing does not strengthen | **refuted as registered** (empty profile); otherwise supported | `e3_not_unconditional` (`direct_not_spec_full`, `Assumed.not_inputsBelow65536`), `assuming_not_chosen`, `e3_not_chosen`; `checkAllowing` guards |
| 3 non-allowed assumption not selected | **refuted as registered** (empty profile); otherwise supported | `assuming_not_chosen`; `checkAllowing` unmet with `[]` and `[wrappingMulIsMod]`, met with `[inputsBelow65536]`; `Assumed.name_injective`, `allowing_names`; NC3 `Rogue` |
| 4 several independent pieces of evidence | supported; strong form false as predicted | `candidate_claims_subject`, `candidate_claims_status`; E2+E4 excluded under `Pp` (record pinned) |
| 5 not movable to another implementation | supported | type error pinned; `exhaustive_foreign`, `sampled_foreign`, `claims_subject`; NC5 |
| 6 not reused after a change | supported | type error pinned; guards on `M2`; NC6 |
| 7 selection depends on the requirement | supported | `table`, `table2`; NC7 |
| 8 `Realizes` and its theorems unchanged | supported | pinned `#check`/`#print`; E4 from `Lowering.meets` (= `Fit.meets`); no `namespace Evident*` in the adapter; NC8 |
| measured side | supported | `rustc` 1.97.0: 65536 inputs (E2) and 5 points (E1) exact; record subjects equal the subject of the text; NC-oracle |

## Counterexamples and limits found

1. **The empty profile admits any evidence** (refutes P2 and P3 as registered).
   `selectWith [] q [cand M [e3]]` and `selectWith [] q [cand M []]` choose `direct` (pinned).
   Documented behaviour of `selectWith`; the prediction did not exclude it. Fix candidates:
   the path from a plan always asks the realization's claim (`Plan.requirements` is never
   empty), so a selection fed from plans could take its profile from them.
2. **A weaker record beside a proof over the same range defeats the proof.** E2 + E4 is
   excluded under `Pp`: with one id, one subject and one range, the assurance model compares
   the records and the weakest decides. Adding a correct exhaustive test removes the candidate
   that the proof alone admits. Whether a test and a proof of one statement should be read as
   disagreeing records is the model's decision; this experiment does not change it.
3. **An assumption is a name in the assurance model.** A claim written by hand that carries
   `inputs_below_65536` for another proposition meets a requirement that allows the
   registered assumption of that name (`rawNamed`, pinned). The adapter prevents this only for
   the claims it builds.
4. **`Selection.Candidate.claims` accepts any claim.** A tested claim written by hand with
   `M`'s subject admits `M` (NC5). The binding to the code holds for the adapter's claims.
5. **`tested` does not say exhaustive or sampled.** The adapter gives a sample one-point
   claims, so a sample never covers a range; a claim built otherwise could.

## What the current selection lacks for C (proposals, not changes)

- an entry that judges candidates with allowed assumptions (`checkAllowing`): `selectWith`
  uses the plain check, so under a non-empty profile a proof under an allowed assumption is
  not selectable (under the empty profile any candidate is). Such an entry must also refuse
  false or unchecked assumption propositions: here `inputsBelow65536` holds of no 32-bit word
  domain, so anything can be proved under it, and allowing it would admit wrong code;
- a way to build candidates from evidence values so that the level, the assumptions and the
  subject are derived, not written;
- allowed assumptions identified by a registered key with its proposition, not by text;
- the kind and count of a measurement in what a requirement can ask for.

## Limits

- `inputsBelow65536` is registered with a false proposition (every 32-bit word below `65536`),
  so the proof under it (E3) proves nothing about `M`; a registry that pairs a name with a
  proposition does not by itself check that the proposition is the intended, satisfiable one.
- `Sampled` counts repeated points (no `Nodup`), and `Exhaustive`'s `hi` has no 32-bit bound.
- `Spec` is about the syntax tree's `eval`. That the printed text means that value for
  `rustc` is the printer's and is not proved; the runs observe it on the inputs of E1 and E2
  only.
- A measurement record is the statement of a run. The check re-runs the text on the record's
  inputs and compares the record's subject with the text; it does not authenticate a record
  made elsewhere.
- One method, one model, one site (Rust). The outcomes that depend on printed text are
  evaluated by compiled code (`#guard`), not by the kernel.

## Reproduce

```sh
bash tests/library/check.sh
bash experiments/evidence-basis/check.sh
```

Recorded run: Lean 4.36.0, rustc 1.97.0 (2d8144b78 2026-07-07), Python 3, Linux x86-64, with
`LEAN_NUM_THREADS=1`. Exit code 0. 34 axiom reports (29 stated theorems and 5 proof fields of structures), axioms `propext`, `Classical.choice` and
`Quot.sound` only; 30 `#guard` and 12 `#guard_msgs`.
