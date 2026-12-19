# Preregistration: evidence separated from the realization method, connected to `selectWith`

Written before any code of this experiment and before any outcome is evaluated. Later edits
are appended under "Amendments" with a reason; the text above them is not rewritten, and no
prediction, falsification condition or control is relaxed after a result.

## Fixed commits

- The candidate selection under test: `37f3d92` (`Evidentc/Realization/Select.lean`,
  `selectWith`, `Selection.Candidate`, `Selection.Admitted`).
- The realization plan under test: `4b42ed1` (`std/Evident/Computation/Realization.lean`:
  `Accuracy`, `Realizes`, `Realization`, `Need`, `Fit`, `Fit.meets`, `Fit.serves`;
  `Evidentc/Realization/Plan.lean`: `Plan.code?`, `Plan.claimRequirement`, `subject`).
- The experiment is built on the merge of the two, `36197ad`. Neither is on `main` (`e4d2205`)
  at the time of writing. None of their files is edited; the assurance model
  (`std/Evident/Verification/Assurance.lean`, `Evidentc/Claim.lean`) is not edited.

## Question

A realization method (here: the Rust function that the plan generates for one realization)
and the evidence for it are kept apart, as design C states: the evidence is a value of a
separate type `Basis f`, indexed by the generated function `f`, with the kinds `proof`,
`proofAssuming` (over a registered enumeration of assumptions, each pairing a name with a
proposition), `exhaustive` and `sampled` (measurement records whose kind and count are checked
when they are built). The level of the claim is derived from the kind (proof gives `proven`,
measurement gives `tested`); no constructor takes a level. A measurement record states the
subject of the code it was run on, and is accepted for `f` only when that subject is the one
computed from the text of `f` (`subject .rust f.print`, as `Plan.claimRequirement` computes
it); a proof is bound to `f` by its type.

Can this connect to the current selection (`selectWith`) through a research adapter only, and
how does the selection of one fixed method change when only its evidence changes: none,
sampled test, exhaustive test, proof under an assumption, unconditional proof?

## Fixture

The model `scale x = 7 * x / 10`, the realization `direct` (`x * 7 / 10` on `u32`) and its plan
for inputs below `65536`, exact, in Rust (`Evidentc.Realization.Examples.planSmall`,
`directLowering`). The method `M` is the function that `Plan.code?` generates for it under the
name `scale`. The claim id is that of the realization, `scale.direct.realizes`. The asked range
`R` is `x` in `[0, 65535]`.

Evidence variants for `M`:

- E0: none;
- E1: sampled, the points `0, 1, 9, 10, 65535` (5 points); each point gives one claim over the
  one-point range of that point (a sample is not a claim over the interval it was drawn from);
- E2: exhaustive over `R`, count 65536: one claim over `R`;
- E3: proof under the registered assumption `inputs_below_65536` over the full word range
  `[0, 4294967295]`;
- E4: unconditional proof over `R`, derived from `Fit.meets` through the lowering;
- E2+E4, E1+E4: two pieces of evidence on one method.

Profiles (each requirement states no subject, so `selectWith` asks it about the candidate's own
subject): `Pp` = realizes `proven` over `R`; `Pt` = realizes `tested` over `R`; `Px` = realizes
`tested` over `[10, 10]`. Quality requirement: no hard constraint, objective `divisions`.
Allowed assumptions are evaluated with the assurance model's `checkAllowing` (the selection has
no allowing profile).

## Predictions

Each is falsified by the observation named after it.

P1 (a measurement never becomes a proof). Every claim built from a measurement record has the
status `tested`, for every record (kernel theorem); no constructor of `Basis` accepts a level.
Under `Pp` the candidate with E1 or E2 alone is excluded and not chosen (theorem for every
measurement-only list; pinned run). NC1: writing a level when building a basis is a type error
(pinned message); a measurement record with a kind and count that disagree does not elaborate
(three pinned errors: exhaustive with a count other than the size of its range, sampled with a
count other than its number of points, sampled with a count equal to the size of the range).
Falsified if any measurement-built claim has the status `proven`, if E1 or E2 alone is chosen
under `Pp`, or if one of the pinned errors is not raised.

P2 (allowing an assumption does not strengthen the proof). The claim built from E3 is the same
term whatever is allowed, has the status `proven` and carries the assumption's name; under the
plain check, and so under `selectWith`, it meets no profile (theorem). E3 is constructible
although its statement is false: `Spec M` over the full word range is refuted by the kernel at
`x = 4294967295`, and the assumption is false. So "met under allowed `[h]`" is not "proven".
NC2: the same claim under `checkAllowing` allowing the assumption is met (the check is not
vacuous). Falsified if E3 is chosen by `selectWith` under any profile, or if the claim of E3
changes with what is allowed.

P3 (a candidate with an assumption that is not allowed is not selected). `selectWith` never
chooses a candidate whose only claims for the asked id carry an assumption (theorem); under
`checkAllowing`, E3 is unmet when the allowed list is empty or names only the other registered
assumption, and met when it names its own. The registry maps names injectively (kernel
theorem). NC3: a registry with two propositions under one name fails that theorem (pinned
error); a raw claim (not built by the adapter) that carries the registered name for another
meaning is accepted by `checkAllowing` (pinned): the assurance model identifies an assumption
by its name only, which the adapter prevents only for claims it builds. Falsified if a
candidate carrying a non-allowed assumption is chosen or met.

P4 (several independent pieces of evidence on one implementation). A method can be given any
list of bases; every claim built for it is about its own subject (theorem). Under `Pt` and `Px`
E2+E4 and E1+E4 are chosen; under `Pp` E1+E4 is chosen. Under `Pp` E2+E4 is **not** chosen:
two records with one id, one subject and the same range are compared, and the weaker (tested)
decides under the same-range reading of the assurance model. So the strong form "adding
evidence never removes admissibility" is predicted false on the current model. NC4: E4 alone
under `Pp` is chosen. Falsified if E2+E4 is chosen under `Pp`, or E1+E4 is not chosen under
`Pp`.

P5 (evidence cannot be moved to another implementation). A proof basis for the function of
`split` given for `M` is a type error (pinned). A measurement record whose subject is the text
of `split` gives no claim for `M` (theorem: every claim built for `f` is about `f`'s subject;
pinned run). NC5: a raw claim written by hand with `M`'s subject is accepted by `selectWith`
(the binding holds for claims built by the adapter, not for every `Assurance.Claim`).
Falsified if moved evidence yields a claim for `M` or makes it chosen.

P6 (a changed implementation does not reuse earlier evidence implicitly). The method `M'`
generated for the same realization under the name `scale2` has another text. A proof basis for
`M` given for `M'` is a type error (pinned); a measurement record of `M` gives no claim for
`M'` (pinned); claims of `M` copied to the candidate of `M'` leave it excluded under `Pt`
(pinned). NC6: a record made for `M'` gives a claim and the candidate is chosen. Falsified if
`M'` is chosen with any evidence made for `M`.

P7 (the same implementation is chosen or not by the requirement). With E1, `M` is chosen under
`Px` and excluded under `Pt` and `Pp`; with E2, chosen under `Pt` and `Px`, excluded under `Pp`;
with E4, chosen under all three; with E0, excluded under all three (pinned table). NC7: a copy
of the table with one predicted outcome changed does not elaborate.
Falsified by any cell differing.

P8 (`Realizes` and its theorems keep their meaning). The adapter declares nothing in
`Evident.Computation` or `Evidentc.Realization`; the statements of `Fit.meets` and `Fit.serves`
are pinned as printed by `#check` and are used as they are (E4 is built from `Fit.meets`
through `Lowering.meets`). NC8: a copy with one changed word in a pinned statement does not
elaborate. Falsified if the adapter must change or wrap a statement of those modules.

Measured side (check.sh): the printed text of `M` is compiled with `rustc` and run on every
input of `R` (E2) and on the points of E1; an oracle written without the Lean development
(`7 * x // 10`) compares. The subject stated in each emitted measurement record is compared with
the subject computed from the emitted text. NC-oracle: the text with one constant changed is
rejected by the oracle. Falsified if the oracle rejects `M` on `R`, or if a record's subject is
not that of the emitted text.

## What would refute the connection as a whole

If any of P1, P3, P5 or P6 is falsified, design C as adapted here is unsound against
`selectWith` and the result is recorded as refuted. A falsified P4 strong form is predicted,
not a failure of the connection; P2 and P7 falsified would show a gap in the adapter.

## Amendments

1. (After the result, from an independent review.) The rule "if any of P1, P3, P5 or P6 is
   falsified, the result is recorded as refuted" applies: P3 is falsified by the empty profile,
   so the README records the result as refuted, and gives the reading for non-empty profiles
   separately as a post-hoc restriction. No prediction or control above is changed.
2. (Same review.) The proposition of `inputsBelow65536` is false (every 32-bit word below
   `65536`), so E3's proof is vacuous; recorded as a limit, not fixed, so that the recorded run
   stays the one evaluated.
