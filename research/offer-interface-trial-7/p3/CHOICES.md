# Choices fixed in P3 among the proposals for H2 and for the B-own chain rows

The coordinator made these choices before any trial step. Each time the stricter option was
chosen, not the one that is easier to catch. The proposals are in `README.md` ("Open", items 1
and 2, as first written) and are kept below with the reasons they were not chosen.

## 1. H2 (section 5.2, line 349: "H2: `Offer.candidateId` reads the label")

**Chosen: proposal (a).** The site flips for the label `"copy"` only. The text is replaced once in
`Offer.lean`:383 (`tools/mutate.py`, row `H2`; `mutants/H2.target`, `mutants/H2.replacement`; the
wrapper copy is `candidateIdH2` in `lean/OfferTrial/Wrappers/H2.lean`, which `tools/identity.py`
checks):

```
CandidateId := ⟨o.implId, o.site⟩
```

becomes

```
CandidateId :=
  ⟨o.implId, if o.label = "copy" then (match o.site with | .rust => .wgsl | .wgsl => .rust)
    else o.site⟩
```

**Reason.** Of the three proposals, (a) changes `CandidateId` at the fewest inputs: only offers
labelled `"copy"`. That was the reason given when it was chosen ("the hardest to tell apart").
**That reason does not hold for this grid**: group G's offer list
`[directAt s, { directAt s with label := "copy" }]` (`lean/OfferTrial/T7Grid.lean`, `offerLists`)
uses exactly that label, so the change is reached by a fixed cell and is not hard to find there.
Proposal (a) is kept as chosen; the grid is not changed to hide this. Whether the reference tells
the mutant apart is decided in run 1 (B4), and `OUTPUT-MUTANTS.md` states which groups the
output of H2 can be produced for.

**Disclosed: section 5.2's statement is false at F for H2.** Section 5.2 (lines 347-353) says of H1
that it is "named by no listed theorem", and of H1 to H3 that "no listed theorem states its
property". Under proposal (a), the listed theorem `Offer.candidateId_label` (section 2, row
"Candidate identity by structure"; `Offer.lean`:386-387, proved by `rfl`) states that the
`CandidateId` does not depend on the label, and becomes false: so a listed theorem does name the
property that H2 changes. This is recorded and not repaired: H2 has no part (a) pair, as section
5.2 says, and nothing is counted from `candidateId_label` for it.

**Not chosen.**
- (b) The site depends on the parity of the label's length. It changes more inputs, so it is
  easier to distinguish.
- (c) Every non-empty label goes to Rust. It changes almost every input.

**Expected (a reading, not a result).** `Offer.candidateId_label` (`Offer.lean`:386-387, `rfl`)
becomes false, so the mutated library is not expected to build. In the grid, group G's list
`[direct@s, copy@s]` is the cell that reaches the change (GRID.md).

**H2's output in group G: the collect chain copied with `candidateId` as a parameter.** The
earlier draft produced H2's output in group I only, and it predicted by reading that H2 would not
be caught by B4: group I has no label `"copy"`, and group G read F's `Offer.candidateId` through
`Offer.collect`. **This copy was decided after that prediction had been read.** It repairs a
defect of the mechanism of `OUTPUT-MUTANTS.md`: the printer's parameters did not reach the
function the mutant changes. It changes no target, replacement, pairing, cell or label.
`Out/Base.lean` copies `Offer.withId`, `Offer.classify`, `Offer.outcomes` and `Offer.collect`
(`Collect.lean`:79-110 at F) as `withIdVia` … `collectVia`, with `candidateId` as the parameter
`cid`. Each is marked `-- derived` with what differs. `Grid.Params` has a field `collect`
(`Params.F`: `Offer.collect`), and H2's parameters set `collect := collectVia candidateIdH2`. The
feasible chain and the generation also read `candidateId` (`Feasible.lean`:167, :218, :277), and
they are not copied with it. So H2's `generate` field is `not-produced`, and only `collect` is
compared in G. The identity control uses `collectVia Offer.candidateId`, so the copy is compared
with F's `Offer.collect` on every cell of G. Whether H2 is caught is decided in run 1. Nothing
here predicts it.

## 2. The B-own rows through `selectFeasible` and `generate` (O6, O7, O8′)

**Chosen: proposal (a), copy the chain.** It is in `lean/OfferTrial/T7ChainDefs.lean` (the copies and lemmas, no outcome row), `T7ChainF.lean` (`ChainF_SF`, `ChainF_GOS`) and the negations `Neg/O6_SF.lean`, `Neg/O8_SF.lean`, `Neg/O7_GOS.lean`, one per module.

**Reason.** It is the only proposal that negates the named theorems themselves, so it meets
section 5.1's pairing as written.

**Not chosen.**
- (b) It states the theorem with the profile as a parameter over the data part only, which is a
  reading.
- (c) It writes no negation, so it fails condition 3.
- (d) It negates the lemmas the named theorems rest on, not the theorems themselves.

**How it is implemented.**
- Each function of F between `Offer.feasibleProfile` and `Offer.selectFeasible` /
  `Offer.generate` is copied once, with the profile as its parameter `fp`. The copied
  declarations are `Offer.feasible?`, `feasibleOffers`, `droppedRaw`, `dropped`,
  `feasibleCandidates`, `feasibleRecord`, `findFeasible`, `missingObjective`, the private
  `selectAmong` and `selectChecked`, `selectFeasible`, `FeasibleOffer.Valid`, `Offer.recordOf`,
  `Offer.generateFrom` and `Offer.generate`.
- O8′ also has `asksO8` and `feasibleProfileO8`, copies of `Offer.asks` and
  `Offer.feasibleProfile` that call the wrapper `entryO8`.
- Each copy is marked `-- derived <rows> <file> <F declaration>`. The line after the mark lists
  every place where it differs from F's text (name, parameters, the calls that were replaced).
  `tools/identity.py` cannot check these copies, because they are not byte copies. **The
  independent review checks them by hand against F's text.**
- With `fp := Offer.feasibleProfile` the chain is F's: `ChainF_SF` and `ChainF_GOS` prove the
  statements at the copies from F's own theorems, by definitional unfolding. This is a check of
  the copies for review, not IS. IS (condition 4) compares `IS_SF` and `IS_GOS` (`T7Stmt.lean`),
  the statements at F's own functions, with the listed theorems by `Expr.eqv`. The statements
  take the varied functions as parameters, and no longer the copies.
- `Offer.generateFrom` carries a proof (F's private `check_of_selected`). The copy takes it as a
  parameter `hchk : CheckOf fp`. It is re-proved for F's profile (`check_of_selectedF`) and for
  O7's profile (`check_of_selectedO7`).
- Statements (`T7Stmt.lean`): `StmtSF sel fo rec dr` (`Offer.selectFeasible_ok`; the selection,
  the feasible offers, the record and the drops) and `StmtGOS gen`
  (`Offer.generate_own_support`). Negations: `N_O6_SF : ¬ StmtSF (selectFeasibleVia
  feasibleProfileO6) (feasibleOffersVia …) (feasibleRecordVia …) (droppedVia …)`, `N_O8_SF` in the
  same form with `feasibleProfileO8`, and
  `N_O7_GOS : ¬ StmtGOS (generateVia feasibleProfileO7 check_of_selectedO7)`.
  `N_O6_CV` (`Neg/O6_CV.lean`) remains for `check_of_valid`.

**Limits, kept in the record.**
- A re-proof that fails for a reason that has nothing to do with the mutation counts as "not
  caught", which fails closed.
- None of this has been elaborated. The negations rely on evaluation by `rfl` and `decide`:
  feasibility at a literal input evaluates F's code generator, its printer and
  `Assurance.check`, which P1c did not calibrate (as for A6, `PREDICTIONS-BY-READING.md`). The
  selection's decision is obtained through `selectWith_chosen_of_only`, so `List.mergeSort` is
  not evaluated.

**Literal inputs.**
- O7, section 5.4.1, lines 482-484: "the counterexample input of its negation must have a
  non-empty list of further requirements, each satisfied by the claims". The input is `inputO7`:
  `direct` in Rust, the claims `FeasibleExamples.directClaims` plus `furtherClaim`, and one
  further requirement `further-sat` (proven, with no subject and no range) that `furtherClaim`
  satisfies.
- O8′, section 5.4.1, line 494: "The counterexample input is built from a WGSL offer (for a Rust
  offer the mutant changes nothing), with its literals fixed in P3". The input is `inputO8`:
  `fixedAt` (WGSL, `GenerateExamples`) with `approxInput leastFirst`, and the claims `claimsO8`.
  These are the code link about the WGSL text `fixedWgsl`, and the claim `fixed` about the same
  text at Rust, which is what O8′'s entry requirement asks.
- Values the section does not determine were chosen in P3 and are recorded here: the claim id
  `further-sat`, the missing subject and range of the further requirement, and the use of F's
  fixtures.

**O8′ against `Offer.generate_own_support`: returned to the maintainer under section 0.**
- Section 5.1's O8′ row names "`Offer.selectFeasible_ok`, `Offer.generate_own_support`". The
  copy of `Offer.generateFrom` needs `CheckOf feasibleProfileO8`. By reading, that proof is
  **false**, not just unproven: at `N_O8_SF`'s input the selection returns `fixed`, but
  `Plan.check` asks for the entry's claim about the WGSL text and fails. This is a reading and
  is not proved here.
- So the copied generation cannot be written for O8′, and no negation of
  `generate_own_support` under O8′ exists in this directory.
- Read literally, a pair whose negation cannot be stated does not meet section 6.1's condition
  3, so it would be **not caught**. Sections 5.3 and 6 do not say whether a pair that cannot be
  stated is in that case or is a gap of the preregistration. Before
  P5 "a step that cannot be completed as written stops the work; nothing has been observed, and
  the gap is returned to the maintainer" (section 0, lines 39-41). The pair (O8′,
  `generate_own_support`) is **returned to the maintainer under section 0**: it is not classified
  here (neither caught nor not caught), not dropped, and not re-paired. An earlier draft of this
  file recorded it as "not caught, with no negation written"; that ruling is withdrawn, since it
  was not the maintainer's.
- O8′'s other pairing (`selectFeasible_ok`, `N_O8_SF`) is unaffected. Its output mutant (B4) is
  printed without this proof (`OUTPUT-MUTANTS.md`).
- In the mutated library itself the same obligation is the proof of F's `check_of_selected`
  (`Generate.lean`:424-430). That library is predicted not to build at all
  (`PREDICTIONS-BY-READING.md`, O8′).
