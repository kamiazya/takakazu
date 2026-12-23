# Choices fixed in P3 among the proposals for H2 and for the B-own chain rows

The coordinator made these choices before any trial step. Each time the stricter option was
chosen, not the one that is easier to catch. The proposals are in `README.md` ("Open", items 1
and 2, as first written) and are kept below with the reasons they were not chosen.

## 1. H2 (section 5.2, line 349: "H2: `Offer.candidateId` reads the label")

**Chosen: proposal (a).** The site flips for the label `"copy"` only. The text is replaced once in
`Offer.lean`:383 (`tools/mutate.py`, row `H2`; `mutants/H2.target`, `mutants/H2.replacement`; the
wrapper copy is `candidateIdH2` in `lean/OfferTrial/T7Wrappers.lean`, which `tools/identity.py`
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

**Reason.** Of the three proposals, (a) changes `CandidateId` at the fewest inputs. That makes it
the hardest for the reference to tell apart, and so the strictest test of part (b).

**Not chosen.**
- (b) The site depends on the parity of the label's length. It changes more inputs, so it is
  easier to distinguish.
- (c) Every non-empty label goes to Rust. It changes almost every input.

**Expected (a reading, not a result).** `Offer.candidateId_label` (`Offer.lean`:386-387, `rfl`)
becomes false, so the mutated library is not expected to build. In the grid, group G's list
`[direct@s, copy@s]` is the cell that reaches the change (GRID.md).

## 2. The B-own rows through `selectFeasible` and `generate` (O6, O7, O8′)

**Chosen: proposal (a), copy the chain.** It is in `lean/OfferTrial/T7Chain.lean`.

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
- With `fp := Offer.feasibleProfile` the chain is F's: `IS_SF` and `IS_GOS` prove the named
  theorems' statements for the copies from F's own theorems, by definitional unfolding. This is
  not `Expr.eqv`: the statements name the copies. It is a reading of condition 4, for review.
- `Offer.generateFrom` carries a proof (F's private `check_of_selected`). The copy takes it as a
  parameter `hchk : CheckOf fp`. It is re-proved for F's profile (`check_of_selectedF`) and for
  O7's profile (`check_of_selectedO7`).
- Statements: `StmtSF fp` (`Offer.selectFeasible_ok`) and `StmtGOS gen`
  (`Offer.generate_own_support`). Negations: `N_O6_SF : ¬ StmtSF feasibleProfileO6`,
  `N_O8_SF : ¬ StmtSF feasibleProfileO8` and
  `N_O7_GOS : ¬ StmtGOS (generateVia feasibleProfileO7 check_of_selectedO7)`.
  `N_O6_CV` (`T7.lean`) remains for `check_of_valid`.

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

**Open: O8′ against `Offer.generate_own_support`.**
- Section 5.1's O8′ row names "`Offer.selectFeasible_ok`, `Offer.generate_own_support`". The
  copy of `Offer.generateFrom` needs `CheckOf feasibleProfileO8`. By reading, that proof is
  **false**, not just unproven: at `N_O8_SF`'s input the selection returns `fixed`, but
  `Plan.check` asks for the entry's claim about the WGSL text and fails. This is a reading and
  is not proved here.
- So the copied generation cannot be written for O8′, and no negation of
  `generate_own_support` under O8′ exists in this file.
- The failure is caused by the mutation, not by an unrelated reason, so the fail-closed rule
  above does not decide the case. How section 6 classifies the pair (O8′,
  `generate_own_support`) is left to the coordinator.
- In the mutated library itself the same obligation is the proof of F's `check_of_selected`
  (`Generate.lean`:424-430). That library is predicted not to build at all
  (`PREDICTIONS-BY-READING.md`, O8′).

## O8′ paired with `Offer.generate_own_support` (decided by the trial's coordinator, before any trial step)

The copied chain's `generateFrom` needs a proof of `CheckOf feasibleProfileO8`, which by reading
is made false by the mutation itself, so no negation of `generate_own_support` under O8′ can be
written. Section 5.3 step 4 and section 6 give no rule for a pair whose negation cannot be stated.
Strict side: the pair is recorded as **not caught, with no negation written**, for the reason
above; it is not dropped, not re-paired, and not counted as caught because the copy does not
build. O8′'s other pairing (`selectFeasible_ok`, `N_O8_SF`) is unaffected.
