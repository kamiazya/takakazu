# cardinality-bounds: pre-registration

This document was written before any definition, proof, script or code of the experiment it
describes, and is committed alone. It fixes the question, the definitions, the hypotheses, the
predictions, the controls, what would refute each hypothesis, the stopping rule and the records,
so that the results in `README.md` can be read against it. It is not updated as the work changes;
a later deviation is recorded in `README.md` with its reason. The skeleton (`scripts/new-experiment.py
cardinality-bounds`) is created after this document is committed.

"Kernel-decided" means proven by `decide` (or `decide +kernel`) or `rfl` in the Lean kernel,
without `native_decide`.

## 1. Question

Issue #583 asks for certified lower and upper bounds on the number of usable elements of a finite
set: a finite universe, a decidable membership predicate and an implicit symmetric conflict
relation, without enumerating a large universe or building its conflict graph. A typical use is a
set of fixed-width identifiers, some values reserved, where two identifiers that are too close
(for example, at Hamming distance 1) must not both be issued. The usable count is then the largest
set of members with no conflicting pair.

This experiment asks, on the smallest form that answers it: can a lower bound be certified by a
checked witness and an upper bound by a checked certificate (a count of members, or a cover of
the members by blocks of pairwise conflicting elements), each checker proven sound in Lean core,
so that the bounds hold as theorems; and do the bounds, on two small universes, agree with an
exhaustive count computed independently?

Out of scope:
- Global constraints other than pairwise conflicts. Feasibility here is pairwise only (section 3),
  and the README says so.
- Optimality of a bound, a search for witnesses or certificates (they are written by hand here),
  dynamic programming, solver certificates, symmetry and orbit arguments (#578), minimum distance
  of a code (#579), rank and unrank (#553), and any claim of scalability.
- Any change to `Evidentc/`, `std/`, another experiment, a workflow or the shared scripts.

## 2. Searched before writing

- Lean core v4.19.0 (the repository's toolchain): `List.Nodup`, `List.Pairwise` with the
  instance `List.instDecidablePairwise`, `List.decidableBAll`, `List.Pairwise.imp_of_mem`,
  `List.Pairwise.and`, `List.pairwise_map`, `List.length_erase_of_mem`, `List.mem_erase_of_ne`,
  `List.Nodup.erase`, `List.finRange`. Core has no lemma that a duplicate-free list contained in
  another is no longer (`Subperm` and `Nodup.length_le_of_subset` are not in core), so that step
  is proven here.
- The repository (`experiments/`, `Evidentc/`, `std/`): no experiment defines an independent set,
  a clique cover or an independence number.
- Mathlib is not used (section 8).

## 3. Definitions fixed now

In `CardinalityBounds/Defs.lean`, for `n : Nat`:

- The universe is `Fin n`. The membership predicate is `P : Fin n → Bool`; the conflict relation
  is `R : Fin n → Fin n → Bool`, given as a function, never as a list of pairs.
- A selection `S : List (Fin n)` is **feasible** when `S.Nodup`, every `x ∈ S` has `P x = true`,
  and `S.Pairwise (fun a b => R a b = false)`. Only pairs are constrained.
- `checkWitness P R S : Bool` is `decide` of feasibility, with the core instances.
- A **block cover** is `block : Fin n → Fin k`. `checkCover P R block : Bool` is `decide` of:
  for all `x y : Fin n`, `P x`, `P y`, `x ≠ y` and `block x = block y` imply `R x y = true`.
- The member count is the number of `x : Fin n` with `P x = true`, over a list of every element
  of `Fin n` defined here.
- `hamming : Fin n → Fin n → Nat` is the number of differing bits of the two values, computed
  from `Nat.xor` by a loop over the bits.

## 4. Hypotheses

- **H1 (lower bound by witness; proven).** For every `n`, `P`, `R` and `S`:
  `checkWitness P R S = true` implies that `S` is feasible, so a feasible selection of size
  `S.length` exists.
- **H2 (upper bounds by counting; proven).** For every `n`, `P`, `R` and feasible `S`:
  (a) `S.length` is at most the member count; (b) for every `k` and `block : Fin n → Fin k` with
  `checkCover P R block = true`, `S.length ≤ k`. Neither statement assumes that `R` is symmetric.
- **H3 (two small universes; kernel-decided bounds, tested exact values).**
  - Universe A: `n = 16` (4-bit identifiers), `P x` is `x ≠ 0 ∧ x ≠ 15` (two reserved values),
    `R x y` is `x ≠ y ∧ hamming x y ≤ 1`.
  - Universe B: `n = 32` (5-bit identifiers), `P x` is true, `R x y` is
    `x ≠ y ∧ hamming x y ≤ 2`.
  - For each: `R` is symmetric (kernel-decided); a witness and a cover written by hand pass their
    checkers (kernel-decided); by H1 and H2 the bounds follow as theorems.
  - An exhaustive search written independently in Python (`exhaustive.py`, from this section only,
    not from the Lean code) computes the largest feasible size and the member count of each
    universe, and re-checks the witnesses and covers with its own checker.

## 5. Predictions (made now, by hand)

- Universe A: member count 14. Witness: the eight odd-weight values `1, 2, 4, 8, 7, 11, 13, 14`
  (pairwise distance at least 2, none reserved). Cover: `block x = x / 2` (8 blocks; the two
  values of a block differ in the lowest bit only). Bounds: 8 ≤ usable ≤ 8, so the exact value
  is 8, and the exhaustive search gives 8.
- Universe B: member count 32. Witness: `0, 7, 25, 30` (`00000, 00111, 11001, 11110`, pairwise
  distance at least 3). Cover: `block x = x / 4` (8 blocks; the values of a block differ in the two
  lowest bits only). Bounds: 4 ≤ usable ≤ 8. The exhaustive search gives 4, so the cover bound is
  not tight here. That a cover with fewer than 6 blocks cannot exist (the largest set of 5-bit
  values with pairwise distance at most 2 has 6 elements) is reasoning, not checked.

## 6. Controls

Kernel-decided, in `Controls.lean`:

- C1: a witness with a repeated value (`[1, 1]` in A) is rejected.
- C2: a witness with a reserved value (`[0, 7]` in A) is rejected.
- C3: a witness with a conflicting pair (`[1, 3]` in A, distance 1) is rejected.
- C4: an invalid cover (`block x = x / 4` in A, whose block `{0, 1, 2, 3}` holds the members
  1 and 2 at distance 2) is rejected.
- C5: an incorrect bound is refuted: "every feasible selection in A has at most 7 elements" is
  proven false from the witness.

Tested, in `check.sh`:

- C6: `exhaustive.py` rejects the bad witnesses and the bad cover of C1–C4 with its own checker,
  and fails when given a wrong expected value (7 for A).

## 7. What would refute

- H1 or H2: no proof of a statement as written, or a decided counterexample.
- H3: a witness or a cover of section 5 that its checker rejects, an exhaustive value that
  differs from section 5, or a control that does not give its stated result. A missed prediction
  is recorded as missed; no universe, witness or cover is changed after a check to make it hold.

## 8. Design and placement

- A new experiment `experiments/cardinality-bounds` (library `CardinalityBounds`), Lean core,
  evident-std and evidentc as the skeleton sets them up; no mathlib, no other experiment.
- Modules: `Defs.lean` (section 3), `Witness.lean` (H1), `Upper.lean` (H2), `Universes.lean`
  (H3), `Controls.lean` (C1–C5), `Main.lean` (the manifest), `Axioms.lean`, the root module
  `CardinalityBounds.lean`; `exhaustive.py` (H3, C6).
- Placement: one unit, `cardinality-bounds/package`, **proposed for** `retain` (the record of the
  question and the result). The proposal is not a decision.

## 9. Stopping rule

**Counting convention**, fixed now:

- Counted: the physical lines (comments and blank lines included) of every `.lean` file under
  `experiments/cardinality-bounds/` written for this experiment, except `Axioms.lean` and
  `lakefile.toml`.
- Each hypothesis counts the modules written for it (section 8) and the root module's own lines;
  `Defs.lean` counts toward every hypothesis; imports are not otherwise followed. `Controls.lean`
  counts toward H3. `Main.lean` counts toward no hypothesis, only toward the package.
- A definition goes in the module of the first hypothesis, in the order H1–H3, that uses it,
  except those of section 3, which are in `Defs.lean`.
- Each module is counted (`wc -l`) and logged in `README.md` when it is first written, before
  the next module is started and before it is built or run.
- A case this convention does not cover, or that it allows more than one reading of, is recorded
  with the count under each reading; the hypothesis is `unknown` if any count passes its cap. No
  reading is chosen by the size of its count.

**Caps** (each includes `Defs.lean` and the root module's lines): H1 120, H2 250, H3 250; package
700 Lean lines; `exhaustive.py` 150 lines. Any Lean process needing more than 4 GiB is a cap too.

**At a cap.** Work on that hypothesis, and on every hypothesis that depends on it (H3 on H1 and
H2), stops at once: no further file of it is written, changed or run. Its statement stays as
written and is recorded `unknown`; what was finished before the cap is reported, and what was
observed after it is reported as an observation, not as evidence. Neither a cap nor the counting
convention is changed after the work starts or after any result is seen.

## 10. Claims and status (planned)

| Claim | Planned status | Basis |
|---|---|---|
| `witness_sound` (H1) | proven | Lean theorem, every `n`, `P`, `R`, `S` |
| `upper_by_count`, `upper_by_cover` (H2) | proven | Lean theorems, every `n`, `P`, `R`, feasible `S`, cover |
| `universe_bounds` (H3: 8 ≤ usable ≤ 8 in A, 4 ≤ usable ≤ 8 in B, symmetry of `R`) | proven | kernel-decided checks with H1 and H2 |
| `certificate_controls` (C1–C5) | proven | kernel-decided |
| `exhaustive_values` (H3: usable 8 and 4, member counts 14 and 32) | tested | `exhaustive.py`, independent of the Lean code |
| `exhaustive_controls` (C6) | tested | `exhaustive.py` |
| optimality of a cover, bounds beyond these universes, global constraints | not claimed | out of scope |

`scripts/tested-claims.py` checks that each tested claim states what the check observed.

## 11. Records

`exhaustive.py` prints its values and the time it took; `check.sh` compares the values with the
manifest. The build and proof time of the package and the search time of `exhaustive.py` are
reported apart in the README, from the CI log of one run; they are observations, not claims.
