# cardinality-bounds

How many elements of a finite set can be used together, when some values are reserved and some
pairs conflict? A typical case is a set of fixed-width identifiers where two identifiers that are
too close (for example at Hamming distance 1) must not both be issued. This experiment certifies
**lower bounds** by a checked witness and **upper bounds** by a checked count or block cover,
over a finite universe `Fin n` with a decidable membership predicate `P` and a conflict relation
`R` given as a function (never as a list of pairs). The checkers are proven sound in Lean core,
for every `n`, `P` and `R`; on two small universes the bounds are compared with an independent
complete search. It answers #583 on its smallest form; the pre-registration is
[PREREGISTRATION.md](PREREGISTRATION.md).

Feasible means: no repeated element, every element a member, and no two elements in conflict.
Only pairs are constrained; a global constraint (for example a limit on how many selected
identifiers share a prefix) is not covered.

## Results

| Hypothesis | Status | What was shown |
|---|---|---|
| H1, lower bound by a checked witness | proven | `witness_sound`, `lower_bound`: a witness that passes `checkWitness` is feasible, so a feasible selection of its size exists |
| H2, upper bounds by counting | proven | `upper_by_count`: a feasible selection has at most as many elements as there are members. `upper_by_cover`: at most as many as a valid block cover has blocks (two distinct members in one block must conflict). `length_le_of_nodup_subset` is proven here, since Lean core v4.19.0 has no lemma that a duplicate-free list contained in another is no longer. Neither bound assumes that `R` is symmetric |
| H3, two small universes | proven bounds, tested exact values | Universe A (4-bit identifiers, 0 and 15 reserved, conflict at distance 1): 14 members, 8 ≤ usable ≤ 8. Universe B (5-bit identifiers, conflict at distance at most 2): 32 members, 4 ≤ usable ≤ 8. The complete search gives 8 and 4, as predicted |

Every prediction of PREREGISTRATION.md section 5 held. In universe B the cover bound (8) is not
tight: the largest feasible selection has 4 elements. A cover with fewer blocks would need larger
blocks of pairwise conflicting values; that no cover with fewer than 6 blocks exists is reasoning
in the pre-registration, not checked here.

The Lean claims were checked by CI's build (the package was not built locally); every theorem
depends on `propext`, `Classical.choice` and `Quot.sound` at most.

## Claims

The manifest (`lake exe generate manifest`) lists:

- `witness_sound` (H1): proven, `CardinalityBounds.witness_sound`, `CardinalityBounds.lower_bound`.
- `upper_by_count`, `upper_by_cover` (H2): proven, `CardinalityBounds.length_le_of_nodup_subset`,
  `CardinalityBounds.upper_by_count`, `CardinalityBounds.upper_by_cover`.
- `universe_bounds` (H3): proven, kernel-decided (`decide +kernel`): `boundsA`, `boundsB`,
  `symmA`, `symmB`, `memberCountA`, `memberCountB`.
- `certificate_controls` (C1–C5): proven, kernel-decided: the witnesses `[1, 1]` (a repeated
  value), `[0, 7]` (a reserved value) and `[1, 3]` (a conflicting pair) and the cover by blocks of
  four are rejected in universe A, and the bound of 7 is refuted.
- `exhaustive_values` (H3): tested, `exhaustive.py`, written from the pre-registration only: its
  own Hamming distance, its own checkers, and a complete search over the sets of members (a branch
  is cut only when taking every remaining member could not beat the best size found).
- `exhaustive_controls` (C6): tested, the same checkers reject the bad certificates of C1–C4, and
  the search fails when told to expect 7 in universe A.

Not claimed: optimality of a cover, bounds beyond these two universes, global constraints, and
any claim of scalability.

## Cost

Observations of one run each, not claims:

- Proof checking: in the CI job `check (cardinality-bounds)` at 763cb6a (GitHub's Ubuntu runner,
  with the shared library already built), `lake build` of the package, which checks every proof
  and kernel-decides the two universes and the controls, took about 7 s; `lake env lean
  Axioms.lean` about 0.3 s.
- Search: `exhaustive.py` took 0.002 s for both universes in that job, and 0.003 s in a run by
  hand before CI.

## Line counts (PREREGISTRATION.md section 9), logged as each module was first written

Physical lines (`wc -l`), counted before the module was built or run.

1. `CardinalityBounds/Defs.lean`: 72 lines (counts toward every hypothesis).
2. `CardinalityBounds/Witness.lean` (H1): 25 lines.
3. `CardinalityBounds/Upper.lean` (H2): 64 lines.
4. `CardinalityBounds/Universes.lean` (H3): 74 lines.
5. `CardinalityBounds/Controls.lean` (H3): 33 lines.
6. `CardinalityBounds.lean` (root module): 5 lines. The skeleton's placeholder of 9 lines was
   replaced before any build; the root module counts toward every hypothesis by its own lines.
7. `Main.lean` (package only): 43 lines.
8. `exhaustive.py`: 106 lines (cap 150).

Totals with `Defs.lean` and the root module: H1 102 (cap 120), H2 141 (cap 250), H3 184 (cap
250); package 316 Lean lines (cap 700). No cap was reached.

## Departures

- **The memory bound.** Section 9 names 4 GiB for any Lean process. The skeleton's `check.sh`
  bounds every Lean process at 3 GiB of resident memory (`scripts/lean-mem.py`), a stricter
  bound, kept as the skeleton sets it.
- **Lean was not run before CI.** Every module was written and counted before the first build,
  which is CI's (at 763cb6a). That build passed with no change to any module.

## Running

```sh
bash experiments/cardinality-bounds/check.sh
```

It needs Lean (elan) and python3.
